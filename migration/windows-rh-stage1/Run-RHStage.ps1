#requires -version 5.1
[CmdletBinding()]
param(
    [string]$Root = 'C:\G4330',
    [ValidateRange(1,64)][int]$Processors = 24,
    [ValidateRange(5,300)][int]$PollSeconds = 30
)

Set-StrictMode -Version 2
$ErrorActionPreference = 'Stop'
$utf8 = [Text.UTF8Encoding]::new($false)
$toolchain = 'leanprover/lean4:v4.33.0'
$leanCommit = 'd8b18978322de05a8f3dba51ef03cf5461676c17'
$mathlibCommit = 'db584cd6d46c92f209a44c0f1c829460d327499d'
$manifestHash = '0cf72b40a7674e627e43daaec16eb7bd5d8926361baa15bfddb2f03850ecc0a8'
$theorem = 'RHIndexed.riemannHypothesis'
$target = '+New.RHOnly'

function Get-Sha([string]$Path) {
    return (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
}

function Write-Record([string]$Path, $Record) {
    $temp = $Path + '.tmp-' + [guid]::NewGuid().ToString('N')
    try {
        [IO.File]::WriteAllText($temp, ($Record | ConvertTo-Json -Depth 5), $utf8)
        [IO.File]::Move($temp, $Path)
    } finally {
        if ([IO.File]::Exists($temp)) { [IO.File]::Delete($temp) }
    }
}

function Open-Lock([string]$Path) {
    try { return [IO.File]::Open($Path, 'OpenOrCreate', 'ReadWrite', 'None') }
    catch [IO.IOException] {
        $win32 = $_.Exception.GetBaseException().HResult -band 0xFFFF
        if ($win32 -in @(32,33)) { return $null }
        throw
    }
}

function Invoke-Logged([string]$Program, [string[]]$Arguments, [string]$Log) {
    $writer = [IO.StreamWriter]::new($Log, $false, $utf8)
    $writer.AutoFlush = $true
    try {
        # Native stderr shares the log with stdout in Windows PowerShell 5.1.
        $ErrorActionPreference = 'Continue'
        & $Program @Arguments 2>&1 | ForEach-Object {
            $line = $_.ToString()
            $writer.WriteLine($line)
            Write-Host $line
        }
        return $LASTEXITCODE
    } finally { $writer.Dispose() }
}

function Get-SourceRevision([string]$Mode, [string]$Revision) {
    $params = @{ Project = $project; Work = $work; Mode = $Mode }
    if ($Revision) { $params.Revision = $Revision }
    $output = @(& $sync @params)
    if ($output.Count -ne 1 -or [string]$output[0] -cnotmatch '^[0-9a-f]{40}$') {
        throw "Source synchronization returned an invalid revision in $Mode mode."
    }
    return [string]$output[0]
}

function Set-CompilerEnvironment {
    $elanDir = $env:ELAN_HOME
    if (-not $elanDir) { $elanDir = Join-Path $env:USERPROFILE '.elan' }
    foreach ($name in @('LEAN','LEAN_GITHASH','LEAN_PATH','LEAN_SRC_PATH','LEAN_ARGS','LAKE',
                        'LAKE_HOME','LAKE_OVERRIDE_LEAN','LAKE_CONFIG','LAKE_PACKAGES_DIR','LAKE_CACHE_DIR')) {
        [Environment]::SetEnvironmentVariable($name, $null, 'Process')
    }
    $env:ELAN_TOOLCHAIN = $toolchain
    $env:LEAN_SYSROOT = Join-Path $elanDir 'toolchains\leanprover--lean4---v4.33.0'
    $bin = Join-Path $env:LEAN_SYSROOT 'bin'
    $env:PATH = $bin + ';' + $env:PATH
    $env:MATHLIB_CACHE_DIR = Join-Path $Root 'cache\mathlib'
    $env:NO_COLOR = '1'
    # Match the cached Windows port without changing user or repository settings.
    $configIndex = 0
    if ($env:GIT_CONFIG_COUNT) { $configIndex = [int]$env:GIT_CONFIG_COUNT }
    foreach ($option in @(@('core.longpaths','true'), @('core.autocrlf','false'))) {
        [Environment]::SetEnvironmentVariable("GIT_CONFIG_KEY_$configIndex", $option[0], 'Process')
        [Environment]::SetEnvironmentVariable("GIT_CONFIG_VALUE_$configIndex", $option[1], 'Process')
        $configIndex++
    }
    $env:GIT_CONFIG_COUNT = [string]$configIndex
    $proc = Get-Process -Id $PID
    $allowed = $proc.ProcessorAffinity.ToInt64()
    [long]$mask = 0
    $n = 0
    for ($i = 0; $i -lt 64 -and $n -lt $Processors; $i++) {
        $bit = [long]1 -shl $i
        if (($allowed -band $bit) -ne 0) { $mask = $mask -bor $bit; $n++ }
    }
    if ($n -eq 0) { throw 'No processors are available for the cached build.' }
    if ($mask -ne $allowed) { $proc.ProcessorAffinity = [IntPtr]::new($mask) }
    $env:LEAN_NUM_THREADS = [string]$n
    return $bin
}

function Test-WarmProject([string]$Directory) {
    if (([IO.File]::ReadAllText((Join-Path $Directory 'lean-toolchain'))).Trim() -cne $toolchain) {
        throw "The cached project has a different Lean pin: $Directory"
    }
    foreach ($shadow in @('lakefile.lean','.lake\package-overrides.json')) {
        if (Test-Path -LiteralPath (Join-Path $Directory $shadow)) { throw "Unexpected Lake override: $shadow" }
    }
    $manifest = Join-Path $Directory 'lake-manifest.json'
    if ((Get-Sha $manifest) -cne $manifestHash) { throw 'The cached dependency manifest differs from the 4.33.0 port.' }
    $lockData = Get-Content -LiteralPath $manifest -Encoding UTF8 -Raw | ConvertFrom-Json
    $packages = Join-Path $Directory $lockData.packagesDir
    foreach ($dep in $lockData.packages) {
        $path = Join-Path $packages $dep.name
        if (-not (Test-Path -LiteralPath (Join-Path $path '.git'))) { throw "Missing cached dependency: $($dep.name)" }
        $sha = @(& $git --no-optional-locks -C $path rev-parse HEAD)
        if ($LASTEXITCODE -ne 0 -or $sha.Count -ne 1 -or $sha[0] -cne $dep.rev) { throw "Dependency pin mismatch: $($dep.name)" }
        $changes = @(& $git --no-optional-locks -C $path status --porcelain --untracked-files=normal --ignore-submodules=none)
        if ($LASTEXITCODE -ne 0 -or $changes.Count -ne 0) { throw "Cached dependency has changes: $($dep.name)" }
    }
}

function Assert-RHAudit([string]$Log) {
    $text = [IO.File]::ReadAllText($Log)
    $reports = [regex]::Matches($text, "(?m)^'([^'\r\n]+)' depends on axioms:\s*\[([^\[\]]*)\]")
    if ($reports.Count -ne 1 -or $reports[0].Groups[1].Value -cne $theorem) {
        throw "Expected one axiom report for $theorem."
    }
    $axioms = @($reports[0].Groups[2].Value.Split(',') | ForEach-Object { $_.Trim() })
    if ($axioms.Count -ne 3 -or $axioms -cnotcontains 'propext' -or
        $axioms -cnotcontains 'Classical.choice' -or $axioms -cnotcontains 'Quot.sound') {
        throw "Unexpected axioms for ${theorem}: $($axioms -join ', ')"
    }
}

if ($env:OS -ne 'Windows_NT') { throw 'This entry point requires the native Windows cached project.' }
$Root = [IO.Path]::GetFullPath($Root)
$work = Join-Path $Root 'compact-4330'
$project = Join-Path $work 'project'
$sync = Join-Path $PSScriptRoot 'Sync-RHStage.ps1'
if (-not [IO.File]::Exists($sync)) { throw "Missing source synchronizer: $sync" }
$runBase = Join-Path $work 'rh-stage-runs'
[void][IO.Directory]::CreateDirectory($runBase)
$sessionLock = Open-Lock (Join-Path $work 'rh-stage-session.lock')
if ($null -eq $sessionLock) { throw "An RH repair session is already open in $work." }
try {
    [Console]::OutputEncoding = $utf8
    $OutputEncoding = $utf8
    $bin = Set-CompilerEnvironment
    $lean = Join-Path $bin 'lean.exe'
    $lake = Join-Path $bin 'lake.exe'
    $git = (Get-Command git.exe -CommandType Application | Select-Object -First 1).Source
    $attempted = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $first = $true
    $lastNotice = ''
    Write-Host "RH repair session is open. Cached project: $project"
    Write-Host "Target $target. Logs: $runBase. Press Ctrl+C to close."
    while ($true) {
        if (-not $first) { Start-Sleep -Seconds $PollSeconds }
        $first = $false
        $buildLock = $null
        $entered = $false
        $run = $null
        $sha = $null
        $phase = 'check-revision'
        try {
            $sha = Get-SourceRevision 'Check' ''
            if ($attempted.Contains($sha)) { continue }
            $phase = 'acquire-cache'
            $buildLock = Open-Lock (Join-Path $work 'run.lock')
            if ($null -eq $buildLock) {
                $msg = 'Another build owns the cache. Waiting in this session.'
                if ($msg -ne $lastNotice) { Write-Host $msg; $lastNotice = $msg }
                continue
            }
            $stamp = [DateTime]::UtcNow.ToString('yyyyMMddTHHmmssZ') + '-' + [guid]::NewGuid().ToString('N').Substring(0,8)
            $run = Join-Path $runBase $stamp
            [void][IO.Directory]::CreateDirectory($run)
            $phase = 'sync-source'
            if ((Get-SourceRevision 'Apply' $sha) -cne $sha) { throw 'The installed revision differs from the requested commit.' }
            $phase = 'check-environment'
            if (-not [IO.File]::Exists($lean) -or -not [IO.File]::Exists($lake)) { throw "Missing native Lean/Lake at $bin" }
            Test-WarmProject $project
            Push-Location -LiteralPath $project
            $entered = $true
            $versionLog = Join-Path $run '00-toolchain.log'
            $code = Invoke-Logged $lean @('--version') $versionLog
            $expected = "Lean (version 4.33.0, x86_64-w64-windows-gnu, commit $leanCommit, Release)"
            if ($code -ne 0 -or ([IO.File]::ReadAllText($versionLog)).Trim() -cne $expected) { throw 'Unexpected compiler identity.' }
            $phase = 'check-warm-cache'
            $probeLog = Join-Path $run '01-cache.log'
            $code = Invoke-Logged $lake @('--keep-toolchain','--no-cache','--no-build','build','@mathlib/+Mathlib') $probeLog
            if ($code -ne 0) { throw "The pinned mathlib cache is not ready (exit $code)." }

            # Once a full build starts, a repair must carry a new commit for automatic re-entry.
            $phase = 'build'
            [void]$attempted.Add($sha)
            $lastNotice = ''
            Write-Host "Building $target at $sha. Attempt: $run"
            $source = Join-Path $project 'src\New\RHOnly.lean'
            $audit = Join-Path $project 'scripts\AuditRH.lean'
            $sourceHash = Get-Sha $source
            $auditHash = Get-Sha $audit
            $buildLog = Join-Path $run '04-build.log'
            $code = Invoke-Logged $lake @('--keep-toolchain','--no-cache','--no-ansi','--log-level=info','build',$target) $buildLog
            if ($code -ne 0) { throw "Cached build exited $code. Full diagnostics: $buildLog" }
            $phase = 'audit-rh'
            $auditLog = Join-Path $run '05-axioms.log'
            $code = Invoke-Logged $lake @('--keep-toolchain','env','lean','scripts/AuditRH.lean') $auditLog
            if ($code -ne 0) { throw "RH type or axiom audit exited $code. Full diagnostics: $auditLog" }
            Assert-RHAudit $auditLog
            if ((Get-Sha $source) -cne $sourceHash -or (Get-Sha $audit) -cne $auditHash) {
                throw 'The RH source or audit changed during this attempt.'
            }
            $phase = 'receipt'
            $receipt = Join-Path $run 'receipt.json'
            Write-Record $receipt ([ordered]@{
                result='LOCAL_RH_4330_BUILD_AND_AXIOMS_PASS'; sourceCommit=$sha; theorem=$theorem
                type='_root_.RiemannHypothesis'; target=$target; leanCommit=$leanCommit; mathlibCommit=$mathlibCommit
                axioms=@('propext','Classical.choice','Quot.sound'); sourceSha256=$sourceHash; auditSourceSha256=$auditHash
                manifestSha256=$manifestHash; oleanSha256=Get-Sha (Join-Path $project '.lake\build\lib\lean\New\RHOnly.olean')
                buildLogSha256=Get-Sha $buildLog; auditLogSha256=Get-Sha $auditLog
                completedUtc=[DateTime]::UtcNow.ToString('o')
            })
            Write-Host "Local RH build and axiom audit passed: $receipt"
            Write-Host 'Session remains open for subsequent committed repairs.'
        } catch {
            $msg = "Stage $phase failed: $($_.Exception.Message)"
            if ($null -ne $run) {
                [IO.File]::WriteAllText((Join-Path $run '07-failure.log'), $msg, $utf8)
            }
            if ($msg -ne $lastNotice -or ($sha -and $attempted.Contains($sha))) {
                Write-Host $msg -ForegroundColor Red
                if ($run) { Write-Host "Attempt: $run" }
                $lastNotice = $msg
                if ($sha -and $attempted.Contains($sha)) {
                    Write-Host 'Build lock will be released. This session will start the next committed revision automatically.'
                } else { Write-Host 'Keeping the session open and retrying after the poll interval.' }
            }
        } finally {
            if ($entered) { Pop-Location }
            if ($null -ne $buildLock) { $buildLock.Dispose() }
        }
    }
} finally { $sessionLock.Dispose() }
