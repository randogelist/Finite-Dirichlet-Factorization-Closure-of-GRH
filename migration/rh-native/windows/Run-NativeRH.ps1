#requires -version 5.1
[CmdletBinding()]
param(
    [string]$Root = 'C:\G4330',
    [ValidateRange(1,64)][int]$Processors = 24,
    [ValidateRange(5,300)][int]$PollSeconds = 30,
    [string]$Repository,
    [string]$FormalismCheckout,
    [switch]$Once
)

Set-StrictMode -Version 2
$ErrorActionPreference = 'Stop'
$utf8 = [Text.UTF8Encoding]::new($false)
$toolchain = 'leanprover/lean4:v4.33.0'
$leanCommit = 'd8b18978322de05a8f3dba51ef03cf5461676c17'
$mathlibCommit = 'db584cd6d46c92f209a44c0f1c829460d327499d'
$manifestHash = '0cf72b40a7674e627e43daaec16eb7bd5d8926361baa15bfddb2f03850ecc0a8'
$target = '+RHNative'
$lakeConfig = 'lakefile.rh-native.toml'
$auditFile = 'scripts/AuditRHNative.lean'
$expectedNames = @(
    'RHNative.primeWindowBound_iff_integral',
    'RHNative.fourthTail_tendsto_zero',
    'RHNative.fourthPowerWindowBudget',
    'RHNative.riemannHypothesis_of_fourthPower',
    'RHNative.riemannHypothesis_of_primeWindow'
)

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
    if ($Repository) { $params.Repository = $Repository }
    if ($FormalismCheckout) { $params.FormalismCheckout = $FormalismCheckout }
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
    $manifest = Join-Path $Directory 'lake-manifest.json'
    if ((Get-Sha $manifest) -cne $manifestHash) {
        $rawText = $utf8.GetString([IO.File]::ReadAllBytes($manifest))
        $lfBytes = $utf8.GetBytes($rawText.Replace("`r`n","`n"))
        $sha256 = [Security.Cryptography.SHA256]::Create()
        try { $lfHash = [BitConverter]::ToString($sha256.ComputeHash($lfBytes)).Replace('-','').ToLowerInvariant() }
        finally { $sha256.Dispose() }
        if ($lfHash -cne $manifestHash) { throw 'The cached dependency manifest differs from the 4.33.0 port.' }
    }
    $lockData = Get-Content -LiteralPath $manifest -Encoding UTF8 -Raw | ConvertFrom-Json
    $override = Join-Path $Directory '.lake\package-overrides.json'
    if (Test-Path -LiteralPath $override) {
        $overrides = (Get-Content -LiteralPath $override -Encoding UTF8 -Raw | ConvertFrom-Json).packages
        foreach ($entry in $overrides) {
            $match = @($lockData.packages | Where-Object { $_.name -ceq $entry.name })
            if ($match.Count -ne 1) { throw "Unpinned package override: $($entry.name)" }
            $keys = @($entry.PSObject.Properties.Name | Sort-Object)
            $expectedKeys = @($match[0].PSObject.Properties.Name | Sort-Object)
            if (($keys -join ',') -cne ($expectedKeys -join ',')) { throw "Package override differs: $($entry.name)" }
            foreach ($key in $keys) {
                if ((ConvertTo-Json -InputObject $entry.$key -Compress) -cne
                    (ConvertTo-Json -InputObject $match[0].$key -Compress)) { throw "Package override differs: $($entry.name)" }
            }
        }
    }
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

function Read-NativeAudit([string]$Log) {
    $output = [IO.File]::ReadAllText($Log)
    $pattern = "(?m)^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\[\]]*)\]|does not depend on any axioms)[ \t]*\r?$"
    $matchesFound = [regex]::Matches($output, $pattern)
    if ($matchesFound.Count -ne $expectedNames.Count) { throw 'Expected exactly five native theorem axiom reports.' }
    $reports = [ordered]@{}
    foreach ($report in $matchesFound) {
        $name = $report.Groups[1].Value
        if ($expectedNames -cnotcontains $name -or $reports.Contains($name)) {
            throw "Unexpected or duplicated audit theorem: $name"
        }
        $items = @()
        if ($report.Groups[2].Value.Length -gt 0) {
            $items = @($report.Groups[2].Value.Split(',') | ForEach-Object { $_.Trim() })
        }
        foreach ($item in $items) {
            if (@('propext','Classical.choice','Quot.sound') -cnotcontains $item) {
                throw "Unexpected axiom for ${name}: $item"
            }
        }
        $reports[$name] = $items
    }
    return $reports
}

function Get-NativeSources {
    $sourcePaths = @($lakeConfig, $auditFile, 'src/RHNative.lean', 'scripts/native-sources/formalism-sources.json')
    $modules = Get-ChildItem -LiteralPath (Join-Path $project 'src/RHNative') -Recurse -File -Filter '*.lean'
    foreach ($module in $modules) { $sourcePaths += $module.FullName.Substring($project.Length + 1).Replace('\','/') }
    $lock = Get-Content -LiteralPath (Join-Path $project 'scripts/native-sources/formalism-sources.json') -Encoding UTF8 -Raw | ConvertFrom-Json
    foreach ($item in $lock.files) {
        if ($item.path -cnotmatch '^src/Formalism/(?:[A-Za-z_0-9]+/)*[A-Za-z_0-9]+\.lean$') {
            throw "Invalid Formalism path in source inventory: $($item.path)"
        }
        $sha = Get-Sha (Join-Path $project $item.path)
        if ($sha -cne $item.sha256) { throw "Changed Formalism source: $($item.path)" }
        "$sha  $($item.path)"
    }
    foreach ($name in ($sourcePaths | Sort-Object)) { "$(Get-Sha (Join-Path $project $name))  $name" }
}

function Get-NativeProducts {
    $modules = @('RHNative.lean')
    $sourceDir = Join-Path $project 'src'
    foreach ($file in Get-ChildItem -LiteralPath (Join-Path $sourceDir 'RHNative') -Filter '*.lean' -File -Recurse) {
        $modules += $file.FullName.Substring($sourceDir.Length + 1).Replace('\','/')
    }
    foreach ($module in ($modules | Sort-Object)) {
        $name = '.lake/build/lib/lean/' + [IO.Path]::ChangeExtension($module,'olean').Replace('\','/')
        "$(Get-Sha (Join-Path $project $name))  $name"
    }
}

if ($env:OS -ne 'Windows_NT') { throw 'This entry point uses the native Windows compiler cache.' }
$Root = [IO.Path]::GetFullPath($Root)
$work = Join-Path $Root 'compact-4330'
$project = Join-Path $work 'project'
$sync = Join-Path $PSScriptRoot 'Sync-NativeRH.ps1'
if (-not [IO.File]::Exists($sync)) { throw "Missing source synchronizer: $sync" }
if (-not [IO.Directory]::Exists($project)) { throw "Missing warm compact project: $project" }
$runBase = Join-Path $work 'rh-native-runs'
$resultName = 'LOCAL_WINDOWS_NATIVE_RH_ARITHMETIC_AND_CONDITIONAL_IMPLICATIONS'
[void][IO.Directory]::CreateDirectory($runBase)
$sessionLock = Open-Lock (Join-Path $work 'rh-native-session.lock')
if ($null -eq $sessionLock) { throw "A native RH session is already open in $work." }
try {
    [Console]::OutputEncoding = $utf8
    $OutputEncoding = $utf8
    $bin = Set-CompilerEnvironment
    $lean = Join-Path $bin 'lean.exe'
    $lake = Join-Path $bin 'lake.exe'
    $git = (Get-Command git.exe -CommandType Application | Select-Object -First 1).Source
    $attempted = [Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
    $lakeOptions = @('--keep-toolchain','--file',$lakeConfig)
    $first = $true
    $lastNotice = ''
    Write-Host "Windows cached native RH target $target. Logs: $runBase"
    if (-not $Once) { Write-Host 'The session will remain open for source repairs. Ctrl+C closes it.' }
    while ($true) {
        if (-not $first) { Start-Sleep -Seconds $PollSeconds }
        $first = $false
        $buildLock = $null
        $run = $null
        $entered = $false
        $phase = 'check-revision'
        try {
            $sha = Get-SourceRevision 'Check' ''
            if ($attempted.Contains($sha)) { continue }
            $buildLock = Open-Lock (Join-Path $work 'run.lock')
            if ($null -eq $buildLock) {
                $msg = 'Another compact build owns the cache. Waiting for the lock.'
                if ($lastNotice -ne $msg) { Write-Host $msg; $lastNotice = $msg }
                continue
            }
            $phase = 'install-source'
            if ((Get-SourceRevision 'Apply' $sha) -cne $sha) { throw 'Installed revision differs from requested commit.' }
            $phase = 'check-environment'
            if (-not [IO.File]::Exists($lean) -or -not [IO.File]::Exists($lake)) { throw "Missing pinned compiler at $bin" }
            Test-WarmProject $project
            Push-Location -LiteralPath $project
            $entered = $true
            $stamp = [DateTime]::UtcNow.ToString('yyyyMMddTHHmmssZ') + '-' + [guid]::NewGuid().ToString('N').Substring(0,8)
            $run = Join-Path $runBase $stamp
            [void][IO.Directory]::CreateDirectory($run)
            $versionLog = Join-Path $run '00-toolchain.log'
            $expected = "Lean (version 4.33.0, x86_64-w64-windows-gnu, commit $leanCommit, Release)"
            if ((Invoke-Logged $lean @('--version') $versionLog) -ne 0 -or
                ([IO.File]::ReadAllText($versionLog)).Trim() -cne $expected) { throw 'Unexpected compiler identity.' }
            $probeLog = Join-Path $run '01-cache.log'
            $probe = $lakeOptions + @('--no-cache','--no-build','build','@mathlib/+Mathlib')
            if ((Invoke-Logged $lake $probe $probeLog) -ne 0) { throw "Pinned mathlib cache check failed. See $probeLog" }
            $sourceList = Join-Path $run '02-sources.txt'
            [string[]]$before = @(Get-NativeSources)
            [IO.File]::WriteAllLines($sourceList, $before, $utf8)
            $sourceHash = Get-Sha $sourceList
            $phase = 'build'
            [void]$attempted.Add($sha)
            $lastNotice = ''
            $buildLog = Join-Path $run '04-build.log'
            Write-Host "Building $target at $sha in $project"
            $build = $lakeOptions + @('--no-cache','--no-ansi','--log-level=info','build',$target)
            $code = Invoke-Logged $lake $build $buildLog
            if ($code -ne 0) { throw "Build exited $code. See $buildLog" }
            $phase = 'audit'
            $auditLog = Join-Path $run '05-axioms.log'
            $audit = $lakeOptions + @('env','lean','-DwarningAsError=true',$auditFile)
            $code = Invoke-Logged $lake $audit $auditLog
            if ($code -ne 0) { throw "Theorem audit exited $code. See $auditLog" }
            $reports = Read-NativeAudit $auditLog
            if (($before -join "`n") -cne (@(Get-NativeSources) -join "`n")) { throw 'Native source changed during this build.' }
            Test-WarmProject $project
            $phase = 'receipt'
            $productList = Join-Path $run '06-products.txt'
            [IO.File]::WriteAllLines($productList, [string[]]@(Get-NativeProducts), $utf8)
            $receipt = Join-Path $run 'receipt.json'
            Write-Record $receipt ([ordered]@{
                result=$resultName; sourceCommit=$sha; target=$target
                platform='native Windows'; leanCommit=$leanCommit; mathlibCommit=$mathlibCommit
                manifestPinnedSha256=$manifestHash; manifestSha256=Get-Sha (Join-Path $project 'lake-manifest.json')
                scope='native arithmetic and conditional implications to RiemannHypothesis'; axioms=$reports
                openHypothesis='forall natural m >= 2, RHNative.primeBlock m <= Real.log 2 / (m : Real)^2'
                primeWindowInstantiated=$false; unconditionalRH=$false; netcupVerified=$false
                sourceInventorySha256=$sourceHash; productsSha256=Get-Sha $productList
                buildLogSha256=Get-Sha $buildLog; auditLogSha256=Get-Sha $auditLog
                completedUtc=[DateTime]::UtcNow.ToString('o')
            })
            Write-Host "Five native theorem audits passed. Prime-window assumption open. Receipt: $receipt"
            if ($Once) { break }
        } catch {
            $msg = "Stage $phase failed: $($_.Exception.Message)"
            if ($run) { [IO.File]::WriteAllText((Join-Path $run '07-failure.log'), $msg, $utf8) }
            if ($Once) { throw $msg }
            if ($msg -ne $lastNotice) {
                Write-Host $msg -ForegroundColor Red
                if ($run) { Write-Host "Attempt logs: $run" }
                $lastNotice = $msg
            }
        } finally {
            if ($entered) { Pop-Location }
            if ($null -ne $buildLock) { $buildLock.Dispose() }
        }
    }
} finally { $sessionLock.Dispose() }
