#requires -version 5.1
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Project,
    [Parameter(Mandatory)][string]$Work,
    [Parameter(Mandatory)][ValidateSet('Check', 'Apply')][string]$Mode,
    [string]$Revision
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$remote = 'https://github.com/randogelist/Finite-Dirichlet-Factorization-Closure-of-GRH.git'
$branch = 'refs/heads/adapter/grh-compact-lean4330'
$base = 'b9bcec89702b8161e95fdf6cfb61fb0c5f8808d9'
$mirror = Join-Path $Work 'rh-stage-git'
$stateFile = Join-Path $Work 'rh-stage-source.json'
$git = (Get-Command git -CommandType Application | Select-Object -First 1).Source

function Invoke-Git([string[]]$Arguments) {
    $output = & $git @Arguments
    if ($LASTEXITCODE -ne 0) { throw "Git failed ($LASTEXITCODE): $($Arguments[0])" }
    $output
}

if ($Mode -eq 'Check') {
    $line = @(Invoke-Git @('ls-remote', '--exit-code', '--heads', $remote, $branch))
    if ($line.Count -ne 1 -or $line[0] -cnotmatch ('^([0-9a-f]{40})\s+' + [regex]::Escape($branch) + '$')) {
        throw 'Could not resolve the repair branch.'
    }
    return $Matches[1]
}
if ($Revision -cnotmatch '^[0-9a-f]{40}$') { throw 'Expected a full commit ID.' }
if (-not (Test-Path -LiteralPath (Join-Path $Project '.lake/build') -PathType Container)) {
    throw "Expected the existing compact build cache in $Project"
}
if (-not (Test-Path -LiteralPath $mirror)) { $null = Invoke-Git @('init', '--bare', $mirror) }
$null = Invoke-Git @('--git-dir', $mirror, 'fetch', '--quiet', '--no-tags', $remote, ($branch + ':refs/heads/repairs'))

function Assert-Ancestor([string]$Ancestor, [string]$Descendant) {
    if ($Ancestor -cnotmatch '^[0-9a-f]{40}$') { throw 'Invalid saved source revision.' }
    & $git --git-dir $mirror merge-base --is-ancestor $Ancestor $Descendant
    if ($LASTEXITCODE -ne 0) { throw "Unexpected branch history: $Ancestor -> $Descendant" }
}
Assert-Ancestor $base $Revision
Assert-Ancestor $Revision 'refs/heads/repairs'

# Caller holds the compact build lock. Store a pending revision before the first
# file replacement so a retry also recognizes bytes installed by an interrupted run.
$last = $base
$pending = $null
if (Test-Path -LiteralPath $stateFile) {
    $state = Get-Content -LiteralPath $stateFile -Raw | ConvertFrom-Json
    $last = $state.applied
    $pending = $state.pending
    Assert-Ancestor $base $last
    Assert-Ancestor $last $Revision
    if ($pending) { Assert-Ancestor $last $pending; Assert-Ancestor $pending $Revision }
}
$oldHashes = Get-Content -LiteralPath (Join-Path $PSScriptRoot 'EarlierSourceHashes.json') -Raw | ConvertFrom-Json
$temp = Join-Path $Work ('rh-snapshot-' + [guid]::NewGuid().ToString('N'))
$null = [IO.Directory]::CreateDirectory($temp)
Add-Type -AssemblyName System.IO.Compression.FileSystem
$pins = @{
    'lean-toolchain' = '302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b'
    'lakefile.toml' = '633d6dcce811838e34244bdbc6e8f6331396cc955ee6a1b22919680f9b9472ad'
    'lake-manifest.json' = '0cf72b40a7674e627e43daaec16eb7bd5d8926361baa15bfddb2f03850ecc0a8'
}
function Digest([string]$Path) { (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant() }
function Save-State([string]$Applied, $PendingRevision) {
    $json = @{applied = $Applied; pending = $PendingRevision} | ConvertTo-Json
    $tmp = $stateFile + '.' + [guid]::NewGuid().ToString('N')
    try {
        [IO.File]::WriteAllText($tmp, $json)
        if ([IO.File]::Exists($stateFile)) {
            [IO.File]::Replace($tmp, $stateFile, [System.Management.Automation.Language.NullString]::Value)
        } else { [IO.File]::Move($tmp, $stateFile) }
    } finally { [IO.File]::Delete($tmp) }
}

function Snapshot([string]$Commit) {
    $dir = Join-Path $temp $Commit
    if (Test-Path -LiteralPath $dir) { return $dir }
    $zip = "$dir.zip"
    $paths = @('grh-compact/src', 'grh-compact/lean-toolchain', 'grh-compact/lakefile.toml', 'grh-compact/lake-manifest.json')
    $overlay = 'migration/windows-rh-stage1'
    $extra = @(Invoke-Git @('--git-dir',$mirror,'ls-tree','--name-only',$Commit,'--',"$overlay/RHOnly.lean","$overlay/AuditRH.lean"))
    $paths += $extra
    $tree = @(Invoke-Git (@('--git-dir',$mirror,'ls-tree','-r',$Commit,'--') + $paths))
    foreach ($entry in $tree) {
        if ($entry -cnotmatch '^100(644|755) blob [a-f0-9]{40}\t(?:grh-compact/(?:src/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean|lean-toolchain|lakefile\.toml|lake-manifest\.json)|migration/windows-rh-stage1/(?:RHOnly|AuditRH)\.lean)$') {
            throw "Unexpected file in compiler source tree: $entry"
        }
    }
    $null = Invoke-Git (@('--git-dir',$mirror,'archive','--format=zip',"--output=$zip",$Commit,'--') + $paths)
    [IO.Compression.ZipFile]::ExtractToDirectory($zip, $dir)
    return $dir
}

function Assert-SafeTarget([string]$File) {
    $path = $File
    while ($path -ne $Project) {
        if (Test-Path -LiteralPath $path) {
            $item = Get-Item -LiteralPath $path -Force
            if (($item.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0) {
                throw "Refusing to modify a redirected source path: $path"
            }
        }
        $parent = [IO.Path]::GetDirectoryName($path)
        if (-not $parent -or $parent -eq $path) { throw 'Source escaped project directory.' }
        $path = $parent
    }
}

try {
    $Project = [IO.DirectoryInfo]::new($Project).FullName.TrimEnd([char[]]@('/', '\'))
    $target = Snapshot $Revision
    $compact = Join-Path $target 'grh-compact'
    foreach ($p in $pins.Keys) {
        if ((Digest (Join-Path $compact $p)) -ne $pins[$p] -or (Digest (Join-Path $Project $p)) -ne $pins[$p]) {
            throw "Build input differs from the pinned 4.33.0 setup: $p"
        }
    }
    $files = @{}
    foreach ($file in Get-ChildItem -LiteralPath (Join-Path $compact 'src') -File -Recurse -Filter '*.lean') {
        $relative = $file.FullName.Substring($compact.Length + 1).Replace('\','/')
        $files[$relative] = 'grh-compact/' + $relative
    }
    $files['src/New/RHOnly.lean'] = 'migration/windows-rh-stage1/RHOnly.lean'
    $files['scripts/AuditRH.lean'] = 'migration/windows-rh-stage1/AuditRH.lean'
    $updates = [Collections.Generic.List[string]]::new()
    foreach ($relative in $files.Keys) {
        $dest = Join-Path $Project $relative
        $src = Join-Path $target $files[$relative]
        $want = Digest $src
        Assert-SafeTarget $dest
        if ([IO.File]::Exists($dest)) {
            $current = Digest $dest
            if ($current -ceq $want) { continue }
            $known = $false
            $historical = $oldHashes.PSObject.Properties[$relative]
            if ($null -ne $historical -and @($historical.Value) -contains $current) { $known = $true }
            foreach ($rev in @($last,$pending)) {
                if ($known -or -not $rev) { continue }
                $prior = Join-Path (Snapshot $rev) $files[$relative]
                if ([IO.File]::Exists($prior) -and (Digest $prior) -ceq $current) { $known = $true }
            }
            if (-not $known) { throw "Preserved unrecognized local edit: $dest" }
        }
        $updates.Add($relative)
    }
    # A deleted module with an old olean could still be importable from this cache.
    # Fail before installing such a revision rather than certifying a mixed tree.
    foreach ($rev in @($last,$pending)) {
        if (-not $rev -or $rev -ceq $Revision) { continue }
        $oldRoot = Join-Path (Snapshot $rev) 'grh-compact'
        foreach ($f in Get-ChildItem -LiteralPath (Join-Path $oldRoot 'src') -File -Recurse -Filter '*.lean') {
            $r = $f.FullName.Substring($oldRoot.Length + 1).Replace('\','/')
            if (-not $files.ContainsKey($r)) { throw "Repair removes cached module $r; explicit cache migration needed." }
        }
    }
    Save-State $last $Revision
    foreach ($relative in $updates) {
        $dest = Join-Path $Project $relative
        $null = [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($dest))
        $tmp = $dest + '.rh-' + [guid]::NewGuid().ToString('N')
        try {
            [IO.File]::Copy((Join-Path $target $files[$relative]), $tmp)
            [IO.File]::SetLastWriteTimeUtc($tmp,[DateTime]::UtcNow)
            if ([IO.File]::Exists($dest)) {
                [IO.File]::Replace($tmp,$dest,[System.Management.Automation.Language.NullString]::Value)
            } else { [IO.File]::Move($tmp,$dest) }
        } finally { [IO.File]::Delete($tmp) }
    }
    Save-State $Revision $null
} finally { if ([IO.Directory]::Exists($temp)) { [IO.Directory]::Delete($temp,$true) } }
return $Revision
