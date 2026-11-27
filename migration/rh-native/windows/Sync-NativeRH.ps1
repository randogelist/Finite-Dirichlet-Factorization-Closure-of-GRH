#requires -version 5.1
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Project,
    [Parameter(Mandatory)][string]$Work,
    [Parameter(Mandatory)][ValidateSet('Check','Apply')][string]$Mode,
    [string]$Revision,
    [string]$Repository = 'https://github.com/randogelist/Finite-Dirichlet-Factorization-Closure-of-GRH.git',
    [string]$FormalismCheckout
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
$branch = 'refs/heads/adapter/grh-compact-lean4330'
$originPin = 'cfabf56cd40776cf3f46d6d462f1c5e09dcfe607'
$originUrl = 'https://github.com/homeowmorphism/riemann-hypothesis-original'
$git = (Get-Command git -CommandType Application | Select-Object -First 1).Source
function Git([string[]]$Arguments) {
    $out = & $git @Arguments
    if ($LASTEXITCODE -ne 0) { throw "Git command failed ($LASTEXITCODE): $($Arguments[0])" }
    $out
}
function Branch-Head {
    $lines = @(Git @('ls-remote','--exit-code','--heads',$Repository,$branch))
    if ($lines.Count -ne 1 -or $lines[0] -cnotmatch ('^([a-f0-9]{40})\s+' + [regex]::Escape($branch) + '$')) {
        throw 'Could not pin the compact repair branch.'
    }
    $Matches[1]
}
if ($Mode -eq 'Check') { return (Branch-Head) }
if ($Revision -cnotmatch '^[a-f0-9]{40}$') { throw 'Apply requires a full revision.' }
$Project = [IO.Path]::GetFullPath($Project).TrimEnd([char[]]@('/','\'))
$Work = [IO.Path]::GetFullPath($Work)
if (-not [IO.Directory]::Exists((Join-Path $Project '.lake/build'))) { throw "Missing warm build cache in $Project" }
$null = [IO.Directory]::CreateDirectory($Work)
$mirror = Join-Path $Work 'native-rh-git'
$stateFile = Join-Path $Work 'native-rh-installed.json'
$externalCache = Join-Path $Work 'native-rh-external'
$utf8 = [Text.UTF8Encoding]::new($false, $true)
function Hash-Bytes([byte[]]$Bytes, [switch]$Blob) {
    if ($Blob) {
        $alg = [Security.Cryptography.SHA1]::Create()
        $header = [Text.Encoding]::ASCII.GetBytes(('blob ' + $Bytes.Length + [char]0))
        $null = $alg.TransformBlock($header,0,$header.Length,$header,0)
        $null = $alg.TransformFinalBlock($Bytes,0,$Bytes.Length)
        $digest = $alg.Hash
    } else {
        $alg = [Security.Cryptography.SHA256]::Create()
        $digest = $alg.ComputeHash($Bytes)
    }
    $alg.Dispose()
    ([BitConverter]::ToString($digest)).Replace('-','').ToLowerInvariant()
}
function LF-Hash([byte[]]$Bytes) {
    Hash-Bytes $utf8.GetBytes($utf8.GetString($Bytes).Replace("`r`n","`n"))
}
function Git-Bytes([string]$Directory, [string]$Object) {
    # Native PowerShell redirects binary stdout as text. Read the process stream itself.
    if ($Object -cnotmatch '^[a-f0-9]{40}(:[A-Za-z0-9_./-]+)?$') { throw "Invalid source object: $Object" }
    $psi = [Diagnostics.ProcessStartInfo]::new()
    $psi.FileName = $git
    $psi.WorkingDirectory = $Directory
    $psi.Arguments = "cat-file blob $Object"
    $psi.UseShellExecute = $false
    $psi.RedirectStandardOutput = $true
    $process = [Diagnostics.Process]::Start($psi)
    $buffer = [IO.MemoryStream]::new()
    try {
        $process.StandardOutput.BaseStream.CopyTo($buffer)
        $process.WaitForExit()
        if ($process.ExitCode -ne 0) { throw "Missing Git object $Object in $Directory" }
        return ,$buffer.ToArray()
    } finally { $buffer.Dispose(); $process.Dispose() }
}
function Assert-SafePath([string]$Destination) {
    $rootPath = $Project + [IO.Path]::DirectorySeparatorChar
    $full = [IO.Path]::GetFullPath($Destination)
    if (-not $full.StartsWith($rootPath,[StringComparison]::OrdinalIgnoreCase)) { throw "Outside project: $full" }
    $p = $full
    while ($p -and $p -cne $Project) {
        $item = Get-Item -Force -LiteralPath $p -ErrorAction SilentlyContinue
        if ($null -ne $item -and ($item.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            throw "Refusing redirected source path: $p"
        }
        $p = [IO.Path]::GetDirectoryName($p)
    }
}
function Put-Bytes([string]$Path,[byte[]]$Bytes) {
    $null = [IO.Directory]::CreateDirectory([IO.Path]::GetDirectoryName($Path))
    $tmp = $Path + '.rh-' + [guid]::NewGuid().ToString('N')
    try {
        [IO.File]::WriteAllBytes($tmp,$Bytes)
        if ([IO.File]::Exists($Path)) { [IO.File]::Replace($tmp,$Path,[System.Management.Automation.Language.NullString]::Value) }
        else { [IO.File]::Move($tmp,$Path) }
    } finally { [IO.File]::Delete($tmp) }
}
function Save-State($Applied,$Pending) {
    $text = @{applied=$Applied; pending=$Pending} | ConvertTo-Json -Depth 5
    Put-Bytes $stateFile $utf8.GetBytes($text)
}
function Allowed-Previous($State,[string]$Name,[string]$Digest) {
    foreach ($stage in @($State.applied,$State.pending)) {
        if ($null -eq $stage) { continue }
        $item = $stage.files.PSObject.Properties[$Name]
        if ($null -ne $item -and $item.Value -ceq $Digest) { return $true }
    }
    return $false
}
function Check-NativeDirectory($Sources) {
    $directory = Join-Path $Project 'src/RHNative'
    if (-not [IO.Directory]::Exists($directory)) { return }
    Assert-SafePath $directory
    $dirs = [Collections.Generic.Stack[string]]::new()
    $dirs.Push($directory)
    while ($dirs.Count) {
        foreach ($item in Get-ChildItem -LiteralPath $dirs.Pop() -Force) {
            if ($item.Attributes -band [IO.FileAttributes]::ReparsePoint) { throw "Redirected native source: $($item.FullName)" }
            if ($item.PSIsContainer) { $dirs.Push($item.FullName); continue }
            if ($item.Extension -ine '.lean') { continue }
            $relative = $item.FullName.Substring($Project.Length + 1).Replace('\','/')
            if (-not $Sources.ContainsKey($relative)) {
                throw "Preserved obsolete or untracked native module: $relative. Move it outside src/RHNative before retrying."
            }
        }
    }
}
function Get-Original([string]$Relative,[string]$Digest) {
    $cache = Join-Path $externalCache $Digest
    if ([IO.File]::Exists($cache)) {
        $cached = [IO.File]::ReadAllBytes($cache)
        if ((Hash-Bytes $cached) -ceq $Digest) { return ,$cached }
    }
    if ($FormalismCheckout) { $data = Git-Bytes $FormalismCheckout "$($originPin):$Relative" }
    else {
        $url = "https://raw.githubusercontent.com/homeowmorphism/riemann-hypothesis-original/$originPin/$Relative"
        [Net.ServicePointManager]::SecurityProtocol = [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12
        $client = [Net.WebClient]::new()
        try {
            for ($attempt=1; $attempt -le 3; $attempt++) {
                try { $data = $client.DownloadData($url); break }
                catch { if ($attempt -eq 3) { throw }; Start-Sleep -Seconds $attempt }
            }
        } finally { $client.Dispose() }
    }
    if ((Hash-Bytes $data) -cne $Digest) { throw "Original source mismatch: $Relative" }
    Put-Bytes $cache $data
    return ,$data
}
$guard = [IO.File]::Open((Join-Path $Work 'native-rh-sync.lock'),'OpenOrCreate','ReadWrite','None')
try {
    if (-not [IO.Directory]::Exists($mirror)) { $null = Git @('init','--bare','--quiet',$mirror) }
    & $git -C $mirror show-ref --verify --quiet "refs/rh-native/$Revision"
    if ($LASTEXITCODE -ne 0) {
        $null = Git @('-C',$mirror,'fetch','--depth=1','--no-tags','--quiet',$Repository,$branch)
        $head = Git @('-C',$mirror,'rev-parse','FETCH_HEAD')
        if ($head -cne $Revision) { throw "Branch moved to $head; retry with its current revision." }
        $null = Git @('-C',$mirror,'update-ref',"refs/rh-native/$Revision",$Revision)
    }
    $pins = @{
        'lean-toolchain'='302cd63c54178885b89e669f33b38f12f4dd7ae7e5cac537b3203e3768d8fb2b'
        'lake-manifest.json'='0cf72b40a7674e627e43daaec16eb7bd5d8926361baa15bfddb2f03850ecc0a8'
    }
    foreach ($p in $pins.Keys) {
        $target = Join-Path $Project $p
        Assert-SafePath $target
        if ((LF-Hash ([IO.File]::ReadAllBytes($target))) -cne $pins[$p] -or
            (Hash-Bytes (Git-Bytes $mirror "$($Revision):grh-compact/$p")) -cne $pins[$p]) {
            throw "Dependency pin differs from the warm compact project: $p"
        }
    }
    $known = @{applied=$null; pending=$null}
    if ([IO.File]::Exists($stateFile)) { $known = $utf8.GetString([IO.File]::ReadAllBytes($stateFile)) | ConvertFrom-Json }
    $files = @{}
    $fixed = @('lakefile.toml','src/RHNative.lean','scripts/AuditRHNative.lean',
        'scripts/native-sources/formalism-sources.json','scripts/native-sources/prepare_sources.py')
    $selection = @($fixed + @('src/RHNative') | ForEach-Object { 'grh-compact/' + $_ })
    $rows = @(Git (@('-C',$mirror,'ls-tree','-r',$Revision,'--') + $selection))
    foreach ($row in $rows) {
        if ($row -cnotmatch '^100(?:644|755) blob ([a-f0-9]{40})\tgrh-compact/(.+)$') { throw "Unexpected staged tree: $row" }
        $id = $Matches[1]; $r = $Matches[2]
        if ($r -cnotin $fixed -and $r -cnotmatch '^src/RHNative/(?:[A-Za-z][A-Za-z0-9_]*/)*[A-Za-z][A-Za-z0-9_]*\.lean$') {
            throw "Unexpected native source path: $r"
        }
        if ($r -ceq 'lakefile.toml') { $r='lakefile.rh-native.toml' }
        $files[$r] = Git-Bytes $mirror $id
    }
    foreach ($f in $fixed) {
        $key = if ($f -ceq 'lakefile.toml') { 'lakefile.rh-native.toml' } else { $f }
        if (-not $files.ContainsKey($key)) { throw "Missing committed native input: $key" }
    }
    Check-NativeDirectory $files
    $manifest = $utf8.GetString($files['scripts/native-sources/formalism-sources.json']) | ConvertFrom-Json
    if ($manifest.repository -cne $originUrl -or $manifest.commit -cne $originPin -or $manifest.files.Count -ne 59) {
        throw 'Unexpected external analytic source lock.'
    }
    foreach ($record in $manifest.files) {
        $r = $record.path
        if ($r -cnotmatch '^src/Formalism/(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean$' -or $files.ContainsKey($r) -or
            $record.sha256 -cnotmatch '^[a-f0-9]{64}$' -or $record.git_blob -cnotmatch '^[a-f0-9]{40}$') { throw "Invalid source lock entry: $r" }
        $path = Join-Path $Project $r
        Assert-SafePath $path
        $data = $null
        if ([IO.File]::Exists($path)) {
            $bytes = [IO.File]::ReadAllBytes($path)
            if ((Hash-Bytes $bytes) -ceq $record.sha256) { $data=$bytes }
            elseif ((LF-Hash $bytes) -ceq $record.sha256) { $data=$utf8.GetBytes($utf8.GetString($bytes).Replace("`r`n","`n")) }
            elseif (-not (Allowed-Previous $known $r (Hash-Bytes $bytes)) -and
                -not (Allowed-Previous $known $r (LF-Hash $bytes))) { throw "Preserved local source edit: $r" }
        }
        if ($null -eq $data) { $data=Get-Original $r $record.sha256 }
        if ((Hash-Bytes $data -Blob) -cne $record.git_blob) { throw "Original Git blob mismatch: $r" }
        $files.Add($r,$data)
    }
    $digests=@{}; $before=@{}; $changes=@()
    foreach ($r in $files.Keys) {
        $path = Join-Path $Project $r
        Assert-SafePath $path
        $want = Hash-Bytes $files[$r]
        $digests[$r] = $want
        if ([IO.File]::Exists($path)) {
            $bytes = [IO.File]::ReadAllBytes($path)
            $raw = Hash-Bytes $bytes
            $before[$r] = $raw
            if ($raw -ceq $want) { continue }
            $lf = LF-Hash $bytes
            if ($lf -cne (LF-Hash $files[$r]) -and -not (Allowed-Previous $known $r $raw) -and
                -not (Allowed-Previous $known $r $lf)) { throw "Preserved local source edit: $r" }
        }
        $changes += $r
    }
    $next = @{commit=$Revision; files=$digests}
    if ($changes.Count -gt 0) {
        # Keep the complete preflighted mixed state when a repair follows a partially applied repair.
        Save-State @{commit=$Revision; files=$before} $next
        foreach ($r in $changes) {
            $path = Join-Path $Project $r
            Assert-SafePath $path
            if ([IO.File]::Exists($path)) {
                $live = Hash-Bytes ([IO.File]::ReadAllBytes($path))
                if ($live -ceq $digests[$r]) { continue }
                if (-not $before.ContainsKey($r) -or $live -cne $before[$r]) { throw "Source changed during sync: $r" }
            } elseif ($before.ContainsKey($r)) { throw "Source was removed during sync: $r" }
            Put-Bytes $path $files[$r]
        }
    }
    Save-State $next $null
    return $Revision
} finally { $guard.Dispose() }
