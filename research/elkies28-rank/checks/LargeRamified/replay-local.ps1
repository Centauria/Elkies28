param(
    [Parameter(Mandatory = $true)][string]$Module,
    [string]$SourceDirectory = (Join-Path $PSScriptRoot 'src'),
    [int]$MemoryMiB = 6144
)

$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$sourcePath = (Resolve-Path $SourceDirectory).Path
$deps = 'D:/Spaces/Lean/F2_rank_LB/materials/Elkies28LinearCertMaterials/OUTPUT/DEPS'
$roots = @(
    $sourcePath,
    (Join-Path $root 'local-replay/norm-parity'),
    (Join-Path $root 'local-replay/cft-oleans'),
    (Join-Path $root 'verification/round2-direct'),
    (Join-Path $root 'local-replay/norm-count-scout/build'),
    (Join-Path $root 'local-replay/resume-two-certificate'),
    (Join-Path $root 'evenness-scout/src-build'),
    (Join-Path $root '../ClassCharacterDimTwo/local-replay/parity-cert/build'),
    (Join-Path $root '../ClassCharacterDimTwo/local-replay/positivity-scout'),
    (Join-Path $root 'small-five-square-scout'),
    (Join-Path $root 'small-ramified-scout'),
    (Join-Path $root 'local-replay/five-repair'),
    (Join-Path $root 'local-replay/norm-certificate-generator/generated-tree-110-full/build-resumable'),
    (Join-Path $root 'local-replay/norm-certificate-generator/generated-tree-101-full/build-resumable'),
    (Join-Path $root 'local-replay/independence-20261206-105716/build'),
    (Join-Path $root 'local-replay/independence-20261206-092908/build')
)
$missing = $roots | Where-Object { -not (Test-Path $_ -PathType Container) }
if ($missing) { throw "Missing known cached dependency directories: $missing" }
$oldPath = $env:LEAN_PATH
try {
    $env:LEAN_PATH = [string]::Join(';', ([string[]]$roots))
    $file = Join-Path $sourcePath "$Module.lean"
    $log = Join-Path $sourcePath "$Module.current.log"
    & lake --dir $deps env lean --threads=1 "--memory=$MemoryMiB" "--root=$sourcePath" "-o" (Join-Path $sourcePath "$Module.olean") $file 2>&1 |
        Tee-Object -FilePath $log
    if ($LASTEXITCODE -ne 0) { throw "Lean failed for ${Module}: exit=$LASTEXITCODE, log=$log" }
    if (Select-String -Path $log -Pattern 'error:|sorryAx|admit|native_decide' -Quiet) {
        throw "Unacceptable diagnostic in log: $log"
    }
    "Verified ${Module}: exit=0, log=$log"
}
finally {
    if ($null -eq $oldPath) { Remove-Item Env:LEAN_PATH -ErrorAction SilentlyContinue }
    else { $env:LEAN_PATH = $oldPath }
}
