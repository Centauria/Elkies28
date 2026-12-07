# Extend a completed final-dimension replay to its independent audit without
# rebuilding the verified dependency closure.  All outputs remain local-only.
param(
    [Parameter(Mandatory = $true)][string]$RunDirectory,
    [string]$DependencyPackage = "D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials",
    [int]$Jobs = 2
)
$ErrorActionPreference = "Stop"
$run = (Resolve-Path -LiteralPath $RunDirectory).Path
$source = Join-Path $run "source"
$build = Join-Path $run "build"
$prior = Join-Path $run "logs\run.jsonl"
$logs = Join-Path $run "logs-final-audit"
foreach ($path in @($source, $build, $prior)) {
    if (-not (Test-Path -LiteralPath $path)) { throw "Missing replay input: $path" }
}
New-Item -ItemType Directory -Path $logs -ErrorAction Stop | Out-Null
$builder = Join-Path $DependencyPackage "OUTPUT\SCRIPTS\build_lean_graph.py"
Push-Location $DependencyPackage
try {
    & uv run --offline --no-project --python 3.12.14 python -I $builder `
        --source $source --build $build --logs $logs `
        --extend-from $prior --jobs $Jobs --memory-mib 12000 K28FinalAudit
    if ($LASTEXITCODE -ne 0) { throw "Final audit extension failed: $LASTEXITCODE" }
}
finally { Pop-Location }
Write-Output "Final audit replay logs (local only): $logs"
