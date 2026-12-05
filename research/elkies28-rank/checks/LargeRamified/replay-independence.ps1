param(
    [string]$DependencyPackage = "D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials",
    [int]$Jobs = 4
)

$ErrorActionPreference = "Stop"
$here = $PSScriptRoot
$rankRoot = Split-Path (Split-Path $here -Parent) -Parent
$runName = "independence-" + (Get-Date -Format "yyyyMMdd-HHmmss")
$run = Join-Path $here "local-replay\$runName"
$source = Join-Path $run "source"
$build = Join-Path $run "build"
$logs = Join-Path $run "logs"
New-Item -ItemType Directory -Path $source | Out-Null

# The graph builder needs every project-local import under one source root.
Copy-Item (Join-Path $rankRoot "formal\*.lean") $source
Copy-Item (Join-Path $rankRoot "checks\VerificationBaseline\migration-sources\repairs\*.lean") $source
Copy-Item (Join-Path $rankRoot "checks\LowerBoundLocal.lean") $source
Copy-Item (Join-Path $here "src\*.lean") $source

$builder = Join-Path $DependencyPackage "OUTPUT\SCRIPTS\build_lean_graph.py"
Push-Location $DependencyPackage
try {
    & uv run --offline --no-project --python 3.12.14 python -I $builder `
        --source $source --build $build --logs $logs --jobs $Jobs `
        --memory-mib 12000 K28LargeRamifiedW
    if ($LASTEXITCODE -ne 0) {
        throw "Lean graph build failed with exit code $LASTEXITCODE"
    }
}
finally {
    Pop-Location
}

$verification = Join-Path $here "verification\independence"
New-Item -ItemType Directory -Path $verification -Force | Out-Null
Copy-Item (Join-Path $logs "*") $verification -Recurse -Force
Write-Output "Replay logs: $verification"
