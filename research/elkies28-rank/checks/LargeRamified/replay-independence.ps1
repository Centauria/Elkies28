param(
    [string]$DependencyPackage = "D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials",
    [int]$Jobs = 4,
    [string]$Target = "K28LargeRamifiedW",
    [string]$VerificationDirectory = "independence"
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
Copy-Item (Join-Path $rankRoot "checks\ClassCharacterDimTwo\ClassCharacterDimTwo.lean") $source
Copy-Item (Join-Path $rankRoot "checks\ClassCharacterDimTwo\local-replay\big-frobenius\*.lean") $source
Copy-Item (Join-Path $rankRoot "checks\BDFLocalization\src\TauCeti") $source -Recurse
Copy-Item (Join-Path $here "vendor\Lib") $source -Recurse
Copy-Item (Join-Path $here "src\*.lean") $source
# Include the complete norm-certificate trees, rather than rebuilt .oleans.
Copy-Item (Join-Path $here "norm-certificates\*.lean") $source
foreach ($chi in "110", "101") {
    Copy-Item (Join-Path $here "norm-certificates\generated-tree-$chi-full\*.lean") $source
}

$builder = Join-Path $DependencyPackage "OUTPUT\SCRIPTS\build_lean_graph.py"
Push-Location $DependencyPackage
try {
    & uv run --offline --no-project --python 3.12.14 python -I $builder `
        --source $source --build $build --logs $logs --jobs $Jobs `
        --memory-mib 12000 $Target
    if ($LASTEXITCODE -ne 0) {
        throw "Lean graph build failed with exit code $LASTEXITCODE"
    }
}
finally {
    Pop-Location
}

$verification = Join-Path (Join-Path $here "verification") $VerificationDirectory
New-Item -ItemType Directory -Path $verification -Force | Out-Null
Copy-Item (Join-Path $logs "*") $verification -Recurse -Force
Write-Output "Replay logs: $verification"
