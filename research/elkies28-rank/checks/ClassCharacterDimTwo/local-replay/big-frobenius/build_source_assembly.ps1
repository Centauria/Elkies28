$ErrorActionPreference = 'Stop'
$deps = 'D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials\OUTPUT\DEPS'
$root = 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks'
$h = "$root\ClassCharacterDimTwo\local-replay\big-frobenius"
$src = "$root\LargeRamified\src"
$out = "$h\source-build"
New-Item -ItemType Directory -Force -Path $out | Out-Null

# Rebuild the two consumer-facing modules from their actual Lean sources in an
# isolated LEAN_PATH root, rather than resolving a historical same-named olean.
# Only the generated copies in this owned output directory are written.
Copy-Item -LiteralPath "$src\K28ActualFunctionals.lean" -Destination "$out\K28ActualFunctionals.lean" -Force
Copy-Item -LiteralPath "$src\K28LargeRamifiedDimTwo.lean" -Destination "$out\K28LargeRamifiedDimTwo.lean" -Force
Get-FileHash -Algorithm SHA256 "$out\K28ActualFunctionals.lean","$out\K28LargeRamifiedDimTwo.lean"

$env:LEAN_PATH = @($out, $h,
  "$root\LargeRamified\verification\round2-direct",
  "$root\LargeRamified\local-replay\independence\kummer-scout-build",
  "$root\LargeRamified\local-replay\round2-build",
  "$root\LargeRamified\local-replay\cft-oleans",
  "$root\ClassCharacterDimTwo\local-replay\parity-cert\build",
  "$root\LargeRamified\local-replay\independence\build4") -join ';'

function Invoke-VerifiedLean {
  param([string]$Name, [string]$SourceFile, [string]$Root)
  & lake --dir $deps env lean -R $Root -o "$out\$Name.olean" $SourceFile 2>&1 |
    Tee-Object -FilePath "$h\SourceAssembly-$Name.log"
  if ($LASTEXITCODE -ne 0) {
    Write-Output "SOURCE_ASSEMBLY_FAILURE=$Name,EXIT=$LASTEXITCODE"
    exit $LASTEXITCODE
  }
}
Invoke-VerifiedLean 'K28ActualFunctionals' "$out\K28ActualFunctionals.lean" $out
Invoke-VerifiedLean 'K28LargeRamifiedDimTwo' "$out\K28LargeRamifiedDimTwo.lean" $out
Invoke-VerifiedLean 'FinalBits' "$h\FinalBits.lean" $h
Invoke-VerifiedLean 'LocalizedFrobeniusGeneric' "$h\LocalizedFrobeniusGeneric.lean" $h
Invoke-VerifiedLean 'K28BigPrimeFrobenius' "$src\K28BigPrimeFrobenius.lean" $src
Invoke-VerifiedLean 'FinalConsumer' "$h\FinalConsumer.lean" $h
Write-Output 'SOURCE_ASSEMBLY_EXIT=0'
