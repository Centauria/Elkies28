$ErrorActionPreference = 'Stop'
$deps = 'D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials\OUTPUT\DEPS'
$root = 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks'
$h = "$root\ClassCharacterDimTwo\local-replay\big-frobenius"
$src = "$root\LargeRamified\src"
$env:LEAN_PATH = @(
  $h,
  "$root\LargeRamified\verification\round2-direct",
  "$root\LargeRamified\local-replay\independence\kummer-scout-build",
  "$root\LargeRamified\local-replay\round2-build",
  "$root\LargeRamified\local-replay\cft-oleans",
  "$root\ClassCharacterDimTwo\local-replay\parity-cert\build",
  "$root\LargeRamified\local-replay\independence\build4"
) -join ';'
$modules = @(
  'GenericLocalEvaluation',
  'NumericPrototype',
  'BigPrimePrototype',
  'BigPrimeAggregation',
  'BigPrimeAllChunks',
  'BigPrimeTotals',
  'RepeatedPrimeTemplate',
  'RepeatedPrimeAllChunks',
  'RepeatedPrimeTotals'
)
Get-Content -LiteralPath "$h\headers.txt" -ErrorAction SilentlyContinue | Out-Null
foreach ($module in $modules) {
  $out = "$h\$module.olean"
  if (Test-Path -LiteralPath $out) { Remove-Item -LiteralPath $out }
  Write-Host "BUILD $module"
  & lake --dir $deps env lean -R $h -o $out "$h\$module.lean" 2>&1 |
    Tee-Object -FilePath "$h\$module.log"
  if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
& pwsh -NoProfile -File "$h\build_source_assembly.ps1"
exit $LASTEXITCODE
