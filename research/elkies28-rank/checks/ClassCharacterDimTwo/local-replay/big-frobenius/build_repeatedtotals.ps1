param([int]$Timeout = 300000)
$h = 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\ClassCharacterDimTwo\local-replay\big-frobenius'
$dirs = @("$h", 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\LargeRamified\local-replay\independence\kummer-scout-build', 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\LargeRamified\local-replay\round2-build', 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\LargeRamified\verification\round2-direct', 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\LargeRamified\local-replay\cft-oleans', 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\ClassCharacterDimTwo\local-replay\parity-cert\build', 'D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks\LargeRamified\local-replay\independence\build4')
$env:LEAN_PATH = ($dirs -join ';')
& lake --dir 'D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials\OUTPUT\DEPS' env lean -R $h -o "$h\RepeatedPrimeTotals.olean" "$h\RepeatedPrimeTotals.lean" 2>&1 | Tee-Object -FilePath "$h\RepeatedPrimeTotals.log"
exit $LASTEXITCODE
