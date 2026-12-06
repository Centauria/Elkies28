$ErrorActionPreference='Stop'
$deps='D:\Spaces\Lean\F2_rank_LB\materials\Elkies28LinearCertMaterials\OUTPUT\DEPS'
$root='D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks'
$h="$root\ClassCharacterDimTwo\local-replay\big-frobenius"
$src="$root\LargeRamified\src"
$env:LEAN_PATH=@($h,"$root\LargeRamified\verification\round2-direct",$src,"$root\LargeRamified\local-replay\independence\kummer-scout-build","$root\LargeRamified\local-replay\round2-build","$root\LargeRamified\local-replay\cft-oleans","$root\ClassCharacterDimTwo\local-replay\parity-cert\build","$root\LargeRamified\local-replay\independence\build4") -join ';'
& lake --dir $deps env lean -R $h -o "$h\FinalBits.olean" "$h\FinalBits.lean" 2>&1 | Tee-Object -FilePath "$h\FinalBits.log"
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& lake --dir $deps env lean -R $h -o "$h\LocalizedFrobeniusGeneric.olean" "$h\LocalizedFrobeniusGeneric.lean" 2>&1 | Tee-Object -FilePath "$h\LocalizedFrobeniusGeneric.log"
if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
& lake --dir $deps env lean -R $src -o "$h\K28BigPrimeFrobenius.olean" "$src\K28BigPrimeFrobenius.lean" 2>&1 | Tee-Object -FilePath "$h\K28BigPrimeFrobenius.log"
exit $LASTEXITCODE
