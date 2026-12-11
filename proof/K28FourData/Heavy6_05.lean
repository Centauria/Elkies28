import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_40 : directPieceWith K28FastLiteral.rowCode weights 6 46431 47790 r6_40 (423483, 1012384) 704 := by decide +kernel
theorem direct_check_6_41 : directPieceWith K28FastLiteral.rowCode weights 6 47790 49151 r6_41 (819478, 843021) 704 := by decide +kernel
theorem direct_check_6_42 : directPieceWith K28FastLiteral.rowCode weights 6 49151 50495 r6_42 (934192, 604248) 704 := by decide +kernel
theorem direct_check_6_43 : directPieceWith K28FastLiteral.rowCode weights 6 50495 51881 r6_43 (532500, 470304) 704 := by decide +kernel
theorem direct_check_6_44 : directPieceWith K28FastLiteral.rowCode weights 6 51881 53230 r6_44 (840061, 242036) 704 := by decide +kernel
theorem direct_check_6_45 : directPieceWith K28FastLiteral.rowCode weights 6 53230 54659 r6_45 (183103, 510180) 704 := by decide +kernel
theorem direct_check_6_46 : directPieceWith K28FastLiteral.rowCode weights 6 54659 56023 r6_46 (548941, 121235) 704 := by decide +kernel
theorem direct_check_6_47 : directPieceWith K28FastLiteral.rowCode weights 6 56023 57473 r6_47 (295416, 363797) 704 := by decide +kernel
end Elkies28.K28FourData
