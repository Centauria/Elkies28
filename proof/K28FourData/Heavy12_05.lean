import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_40 : directPieceWith K28FastLiteral.rowCode weights 12 46431 47790 r12_40 (0, 709124) 704 := by decide +kernel
theorem direct_check_12_41 : directPieceWith K28FastLiteral.rowCode weights 12 47790 49151 r12_41 (0, 239194) 704 := by decide +kernel
theorem direct_check_12_42 : directPieceWith K28FastLiteral.rowCode weights 12 49151 50495 r12_42 (0, 110295) 704 := by decide +kernel
theorem direct_check_12_43 : directPieceWith K28FastLiteral.rowCode weights 12 50495 51881 r12_43 (0, 109635) 704 := by decide +kernel
theorem direct_check_12_44 : directPieceWith K28FastLiteral.rowCode weights 12 51881 53230 r12_44 (0, 663566) 704 := by decide +kernel
theorem direct_check_12_45 : directPieceWith K28FastLiteral.rowCode weights 12 53230 54659 r12_45 (0, 1001880) 704 := by decide +kernel
theorem direct_check_12_46 : directPieceWith K28FastLiteral.rowCode weights 12 54659 56023 r12_46 (0, 803848) 704 := by decide +kernel
theorem direct_check_12_47 : directPieceWith K28FastLiteral.rowCode weights 12 56023 57473 r12_47 (0, 488470) 704 := by decide +kernel
end Elkies28.K28FourData
