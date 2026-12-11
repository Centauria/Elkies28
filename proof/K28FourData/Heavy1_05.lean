import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_40 : directPieceWith K28FastLiteral.rowCode weights 1 46431 47790 r1_40 (80535, 343225) 704 := by decide +kernel
theorem direct_check_1_41 : directPieceWith K28FastLiteral.rowCode weights 1 47790 49151 r1_41 (327713, 968471) 704 := by decide +kernel
theorem direct_check_1_42 : directPieceWith K28FastLiteral.rowCode weights 1 49151 50495 r1_42 (815101, 779156) 704 := by decide +kernel
theorem direct_check_1_43 : directPieceWith K28FastLiteral.rowCode weights 1 50495 51881 r1_43 (391777, 451003) 704 := by decide +kernel
theorem direct_check_1_44 : directPieceWith K28FastLiteral.rowCode weights 1 51881 53230 r1_44 (432363, 218363) 704 := by decide +kernel
theorem direct_check_1_45 : directPieceWith K28FastLiteral.rowCode weights 1 53230 54659 r1_45 (512631, 205020) 704 := by decide +kernel
theorem direct_check_1_46 : directPieceWith K28FastLiteral.rowCode weights 1 54659 56023 r1_46 (733673, 298227) 704 := by decide +kernel
theorem direct_check_1_47 : directPieceWith K28FastLiteral.rowCode weights 1 56023 57473 r1_47 (609059, 815565) 704 := by decide +kernel
end Elkies28.K28FourData
