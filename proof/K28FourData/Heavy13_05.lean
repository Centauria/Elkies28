-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_40 : directPieceWith K28FastLiteral.rowCode weights 13 46431 47790 r13_40 (709124, 603509) 704 := by decide +kernel
theorem direct_check_13_41 : directPieceWith K28FastLiteral.rowCode weights 13 47790 49151 r13_41 (239194, 252453) 704 := by decide +kernel
theorem direct_check_13_42 : directPieceWith K28FastLiteral.rowCode weights 13 49151 50495 r13_42 (110295, 768956) 704 := by decide +kernel
theorem direct_check_13_43 : directPieceWith K28FastLiteral.rowCode weights 13 50495 51881 r13_43 (109635, 461536) 704 := by decide +kernel
theorem direct_check_13_44 : directPieceWith K28FastLiteral.rowCode weights 13 51881 53230 r13_44 (663566, 95967) 704 := by decide +kernel
theorem direct_check_13_45 : directPieceWith K28FastLiteral.rowCode weights 13 53230 54659 r13_45 (1001880, 343471) 704 := by decide +kernel
theorem direct_check_13_46 : directPieceWith K28FastLiteral.rowCode weights 13 54659 56023 r13_46 (803848, 488283) 704 := by decide +kernel
theorem direct_check_13_47 : directPieceWith K28FastLiteral.rowCode weights 13 56023 57473 r13_47 (488470, 433540) 704 := by decide +kernel
end Elkies28.K28FourData
