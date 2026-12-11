-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_40 : directPieceWith K28FastLiteral.rowCode weights 9 46431 47790 r9_40 (709124, 603509) 704 := by decide +kernel
theorem d9_41 : directPieceWith K28FastLiteral.rowCode weights 9 47790 49151 r9_41 (239194, 252453) 704 := by decide +kernel
theorem d9_42 : directPieceWith K28FastLiteral.rowCode weights 9 49151 50495 r9_42 (110295, 768956) 704 := by decide +kernel
theorem d9_43 : directPieceWith K28FastLiteral.rowCode weights 9 50495 51881 r9_43 (109635, 461536) 704 := by decide +kernel
theorem d9_44 : directPieceWith K28FastLiteral.rowCode weights 9 51881 53230 r9_44 (663566, 95967) 704 := by decide +kernel
theorem d9_45 : directPieceWith K28FastLiteral.rowCode weights 9 53230 54659 r9_45 (1001880, 343471) 704 := by decide +kernel
theorem d9_46 : directPieceWith K28FastLiteral.rowCode weights 9 54659 56023 r9_46 (803848, 488283) 704 := by decide +kernel
theorem d9_47 : directPieceWith K28FastLiteral.rowCode weights 9 56023 57473 r9_47 (488470, 433540) 704 := by decide +kernel
end Elkies28.K28FourData
