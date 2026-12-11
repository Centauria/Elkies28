-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_40 : directPieceWith K28FastLiteral.rowCode weights 8 46431 47790 r8_40 (0, 709124) 704 := by decide +kernel
theorem d8_41 : directPieceWith K28FastLiteral.rowCode weights 8 47790 49151 r8_41 (0, 239194) 704 := by decide +kernel
theorem d8_42 : directPieceWith K28FastLiteral.rowCode weights 8 49151 50495 r8_42 (0, 110295) 704 := by decide +kernel
theorem d8_43 : directPieceWith K28FastLiteral.rowCode weights 8 50495 51881 r8_43 (0, 109635) 704 := by decide +kernel
theorem d8_44 : directPieceWith K28FastLiteral.rowCode weights 8 51881 53230 r8_44 (0, 663566) 704 := by decide +kernel
theorem d8_45 : directPieceWith K28FastLiteral.rowCode weights 8 53230 54659 r8_45 (0, 1001880) 704 := by decide +kernel
theorem d8_46 : directPieceWith K28FastLiteral.rowCode weights 8 54659 56023 r8_46 (0, 803848) 704 := by decide +kernel
theorem d8_47 : directPieceWith K28FastLiteral.rowCode weights 8 56023 57473 r8_47 (0, 488470) 704 := by decide +kernel
end Elkies28.K28FourData
