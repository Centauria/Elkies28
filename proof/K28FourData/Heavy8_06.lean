-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_48 : directPieceWith K28FastLiteral.rowCode weights 8 57473 58920 r8_48 (0, 523796) 704 := by decide +kernel
theorem d8_49 : directPieceWith K28FastLiteral.rowCode weights 8 58920 60350 r8_49 (0, 320711) 704 := by decide +kernel
theorem d8_50 : directPieceWith K28FastLiteral.rowCode weights 8 60350 61779 r8_50 (0, 551606) 704 := by decide +kernel
theorem d8_51 : directPieceWith K28FastLiteral.rowCode weights 8 61779 63248 r8_51 (0, 378583) 704 := by decide +kernel
theorem d8_52 : directPieceWith K28FastLiteral.rowCode weights 8 63248 64710 r8_52 (0, 546245) 704 := by decide +kernel
theorem d8_53 : directPieceWith K28FastLiteral.rowCode weights 8 64710 66222 r8_53 (0, 777947) 704 := by decide +kernel
theorem d8_54 : directPieceWith K28FastLiteral.rowCode weights 8 66222 67690 r8_54 (0, 899872) 704 := by decide +kernel
theorem d8_55 : directPieceWith K28FastLiteral.rowCode weights 8 67690 69253 r8_55 (0, 938880) 704 := by decide +kernel
end Elkies28.K28FourData
