-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_48 : directPieceWith K28FastLiteral.rowCode weights 9 57473 58920 r9_48 (523796, 147578) 704 := by decide +kernel
theorem d9_49 : directPieceWith K28FastLiteral.rowCode weights 9 58920 60350 r9_49 (320711, 94039) 704 := by decide +kernel
theorem d9_50 : directPieceWith K28FastLiteral.rowCode weights 9 60350 61779 r9_50 (551606, 356909) 704 := by decide +kernel
theorem d9_51 : directPieceWith K28FastLiteral.rowCode weights 9 61779 63248 r9_51 (378583, 477601) 704 := by decide +kernel
theorem d9_52 : directPieceWith K28FastLiteral.rowCode weights 9 63248 64710 r9_52 (546245, 485626) 704 := by decide +kernel
theorem d9_53 : directPieceWith K28FastLiteral.rowCode weights 9 64710 66222 r9_53 (777947, 919521) 704 := by decide +kernel
theorem d9_54 : directPieceWith K28FastLiteral.rowCode weights 9 66222 67690 r9_54 (899872, 1031033) 704 := by decide +kernel
theorem d9_55 : directPieceWith K28FastLiteral.rowCode weights 9 67690 69253 r9_55 (938880, 342577) 704 := by decide +kernel
end Elkies28.K28FourData
