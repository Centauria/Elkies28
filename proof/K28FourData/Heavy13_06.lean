-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_48 : directPieceWith K28FastLiteral.rowCode weights 13 57473 58920 r13_48 (523796, 147578) 704 := by decide +kernel
theorem direct_check_13_49 : directPieceWith K28FastLiteral.rowCode weights 13 58920 60350 r13_49 (320711, 94039) 704 := by decide +kernel
theorem direct_check_13_50 : directPieceWith K28FastLiteral.rowCode weights 13 60350 61779 r13_50 (551606, 356909) 704 := by decide +kernel
theorem direct_check_13_51 : directPieceWith K28FastLiteral.rowCode weights 13 61779 63248 r13_51 (378583, 477601) 704 := by decide +kernel
theorem direct_check_13_52 : directPieceWith K28FastLiteral.rowCode weights 13 63248 64710 r13_52 (546245, 485626) 704 := by decide +kernel
theorem direct_check_13_53 : directPieceWith K28FastLiteral.rowCode weights 13 64710 66222 r13_53 (777947, 919521) 704 := by decide +kernel
theorem direct_check_13_54 : directPieceWith K28FastLiteral.rowCode weights 13 66222 67690 r13_54 (899872, 1031033) 704 := by decide +kernel
theorem direct_check_13_55 : directPieceWith K28FastLiteral.rowCode weights 13 67690 69253 r13_55 (938880, 342577) 704 := by decide +kernel
end Elkies28.K28FourData
