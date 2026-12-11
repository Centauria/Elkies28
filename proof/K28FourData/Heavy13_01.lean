-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_8 : directPieceWith K28FastLiteral.rowCode weights 13 8017 9090 r13_8 (759166, 49788) 704 := by decide +kernel
theorem direct_check_13_9 : directPieceWith K28FastLiteral.rowCode weights 13 9090 10176 r13_9 (785329, 116076) 704 := by decide +kernel
theorem direct_check_13_10 : directPieceWith K28FastLiteral.rowCode weights 13 10176 11261 r13_10 (804802, 674189) 704 := by decide +kernel
theorem direct_check_13_11 : directPieceWith K28FastLiteral.rowCode weights 13 11261 12334 r13_11 (315441, 311824) 704 := by decide +kernel
theorem direct_check_13_12 : directPieceWith K28FastLiteral.rowCode weights 13 12334 13399 r13_12 (727758, 190233) 704 := by decide +kernel
theorem direct_check_13_13 : directPieceWith K28FastLiteral.rowCode weights 13 13399 14464 r13_13 (473838, 833408) 704 := by decide +kernel
theorem direct_check_13_14 : directPieceWith K28FastLiteral.rowCode weights 13 14464 15574 r13_14 (470715, 815426) 704 := by decide +kernel
theorem direct_check_13_15 : directPieceWith K28FastLiteral.rowCode weights 13 15574 16698 r13_15 (596743, 452213) 704 := by decide +kernel
end Elkies28.K28FourData
