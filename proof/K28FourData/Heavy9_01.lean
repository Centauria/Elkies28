-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_8 : directPieceWith K28FastLiteral.rowCode weights 9 8017 9090 r9_8 (759166, 49788) 704 := by decide +kernel
theorem d9_9 : directPieceWith K28FastLiteral.rowCode weights 9 9090 10176 r9_9 (785329, 116076) 704 := by decide +kernel
theorem d9_10 : directPieceWith K28FastLiteral.rowCode weights 9 10176 11261 r9_10 (804802, 674189) 704 := by decide +kernel
theorem d9_11 : directPieceWith K28FastLiteral.rowCode weights 9 11261 12334 r9_11 (315441, 311824) 704 := by decide +kernel
theorem d9_12 : directPieceWith K28FastLiteral.rowCode weights 9 12334 13399 r9_12 (727758, 190233) 704 := by decide +kernel
theorem d9_13 : directPieceWith K28FastLiteral.rowCode weights 9 13399 14464 r9_13 (473838, 833408) 704 := by decide +kernel
theorem d9_14 : directPieceWith K28FastLiteral.rowCode weights 9 14464 15574 r9_14 (470715, 815426) 704 := by decide +kernel
theorem d9_15 : directPieceWith K28FastLiteral.rowCode weights 9 15574 16698 r9_15 (596743, 452213) 704 := by decide +kernel
end Elkies28.K28FourData
