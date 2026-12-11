-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_80 : directPieceWith K28FastLiteral.rowCode weights 9 107889 109673 r9_80 (915787, 158261) 704 := by decide +kernel
theorem d9_81 : directPieceWith K28FastLiteral.rowCode weights 9 109673 111339 r9_81 (745050, 367112) 704 := by decide +kernel
theorem d9_82 : directPieceWith K28FastLiteral.rowCode weights 9 111339 113108 r9_82 (321514, 263969) 704 := by decide +kernel
theorem d9_83 : directPieceWith K28FastLiteral.rowCode weights 9 113108 114818 r9_83 (231292, 669869) 704 := by decide +kernel
theorem d9_84 : directPieceWith K28FastLiteral.rowCode weights 9 114818 116590 r9_84 (932737, 694407) 704 := by decide +kernel
theorem d9_85 : directPieceWith K28FastLiteral.rowCode weights 9 116590 118445 r9_85 (804244, 678128) 704 := by decide +kernel
theorem d9_86 : directPieceWith K28FastLiteral.rowCode weights 9 118445 120219 r9_86 (442067, 588096) 704 := by decide +kernel
theorem d9_87 : directPieceWith K28FastLiteral.rowCode weights 9 120219 121998 r9_87 (659794, 271097) 704 := by decide +kernel
end Elkies28.K28FourData
