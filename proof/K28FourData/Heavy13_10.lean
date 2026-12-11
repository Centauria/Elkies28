-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_80 : directPieceWith K28FastLiteral.rowCode weights 13 107889 109673 r13_80 (915787, 158261) 704 := by decide +kernel
theorem direct_check_13_81 : directPieceWith K28FastLiteral.rowCode weights 13 109673 111339 r13_81 (745050, 367112) 704 := by decide +kernel
theorem direct_check_13_82 : directPieceWith K28FastLiteral.rowCode weights 13 111339 113108 r13_82 (321514, 263969) 704 := by decide +kernel
theorem direct_check_13_83 : directPieceWith K28FastLiteral.rowCode weights 13 113108 114818 r13_83 (231292, 669869) 704 := by decide +kernel
theorem direct_check_13_84 : directPieceWith K28FastLiteral.rowCode weights 13 114818 116590 r13_84 (932737, 694407) 704 := by decide +kernel
theorem direct_check_13_85 : directPieceWith K28FastLiteral.rowCode weights 13 116590 118445 r13_85 (804244, 678128) 704 := by decide +kernel
theorem direct_check_13_86 : directPieceWith K28FastLiteral.rowCode weights 13 118445 120219 r13_86 (442067, 588096) 704 := by decide +kernel
theorem direct_check_13_87 : directPieceWith K28FastLiteral.rowCode weights 13 120219 121998 r13_87 (659794, 271097) 704 := by decide +kernel
end Elkies28.K28FourData
