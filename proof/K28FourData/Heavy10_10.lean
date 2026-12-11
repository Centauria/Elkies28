import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_80 : directPieceWith K28FastLiteral.rowCode weights 10 107889 109673 r10_80 (0, 915787) 704 := by decide +kernel
theorem direct_check_10_81 : directPieceWith K28FastLiteral.rowCode weights 10 109673 111339 r10_81 (0, 745050) 704 := by decide +kernel
theorem direct_check_10_82 : directPieceWith K28FastLiteral.rowCode weights 10 111339 113108 r10_82 (0, 321514) 704 := by decide +kernel
theorem direct_check_10_83 : directPieceWith K28FastLiteral.rowCode weights 10 113108 114818 r10_83 (0, 231292) 704 := by decide +kernel
theorem direct_check_10_84 : directPieceWith K28FastLiteral.rowCode weights 10 114818 116590 r10_84 (0, 932737) 704 := by decide +kernel
theorem direct_check_10_85 : directPieceWith K28FastLiteral.rowCode weights 10 116590 118445 r10_85 (0, 804244) 704 := by decide +kernel
theorem direct_check_10_86 : directPieceWith K28FastLiteral.rowCode weights 10 118445 120219 r10_86 (0, 442067) 704 := by decide +kernel
theorem direct_check_10_87 : directPieceWith K28FastLiteral.rowCode weights 10 120219 121998 r10_87 (0, 659794) 704 := by decide +kernel
end Elkies28.K28FourData
