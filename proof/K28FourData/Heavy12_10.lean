import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_80 : directPieceWith K28FastLiteral.rowCode weights 12 107889 109673 r12_80 (0, 915787) 704 := by decide +kernel
theorem direct_check_12_81 : directPieceWith K28FastLiteral.rowCode weights 12 109673 111339 r12_81 (0, 745050) 704 := by decide +kernel
theorem direct_check_12_82 : directPieceWith K28FastLiteral.rowCode weights 12 111339 113108 r12_82 (0, 321514) 704 := by decide +kernel
theorem direct_check_12_83 : directPieceWith K28FastLiteral.rowCode weights 12 113108 114818 r12_83 (0, 231292) 704 := by decide +kernel
theorem direct_check_12_84 : directPieceWith K28FastLiteral.rowCode weights 12 114818 116590 r12_84 (0, 932737) 704 := by decide +kernel
theorem direct_check_12_85 : directPieceWith K28FastLiteral.rowCode weights 12 116590 118445 r12_85 (0, 804244) 704 := by decide +kernel
theorem direct_check_12_86 : directPieceWith K28FastLiteral.rowCode weights 12 118445 120219 r12_86 (0, 442067) 704 := by decide +kernel
theorem direct_check_12_87 : directPieceWith K28FastLiteral.rowCode weights 12 120219 121998 r12_87 (0, 659794) 704 := by decide +kernel
end Elkies28.K28FourData
