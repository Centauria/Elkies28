import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_80 : directPieceWith K28FastLiteral.rowCode weights 1 107889 109673 r1_80 (963011, 916139) 704 := by decide +kernel
theorem direct_check_1_81 : directPieceWith K28FastLiteral.rowCode weights 1 109673 111339 r1_81 (256988, 685656) 704 := by decide +kernel
theorem direct_check_1_82 : directPieceWith K28FastLiteral.rowCode weights 1 111339 113108 r1_82 (714444, 1023880) 704 := by decide +kernel
theorem direct_check_1_83 : directPieceWith K28FastLiteral.rowCode weights 1 113108 114818 r1_83 (119569, 566962) 704 := by decide +kernel
theorem direct_check_1_84 : directPieceWith K28FastLiteral.rowCode weights 1 114818 116590 r1_84 (73900, 1003502) 704 := by decide +kernel
theorem direct_check_1_85 : directPieceWith K28FastLiteral.rowCode weights 1 116590 118445 r1_85 (850793, 247690) 704 := by decide +kernel
theorem direct_check_1_86 : directPieceWith K28FastLiteral.rowCode weights 1 118445 120219 r1_86 (470712, 876323) 704 := by decide +kernel
theorem direct_check_1_87 : directPieceWith K28FastLiteral.rowCode weights 1 120219 121998 r1_87 (27095, 907588) 704 := by decide +kernel
end Elkies28.K28FourData
