import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_16 : directPieceWith K28FastLiteral.rowCode weights 12 16698 17843 r12_16 (0, 247543) 704 := by decide +kernel
theorem direct_check_12_17 : directPieceWith K28FastLiteral.rowCode weights 12 17843 18990 r12_17 (0, 689299) 704 := by decide +kernel
theorem direct_check_12_18 : directPieceWith K28FastLiteral.rowCode weights 12 18990 20166 r12_18 (0, 427224) 704 := by decide +kernel
theorem direct_check_12_19 : directPieceWith K28FastLiteral.rowCode weights 12 20166 21312 r12_19 (0, 818356) 704 := by decide +kernel
theorem direct_check_12_20 : directPieceWith K28FastLiteral.rowCode weights 12 21312 22508 r12_20 (0, 670550) 704 := by decide +kernel
theorem direct_check_12_21 : directPieceWith K28FastLiteral.rowCode weights 12 22508 23689 r12_21 (0, 927692) 704 := by decide +kernel
theorem direct_check_12_22 : directPieceWith K28FastLiteral.rowCode weights 12 23689 24877 r12_22 (0, 479595) 704 := by decide +kernel
theorem direct_check_12_23 : directPieceWith K28FastLiteral.rowCode weights 12 24877 26039 r12_23 (0, 750140) 704 := by decide +kernel
end Elkies28.K28FourData
