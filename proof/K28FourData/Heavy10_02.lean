import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_16 : directPieceWith K28FastLiteral.rowCode weights 10 16698 17843 r10_16 (0, 247543) 704 := by decide +kernel
theorem direct_check_10_17 : directPieceWith K28FastLiteral.rowCode weights 10 17843 18990 r10_17 (0, 689299) 704 := by decide +kernel
theorem direct_check_10_18 : directPieceWith K28FastLiteral.rowCode weights 10 18990 20166 r10_18 (0, 427224) 704 := by decide +kernel
theorem direct_check_10_19 : directPieceWith K28FastLiteral.rowCode weights 10 20166 21312 r10_19 (0, 818356) 704 := by decide +kernel
theorem direct_check_10_20 : directPieceWith K28FastLiteral.rowCode weights 10 21312 22508 r10_20 (0, 670550) 704 := by decide +kernel
theorem direct_check_10_21 : directPieceWith K28FastLiteral.rowCode weights 10 22508 23689 r10_21 (0, 927692) 704 := by decide +kernel
theorem direct_check_10_22 : directPieceWith K28FastLiteral.rowCode weights 10 23689 24877 r10_22 (0, 479595) 704 := by decide +kernel
theorem direct_check_10_23 : directPieceWith K28FastLiteral.rowCode weights 10 24877 26039 r10_23 (0, 750140) 704 := by decide +kernel
end Elkies28.K28FourData
