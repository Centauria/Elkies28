import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_16 : directPieceWith K28FastLiteral.rowCode weights 6 16698 17843 r6_16 (648718, 414039) 704 := by decide +kernel
theorem direct_check_6_17 : directPieceWith K28FastLiteral.rowCode weights 6 17843 18990 r6_17 (96506, 1010806) 704 := by decide +kernel
theorem direct_check_6_18 : directPieceWith K28FastLiteral.rowCode weights 6 18990 20166 r6_18 (791785, 423405) 704 := by decide +kernel
theorem direct_check_6_19 : directPieceWith K28FastLiteral.rowCode weights 6 20166 21312 r6_19 (452704, 1038212) 704 := by decide +kernel
theorem direct_check_6_20 : directPieceWith K28FastLiteral.rowCode weights 6 21312 22508 r6_20 (1017871, 1033067) 704 := by decide +kernel
theorem direct_check_6_21 : directPieceWith K28FastLiteral.rowCode weights 6 22508 23689 r6_21 (979213, 905446) 704 := by decide +kernel
theorem direct_check_6_22 : directPieceWith K28FastLiteral.rowCode weights 6 23689 24877 r6_22 (892045, 955284) 704 := by decide +kernel
theorem direct_check_6_23 : directPieceWith K28FastLiteral.rowCode weights 6 24877 26039 r6_23 (59373, 457976) 704 := by decide +kernel
end Elkies28.K28FourData
