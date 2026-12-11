import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_16 : directPieceWith K28FastLiteral.rowCode weights 1 16698 17843 r1_16 (543335, 657761) 704 := by decide +kernel
theorem direct_check_1_17 : directPieceWith K28FastLiteral.rowCode weights 1 17843 18990 r1_17 (828557, 30463) 704 := by decide +kernel
theorem direct_check_1_18 : directPieceWith K28FastLiteral.rowCode weights 1 18990 20166 r1_18 (907121, 614579) 704 := by decide +kernel
theorem direct_check_1_19 : directPieceWith K28FastLiteral.rowCode weights 1 20166 21312 r1_19 (130375, 316582) 704 := by decide +kernel
theorem direct_check_1_20 : directPieceWith K28FastLiteral.rowCode weights 1 21312 22508 r1_20 (767485, 946970) 704 := by decide +kernel
theorem direct_check_1_21 : directPieceWith K28FastLiteral.rowCode weights 1 22508 23689 r1_21 (423942, 1334) 704 := by decide +kernel
theorem direct_check_1_22 : directPieceWith K28FastLiteral.rowCode weights 1 23689 24877 r1_22 (591493, 595069) 704 := by decide +kernel
theorem direct_check_1_23 : directPieceWith K28FastLiteral.rowCode weights 1 24877 26039 r1_23 (586984, 689280) 704 := by decide +kernel
end Elkies28.K28FourData
