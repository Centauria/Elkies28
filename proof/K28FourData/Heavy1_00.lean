import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_0 : directPieceWith K28FastLiteral.rowCode weights 1 0 971 r1_0 (412930, 151489) 704 := by decide +kernel
theorem direct_check_1_1 : directPieceWith K28FastLiteral.rowCode weights 1 971 1936 r1_1 (801320, 223065) 704 := by decide +kernel
theorem direct_check_1_2 : directPieceWith K28FastLiteral.rowCode weights 1 1936 2925 r1_2 (509681, 512548) 704 := by decide +kernel
theorem direct_check_1_3 : directPieceWith K28FastLiteral.rowCode weights 1 2925 3907 r1_3 (1037406, 955444) 704 := by decide +kernel
theorem direct_check_1_4 : directPieceWith K28FastLiteral.rowCode weights 1 3907 4929 r1_4 (320680, 670746) 704 := by decide +kernel
theorem direct_check_1_5 : directPieceWith K28FastLiteral.rowCode weights 1 4929 5952 r1_5 (381757, 338191) 704 := by decide +kernel
theorem direct_check_1_6 : directPieceWith K28FastLiteral.rowCode weights 1 5952 7004 r1_6 (857737, 458680) 704 := by decide +kernel
theorem direct_check_1_7 : directPieceWith K28FastLiteral.rowCode weights 1 7004 8017 r1_7 (724816, 781729) 704 := by decide +kernel
end Elkies28.K28FourData
