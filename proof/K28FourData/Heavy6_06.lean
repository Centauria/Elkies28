import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_48 : directPieceWith K28FastLiteral.rowCode weights 6 57473 58920 r6_48 (628149, 227813) 704 := by decide +kernel
theorem direct_check_6_49 : directPieceWith K28FastLiteral.rowCode weights 6 58920 60350 r6_49 (131716, 1035744) 704 := by decide +kernel
theorem direct_check_6_50 : directPieceWith K28FastLiteral.rowCode weights 6 60350 61779 r6_50 (1043313, 163163) 704 := by decide +kernel
theorem direct_check_6_51 : directPieceWith K28FastLiteral.rowCode weights 6 61779 63248 r6_51 (659897, 814662) 704 := by decide +kernel
theorem direct_check_6_52 : directPieceWith K28FastLiteral.rowCode weights 6 63248 64710 r6_52 (135069, 508764) 704 := by decide +kernel
theorem direct_check_6_53 : directPieceWith K28FastLiteral.rowCode weights 6 64710 66222 r6_53 (191206, 808057) 704 := by decide +kernel
theorem direct_check_6_54 : directPieceWith K28FastLiteral.rowCode weights 6 66222 67690 r6_54 (424984, 459022) 704 := by decide +kernel
theorem direct_check_6_55 : directPieceWith K28FastLiteral.rowCode weights 6 67690 69253 r6_55 (750948, 721487) 704 := by decide +kernel
end Elkies28.K28FourData
