import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_10_48 : directPieceWith K28FastLiteral.rowCode weights 10 57473 58920 r10_48 (0, 523796) 704 := by decide +kernel
theorem direct_check_10_49 : directPieceWith K28FastLiteral.rowCode weights 10 58920 60350 r10_49 (0, 320711) 704 := by decide +kernel
theorem direct_check_10_50 : directPieceWith K28FastLiteral.rowCode weights 10 60350 61779 r10_50 (0, 551606) 704 := by decide +kernel
theorem direct_check_10_51 : directPieceWith K28FastLiteral.rowCode weights 10 61779 63248 r10_51 (0, 378583) 704 := by decide +kernel
theorem direct_check_10_52 : directPieceWith K28FastLiteral.rowCode weights 10 63248 64710 r10_52 (0, 546245) 704 := by decide +kernel
theorem direct_check_10_53 : directPieceWith K28FastLiteral.rowCode weights 10 64710 66222 r10_53 (0, 777947) 704 := by decide +kernel
theorem direct_check_10_54 : directPieceWith K28FastLiteral.rowCode weights 10 66222 67690 r10_54 (0, 899872) 704 := by decide +kernel
theorem direct_check_10_55 : directPieceWith K28FastLiteral.rowCode weights 10 67690 69253 r10_55 (0, 938880) 704 := by decide +kernel
end Elkies28.K28FourData
