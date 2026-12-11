import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_12_48 : directPieceWith K28FastLiteral.rowCode weights 12 57473 58920 r12_48 (0, 523796) 704 := by decide +kernel
theorem direct_check_12_49 : directPieceWith K28FastLiteral.rowCode weights 12 58920 60350 r12_49 (0, 320711) 704 := by decide +kernel
theorem direct_check_12_50 : directPieceWith K28FastLiteral.rowCode weights 12 60350 61779 r12_50 (0, 551606) 704 := by decide +kernel
theorem direct_check_12_51 : directPieceWith K28FastLiteral.rowCode weights 12 61779 63248 r12_51 (0, 378583) 704 := by decide +kernel
theorem direct_check_12_52 : directPieceWith K28FastLiteral.rowCode weights 12 63248 64710 r12_52 (0, 546245) 704 := by decide +kernel
theorem direct_check_12_53 : directPieceWith K28FastLiteral.rowCode weights 12 64710 66222 r12_53 (0, 777947) 704 := by decide +kernel
theorem direct_check_12_54 : directPieceWith K28FastLiteral.rowCode weights 12 66222 67690 r12_54 (0, 899872) 704 := by decide +kernel
theorem direct_check_12_55 : directPieceWith K28FastLiteral.rowCode weights 12 67690 69253 r12_55 (0, 938880) 704 := by decide +kernel
end Elkies28.K28FourData
