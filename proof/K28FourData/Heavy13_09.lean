-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_72 : directPieceWith K28FastLiteral.rowCode weights 13 94240 95893 r13_72 (497237, 697985) 704 := by decide +kernel
theorem direct_check_13_73 : directPieceWith K28FastLiteral.rowCode weights 13 95893 97610 r13_73 (439558, 1036133) 704 := by decide +kernel
theorem direct_check_13_74 : directPieceWith K28FastLiteral.rowCode weights 13 97610 99273 r13_74 (930854, 947198) 704 := by decide +kernel
theorem direct_check_13_75 : directPieceWith K28FastLiteral.rowCode weights 13 99273 101002 r13_75 (966087, 197077) 704 := by decide +kernel
theorem direct_check_13_76 : directPieceWith K28FastLiteral.rowCode weights 13 101002 102682 r13_76 (761544, 320760) 704 := by decide +kernel
theorem direct_check_13_77 : directPieceWith K28FastLiteral.rowCode weights 13 102682 104395 r13_77 (751383, 954240) 704 := by decide +kernel
theorem direct_check_13_78 : directPieceWith K28FastLiteral.rowCode weights 13 104395 106127 r13_78 (361505, 1036660) 704 := by decide +kernel
theorem direct_check_13_79 : directPieceWith K28FastLiteral.rowCode weights 13 106127 107889 r13_79 (639716, 461136) 704 := by decide +kernel
end Elkies28.K28FourData
