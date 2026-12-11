-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_72 : directPieceWith K28FastLiteral.rowCode weights 9 94240 95893 r9_72 (497237, 697985) 704 := by decide +kernel
theorem d9_73 : directPieceWith K28FastLiteral.rowCode weights 9 95893 97610 r9_73 (439558, 1036133) 704 := by decide +kernel
theorem d9_74 : directPieceWith K28FastLiteral.rowCode weights 9 97610 99273 r9_74 (930854, 947198) 704 := by decide +kernel
theorem d9_75 : directPieceWith K28FastLiteral.rowCode weights 9 99273 101002 r9_75 (966087, 197077) 704 := by decide +kernel
theorem d9_76 : directPieceWith K28FastLiteral.rowCode weights 9 101002 102682 r9_76 (761544, 320760) 704 := by decide +kernel
theorem d9_77 : directPieceWith K28FastLiteral.rowCode weights 9 102682 104395 r9_77 (751383, 954240) 704 := by decide +kernel
theorem d9_78 : directPieceWith K28FastLiteral.rowCode weights 9 104395 106127 r9_78 (361505, 1036660) 704 := by decide +kernel
theorem d9_79 : directPieceWith K28FastLiteral.rowCode weights 9 106127 107889 r9_79 (639716, 461136) 704 := by decide +kernel
end Elkies28.K28FourData
