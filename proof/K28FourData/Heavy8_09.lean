-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_72 : directPieceWith K28FastLiteral.rowCode weights 8 94240 95893 r8_72 (0, 497237) 704 := by decide +kernel
theorem d8_73 : directPieceWith K28FastLiteral.rowCode weights 8 95893 97610 r8_73 (0, 439558) 704 := by decide +kernel
theorem d8_74 : directPieceWith K28FastLiteral.rowCode weights 8 97610 99273 r8_74 (0, 930854) 704 := by decide +kernel
theorem d8_75 : directPieceWith K28FastLiteral.rowCode weights 8 99273 101002 r8_75 (0, 966087) 704 := by decide +kernel
theorem d8_76 : directPieceWith K28FastLiteral.rowCode weights 8 101002 102682 r8_76 (0, 761544) 704 := by decide +kernel
theorem d8_77 : directPieceWith K28FastLiteral.rowCode weights 8 102682 104395 r8_77 (0, 751383) 704 := by decide +kernel
theorem d8_78 : directPieceWith K28FastLiteral.rowCode weights 8 104395 106127 r8_78 (0, 361505) 704 := by decide +kernel
theorem d8_79 : directPieceWith K28FastLiteral.rowCode weights 8 106127 107889 r8_79 (0, 639716) 704 := by decide +kernel
end Elkies28.K28FourData
