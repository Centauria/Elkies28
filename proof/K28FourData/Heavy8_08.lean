-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_64 : directPieceWith K28FastLiteral.rowCode weights 8 81429 83067 r8_64 (0, 119243) 704 := by decide +kernel
theorem d8_65 : directPieceWith K28FastLiteral.rowCode weights 8 83067 84622 r8_65 (0, 79852) 704 := by decide +kernel
theorem d8_66 : directPieceWith K28FastLiteral.rowCode weights 8 84622 86249 r8_66 (0, 1020133) 704 := by decide +kernel
theorem d8_67 : directPieceWith K28FastLiteral.rowCode weights 8 86249 87845 r8_67 (0, 241521) 704 := by decide +kernel
theorem d8_68 : directPieceWith K28FastLiteral.rowCode weights 8 87845 89386 r8_68 (0, 536971) 704 := by decide +kernel
theorem d8_69 : directPieceWith K28FastLiteral.rowCode weights 8 89386 90999 r8_69 (0, 528527) 704 := by decide +kernel
theorem d8_70 : directPieceWith K28FastLiteral.rowCode weights 8 90999 92650 r8_70 (0, 623000) 704 := by decide +kernel
theorem d8_71 : directPieceWith K28FastLiteral.rowCode weights 8 92650 94240 r8_71 (0, 460222) 704 := by decide +kernel
end Elkies28.K28FourData
