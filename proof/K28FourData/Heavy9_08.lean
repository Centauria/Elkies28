-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d9_64 : directPieceWith K28FastLiteral.rowCode weights 9 81429 83067 r9_64 (119243, 167516) 704 := by decide +kernel
theorem d9_65 : directPieceWith K28FastLiteral.rowCode weights 9 83067 84622 r9_65 (79852, 933506) 704 := by decide +kernel
theorem d9_66 : directPieceWith K28FastLiteral.rowCode weights 9 84622 86249 r9_66 (1020133, 918503) 704 := by decide +kernel
theorem d9_67 : directPieceWith K28FastLiteral.rowCode weights 9 86249 87845 r9_67 (241521, 813835) 704 := by decide +kernel
theorem d9_68 : directPieceWith K28FastLiteral.rowCode weights 9 87845 89386 r9_68 (536971, 844295) 704 := by decide +kernel
theorem d9_69 : directPieceWith K28FastLiteral.rowCode weights 9 89386 90999 r9_69 (528527, 298380) 704 := by decide +kernel
theorem d9_70 : directPieceWith K28FastLiteral.rowCode weights 9 90999 92650 r9_70 (623000, 642423) 704 := by decide +kernel
theorem d9_71 : directPieceWith K28FastLiteral.rowCode weights 9 92650 94240 r9_71 (460222, 286090) 704 := by decide +kernel
end Elkies28.K28FourData
