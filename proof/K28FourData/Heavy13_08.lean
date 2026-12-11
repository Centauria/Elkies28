-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_13_64 : directPieceWith K28FastLiteral.rowCode weights 13 81429 83067 r13_64 (119243, 167516) 704 := by decide +kernel
theorem direct_check_13_65 : directPieceWith K28FastLiteral.rowCode weights 13 83067 84622 r13_65 (79852, 933506) 704 := by decide +kernel
theorem direct_check_13_66 : directPieceWith K28FastLiteral.rowCode weights 13 84622 86249 r13_66 (1020133, 918503) 704 := by decide +kernel
theorem direct_check_13_67 : directPieceWith K28FastLiteral.rowCode weights 13 86249 87845 r13_67 (241521, 813835) 704 := by decide +kernel
theorem direct_check_13_68 : directPieceWith K28FastLiteral.rowCode weights 13 87845 89386 r13_68 (536971, 844295) 704 := by decide +kernel
theorem direct_check_13_69 : directPieceWith K28FastLiteral.rowCode weights 13 89386 90999 r13_69 (528527, 298380) 704 := by decide +kernel
theorem direct_check_13_70 : directPieceWith K28FastLiteral.rowCode weights 13 90999 92650 r13_70 (623000, 642423) 704 := by decide +kernel
theorem direct_check_13_71 : directPieceWith K28FastLiteral.rowCode weights 13 92650 94240 r13_71 (460222, 286090) 704 := by decide +kernel
end Elkies28.K28FourData
