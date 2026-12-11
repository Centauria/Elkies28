import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_64 : directPieceWith K28FastLiteral.rowCode weights 6 81429 83067 r6_64 (413542, 353152) 704 := by decide +kernel
theorem direct_check_6_65 : directPieceWith K28FastLiteral.rowCode weights 6 83067 84622 r6_65 (175595, 99359) 704 := by decide +kernel
theorem direct_check_6_66 : directPieceWith K28FastLiteral.rowCode weights 6 84622 86249 r6_66 (747873, 809183) 704 := by decide +kernel
theorem direct_check_6_67 : directPieceWith K28FastLiteral.rowCode weights 6 86249 87845 r6_67 (624608, 235875) 704 := by decide +kernel
theorem direct_check_6_68 : directPieceWith K28FastLiteral.rowCode weights 6 87845 89386 r6_68 (593471, 960153) 704 := by decide +kernel
theorem direct_check_6_69 : directPieceWith K28FastLiteral.rowCode weights 6 89386 90999 r6_69 (152891, 983499) 704 := by decide +kernel
theorem direct_check_6_70 : directPieceWith K28FastLiteral.rowCode weights 6 90999 92650 r6_70 (934210, 526858) 704 := by decide +kernel
theorem direct_check_6_71 : directPieceWith K28FastLiteral.rowCode weights 6 92650 94240 r6_71 (218537, 72830) 704 := by decide +kernel
end Elkies28.K28FourData
