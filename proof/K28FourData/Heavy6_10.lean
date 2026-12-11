import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_6_80 : directPieceWith K28FastLiteral.rowCode weights 6 107889 109673 r6_80 (287482, 227076) 704 := by decide +kernel
theorem direct_check_6_81 : directPieceWith K28FastLiteral.rowCode weights 6 109673 111339 r6_81 (375396, 758017) 704 := by decide +kernel
theorem direct_check_6_82 : directPieceWith K28FastLiteral.rowCode weights 6 111339 113108 r6_82 (426022, 440457) 704 := by decide +kernel
theorem direct_check_6_83 : directPieceWith K28FastLiteral.rowCode weights 6 113108 114818 r6_83 (222173, 371506) 704 := by decide +kernel
theorem direct_check_6_84 : directPieceWith K28FastLiteral.rowCode weights 6 114818 116590 r6_84 (671426, 639774) 704 := by decide +kernel
theorem direct_check_6_85 : directPieceWith K28FastLiteral.rowCode weights 6 116590 118445 r6_85 (142411, 947952) 704 := by decide +kernel
theorem direct_check_6_86 : directPieceWith K28FastLiteral.rowCode weights 6 118445 120219 r6_86 (458583, 793616) 704 := by decide +kernel
theorem direct_check_6_87 : directPieceWith K28FastLiteral.rowCode weights 6 120219 121998 r6_87 (133235, 399528) 704 := by decide +kernel
end Elkies28.K28FourData
