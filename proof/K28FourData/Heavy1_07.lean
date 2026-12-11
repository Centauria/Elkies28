import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem direct_check_1_56 : directPieceWith K28FastLiteral.rowCode weights 1 69253 70790 r1_56 (51294, 843379) 704 := by decide +kernel
theorem direct_check_1_57 : directPieceWith K28FastLiteral.rowCode weights 1 70790 72258 r1_57 (926339, 246711) 704 := by decide +kernel
theorem direct_check_1_58 : directPieceWith K28FastLiteral.rowCode weights 1 72258 73788 r1_58 (75188, 660114) 704 := by decide +kernel
theorem direct_check_1_59 : directPieceWith K28FastLiteral.rowCode weights 1 73788 75352 r1_59 (269093, 407944) 704 := by decide +kernel
theorem direct_check_1_60 : directPieceWith K28FastLiteral.rowCode weights 1 75352 76848 r1_60 (19914, 132104) 704 := by decide +kernel
theorem direct_check_1_61 : directPieceWith K28FastLiteral.rowCode weights 1 76848 78355 r1_61 (453946, 769633) 704 := by decide +kernel
theorem direct_check_1_62 : directPieceWith K28FastLiteral.rowCode weights 1 78355 79931 r1_62 (652186, 1025293) 704 := by decide +kernel
theorem direct_check_1_63 : directPieceWith K28FastLiteral.rowCode weights 1 79931 81429 r1_63 (206318, 395604) 704 := by decide +kernel
end Elkies28.K28FourData
