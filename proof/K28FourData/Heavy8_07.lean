-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_56 : directPieceWith K28FastLiteral.rowCode weights 8 69253 70790 r8_56 (0, 955057) 704 := by decide +kernel
theorem d8_57 : directPieceWith K28FastLiteral.rowCode weights 8 70790 72258 r8_57 (0, 1023053) 704 := by decide +kernel
theorem d8_58 : directPieceWith K28FastLiteral.rowCode weights 8 72258 73788 r8_58 (0, 817566) 704 := by decide +kernel
theorem d8_59 : directPieceWith K28FastLiteral.rowCode weights 8 73788 75352 r8_59 (0, 552184) 704 := by decide +kernel
theorem d8_60 : directPieceWith K28FastLiteral.rowCode weights 8 75352 76848 r8_60 (0, 10913) 704 := by decide +kernel
theorem d8_61 : directPieceWith K28FastLiteral.rowCode weights 8 76848 78355 r8_61 (0, 114454) 704 := by decide +kernel
theorem d8_62 : directPieceWith K28FastLiteral.rowCode weights 8 78355 79931 r8_62 (0, 703065) 704 := by decide +kernel
theorem d8_63 : directPieceWith K28FastLiteral.rowCode weights 8 79931 81429 r8_63 (0, 170663) 704 := by decide +kernel
end Elkies28.K28FourData
