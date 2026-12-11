-- Private re-certification of the public direct inputs; no native_decide.
import K28FourData.Columns
namespace Elkies28.K28FourData
open K28ModFourChecker K28ModFourInput K28ModFourDirect
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem d8_80 : directPieceWith K28FastLiteral.rowCode weights 8 107889 109673 r8_80 (0, 915787) 704 := by decide +kernel
theorem d8_81 : directPieceWith K28FastLiteral.rowCode weights 8 109673 111339 r8_81 (0, 745050) 704 := by decide +kernel
theorem d8_82 : directPieceWith K28FastLiteral.rowCode weights 8 111339 113108 r8_82 (0, 321514) 704 := by decide +kernel
theorem d8_83 : directPieceWith K28FastLiteral.rowCode weights 8 113108 114818 r8_83 (0, 231292) 704 := by decide +kernel
theorem d8_84 : directPieceWith K28FastLiteral.rowCode weights 8 114818 116590 r8_84 (0, 932737) 704 := by decide +kernel
theorem d8_85 : directPieceWith K28FastLiteral.rowCode weights 8 116590 118445 r8_85 (0, 804244) 704 := by decide +kernel
theorem d8_86 : directPieceWith K28FastLiteral.rowCode weights 8 118445 120219 r8_86 (0, 442067) 704 := by decide +kernel
theorem d8_87 : directPieceWith K28FastLiteral.rowCode weights 8 120219 121998 r8_87 (0, 659794) 704 := by decide +kernel
end Elkies28.K28FourData
