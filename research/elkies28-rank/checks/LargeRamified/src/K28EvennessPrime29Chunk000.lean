import K28EvennessPrime29

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28Evenness.Demo29

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28KummerWitness
open Elkies28.K28KummerWitnessData
open Elkies28.ParityCertificate
open Elkies28.K28HenselBridge

lemma row003_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14792316996681) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row012_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14789589492236) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row018_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14787281972213) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row020_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14786960998947) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row021_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14786626228058) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row022_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14787002102634) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row024_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14786226944477) 2))) = 1 := by
  apply integralFactor_count_eq (-14786226944477) 2 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row025_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14786181115837) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row026_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14785900322246) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row028_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14785606519112) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row029_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14785754991171) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row031_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14784143601208) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row032_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14784029015332) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row037_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14782868353318) 4))) = 1 := by
  apply integralFactor_count_eq (-14782868353318) 4 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row038_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14782482789458) 0))) = 1 := by
  apply integralFactor_count_eq (-14782482789458) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row040_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14781428298673) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row044_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14780069604117) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row045_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14780591662187) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row053_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14778758296775) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row055_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14778738639159) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row060_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14777698033430) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row066_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14776196901047) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row069_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14774945824888) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row070_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14774350410186) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row071_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14774115590624) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row073_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14773868453958) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row074_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14773130703394) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row080_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14771649160791) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row081_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14771206056766) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row083_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14770717427309) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row085_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14769686079093) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row086_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14769576532269) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row092_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14767769303302) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row093_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14767382666044) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row094_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14767296744448) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row095_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14767316109437) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row096_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14767264598791) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row098_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14767043504783) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row101_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14766642398563) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row104_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14765562534528) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row105_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14765107889289) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row108_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14763276515717) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row110_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14762780721141) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row111_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14762243659425) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row118_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14760504206586) 0))) = 1 := by
  apply integralFactor_count_eq (-14760504206586) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row119_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14760291813713) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row120_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14760511277307) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row121_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14760120381641) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row122_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14760076358077) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row123_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14759792454071) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row125_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14759727667023) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row130_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14758350684837) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row131_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14758117168496) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row132_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14757609387169) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row133_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14758000649766) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row134_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14757720611438) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row135_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14757142295588) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row139_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14756365468598) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row140_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14755617543413) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row142_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14754708689101) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row147_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14754091065483) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row148_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14752912919122) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row149_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14752901060432) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row150_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14752197496598) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row151_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14752505503483) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row153_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14751430751375) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row154_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14751256430963) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row155_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14751235055242) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row156_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14750935960309) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row161_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14750104673905) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row162_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14749996971844) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row164_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14749932903221) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row165_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14749784667994) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row166_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14749197491037) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row169_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14748759912741) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row170_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14748480340896) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row172_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14748421546473) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row174_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14746415768378) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row176_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14746355663660) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row179_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14744946022856) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row180_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14744400647246) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row183_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14744052249434) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row184_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14743571259698) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row186_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14742730278088) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row187_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14742782618766) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row189_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14741629013853) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row193_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14740237422519) 0))) = 2 := by
  apply integralFactor_count_eq (-14740237422519) 0 (4127) 2 3
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row195_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14739382874913) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row197_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14739129905313) 4))) = 2 := by
  apply integralFactor_count_eq (-14739129905313) 4 (4127) 2 3
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row199_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14738564088815) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row200_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14738292737359) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row202_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14738119694698) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row205_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14737193162564) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row208_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14736665118387) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row210_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14735982675131) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row217_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14733953839584) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row218_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14734360648828) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row220_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14733609001596) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row222_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14733346331111) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row223_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14732579982303) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row228_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14731657893525) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row230_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14731644249368) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row232_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14730755321258) 0))) = 1 := by
  apply integralFactor_count_eq (-14730755321258) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row233_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14731053620511) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row236_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14729678155181) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row237_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14729163296961) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row239_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14729305554627) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row240_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14729546812018) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row241_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14728938218264) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row242_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14728178175991) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row247_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14727599423602) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row250_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14725887362108) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row253_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14725246199030) 0))) = 1 := by
  apply integralFactor_count_eq (-14725246199030) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row257_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14724119027852) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row258_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14723380906251) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row266_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14719595589670) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row269_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14719212689122) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row270_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14718394598361) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row272_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14717484957617) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row275_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14717743096307) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row278_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14716956451681) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row279_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14716426414878) 0))) = 1 := by
  apply integralFactor_count_eq (-14716426414878) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row281_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14715830029106) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row285_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14715021409811) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row286_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14714607236795) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row287_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14714281936389) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row289_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14713982130807) 1))) = 1 := by
  apply integralFactor_count_eq (-14713982130807) 1 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row290_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14713266418622) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row298_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14709700768729) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row301_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14709091218134) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row304_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14708097733566) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row306_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14707330119449) 1))) = 1 := by
  apply integralFactor_count_eq (-14707330119449) 1 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row307_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14707309028681) 4))) = 2 := by
  apply integralFactor_count_eq (-14707309028681) 4 (4127) 2 3
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row309_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14706546237323) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row311_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14706328933443) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row313_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14705911732548) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row314_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14704919828794) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row317_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14704208666063) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row318_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14703663254283) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row320_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14702846918110) 2))) = 1 := by
  apply integralFactor_count_eq (-14702846918110) 2 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row321_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14702988268797) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row322_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14702708761903) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row323_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14702380354296) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row324_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14702623786553) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row330_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14701010728097) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row332_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14699583028433) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row335_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14698460295916) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row337_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14698434518689) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row338_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14698179578801) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row342_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14695807279693) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row343_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14696042394884) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row344_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14695835695097) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row345_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14696061326379) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row346_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14695043957266) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row352_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14693852347387) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row353_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14693346944620) 0))) = 1 := by
  apply integralFactor_count_eq (-14693346944620) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row355_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14693479303651) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row356_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14693131060061) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row357_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14692927918428) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row359_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14691090700163) 0))) = 1 := by
  apply integralFactor_count_eq (-14691090700163) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row363_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14689557303033) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row364_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14689449663744) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row368_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14687789343219) 1))) = 1 := by
  apply integralFactor_count_eq (-14687789343219) 1 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row371_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14687514686877) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row372_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14687297988045) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row373_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14687050693061) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row375_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14685713871997) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row377_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14685537004479) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row379_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14684889450706) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row380_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14684560258969) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row381_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14683700571868) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row383_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14683333036831) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row384_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14683006855588) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row385_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14683067034771) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row386_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14683313249542) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row390_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14681558966917) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row392_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14680781787703) 0))) = 1 := by
  apply integralFactor_count_eq (-14680781787703) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row396_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14680295551824) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row399_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14679153666447) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row400_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14679207774221) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row404_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14678724409601) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row408_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14677202812211) 0))) = 1 := by
  apply integralFactor_count_eq (-14677202812211) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row410_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14677196892893) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row412_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14677033250372) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row413_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14676538524383) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row418_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14676052104143) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row420_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14675915281343) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row424_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14674530799169) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row425_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14674171675503) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row426_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14673779881162) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row431_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14672473778116) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row433_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14670699778307) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row434_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14670192261746) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row435_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14669168839057) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row439_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14667689250537) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row440_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14667740338179) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row446_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14664546361556) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row449_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14663095944511) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row451_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14663553445807) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row453_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14662958617526) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row455_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14661996012101) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row457_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14661719921126) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row461_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14661096967868) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row463_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14659592295745) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row464_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14659322928800) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row465_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14659307738741) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row466_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14658025469785) 3))) = 1 := by
  apply integralFactor_count_eq (-14658025469785) 3 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row468_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14657582744335) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row469_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14656994848124) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row473_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14655098783458) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row475_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14655245315625) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row478_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14653960188668) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row480_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14653436355051) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row482_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14653274251047) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row486_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14651707586955) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row487_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14651546596796) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row488_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14651301436103) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row489_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14650669506487) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row495_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14648986110959) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row497_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14648053450085) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row498_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14648335053216) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row503_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14645902616281) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row504_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14646005875889) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row507_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14645118180321) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row510_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14644247661836) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row511_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14644683798385) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row514_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14644177212867) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row515_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14643643915103) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row517_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14642718172969) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row519_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14642833638211) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row521_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14642798846987) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row522_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14642245472448) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row523_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14642480417863) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row527_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14642487041821) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row529_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14642011416143) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row530_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14641339309577) 1))) = 1 := by
  apply integralFactor_count_eq (-14641339309577) 1 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row531_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14641366248964) 2))) = 1 := by
  apply integralFactor_count_eq (-14641366248964) 2 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row532_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14641353515743) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row536_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14638894670096) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row543_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14637676715683) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row544_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14636896665448) 2))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row545_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14636977397328) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row547_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14636356905183) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row548_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14635913745952) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row551_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14635160683131) 1))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row552_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14635516401431) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row553_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14635141251647) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row554_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14635413605416) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row562_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14633570702828) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row563_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14632964873832) 0))) = 1 := by
  apply integralFactor_count_eq (-14632964873832) 0 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row565_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14632938237525) 3))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row569_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14631621190942) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row571_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14630332011753) 4))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row572_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14630260085086) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma row573_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14630080017857) 2))) = 1 := by
  apply integralFactor_count_eq (-14630080017857) 2 (763) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma row578_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-14627700147875) 0))) = 0 := by
  apply integralFactor_count_zero
  norm_num [K28Cubic.c1, K28Cubic.k]

lemma chi110_chunk_000_count : FractionalIdeal.count K28Cubic.K v (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi110_chunk_000))) = 26 := by
  rw [count_integralProduct]
  simp only [chi110_chunk_000, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    row003_count, row012_count, row018_count, row020_count, row021_count, row022_count, row024_count, row025_count, row026_count, row028_count, row029_count, row031_count, row032_count, row037_count, row038_count, row040_count, row044_count, row045_count, row053_count, row055_count, row060_count, row066_count, row069_count, row070_count, row071_count, row073_count, row074_count, row080_count, row081_count, row083_count, row085_count, row086_count, row092_count, row093_count, row094_count, row095_count, row096_count, row098_count, row101_count, row104_count, row105_count, row108_count, row110_count, row111_count, row118_count, row119_count, row120_count, row121_count, row122_count, row123_count, row125_count, row130_count, row131_count, row132_count, row133_count, row134_count, row135_count, row139_count, row140_count, row142_count, row147_count, row148_count, row149_count, row150_count, row151_count, row153_count, row154_count, row155_count, row156_count, row161_count, row162_count, row164_count, row165_count, row166_count, row169_count, row170_count, row172_count, row174_count, row176_count, row179_count, row180_count, row183_count, row184_count, row186_count, row187_count, row189_count, row193_count, row195_count, row197_count, row199_count, row200_count, row202_count, row205_count, row208_count, row210_count, row217_count, row218_count, row220_count, row222_count, row223_count, row228_count, row230_count, row232_count, row233_count, row236_count, row237_count, row239_count, row240_count, row241_count, row242_count, row247_count, row250_count, row253_count, row257_count, row258_count, row266_count, row269_count, row270_count, row272_count, row275_count, row278_count, row279_count, row281_count, row285_count, row286_count, row287_count, row289_count, row290_count, row298_count, row301_count, row304_count, row306_count, row307_count, row309_count, row311_count, row313_count, row314_count, row317_count, row318_count, row320_count, row321_count, row322_count, row323_count, row324_count, row330_count, row332_count, row335_count, row337_count, row338_count, row342_count, row343_count, row344_count, row345_count, row346_count, row352_count, row353_count, row355_count, row356_count, row357_count, row359_count, row363_count, row364_count, row368_count, row371_count, row372_count, row373_count, row375_count, row377_count, row379_count, row380_count, row381_count, row383_count, row384_count, row385_count, row386_count, row390_count, row392_count, row396_count, row399_count, row400_count, row404_count, row408_count, row410_count, row412_count, row413_count, row418_count, row420_count, row424_count, row425_count, row426_count, row431_count, row433_count, row434_count, row435_count, row439_count, row440_count, row446_count, row449_count, row451_count, row453_count, row455_count, row457_count, row461_count, row463_count, row464_count, row465_count, row466_count, row468_count, row469_count, row473_count, row475_count, row478_count, row480_count, row482_count, row486_count, row487_count, row488_count, row489_count, row495_count, row497_count, row498_count, row503_count, row504_count, row507_count, row510_count, row511_count, row514_count, row515_count, row517_count, row519_count, row521_count, row522_count, row523_count, row527_count, row529_count, row530_count, row531_count, row532_count, row536_count, row543_count, row544_count, row545_count, row547_count, row548_count, row551_count, row552_count, row553_count, row554_count, row562_count, row563_count, row565_count, row569_count, row571_count, row572_count, row573_count, row578_count]
  norm_num

lemma chi110_chunk_000_even_log :
    Even (WithZero.log (v.valuation K28Cubic.K
      (integralProduct chi110_chunk_000 : K28Cubic.K))) := by
  apply (even_log_valuation_coe_iff_even_count v _ (integralProduct_ne_zero _)).mpr
  rw [chi110_chunk_000_count]
  exact ⟨13, by norm_num⟩

end
end Elkies28.K28Evenness.Demo29
