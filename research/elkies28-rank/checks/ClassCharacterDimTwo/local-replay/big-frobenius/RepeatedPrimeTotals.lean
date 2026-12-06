import RepeatedPrimeAllChunks
import BigPrimeTotals

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra
local instance : Fact (Nat.Prime ElkiesBK.P1) := ⟨Elkies28.Pratt.prime_P1⟩
local instance : Fact (Nat.Prime ElkiesBK.P2) := ⟨Elkies28.Pratt.prime_P2⟩

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain Elkies28.FactorRingTransport.FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing Elkies28.FactorRingTransport.FactorIntegers
    Elkies28.FactorRingTransport.FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

open New WithZero Elkies28 K28KummerWitnessData
open Elkies28.K28ActualCharacterData
open Elkies28.K28ActualKummerCharacter
open Elkies28.LargeRamifiedFactorCover

/-- Aggregate arbitrary residue-homomorphism images over flattened chunks. -/
theorem residueHom_integralProduct_flatten {p : ℕ} (hom : 𝓞 K28Cubic.K →+* ZMod p)
    (chunks : List (List (ℤ × ℕ))) :
    hom (integralProduct chunks.flatten) =
      (chunks.map fun data => hom (integralProduct data)).prod := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons data rest ih =>
      rw [show (data :: rest).flatten = data ++ rest.flatten from rfl,
        integralProduct_append, map_mul, ih, List.map_cons, List.prod_cons]

/-- The two genuine repeated ramified places are odd. -/
theorem two_notMem_p1 : (2 : 𝓞 K28Cubic.K) ∉
    Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal := by
  intro hmem
  letI : Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal.LiesOver
      (Ideal.span {(ElkiesBK.P1 : ℤ)}) :=
    p1_w_isPrimeOver.2
  have hu : (2 : ℤ) ∈ Ideal.under ℤ Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal :=
    (Ideal.mem_under ℤ Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal).2 (by simpa using hmem)
  rw [← Ideal.LiesOver.over
      (p := Ideal.span {(ElkiesBK.P1 : ℤ)})
      (P := Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal),
    Ideal.mem_span_singleton] at hu
  norm_num [ElkiesBK.P1] at hu

theorem two_notMem_p2 : (2 : 𝓞 K28Cubic.K) ∉
    Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal := by
  intro hmem
  letI : Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal.LiesOver
      (Ideal.span {(ElkiesBK.P2 : ℤ)}) :=
    p2_w_isPrimeOver.2
  have hu : (2 : ℤ) ∈ Ideal.under ℤ Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal :=
    (Ideal.mem_under ℤ Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal).2 (by simpa using hmem)
  rw [← Ideal.LiesOver.over
      (p := Ideal.span {(ElkiesBK.P2 : ℤ)})
      (P := Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal),
    Ideal.mem_span_singleton] at hu
  norm_num [ElkiesBK.P2] at hu


/-- Euler nonsquare criterion at the real p1 prime. -/
theorem p1_nonsquare_of_euler (a : ℕ)
    (ha0 : (a : ZMod ElkiesBK.P1) ≠ 0)
    (heuler : (a : ZMod ElkiesBK.P1) ^ 157787451345790938764172506999568364317331560 = -1) :
    ¬ IsSquare (a : ZMod ElkiesBK.P1) := by
  intro hs
  have hp := (FiniteField.isSquare_iff (F := ZMod ElkiesBK.P1)
    (by rw [ZMod.ringChar_zmod_n]; norm_num [ElkiesBK.P1] : ringChar (ZMod ElkiesBK.P1) ≠ 2) ha0).1 hs
  norm_num [ElkiesBK.P1] at hp
  rw [heuler] at hp
  have hc := ZMod.neg_one_eq_one_iff.mp hp
  norm_num [ElkiesBK.P1] at hc


/-- Total residue of the genuine χ110 relation product at p1. -/
theorem chi110_data_p1Residue :
    p1ResidueHom (integralProduct chi110_data) = (245226257260082696838477978018084790050921725 : ZMod ElkiesBK.P1) := by
  rw [chi110_data, residueHom_integralProduct_flatten, chi110_chunks]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi110_chunk_000_p1Residue,
    chi110_chunk_001_p1Residue,
    chi110_chunk_002_p1Residue,
    chi110_chunk_003_p1Residue,
    chi110_chunk_004_p1Residue,
    chi110_chunk_005_p1Residue,
    chi110_chunk_006_p1Residue,
    chi110_chunk_007_p1Residue,
    chi110_chunk_008_p1Residue,
    chi110_chunk_009_p1Residue,
    chi110_chunk_010_p1Residue,
    chi110_chunk_011_p1Residue,
    chi110_chunk_012_p1Residue,
    chi110_chunk_013_p1Residue,
    chi110_chunk_014_p1Residue,
    chi110_chunk_015_p1Residue,
    chi110_chunk_016_p1Residue,
    chi110_chunk_017_p1Residue,
    chi110_chunk_018_p1Residue,
    chi110_chunk_019_p1Residue,
    chi110_chunk_020_p1Residue,
    chi110_chunk_021_p1Residue,
    chi110_chunk_022_p1Residue,
    chi110_chunk_023_p1Residue,
    chi110_chunk_024_p1Residue,
    chi110_chunk_025_p1Residue,
    chi110_chunk_026_p1Residue,
    chi110_chunk_027_p1Residue,
    chi110_chunk_028_p1Residue,
    chi110_chunk_029_p1Residue,
    chi110_chunk_030_p1Residue,
    chi110_chunk_031_p1Residue,
    chi110_chunk_032_p1Residue,
    chi110_chunk_033_p1Residue,
    chi110_chunk_034_p1Residue,
    chi110_chunk_035_p1Residue,
    chi110_chunk_036_p1Residue,
    chi110_chunk_037_p1Residue,
    chi110_chunk_038_p1Residue,
    chi110_chunk_039_p1Residue,
    chi110_chunk_040_p1Residue,
    chi110_chunk_041_p1Residue,
    chi110_chunk_042_p1Residue,
    chi110_chunk_043_p1Residue,
    chi110_chunk_044_p1Residue,
    chi110_chunk_045_p1Residue,
    chi110_chunk_046_p1Residue,
    chi110_chunk_047_p1Residue,
    chi110_chunk_048_p1Residue,
    chi110_chunk_049_p1Residue,
    chi110_chunk_050_p1Residue,
    chi110_chunk_051_p1Residue,
    chi110_chunk_052_p1Residue,
    chi110_chunk_053_p1Residue,
    chi110_chunk_054_p1Residue,
    chi110_chunk_055_p1Residue,
    chi110_chunk_056_p1Residue,
    chi110_chunk_057_p1Residue,
    chi110_chunk_058_p1Residue,
    chi110_chunk_059_p1Residue,
    chi110_chunk_060_p1Residue,
    chi110_chunk_061_p1Residue,
    chi110_chunk_062_p1Residue,
    chi110_chunk_063_p1Residue,
    chi110_chunk_064_p1Residue,
    chi110_chunk_065_p1Residue,
    chi110_chunk_066_p1Residue,
    chi110_chunk_067_p1Residue,
    chi110_chunk_068_p1Residue,
    chi110_chunk_069_p1Residue,
    chi110_chunk_070_p1Residue,
    chi110_chunk_071_p1Residue,
    chi110_chunk_072_p1Residue,
    chi110_chunk_073_p1Residue,
    chi110_chunk_074_p1Residue,
    chi110_chunk_075_p1Residue,
    chi110_chunk_076_p1Residue,
    chi110_chunk_077_p1Residue,
    chi110_chunk_078_p1Residue,
    chi110_chunk_079_p1Residue,
    chi110_chunk_080_p1Residue,
    chi110_chunk_081_p1Residue,
    chi110_chunk_082_p1Residue,
    chi110_chunk_083_p1Residue,
    chi110_chunk_084_p1Residue,
    chi110_chunk_085_p1Residue,
    chi110_chunk_086_p1Residue,
    chi110_chunk_087_p1Residue,
    chi110_chunk_088_p1Residue,
    chi110_chunk_089_p1Residue,
    chi110_chunk_090_p1Residue,
    chi110_chunk_091_p1Residue,
    chi110_chunk_092_p1Residue,
    chi110_chunk_093_p1Residue,
    chi110_chunk_094_p1Residue,
    chi110_chunk_095_p1Residue,
    chi110_chunk_096_p1Residue,
    chi110_chunk_097_p1Residue,
    chi110_chunk_098_p1Residue,
    chi110_chunk_099_p1Residue,
    chi110_chunk_100_p1Residue,
    chi110_chunk_101_p1Residue,
    chi110_chunk_102_p1Residue,
    chi110_chunk_103_p1Residue,
    chi110_chunk_104_p1Residue,
    chi110_chunk_105_p1Residue,
    chi110_chunk_106_p1Residue,
    chi110_chunk_107_p1Residue,
    chi110_chunk_108_p1Residue,
    chi110_chunk_109_p1Residue,
    chi110_chunk_110_p1Residue,
    chi110_chunk_111_p1Residue,
    chi110_chunk_112_p1Residue,
    chi110_chunk_113_p1Residue,
    chi110_chunk_114_p1Residue,
    chi110_chunk_115_p1Residue,
    chi110_chunk_116_p1Residue,
    chi110_chunk_117_p1Residue,
    chi110_chunk_118_p1Residue,
    chi110_chunk_119_p1Residue,
    chi110_chunk_120_p1Residue,
    chi110_chunk_121_p1Residue,
    chi110_chunk_122_p1Residue,
    chi110_chunk_123_p1Residue,
    chi110_chunk_124_p1Residue,
    chi110_chunk_125_p1Residue,
    chi110_chunk_126_p1Residue,
    chi110_chunk_127_p1Residue,
    chi110_chunk_128_p1Residue,
    chi110_chunk_129_p1Residue,
    chi110_chunk_130_p1Residue,
    chi110_chunk_131_p1Residue,
    chi110_chunk_132_p1Residue,
    chi110_chunk_133_p1Residue,
    chi110_chunk_134_p1Residue,
    chi110_chunk_135_p1Residue,
    chi110_chunk_136_p1Residue,
    chi110_chunk_137_p1Residue,
    chi110_chunk_138_p1Residue,
    chi110_chunk_139_p1Residue,
    chi110_chunk_140_p1Residue,
    chi110_chunk_141_p1Residue,
    chi110_chunk_142_p1Residue,
    chi110_chunk_143_p1Residue,
    chi110_chunk_144_p1Residue,
    chi110_chunk_145_p1Residue,
    chi110_chunk_146_p1Residue,
    chi110_chunk_147_p1Residue,
    chi110_chunk_148_p1Residue,
    chi110_chunk_149_p1Residue,
    chi110_chunk_150_p1Residue,
    chi110_chunk_151_p1Residue,
    chi110_chunk_152_p1Residue,
    chi110_chunk_153_p1Residue,
    chi110_chunk_154_p1Residue,
    chi110_chunk_155_p1Residue,
    chi110_chunk_156_p1Residue,
    chi110_chunk_157_p1Residue]
  decide

theorem chi110_integral_p1Residue :
    p1ResidueHom chi110_integral = (245226257260082696838477978018084790050921725 : ZMod ElkiesBK.P1) := by
  exact chi110_data_p1Residue

theorem chi110_integral_notMem_p1 :
    chi110_integral ∉ Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  have he : p1ResidueHom chi110_integral = 0 := by
    rw [p1ResidueHom_apply, hz, map_zero]
  rw [chi110_integral_p1Residue] at he
  exact (by decide : (245226257260082696838477978018084790050921725 : ZMod ElkiesBK.P1) ≠ 0) he

theorem chi110_valuation_p1 :
    Elkies28.LargeRamifiedDecompositions.P1.w.valuation K28Cubic.K (chi110_integral : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one chi110_integral_notMem_p1


set_option maxRecDepth 4000000 in
/-- Modular square-root/inverse certificate for the zero bit at p1. -/
theorem chi110_p1Residue_mul_inv_sq :
    algebraMap (𝓞 K28Cubic.K) (New.ResField Elkies28.LargeRamifiedDecompositions.P1.w) chi110_integral *
      (algebraMap ℤ (New.ResField Elkies28.LargeRamifiedDecompositions.P1.w) (10608488600347133205237346545474228394172904 : ℕ)) ^ 2 = 1 := by
  have h : p1ResidueHom chi110_integral *
      ((10608488600347133205237346545474228394172904 : ℕ) : ZMod ElkiesBK.P1)^2 = 1 := by
    rw [chi110_integral_p1Residue]
    change ((245226257260082696838477978018084790050921725 : ℕ) : ZMod ElkiesBK.P1) *
      ((10608488600347133205237346545474228394172904 : ℕ) : ZMod ElkiesBK.P1)^2 = 1
    simp only [← Nat.cast_mul, ← Nat.cast_pow]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    decide
  have hm := congrArg (fun z : ZMod ElkiesBK.P1 => p1ResidueEquiv z) h
  simpa only [map_mul, map_pow, map_one, map_intCast, p1ResidueHom_apply,
    RingEquiv.apply_symm_apply, map_natCast] using hm

/-- Actual ordinary character evaluation at p1: bit zero, via Hensel. -/
theorem ordinaryCharacter_chi110_p1_eq_zero
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) :
    ordinaryCharacter chi110Unit chi110Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq Elkies28.LargeRamifiedDecompositions.P1.w.classGroupMk =
        Multiplicative.ofAdd 0 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_zero_of_isSquare_residue
    (x := chi110_integral) (t := 10608488600347133205237346545474228394172904)
  · exact chi110Unit_value
  · exact two_notMem_p1
  · rw [chi110Unit_value, chi110_valuation_p1]
    simp
  · exact chi110_p1Residue_mul_inv_sq


/-- Total residue of the genuine χ101 relation product at p1. -/
theorem chi101_data_p1Residue :
    p1ResidueHom (integralProduct chi101_data) = (260829502418498954760264657106947733335795859 : ZMod ElkiesBK.P1) := by
  rw [chi101_data, residueHom_integralProduct_flatten, chi101_chunks]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi101_chunk_000_p1Residue,
    chi101_chunk_001_p1Residue,
    chi101_chunk_002_p1Residue,
    chi101_chunk_003_p1Residue,
    chi101_chunk_004_p1Residue,
    chi101_chunk_005_p1Residue,
    chi101_chunk_006_p1Residue,
    chi101_chunk_007_p1Residue,
    chi101_chunk_008_p1Residue,
    chi101_chunk_009_p1Residue,
    chi101_chunk_010_p1Residue,
    chi101_chunk_011_p1Residue,
    chi101_chunk_012_p1Residue,
    chi101_chunk_013_p1Residue,
    chi101_chunk_014_p1Residue,
    chi101_chunk_015_p1Residue,
    chi101_chunk_016_p1Residue,
    chi101_chunk_017_p1Residue,
    chi101_chunk_018_p1Residue,
    chi101_chunk_019_p1Residue,
    chi101_chunk_020_p1Residue,
    chi101_chunk_021_p1Residue,
    chi101_chunk_022_p1Residue,
    chi101_chunk_023_p1Residue,
    chi101_chunk_024_p1Residue,
    chi101_chunk_025_p1Residue,
    chi101_chunk_026_p1Residue,
    chi101_chunk_027_p1Residue,
    chi101_chunk_028_p1Residue,
    chi101_chunk_029_p1Residue,
    chi101_chunk_030_p1Residue,
    chi101_chunk_031_p1Residue,
    chi101_chunk_032_p1Residue,
    chi101_chunk_033_p1Residue,
    chi101_chunk_034_p1Residue,
    chi101_chunk_035_p1Residue,
    chi101_chunk_036_p1Residue,
    chi101_chunk_037_p1Residue,
    chi101_chunk_038_p1Residue,
    chi101_chunk_039_p1Residue,
    chi101_chunk_040_p1Residue,
    chi101_chunk_041_p1Residue,
    chi101_chunk_042_p1Residue,
    chi101_chunk_043_p1Residue,
    chi101_chunk_044_p1Residue,
    chi101_chunk_045_p1Residue,
    chi101_chunk_046_p1Residue,
    chi101_chunk_047_p1Residue,
    chi101_chunk_048_p1Residue,
    chi101_chunk_049_p1Residue,
    chi101_chunk_050_p1Residue,
    chi101_chunk_051_p1Residue,
    chi101_chunk_052_p1Residue,
    chi101_chunk_053_p1Residue,
    chi101_chunk_054_p1Residue,
    chi101_chunk_055_p1Residue,
    chi101_chunk_056_p1Residue,
    chi101_chunk_057_p1Residue,
    chi101_chunk_058_p1Residue,
    chi101_chunk_059_p1Residue,
    chi101_chunk_060_p1Residue,
    chi101_chunk_061_p1Residue,
    chi101_chunk_062_p1Residue,
    chi101_chunk_063_p1Residue,
    chi101_chunk_064_p1Residue,
    chi101_chunk_065_p1Residue,
    chi101_chunk_066_p1Residue,
    chi101_chunk_067_p1Residue,
    chi101_chunk_068_p1Residue,
    chi101_chunk_069_p1Residue,
    chi101_chunk_070_p1Residue,
    chi101_chunk_071_p1Residue,
    chi101_chunk_072_p1Residue,
    chi101_chunk_073_p1Residue,
    chi101_chunk_074_p1Residue,
    chi101_chunk_075_p1Residue,
    chi101_chunk_076_p1Residue,
    chi101_chunk_077_p1Residue,
    chi101_chunk_078_p1Residue,
    chi101_chunk_079_p1Residue,
    chi101_chunk_080_p1Residue,
    chi101_chunk_081_p1Residue,
    chi101_chunk_082_p1Residue,
    chi101_chunk_083_p1Residue,
    chi101_chunk_084_p1Residue,
    chi101_chunk_085_p1Residue,
    chi101_chunk_086_p1Residue,
    chi101_chunk_087_p1Residue,
    chi101_chunk_088_p1Residue,
    chi101_chunk_089_p1Residue,
    chi101_chunk_090_p1Residue,
    chi101_chunk_091_p1Residue,
    chi101_chunk_092_p1Residue,
    chi101_chunk_093_p1Residue,
    chi101_chunk_094_p1Residue,
    chi101_chunk_095_p1Residue,
    chi101_chunk_096_p1Residue,
    chi101_chunk_097_p1Residue,
    chi101_chunk_098_p1Residue,
    chi101_chunk_099_p1Residue,
    chi101_chunk_100_p1Residue,
    chi101_chunk_101_p1Residue,
    chi101_chunk_102_p1Residue,
    chi101_chunk_103_p1Residue,
    chi101_chunk_104_p1Residue,
    chi101_chunk_105_p1Residue,
    chi101_chunk_106_p1Residue,
    chi101_chunk_107_p1Residue,
    chi101_chunk_108_p1Residue,
    chi101_chunk_109_p1Residue,
    chi101_chunk_110_p1Residue,
    chi101_chunk_111_p1Residue,
    chi101_chunk_112_p1Residue,
    chi101_chunk_113_p1Residue,
    chi101_chunk_114_p1Residue,
    chi101_chunk_115_p1Residue,
    chi101_chunk_116_p1Residue,
    chi101_chunk_117_p1Residue,
    chi101_chunk_118_p1Residue,
    chi101_chunk_119_p1Residue,
    chi101_chunk_120_p1Residue,
    chi101_chunk_121_p1Residue,
    chi101_chunk_122_p1Residue,
    chi101_chunk_123_p1Residue,
    chi101_chunk_124_p1Residue,
    chi101_chunk_125_p1Residue,
    chi101_chunk_126_p1Residue,
    chi101_chunk_127_p1Residue,
    chi101_chunk_128_p1Residue,
    chi101_chunk_129_p1Residue,
    chi101_chunk_130_p1Residue,
    chi101_chunk_131_p1Residue,
    chi101_chunk_132_p1Residue,
    chi101_chunk_133_p1Residue,
    chi101_chunk_134_p1Residue,
    chi101_chunk_135_p1Residue,
    chi101_chunk_136_p1Residue,
    chi101_chunk_137_p1Residue,
    chi101_chunk_138_p1Residue,
    chi101_chunk_139_p1Residue,
    chi101_chunk_140_p1Residue,
    chi101_chunk_141_p1Residue,
    chi101_chunk_142_p1Residue,
    chi101_chunk_143_p1Residue,
    chi101_chunk_144_p1Residue,
    chi101_chunk_145_p1Residue,
    chi101_chunk_146_p1Residue,
    chi101_chunk_147_p1Residue,
    chi101_chunk_148_p1Residue,
    chi101_chunk_149_p1Residue,
    chi101_chunk_150_p1Residue,
    chi101_chunk_151_p1Residue,
    chi101_chunk_152_p1Residue,
    chi101_chunk_153_p1Residue,
    chi101_chunk_154_p1Residue,
    chi101_chunk_155_p1Residue,
    chi101_chunk_156_p1Residue,
    chi101_chunk_157_p1Residue]
  decide

theorem chi101_integral_p1Residue :
    p1ResidueHom chi101_integral = (260829502418498954760264657106947733335795859 : ZMod ElkiesBK.P1) := by
  exact chi101_data_p1Residue

theorem chi101_integral_notMem_p1 :
    chi101_integral ∉ Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  have he : p1ResidueHom chi101_integral = 0 := by
    rw [p1ResidueHom_apply, hz, map_zero]
  rw [chi101_integral_p1Residue] at he
  exact (by decide : (260829502418498954760264657106947733335795859 : ZMod ElkiesBK.P1) ≠ 0) he

theorem chi101_valuation_p1 :
    Elkies28.LargeRamifiedDecompositions.P1.w.valuation K28Cubic.K (chi101_integral : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one chi101_integral_notMem_p1


theorem chi101_p1_euler :
    (260829502418498954760264657106947733335795859 : ZMod ElkiesBK.P1) ^ 157787451345790938764172506999568364317331560 = -1 := by
  change (((260829502418498954760264657106947733335795859 : ℕ) : ZMod ElkiesBK.P1) ^ 157787451345790938764172506999568364317331560 = -1)
  unfold ElkiesBK.P1
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Mathlib.Tactic.Primality.powMod_def,
    show Mathlib.Tactic.Primality.powMod 260829502418498954760264657106947733335795859 157787451345790938764172506999568364317331560 315574902691581877528345013999136728634663121 = 315574902691581877528345013999136728634663120 by
      norm_num [Mathlib.Tactic.Primality.powMod, ElkiesBK.P1, ElkiesBK.P2]]
  rw [show 315574902691581877528345013999136728634663120 = 315574902691581877528345013999136728634663121 - 1 by norm_num, Nat.cast_pred (by norm_num),
    ZMod.natCast_self, zero_sub]

theorem chi101_integral_nonsquare_zmod_p1 :
    ¬ IsSquare (p1ResidueHom chi101_integral) := by
  rw [chi101_integral_p1Residue]
  exact p1_nonsquare_of_euler 260829502418498954760264657106947733335795859 (by decide) chi101_p1_euler

theorem chi101_integral_nonsquare_residue_p1 :
    ¬ IsSquare (algebraMap (𝓞 K28Cubic.K) (New.ResField Elkies28.LargeRamifiedDecompositions.P1.w)
      chi101_integral) := by
  intro hs
  apply chi101_integral_nonsquare_zmod_p1
  rw [p1ResidueHom_apply]
  exact hs.map p1ResidueEquiv.symm.toMonoidHom

/-- Actual ordinary character evaluation at p1: bit one. -/
theorem ordinaryCharacter_chi101_p1_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
    ordinaryCharacter chi101Unit chi101Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq Elkies28.LargeRamifiedDecompositions.P1.w.classGroupMk =
        Multiplicative.ofAdd 1 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
    (x := chi101_integral)
  · exact chi101Unit_value
  · exact two_notMem_p1
  · rw [chi101Unit_value, chi101_valuation_p1]
    simp
  · exact chi101_integral_nonsquare_residue_p1


/-- Euler nonsquare criterion at the real p2 prime. -/
theorem p2_nonsquare_of_euler (a : ℕ)
    (ha0 : (a : ZMod ElkiesBK.P2) ≠ 0)
    (heuler : (a : ZMod ElkiesBK.P2) ^ 188009420131596744698993719618436791998561048255726171612886056500305543835706 = -1) :
    ¬ IsSquare (a : ZMod ElkiesBK.P2) := by
  intro hs
  have hp := (FiniteField.isSquare_iff (F := ZMod ElkiesBK.P2)
    (by rw [ZMod.ringChar_zmod_n]; norm_num [ElkiesBK.P2] : ringChar (ZMod ElkiesBK.P2) ≠ 2) ha0).1 hs
  norm_num [ElkiesBK.P2] at hp
  rw [heuler] at hp
  have hc := ZMod.neg_one_eq_one_iff.mp hp
  norm_num [ElkiesBK.P2] at hc


/-- Total residue of the genuine χ110 relation product at p2. -/
theorem chi110_data_p2Residue :
    p2ResidueHom (integralProduct chi110_data) = (281456770003105014633269508867217194125926834297245469357710205749497065069104 : ZMod ElkiesBK.P2) := by
  rw [chi110_data, residueHom_integralProduct_flatten, chi110_chunks]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi110_chunk_000_p2Residue,
    chi110_chunk_001_p2Residue,
    chi110_chunk_002_p2Residue,
    chi110_chunk_003_p2Residue,
    chi110_chunk_004_p2Residue,
    chi110_chunk_005_p2Residue,
    chi110_chunk_006_p2Residue,
    chi110_chunk_007_p2Residue,
    chi110_chunk_008_p2Residue,
    chi110_chunk_009_p2Residue,
    chi110_chunk_010_p2Residue,
    chi110_chunk_011_p2Residue,
    chi110_chunk_012_p2Residue,
    chi110_chunk_013_p2Residue,
    chi110_chunk_014_p2Residue,
    chi110_chunk_015_p2Residue,
    chi110_chunk_016_p2Residue,
    chi110_chunk_017_p2Residue,
    chi110_chunk_018_p2Residue,
    chi110_chunk_019_p2Residue,
    chi110_chunk_020_p2Residue,
    chi110_chunk_021_p2Residue,
    chi110_chunk_022_p2Residue,
    chi110_chunk_023_p2Residue,
    chi110_chunk_024_p2Residue,
    chi110_chunk_025_p2Residue,
    chi110_chunk_026_p2Residue,
    chi110_chunk_027_p2Residue,
    chi110_chunk_028_p2Residue,
    chi110_chunk_029_p2Residue,
    chi110_chunk_030_p2Residue,
    chi110_chunk_031_p2Residue,
    chi110_chunk_032_p2Residue,
    chi110_chunk_033_p2Residue,
    chi110_chunk_034_p2Residue,
    chi110_chunk_035_p2Residue,
    chi110_chunk_036_p2Residue,
    chi110_chunk_037_p2Residue,
    chi110_chunk_038_p2Residue,
    chi110_chunk_039_p2Residue,
    chi110_chunk_040_p2Residue,
    chi110_chunk_041_p2Residue,
    chi110_chunk_042_p2Residue,
    chi110_chunk_043_p2Residue,
    chi110_chunk_044_p2Residue,
    chi110_chunk_045_p2Residue,
    chi110_chunk_046_p2Residue,
    chi110_chunk_047_p2Residue,
    chi110_chunk_048_p2Residue,
    chi110_chunk_049_p2Residue,
    chi110_chunk_050_p2Residue,
    chi110_chunk_051_p2Residue,
    chi110_chunk_052_p2Residue,
    chi110_chunk_053_p2Residue,
    chi110_chunk_054_p2Residue,
    chi110_chunk_055_p2Residue,
    chi110_chunk_056_p2Residue,
    chi110_chunk_057_p2Residue,
    chi110_chunk_058_p2Residue,
    chi110_chunk_059_p2Residue,
    chi110_chunk_060_p2Residue,
    chi110_chunk_061_p2Residue,
    chi110_chunk_062_p2Residue,
    chi110_chunk_063_p2Residue,
    chi110_chunk_064_p2Residue,
    chi110_chunk_065_p2Residue,
    chi110_chunk_066_p2Residue,
    chi110_chunk_067_p2Residue,
    chi110_chunk_068_p2Residue,
    chi110_chunk_069_p2Residue,
    chi110_chunk_070_p2Residue,
    chi110_chunk_071_p2Residue,
    chi110_chunk_072_p2Residue,
    chi110_chunk_073_p2Residue,
    chi110_chunk_074_p2Residue,
    chi110_chunk_075_p2Residue,
    chi110_chunk_076_p2Residue,
    chi110_chunk_077_p2Residue,
    chi110_chunk_078_p2Residue,
    chi110_chunk_079_p2Residue,
    chi110_chunk_080_p2Residue,
    chi110_chunk_081_p2Residue,
    chi110_chunk_082_p2Residue,
    chi110_chunk_083_p2Residue,
    chi110_chunk_084_p2Residue,
    chi110_chunk_085_p2Residue,
    chi110_chunk_086_p2Residue,
    chi110_chunk_087_p2Residue,
    chi110_chunk_088_p2Residue,
    chi110_chunk_089_p2Residue,
    chi110_chunk_090_p2Residue,
    chi110_chunk_091_p2Residue,
    chi110_chunk_092_p2Residue,
    chi110_chunk_093_p2Residue,
    chi110_chunk_094_p2Residue,
    chi110_chunk_095_p2Residue,
    chi110_chunk_096_p2Residue,
    chi110_chunk_097_p2Residue,
    chi110_chunk_098_p2Residue,
    chi110_chunk_099_p2Residue,
    chi110_chunk_100_p2Residue,
    chi110_chunk_101_p2Residue,
    chi110_chunk_102_p2Residue,
    chi110_chunk_103_p2Residue,
    chi110_chunk_104_p2Residue,
    chi110_chunk_105_p2Residue,
    chi110_chunk_106_p2Residue,
    chi110_chunk_107_p2Residue,
    chi110_chunk_108_p2Residue,
    chi110_chunk_109_p2Residue,
    chi110_chunk_110_p2Residue,
    chi110_chunk_111_p2Residue,
    chi110_chunk_112_p2Residue,
    chi110_chunk_113_p2Residue,
    chi110_chunk_114_p2Residue,
    chi110_chunk_115_p2Residue,
    chi110_chunk_116_p2Residue,
    chi110_chunk_117_p2Residue,
    chi110_chunk_118_p2Residue,
    chi110_chunk_119_p2Residue,
    chi110_chunk_120_p2Residue,
    chi110_chunk_121_p2Residue,
    chi110_chunk_122_p2Residue,
    chi110_chunk_123_p2Residue,
    chi110_chunk_124_p2Residue,
    chi110_chunk_125_p2Residue,
    chi110_chunk_126_p2Residue,
    chi110_chunk_127_p2Residue,
    chi110_chunk_128_p2Residue,
    chi110_chunk_129_p2Residue,
    chi110_chunk_130_p2Residue,
    chi110_chunk_131_p2Residue,
    chi110_chunk_132_p2Residue,
    chi110_chunk_133_p2Residue,
    chi110_chunk_134_p2Residue,
    chi110_chunk_135_p2Residue,
    chi110_chunk_136_p2Residue,
    chi110_chunk_137_p2Residue,
    chi110_chunk_138_p2Residue,
    chi110_chunk_139_p2Residue,
    chi110_chunk_140_p2Residue,
    chi110_chunk_141_p2Residue,
    chi110_chunk_142_p2Residue,
    chi110_chunk_143_p2Residue,
    chi110_chunk_144_p2Residue,
    chi110_chunk_145_p2Residue,
    chi110_chunk_146_p2Residue,
    chi110_chunk_147_p2Residue,
    chi110_chunk_148_p2Residue,
    chi110_chunk_149_p2Residue,
    chi110_chunk_150_p2Residue,
    chi110_chunk_151_p2Residue,
    chi110_chunk_152_p2Residue,
    chi110_chunk_153_p2Residue,
    chi110_chunk_154_p2Residue,
    chi110_chunk_155_p2Residue,
    chi110_chunk_156_p2Residue,
    chi110_chunk_157_p2Residue]
  decide

theorem chi110_integral_p2Residue :
    p2ResidueHom chi110_integral = (281456770003105014633269508867217194125926834297245469357710205749497065069104 : ZMod ElkiesBK.P2) := by
  exact chi110_data_p2Residue

theorem chi110_integral_notMem_p2 :
    chi110_integral ∉ Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  have he : p2ResidueHom chi110_integral = 0 := by
    rw [p2ResidueHom_apply, hz, map_zero]
  rw [chi110_integral_p2Residue] at he
  exact (by decide : (281456770003105014633269508867217194125926834297245469357710205749497065069104 : ZMod ElkiesBK.P2) ≠ 0) he

theorem chi110_valuation_p2 :
    Elkies28.LargeRamifiedDecompositions.P2.w.valuation K28Cubic.K (chi110_integral : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one chi110_integral_notMem_p2


theorem chi110_p2_euler :
    (281456770003105014633269508867217194125926834297245469357710205749497065069104 : ZMod ElkiesBK.P2) ^ 188009420131596744698993719618436791998561048255726171612886056500305543835706 = -1 := by
  change (((281456770003105014633269508867217194125926834297245469357710205749497065069104 : ℕ) : ZMod ElkiesBK.P2) ^ 188009420131596744698993719618436791998561048255726171612886056500305543835706 = -1)
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Mathlib.Tactic.Primality.powMod_def,
    show Mathlib.Tactic.Primality.powMod 281456770003105014633269508867217194125926834297245469357710205749497065069104 188009420131596744698993719618436791998561048255726171612886056500305543835706 ElkiesBK.P2 = ElkiesBK.P2 - 1 by
      norm_num [Mathlib.Tactic.Primality.powMod, ElkiesBK.P2]]
  rw [Nat.cast_pred (by norm_num [ElkiesBK.P2]), ZMod.natCast_self, zero_sub]

theorem chi110_integral_nonsquare_zmod_p2 :
    ¬ IsSquare (p2ResidueHom chi110_integral) := by
  rw [chi110_integral_p2Residue]
  exact p2_nonsquare_of_euler 281456770003105014633269508867217194125926834297245469357710205749497065069104 (by decide) chi110_p2_euler

theorem chi110_integral_nonsquare_residue_p2 :
    ¬ IsSquare (algebraMap (𝓞 K28Cubic.K) (New.ResField Elkies28.LargeRamifiedDecompositions.P2.w)
      chi110_integral) := by
  intro hs
  apply chi110_integral_nonsquare_zmod_p2
  rw [p2ResidueHom_apply]
  exact hs.map p2ResidueEquiv.symm.toMonoidHom

/-- Actual ordinary character evaluation at p2: bit one. -/
theorem ordinaryCharacter_chi110_p2_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) :
    ordinaryCharacter chi110Unit chi110Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq Elkies28.LargeRamifiedDecompositions.P2.w.classGroupMk =
        Multiplicative.ofAdd 1 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
    (x := chi110_integral)
  · exact chi110Unit_value
  · exact two_notMem_p2
  · rw [chi110Unit_value, chi110_valuation_p2]
    simp
  · exact chi110_integral_nonsquare_residue_p2


/-- Total residue of the genuine χ101 relation product at p2. -/
theorem chi101_data_p2Residue :
    p2ResidueHom (integralProduct chi101_data) = (22452752485502298244384084080648519706555664852550478818589177778657470059639 : ZMod ElkiesBK.P2) := by
  rw [chi101_data, residueHom_integralProduct_flatten, chi101_chunks]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi101_chunk_000_p2Residue,
    chi101_chunk_001_p2Residue,
    chi101_chunk_002_p2Residue,
    chi101_chunk_003_p2Residue,
    chi101_chunk_004_p2Residue,
    chi101_chunk_005_p2Residue,
    chi101_chunk_006_p2Residue,
    chi101_chunk_007_p2Residue,
    chi101_chunk_008_p2Residue,
    chi101_chunk_009_p2Residue,
    chi101_chunk_010_p2Residue,
    chi101_chunk_011_p2Residue,
    chi101_chunk_012_p2Residue,
    chi101_chunk_013_p2Residue,
    chi101_chunk_014_p2Residue,
    chi101_chunk_015_p2Residue,
    chi101_chunk_016_p2Residue,
    chi101_chunk_017_p2Residue,
    chi101_chunk_018_p2Residue,
    chi101_chunk_019_p2Residue,
    chi101_chunk_020_p2Residue,
    chi101_chunk_021_p2Residue,
    chi101_chunk_022_p2Residue,
    chi101_chunk_023_p2Residue,
    chi101_chunk_024_p2Residue,
    chi101_chunk_025_p2Residue,
    chi101_chunk_026_p2Residue,
    chi101_chunk_027_p2Residue,
    chi101_chunk_028_p2Residue,
    chi101_chunk_029_p2Residue,
    chi101_chunk_030_p2Residue,
    chi101_chunk_031_p2Residue,
    chi101_chunk_032_p2Residue,
    chi101_chunk_033_p2Residue,
    chi101_chunk_034_p2Residue,
    chi101_chunk_035_p2Residue,
    chi101_chunk_036_p2Residue,
    chi101_chunk_037_p2Residue,
    chi101_chunk_038_p2Residue,
    chi101_chunk_039_p2Residue,
    chi101_chunk_040_p2Residue,
    chi101_chunk_041_p2Residue,
    chi101_chunk_042_p2Residue,
    chi101_chunk_043_p2Residue,
    chi101_chunk_044_p2Residue,
    chi101_chunk_045_p2Residue,
    chi101_chunk_046_p2Residue,
    chi101_chunk_047_p2Residue,
    chi101_chunk_048_p2Residue,
    chi101_chunk_049_p2Residue,
    chi101_chunk_050_p2Residue,
    chi101_chunk_051_p2Residue,
    chi101_chunk_052_p2Residue,
    chi101_chunk_053_p2Residue,
    chi101_chunk_054_p2Residue,
    chi101_chunk_055_p2Residue,
    chi101_chunk_056_p2Residue,
    chi101_chunk_057_p2Residue,
    chi101_chunk_058_p2Residue,
    chi101_chunk_059_p2Residue,
    chi101_chunk_060_p2Residue,
    chi101_chunk_061_p2Residue,
    chi101_chunk_062_p2Residue,
    chi101_chunk_063_p2Residue,
    chi101_chunk_064_p2Residue,
    chi101_chunk_065_p2Residue,
    chi101_chunk_066_p2Residue,
    chi101_chunk_067_p2Residue,
    chi101_chunk_068_p2Residue,
    chi101_chunk_069_p2Residue,
    chi101_chunk_070_p2Residue,
    chi101_chunk_071_p2Residue,
    chi101_chunk_072_p2Residue,
    chi101_chunk_073_p2Residue,
    chi101_chunk_074_p2Residue,
    chi101_chunk_075_p2Residue,
    chi101_chunk_076_p2Residue,
    chi101_chunk_077_p2Residue,
    chi101_chunk_078_p2Residue,
    chi101_chunk_079_p2Residue,
    chi101_chunk_080_p2Residue,
    chi101_chunk_081_p2Residue,
    chi101_chunk_082_p2Residue,
    chi101_chunk_083_p2Residue,
    chi101_chunk_084_p2Residue,
    chi101_chunk_085_p2Residue,
    chi101_chunk_086_p2Residue,
    chi101_chunk_087_p2Residue,
    chi101_chunk_088_p2Residue,
    chi101_chunk_089_p2Residue,
    chi101_chunk_090_p2Residue,
    chi101_chunk_091_p2Residue,
    chi101_chunk_092_p2Residue,
    chi101_chunk_093_p2Residue,
    chi101_chunk_094_p2Residue,
    chi101_chunk_095_p2Residue,
    chi101_chunk_096_p2Residue,
    chi101_chunk_097_p2Residue,
    chi101_chunk_098_p2Residue,
    chi101_chunk_099_p2Residue,
    chi101_chunk_100_p2Residue,
    chi101_chunk_101_p2Residue,
    chi101_chunk_102_p2Residue,
    chi101_chunk_103_p2Residue,
    chi101_chunk_104_p2Residue,
    chi101_chunk_105_p2Residue,
    chi101_chunk_106_p2Residue,
    chi101_chunk_107_p2Residue,
    chi101_chunk_108_p2Residue,
    chi101_chunk_109_p2Residue,
    chi101_chunk_110_p2Residue,
    chi101_chunk_111_p2Residue,
    chi101_chunk_112_p2Residue,
    chi101_chunk_113_p2Residue,
    chi101_chunk_114_p2Residue,
    chi101_chunk_115_p2Residue,
    chi101_chunk_116_p2Residue,
    chi101_chunk_117_p2Residue,
    chi101_chunk_118_p2Residue,
    chi101_chunk_119_p2Residue,
    chi101_chunk_120_p2Residue,
    chi101_chunk_121_p2Residue,
    chi101_chunk_122_p2Residue,
    chi101_chunk_123_p2Residue,
    chi101_chunk_124_p2Residue,
    chi101_chunk_125_p2Residue,
    chi101_chunk_126_p2Residue,
    chi101_chunk_127_p2Residue,
    chi101_chunk_128_p2Residue,
    chi101_chunk_129_p2Residue,
    chi101_chunk_130_p2Residue,
    chi101_chunk_131_p2Residue,
    chi101_chunk_132_p2Residue,
    chi101_chunk_133_p2Residue,
    chi101_chunk_134_p2Residue,
    chi101_chunk_135_p2Residue,
    chi101_chunk_136_p2Residue,
    chi101_chunk_137_p2Residue,
    chi101_chunk_138_p2Residue,
    chi101_chunk_139_p2Residue,
    chi101_chunk_140_p2Residue,
    chi101_chunk_141_p2Residue,
    chi101_chunk_142_p2Residue,
    chi101_chunk_143_p2Residue,
    chi101_chunk_144_p2Residue,
    chi101_chunk_145_p2Residue,
    chi101_chunk_146_p2Residue,
    chi101_chunk_147_p2Residue,
    chi101_chunk_148_p2Residue,
    chi101_chunk_149_p2Residue,
    chi101_chunk_150_p2Residue,
    chi101_chunk_151_p2Residue,
    chi101_chunk_152_p2Residue,
    chi101_chunk_153_p2Residue,
    chi101_chunk_154_p2Residue,
    chi101_chunk_155_p2Residue,
    chi101_chunk_156_p2Residue,
    chi101_chunk_157_p2Residue]
  decide

theorem chi101_integral_p2Residue :
    p2ResidueHom chi101_integral = (22452752485502298244384084080648519706555664852550478818589177778657470059639 : ZMod ElkiesBK.P2) := by
  exact chi101_data_p2Residue

theorem chi101_integral_notMem_p2 :
    chi101_integral ∉ Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  have he : p2ResidueHom chi101_integral = 0 := by
    rw [p2ResidueHom_apply, hz, map_zero]
  rw [chi101_integral_p2Residue] at he
  exact (by decide : (22452752485502298244384084080648519706555664852550478818589177778657470059639 : ZMod ElkiesBK.P2) ≠ 0) he

theorem chi101_valuation_p2 :
    Elkies28.LargeRamifiedDecompositions.P2.w.valuation K28Cubic.K (chi101_integral : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one chi101_integral_notMem_p2


set_option maxRecDepth 4000000 in
/-- Modular square-root/inverse certificate for the zero bit at p2. -/
theorem chi101_p2Residue_mul_inv_sq :
    algebraMap (𝓞 K28Cubic.K) (New.ResField Elkies28.LargeRamifiedDecompositions.P2.w) chi101_integral *
      (algebraMap ℤ (New.ResField Elkies28.LargeRamifiedDecompositions.P2.w) (144460850329784113867612388584194846390700226499033917495059843740234226291809 : ℕ)) ^ 2 = 1 := by
  have h : p2ResidueHom chi101_integral *
      ((144460850329784113867612388584194846390700226499033917495059843740234226291809 : ℕ) : ZMod ElkiesBK.P2)^2 = 1 := by
    rw [chi101_integral_p2Residue]
    change ((22452752485502298244384084080648519706555664852550478818589177778657470059639 : ℕ) : ZMod ElkiesBK.P2) *
      ((144460850329784113867612388584194846390700226499033917495059843740234226291809 : ℕ) : ZMod ElkiesBK.P2)^2 = 1
    simp only [← Nat.cast_mul, ← Nat.cast_pow]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    decide
  have hm := congrArg (fun z : ZMod ElkiesBK.P2 => p2ResidueEquiv z) h
  simpa only [map_mul, map_pow, map_one, map_intCast, p2ResidueHom_apply,
    RingEquiv.apply_symm_apply, map_natCast] using hm

/-- Actual ordinary character evaluation at p2: bit zero, via Hensel. -/
theorem ordinaryCharacter_chi101_p2_eq_zero
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
    ordinaryCharacter chi101Unit chi101Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq Elkies28.LargeRamifiedDecompositions.P2.w.classGroupMk =
        Multiplicative.ofAdd 0 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_zero_of_isSquare_residue
    (x := chi101_integral) (t := 144460850329784113867612388584194846390700226499033917495059843740234226291809)
  · exact chi101Unit_value
  · exact two_notMem_p2
  · rw [chi101Unit_value, chi101_valuation_p2]
    simp
  · exact chi101_p2Residue_mul_inv_sq


#print axioms Elkies28.BigFrobenius.chi110_data_p1Residue

#print axioms Elkies28.BigFrobenius.ordinaryCharacter_chi110_p1_eq_zero


#print axioms Elkies28.BigFrobenius.chi101_data_p1Residue

#print axioms Elkies28.BigFrobenius.ordinaryCharacter_chi101_p1_eq_one


#print axioms Elkies28.BigFrobenius.chi110_data_p2Residue

#print axioms Elkies28.BigFrobenius.ordinaryCharacter_chi110_p2_eq_one


#print axioms Elkies28.BigFrobenius.chi101_data_p2Residue

#print axioms Elkies28.BigFrobenius.ordinaryCharacter_chi101_p2_eq_zero


end
end Elkies28.BigFrobenius
