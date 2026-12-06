import BigPrimeAllChunks
import K28ActualCharacterData
import K28ActualKummerCharacter

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra
local instance : Fact (Nat.Prime 20650099) := ⟨by norm_num⟩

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

/-- Aggregate chunk residues without changing the real Kummer products. -/
theorem integralProduct_append (a b : List (ℤ × ℕ)) :
    integralProduct (a ++ b) = integralProduct a * integralProduct b := by
  simp [integralProduct]

theorem bigResidueHom_integralProduct_flatten (chunks : List (List (ℤ × ℕ))) :
    bigResidueHom (integralProduct chunks.flatten) =
      (chunks.map fun data => bigResidueHom (integralProduct data)).prod := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons data rest ih =>
      rw [show (data :: rest).flatten = data ++ rest.flatten from rfl,
        integralProduct_append, map_mul, ih, List.map_cons, List.prod_cons]

/-- Total residue of the genuine χ110 relation product. -/
theorem chi110_data_bigResidue :
    bigResidueHom (integralProduct chi110_data) = (11720472 : ZMod 20650099) := by
  rw [chi110_data, bigResidueHom_integralProduct_flatten, chi110_chunks]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi110_chunk_000_allBigResidue, chi110_chunk_001_allBigResidue, chi110_chunk_002_allBigResidue, chi110_chunk_003_allBigResidue, chi110_chunk_004_allBigResidue, chi110_chunk_005_allBigResidue, chi110_chunk_006_allBigResidue, chi110_chunk_007_allBigResidue, chi110_chunk_008_allBigResidue, chi110_chunk_009_allBigResidue, chi110_chunk_010_allBigResidue, chi110_chunk_011_allBigResidue, chi110_chunk_012_allBigResidue, chi110_chunk_013_allBigResidue, chi110_chunk_014_allBigResidue, chi110_chunk_015_allBigResidue, chi110_chunk_016_allBigResidue, chi110_chunk_017_allBigResidue, chi110_chunk_018_allBigResidue, chi110_chunk_019_allBigResidue, chi110_chunk_020_allBigResidue, chi110_chunk_021_allBigResidue, chi110_chunk_022_allBigResidue, chi110_chunk_023_allBigResidue, chi110_chunk_024_allBigResidue, chi110_chunk_025_allBigResidue, chi110_chunk_026_allBigResidue, chi110_chunk_027_allBigResidue, chi110_chunk_028_allBigResidue, chi110_chunk_029_allBigResidue, chi110_chunk_030_allBigResidue, chi110_chunk_031_allBigResidue, chi110_chunk_032_allBigResidue, chi110_chunk_033_allBigResidue, chi110_chunk_034_allBigResidue, chi110_chunk_035_allBigResidue, chi110_chunk_036_allBigResidue, chi110_chunk_037_allBigResidue, chi110_chunk_038_allBigResidue, chi110_chunk_039_allBigResidue, chi110_chunk_040_allBigResidue, chi110_chunk_041_allBigResidue, chi110_chunk_042_allBigResidue, chi110_chunk_043_allBigResidue, chi110_chunk_044_allBigResidue, chi110_chunk_045_allBigResidue, chi110_chunk_046_allBigResidue, chi110_chunk_047_allBigResidue, chi110_chunk_048_allBigResidue, chi110_chunk_049_allBigResidue, chi110_chunk_050_allBigResidue, chi110_chunk_051_allBigResidue, chi110_chunk_052_allBigResidue, chi110_chunk_053_allBigResidue, chi110_chunk_054_allBigResidue, chi110_chunk_055_allBigResidue, chi110_chunk_056_allBigResidue, chi110_chunk_057_allBigResidue, chi110_chunk_058_allBigResidue, chi110_chunk_059_allBigResidue, chi110_chunk_060_allBigResidue, chi110_chunk_061_allBigResidue, chi110_chunk_062_allBigResidue, chi110_chunk_063_allBigResidue, chi110_chunk_064_allBigResidue, chi110_chunk_065_allBigResidue, chi110_chunk_066_allBigResidue, chi110_chunk_067_allBigResidue, chi110_chunk_068_allBigResidue, chi110_chunk_069_allBigResidue, chi110_chunk_070_allBigResidue, chi110_chunk_071_allBigResidue, chi110_chunk_072_allBigResidue, chi110_chunk_073_allBigResidue, chi110_chunk_074_allBigResidue, chi110_chunk_075_allBigResidue, chi110_chunk_076_allBigResidue, chi110_chunk_077_allBigResidue, chi110_chunk_078_allBigResidue, chi110_chunk_079_allBigResidue, chi110_chunk_080_allBigResidue, chi110_chunk_081_allBigResidue, chi110_chunk_082_allBigResidue, chi110_chunk_083_allBigResidue, chi110_chunk_084_allBigResidue, chi110_chunk_085_allBigResidue, chi110_chunk_086_allBigResidue, chi110_chunk_087_allBigResidue, chi110_chunk_088_allBigResidue, chi110_chunk_089_allBigResidue, chi110_chunk_090_allBigResidue, chi110_chunk_091_allBigResidue, chi110_chunk_092_allBigResidue, chi110_chunk_093_allBigResidue, chi110_chunk_094_allBigResidue, chi110_chunk_095_allBigResidue, chi110_chunk_096_allBigResidue, chi110_chunk_097_allBigResidue, chi110_chunk_098_allBigResidue, chi110_chunk_099_allBigResidue, chi110_chunk_100_allBigResidue, chi110_chunk_101_allBigResidue, chi110_chunk_102_allBigResidue, chi110_chunk_103_allBigResidue, chi110_chunk_104_allBigResidue, chi110_chunk_105_allBigResidue, chi110_chunk_106_allBigResidue, chi110_chunk_107_allBigResidue, chi110_chunk_108_allBigResidue, chi110_chunk_109_allBigResidue, chi110_chunk_110_allBigResidue, chi110_chunk_111_allBigResidue, chi110_chunk_112_allBigResidue, chi110_chunk_113_allBigResidue, chi110_chunk_114_allBigResidue, chi110_chunk_115_allBigResidue, chi110_chunk_116_allBigResidue, chi110_chunk_117_allBigResidue, chi110_chunk_118_allBigResidue, chi110_chunk_119_allBigResidue, chi110_chunk_120_allBigResidue, chi110_chunk_121_allBigResidue, chi110_chunk_122_allBigResidue, chi110_chunk_123_allBigResidue, chi110_chunk_124_allBigResidue, chi110_chunk_125_allBigResidue, chi110_chunk_126_allBigResidue, chi110_chunk_127_allBigResidue, chi110_chunk_128_allBigResidue, chi110_chunk_129_allBigResidue, chi110_chunk_130_allBigResidue, chi110_chunk_131_allBigResidue, chi110_chunk_132_allBigResidue, chi110_chunk_133_allBigResidue, chi110_chunk_134_allBigResidue, chi110_chunk_135_allBigResidue, chi110_chunk_136_allBigResidue, chi110_chunk_137_allBigResidue, chi110_chunk_138_allBigResidue, chi110_chunk_139_allBigResidue, chi110_chunk_140_allBigResidue, chi110_chunk_141_allBigResidue, chi110_chunk_142_allBigResidue, chi110_chunk_143_allBigResidue, chi110_chunk_144_allBigResidue, chi110_chunk_145_allBigResidue, chi110_chunk_146_allBigResidue, chi110_chunk_147_allBigResidue, chi110_chunk_148_allBigResidue, chi110_chunk_149_allBigResidue, chi110_chunk_150_allBigResidue, chi110_chunk_151_allBigResidue, chi110_chunk_152_allBigResidue, chi110_chunk_153_allBigResidue, chi110_chunk_154_allBigResidue, chi110_chunk_155_allBigResidue, chi110_chunk_156_allBigResidue, chi110_chunk_157_allBigResidue]
  decide

theorem chi110_integral_bigResidue :
    bigResidueHom chi110_integral = (11720472 : ZMod 20650099) := by
  exact chi110_data_bigResidue

/-- Total residue of the genuine χ101 relation product. -/
theorem chi101_data_bigResidue :
    bigResidueHom (integralProduct chi101_data) = (19718698 : ZMod 20650099) := by
  rw [chi101_data, bigResidueHom_integralProduct_flatten, chi101_chunks]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi101_chunk_000_allBigResidue, chi101_chunk_001_allBigResidue, chi101_chunk_002_allBigResidue, chi101_chunk_003_allBigResidue, chi101_chunk_004_allBigResidue, chi101_chunk_005_allBigResidue, chi101_chunk_006_allBigResidue, chi101_chunk_007_allBigResidue, chi101_chunk_008_allBigResidue, chi101_chunk_009_allBigResidue, chi101_chunk_010_allBigResidue, chi101_chunk_011_allBigResidue, chi101_chunk_012_allBigResidue, chi101_chunk_013_allBigResidue, chi101_chunk_014_allBigResidue, chi101_chunk_015_allBigResidue, chi101_chunk_016_allBigResidue, chi101_chunk_017_allBigResidue, chi101_chunk_018_allBigResidue, chi101_chunk_019_allBigResidue, chi101_chunk_020_allBigResidue, chi101_chunk_021_allBigResidue, chi101_chunk_022_allBigResidue, chi101_chunk_023_allBigResidue, chi101_chunk_024_allBigResidue, chi101_chunk_025_allBigResidue, chi101_chunk_026_allBigResidue, chi101_chunk_027_allBigResidue, chi101_chunk_028_allBigResidue, chi101_chunk_029_allBigResidue, chi101_chunk_030_allBigResidue, chi101_chunk_031_allBigResidue, chi101_chunk_032_allBigResidue, chi101_chunk_033_allBigResidue, chi101_chunk_034_allBigResidue, chi101_chunk_035_allBigResidue, chi101_chunk_036_allBigResidue, chi101_chunk_037_allBigResidue, chi101_chunk_038_allBigResidue, chi101_chunk_039_allBigResidue, chi101_chunk_040_allBigResidue, chi101_chunk_041_allBigResidue, chi101_chunk_042_allBigResidue, chi101_chunk_043_allBigResidue, chi101_chunk_044_allBigResidue, chi101_chunk_045_allBigResidue, chi101_chunk_046_allBigResidue, chi101_chunk_047_allBigResidue, chi101_chunk_048_allBigResidue, chi101_chunk_049_allBigResidue, chi101_chunk_050_allBigResidue, chi101_chunk_051_allBigResidue, chi101_chunk_052_allBigResidue, chi101_chunk_053_allBigResidue, chi101_chunk_054_allBigResidue, chi101_chunk_055_allBigResidue, chi101_chunk_056_allBigResidue, chi101_chunk_057_allBigResidue, chi101_chunk_058_allBigResidue, chi101_chunk_059_allBigResidue, chi101_chunk_060_allBigResidue, chi101_chunk_061_allBigResidue, chi101_chunk_062_allBigResidue, chi101_chunk_063_allBigResidue, chi101_chunk_064_allBigResidue, chi101_chunk_065_allBigResidue, chi101_chunk_066_allBigResidue, chi101_chunk_067_allBigResidue, chi101_chunk_068_allBigResidue, chi101_chunk_069_allBigResidue, chi101_chunk_070_allBigResidue, chi101_chunk_071_allBigResidue, chi101_chunk_072_allBigResidue, chi101_chunk_073_allBigResidue, chi101_chunk_074_allBigResidue, chi101_chunk_075_allBigResidue, chi101_chunk_076_allBigResidue, chi101_chunk_077_allBigResidue, chi101_chunk_078_allBigResidue, chi101_chunk_079_allBigResidue, chi101_chunk_080_allBigResidue, chi101_chunk_081_allBigResidue, chi101_chunk_082_allBigResidue, chi101_chunk_083_allBigResidue, chi101_chunk_084_allBigResidue, chi101_chunk_085_allBigResidue, chi101_chunk_086_allBigResidue, chi101_chunk_087_allBigResidue, chi101_chunk_088_allBigResidue, chi101_chunk_089_allBigResidue, chi101_chunk_090_allBigResidue, chi101_chunk_091_allBigResidue, chi101_chunk_092_allBigResidue, chi101_chunk_093_allBigResidue, chi101_chunk_094_allBigResidue, chi101_chunk_095_allBigResidue, chi101_chunk_096_allBigResidue, chi101_chunk_097_allBigResidue, chi101_chunk_098_allBigResidue, chi101_chunk_099_allBigResidue, chi101_chunk_100_allBigResidue, chi101_chunk_101_allBigResidue, chi101_chunk_102_allBigResidue, chi101_chunk_103_allBigResidue, chi101_chunk_104_allBigResidue, chi101_chunk_105_allBigResidue, chi101_chunk_106_allBigResidue, chi101_chunk_107_allBigResidue, chi101_chunk_108_allBigResidue, chi101_chunk_109_allBigResidue, chi101_chunk_110_allBigResidue, chi101_chunk_111_allBigResidue, chi101_chunk_112_allBigResidue, chi101_chunk_113_allBigResidue, chi101_chunk_114_allBigResidue, chi101_chunk_115_allBigResidue, chi101_chunk_116_allBigResidue, chi101_chunk_117_allBigResidue, chi101_chunk_118_allBigResidue, chi101_chunk_119_allBigResidue, chi101_chunk_120_allBigResidue, chi101_chunk_121_allBigResidue, chi101_chunk_122_allBigResidue, chi101_chunk_123_allBigResidue, chi101_chunk_124_allBigResidue, chi101_chunk_125_allBigResidue, chi101_chunk_126_allBigResidue, chi101_chunk_127_allBigResidue, chi101_chunk_128_allBigResidue, chi101_chunk_129_allBigResidue, chi101_chunk_130_allBigResidue, chi101_chunk_131_allBigResidue, chi101_chunk_132_allBigResidue, chi101_chunk_133_allBigResidue, chi101_chunk_134_allBigResidue, chi101_chunk_135_allBigResidue, chi101_chunk_136_allBigResidue, chi101_chunk_137_allBigResidue, chi101_chunk_138_allBigResidue, chi101_chunk_139_allBigResidue, chi101_chunk_140_allBigResidue, chi101_chunk_141_allBigResidue, chi101_chunk_142_allBigResidue, chi101_chunk_143_allBigResidue, chi101_chunk_144_allBigResidue, chi101_chunk_145_allBigResidue, chi101_chunk_146_allBigResidue, chi101_chunk_147_allBigResidue, chi101_chunk_148_allBigResidue, chi101_chunk_149_allBigResidue, chi101_chunk_150_allBigResidue, chi101_chunk_151_allBigResidue, chi101_chunk_152_allBigResidue, chi101_chunk_153_allBigResidue, chi101_chunk_154_allBigResidue, chi101_chunk_155_allBigResidue, chi101_chunk_156_allBigResidue, chi101_chunk_157_allBigResidue]
  decide

theorem chi101_integral_bigResidue :
    bigResidueHom chi101_integral = (19718698 : ZMod 20650099) := by
  exact chi101_data_bigResidue

/-- Euler's criterion, with all large arithmetic delegated to a compact certificate. -/
theorem big_nonsquare_of_euler (a : ℕ)
    (ha0 : (a : ZMod 20650099) ≠ 0)
    (heuler : (a : ZMod 20650099) ^ 10325049 = -1) :
    ¬ IsSquare (a : ZMod 20650099) := by
  intro hs
  have hp := (FiniteField.isSquare_iff (F := ZMod 20650099)
    (by simp [ZMod.ringChar_zmod_n] : ringChar (ZMod 20650099) ≠ 2) ha0).1 hs
  norm_num at hp
  rw [heuler] at hp
  have hc := ZMod.neg_one_eq_one_iff.mp hp
  norm_num at hc

theorem chi110_big_euler :
    (11720472 : ZMod 20650099) ^ 10325049 = -1 := by
  change (((11720472 : ℕ) : ZMod 20650099) ^ 10325049 = -1)
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Mathlib.Tactic.Primality.powMod_def,
    show Mathlib.Tactic.Primality.powMod 11720472 10325049 20650099 = 20650098 by
      norm_num [Mathlib.Tactic.Primality.powMod]]
  rw [show 20650098 = 20650099 - 1 by norm_num, Nat.cast_pred (by norm_num),
    ZMod.natCast_self, zero_sub]

theorem chi110_integral_nonsquare_zmod :
    ¬ IsSquare (bigResidueHom chi110_integral) := by
  rw [chi110_integral_bigResidue]
  exact big_nonsquare_of_euler 11720472 (by decide) chi110_big_euler

theorem chi110_integral_nonsquare_residue :
    ¬ IsSquare (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
      chi110_integral) := by
  intro hs
  apply chi110_integral_nonsquare_zmod
  rw [bigResidueHom_apply]
  exact hs.map bigResidueEquiv.symm.toMonoidHom

theorem chi110_integral_notMem_big : chi110_integral ∉ BigPrimeKummer.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  apply chi110_integral_nonsquare_residue
  rw [hz]
  exact ⟨0, by simp⟩

theorem chi110_valuation_big :
    BigPrimeKummer.w.valuation K28Cubic.K (chi110_integral : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one chi110_integral_notMem_big

theorem chi110_not_isSquare_completion :
    ¬ IsSquare (algebraMap K28Cubic.K (New.LocField BigPrimeKummer.w)
      (chi110_integral : K28Cubic.K)) :=
  not_isSquare_algebraMap_of_not_isSquare_residue BigPrimeKummer.w
    chi110_integral chi110_integral_nonsquare_residue

theorem hilbertSymbol_chi110Unit_big_ne_one :
    New.hilbertSymbol BigPrimeKummer.w chi110Unit (New.uniformizer BigPrimeKummer.w) ≠ 1 := by
  apply hilbertSymbol_uniformizer_ne_one_of_not_isSquare_residue
    BigPrimeKummer.w chi110Unit chi110_integral chi110Unit_value two_notMem_big
  · rw [chi110Unit_value, chi110_valuation_big]
    simp
  · exact chi110_integral_nonsquare_residue

theorem chi101_big_euler :
    (19718698 : ZMod 20650099) ^ 10325049 = -1 := by
  change (((19718698 : ℕ) : ZMod 20650099) ^ 10325049 = -1)
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Mathlib.Tactic.Primality.powMod_def,
    show Mathlib.Tactic.Primality.powMod 19718698 10325049 20650099 = 20650098 by
      norm_num [Mathlib.Tactic.Primality.powMod]]
  rw [show 20650098 = 20650099 - 1 by norm_num, Nat.cast_pred (by norm_num),
    ZMod.natCast_self, zero_sub]

theorem chi101_integral_nonsquare_zmod :
    ¬ IsSquare (bigResidueHom chi101_integral) := by
  rw [chi101_integral_bigResidue]
  exact big_nonsquare_of_euler 19718698 (by decide) chi101_big_euler

theorem chi101_integral_nonsquare_residue :
    ¬ IsSquare (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
      chi101_integral) := by
  intro hs
  apply chi101_integral_nonsquare_zmod
  rw [bigResidueHom_apply]
  exact hs.map bigResidueEquiv.symm.toMonoidHom

theorem chi101_integral_notMem_big : chi101_integral ∉ BigPrimeKummer.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  apply chi101_integral_nonsquare_residue
  rw [hz]
  exact ⟨0, by simp⟩

theorem chi101_valuation_big :
    BigPrimeKummer.w.valuation K28Cubic.K (chi101_integral : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one chi101_integral_notMem_big

theorem chi101_not_isSquare_completion :
    ¬ IsSquare (algebraMap K28Cubic.K (New.LocField BigPrimeKummer.w)
      (chi101_integral : K28Cubic.K)) :=
  not_isSquare_algebraMap_of_not_isSquare_residue BigPrimeKummer.w
    chi101_integral chi101_integral_nonsquare_residue

theorem hilbertSymbol_chi101Unit_big_ne_one :
    New.hilbertSymbol BigPrimeKummer.w chi101Unit (New.uniformizer BigPrimeKummer.w) ≠ 1 := by
  apply hilbertSymbol_uniformizer_ne_one_of_not_isSquare_residue
    BigPrimeKummer.w chi101Unit chi101_integral chi101Unit_value two_notMem_big
  · rw [chi101Unit_value, chi101_valuation_big]
    simp
  · exact chi101_integral_nonsquare_residue

/-- Actual ordinary character evaluation at Big, parameterized only by the already
explicit global finite-place certificates required by the generic Kummer character. -/
theorem ordinaryCharacter_chi110_big_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) :
    ordinaryCharacter chi110Unit chi110Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq BigPrimeKummer.w.classGroupMk =
        Multiplicative.ofAdd 1 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
    (x := chi110_integral)
  · exact chi110Unit_value
  · exact two_notMem_big
  · rw [chi110Unit_value, chi110_valuation_big]
    simp
  · exact chi110_integral_nonsquare_residue

/-- The genuine generic Kummer functional on the actual large-ramified class. -/
theorem kummerFunctional_chi110_big_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi110Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val)) :
    kummerFunctional chi110Unit chi110Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq (largeRamifiedClass 0) = 1 := by
  rw [kummerFunctional_largeRamifiedClass]
  change Multiplicative.toAdd
    ((factorCharacter chi110Unit chi110Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq)
        (ofK28 BigPrimeKummer.w).classGroupMk) = 1
  rw [factorCharacter_apply_ofK28]
  rw [ordinaryCharacter_chi110_big_eq_one]
  rfl

/-- Actual ordinary character evaluation at Big, parameterized only by the already
explicit global finite-place certificates required by the generic Kummer character. -/
theorem ordinaryCharacter_chi101_big_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
    ordinaryCharacter chi101Unit chi101Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq BigPrimeKummer.w.classGroupMk =
        Multiplicative.ofAdd 1 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
    (x := chi101_integral)
  · exact chi101Unit_value
  · exact two_notMem_big
  · rw [chi101Unit_value, chi101_valuation_big]
    simp
  · exact chi101_integral_nonsquare_residue

/-- The genuine generic Kummer functional on the actual large-ramified class. -/
theorem kummerFunctional_chi101_big_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi101Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val)) :
    kummerFunctional chi101Unit chi101Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq (largeRamifiedClass 0) = 1 := by
  rw [kummerFunctional_largeRamifiedClass]
  change Multiplicative.toAdd
    ((factorCharacter chi101Unit chi101Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq)
        (ofK28 BigPrimeKummer.w).classGroupMk) = 1
  rw [factorCharacter_apply_ofK28]
  rw [ordinaryCharacter_chi101_big_eq_one]
  rfl

#print axioms chi110_data_bigResidue
#print axioms chi101_data_bigResidue
#print axioms chi110_integral_nonsquare_residue
#print axioms chi101_integral_nonsquare_residue
#print axioms hilbertSymbol_chi110Unit_big_ne_one
#print axioms hilbertSymbol_chi101Unit_big_ne_one
#print axioms ordinaryCharacter_chi110_big_eq_one
#print axioms ordinaryCharacter_chi101_big_eq_one
#print axioms kummerFunctional_chi110_big_eq_one
#print axioms kummerFunctional_chi101_big_eq_one

end
end Elkies28.BigFrobenius
