from pathlib import Path
import re

ROOT = Path(r"D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks")
text = (ROOT / "LargeRamified/src/K28KummerWitnessData.lean").read_text(encoding="utf-8")
out = ROOT / "ClassCharacterDimTwo/local-replay/big-frobenius/BigPrimeTotals.lean"
chunks = {chi: re.findall(rf"(?m)^def (chi{chi}_chunk_\d+) :", text) for chi in (110, 101)}
assert all(len(v) == 158 for v in chunks.values())

s = r'''import BigPrimeAllChunks
import K28ActualCharacterData
import K28ActualKummerCharacter

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra
local instance : Fact (Nat.Prime 20650099) := ⟨by norm_num⟩

open New WithZero Elkies28 K28KummerWitnessData
open Elkies28.K28ActualCharacterData
open Elkies28.K28ActualKummerCharacter
open Elkies28.LargeRamifiedFactorCover

/-- Aggregate chunk residues without changing the real Kummer products. -/
theorem bigResidueHom_integralProduct_flatten (chunks : List (List (ℤ × ℕ))) :
    bigResidueHom (integralProduct chunks.flatten) =
      (chunks.map fun data => bigResidueHom (integralProduct data)).prod := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons data rest ih =>
      rw [List.flatten_cons, integralProduct, List.map_append, List.prod_append,
        map_mul, ih, List.map_cons, List.prod_cons]

'''
for chi, target in ((110, 11720472), (101, 19718698)):
    names = [f"{n}_allBigResidue" for n in chunks[chi]]
    s += f'''/-- Total residue of the genuine χ{chi} relation product. -/
theorem chi{chi}_data_bigResidue :
    bigResidueHom (integralProduct chi{chi}_data) = ({target} : ZMod 20650099) := by
  rw [chi{chi}_data, bigResidueHom_integralProduct_flatten]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    {', '.join(names)}]
  decide

theorem chi{chi}_integral_bigResidue :
    bigResidueHom chi{chi}_integral = ({target} : ZMod 20650099) := by
  exact chi{chi}_data_bigResidue

'''

s += r'''/-- Euler's criterion, with all large arithmetic delegated to a compact certificate. -/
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

'''
for chi, target in ((110, 11720472), (101, 19718698)):
    s += f'''theorem chi{chi}_big_euler :
    ({target} : ZMod 20650099) ^ 10325049 = -1 := by
  change ((({target} : ℕ) : ZMod 20650099) ^ 10325049 = -1)
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Mathlib.Tactic.Primality.powMod_def,
    show Mathlib.Tactic.Primality.powMod {target} 10325049 20650099 = 20650098 by
      norm_num [Mathlib.Tactic.Primality.powMod]]
  rw [show 20650098 = 20650099 - 1 by norm_num, Nat.cast_pred (by norm_num),
    ZMod.natCast_self, zero_sub]

theorem chi{chi}_integral_nonsquare_zmod :
    ¬ IsSquare (bigResidueHom chi{chi}_integral) := by
  rw [chi{chi}_integral_bigResidue]
  exact big_nonsquare_of_euler {target} (by decide) chi{chi}_big_euler

theorem chi{chi}_integral_nonsquare_residue :
    ¬ IsSquare (algebraMap (𝓞 K28Cubic.K) (New.ResField BigPrimeKummer.w)
      chi{chi}_integral) := by
  intro hs
  apply chi{chi}_integral_nonsquare_zmod
  rw [bigResidueHom_apply]
  exact hs.map bigResidueEquiv.symm.toMonoidHom

theorem chi{chi}_integral_notMem_big : chi{chi}_integral ∉ BigPrimeKummer.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  apply chi{chi}_integral_nonsquare_residue
  rw [hz]
  exact ⟨0, by simp⟩

theorem chi{chi}_valuation_big :
    BigPrimeKummer.w.valuation K28Cubic.K (chi{chi}_integral : K28Cubic.K) = 1 :=
  New.v_algebraMap_eq_one chi{chi}_integral_notMem_big

theorem chi{chi}_not_isSquare_completion :
    ¬ IsSquare (algebraMap K28Cubic.K (New.LocField BigPrimeKummer.w)
      (chi{chi}_integral : K28Cubic.K)) :=
  not_isSquare_algebraMap_of_not_isSquare_residue BigPrimeKummer.w
    chi{chi}_integral chi{chi}_integral_nonsquare_residue

theorem hilbertSymbol_chi{chi}Unit_big_ne_one :
    New.hilbertSymbol BigPrimeKummer.w chi{chi}Unit (New.uniformizer BigPrimeKummer.w) ≠ 1 := by
  apply hilbertSymbol_uniformizer_ne_one_of_not_isSquare_residue
    BigPrimeKummer.w chi{chi}Unit chi{chi}_integral chi{chi}Unit_value two_notMem_big
  · rw [chi{chi}Unit_value, New.v_algebraMap_eq_intValuation, chi{chi}_valuation_big]
    simp
  · exact chi{chi}_integral_nonsquare_residue

'''

for chi in (110, 101):
    s += f'''/-- Actual ordinary character evaluation at Big, parameterized only by the already
explicit global finite-place certificates required by the generic Kummer character. -/
theorem ordinaryCharacter_chi{chi}_big_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi{chi}Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi{chi}Unit.val)) :
    ordinaryCharacter chi{chi}Unit chi{chi}Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq BigPrimeKummer.w.classGroupMk =
        Multiplicative.ofAdd 1 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
    (x := chi{chi}_integral)
  · exact chi{chi}Unit_value
  · exact two_notMem_big
  · rw [chi{chi}Unit_value, New.v_algebraMap_eq_intValuation, chi{chi}_valuation_big]
    simp
  · exact chi{chi}_integral_nonsquare_residue

/-- The genuine generic Kummer functional on the actual large-ramified class. -/
theorem kummerFunctional_chi{chi}_big_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi{chi}Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi{chi}Unit.val)) :
    kummerFunctional chi{chi}Unit chi{chi}Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq (largeRamifiedClass 0) = 1 := by
  rw [kummerFunctional_largeRamifiedClass]
  change Multiplicative.toAdd
    ((factorCharacter chi{chi}Unit chi{chi}Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq)
        (ofK28 BigPrimeKummer.w).classGroupMk) = 1
  rw [factorCharacter_apply_ofK28]
  rw [ordinaryCharacter_chi{chi}_big_eq_one]
  rfl

'''

s += '''#print axioms chi110_data_bigResidue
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
'''
out.write_text(s, encoding="utf-8")
print(f"wrote {out} ({len(s)} bytes)")
