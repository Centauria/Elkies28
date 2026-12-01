import New.Congruences.BrumerStark.SelmerAction
import Mathlib.Algebra.Ring.Action.End

/-!
# The minimal smooth-unit transport for a quotient by an automorphism

No integrality hypothesis is imposed. The only stability premise is the one used in the
valuation calculation: the inverse automorphism sends the given finite prime of `T` back into
`T`. In particular, no stability assertion at primes outside `T` is made.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H]

/-- If `σ⁻¹` preserves `T`, then `z / σz` is a smooth unit whenever `z` is one.
The hypothesis concerns only `σ⁻¹`; it does not assert that an arbitrary field automorphism
preserves every smoothing set. -/
lemma div_unitAct_mem_smoothUnits_of_stable
    {T : Set (HeightOneSpectrum (𝓞 H))} (σ : RingAut H)
    (hT : ∀ w ∈ T, primeAct σ⁻¹ w ∈ T)
    {z : Hˣ} (hz : z ∈ smoothUnits H T) :
    z / unitAct σ z ∈ smoothUnits H T := by
  have hσz : unitAct σ z ∈ smoothUnits H T := by
    intro w hw
    have he : ((unitAct σ z : Hˣ) : H) - 1 = σ • ((z : H) - 1) := by
      rw [coe_unitAct, smul_sub, smul_one]
    have hv := valuation_primeAct σ (primeAct σ⁻¹ w) ((z : H) - 1)
    rw [primeAct_apply_inv] at hv
    rw [he, hv]
    exact hz _ (hT w hw)
  exact (smoothUnits H T).div_mem hz hσz

/-- The literal local congruence for `z / σz`, using the genuine nonarchimedean valuation. -/
lemma valuation_div_aut_sub_one_lt_one
    {T : Set (HeightOneSpectrum (𝓞 H))} (σ : RingAut H)
    (hT : ∀ w ∈ T, primeAct σ⁻¹ w ∈ T)
    {z : Hˣ} (hz : z ∈ smoothUnits H T)
    (w : HeightOneSpectrum (𝓞 H)) (hw : w ∈ T) :
    w.valuation H ((z : H) / σ (z : H) - 1) < 1 := by
  have h := div_unitAct_mem_smoothUnits_of_stable σ hT hz w hw
  simpa only [Units.val_div_eq_div_val, coe_unitAct, RingAut.smul_def] using h

/-- The analogous congruence written with the nonzero unit `z / σz` itself. -/
lemma valuation_div_unitAct_sub_one_lt_one
    {T : Set (HeightOneSpectrum (𝓞 H))} (σ : RingAut H)
    (hT : ∀ w ∈ T, primeAct σ⁻¹ w ∈ T)
    {z : Hˣ} (hz : z ∈ smoothUnits H T)
    (w : HeightOneSpectrum (𝓞 H)) (hw : w ∈ T) :
    w.valuation H (((z / unitAct σ z : Hˣ) : H) - 1) < 1 :=
  div_unitAct_mem_smoothUnits_of_stable σ hT hz w hw

end New.BrumerStark

#print axioms New.BrumerStark.div_unitAct_mem_smoothUnits_of_stable
#print axioms New.BrumerStark.valuation_div_aut_sub_one_lt_one
#print axioms New.BrumerStark.valuation_div_unitAct_sub_one_lt_one
