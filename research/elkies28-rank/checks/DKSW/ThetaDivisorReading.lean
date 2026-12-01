import New.Congruences.FirstOrder.RibetLayerMinus
import New.Congruences.BrumerStark.DivisorAction
import ActionIdentity

/-!
# Forward divisor-to-character comparison on the genuine dyadic layer

Equation (11) is consumed as an equality of the source `divMap` with the
explicit `word(θ)` divisor of a prime. On a free Galois orbit this gives the
inverse-Frobenius character sum. No unit-existence theorem, analytic L-value,
or character identity is assumed. The remaining analytic identification with
`layerEulerReading` is deliberately outside this file.
-/

noncomputable section
open scoped Classical BigOperators Pointwise MonoidAlgebra
open IsDedekindDomain NumberField WithZero
open New New.BrumerStark New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate

namespace DKSW.ThetaDivisor

/-- The source order is exactly the normalized order used by the DKSW unit
statement. -/
theorem ordAt_eq_neg_log_valuation {H : Type*} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) (x : Hˣ) :
    New.BrumerStark.ordAt H w (Additive.ofMul x) =
      -(w.valuation H (x : H)).log := by
  have hval : w.valuation H (x : H) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero x)) := by
    rw [← w.valuationOfNeZero_eq x]
    exact congrArg WithZero.coe (ofAdd_toAdd (w.valuationOfNeZero x)).symm
  change -Multiplicative.toAdd (w.valuationOfNeZero x) = _
  rw [hval, WithZero.log_exp]

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "G" => RibetLayerGroup 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup

omit [IsCMField E] in
/-- `primeAct` agrees with the native Galois action on finite places. -/
lemma primeAct_eq_native (g : G) (w : FinPlace H) :
    New.BrumerStark.primeAct g w = g • w :=
  DKSW.LayerAction.primeAct_algEquiv_eq_smul (fun _ _ ↦ rfl) g w

/-- The literal integral group-ring word whose coefficients are indexed by
inverse signed cyclotomic labels. -/
noncomputable def layerWord (θ : labels → ℤ) : ℤ[G] :=
  ∑ s : G, θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) •
    MonoidAlgebra.of ℤ G s

/-- This is the source `inverseClassTheta`, with its original representatives
eliminated by `inverseClassTheta_eq_sum_galois`. -/
theorem layerWord_eq_inverseClassTheta (θ : labels → ℤ) :
    layerWord (E := E) b θ = inverseClassTheta (E := E) b θ :=
  (inverseClassTheta_eq_sum_galois (E := E) b θ).symm

/-- Evaluation of `layerWord θ` on the divisor `P`. This explicit finite sum
uses the source divisor action; it is not an uninterpreted coefficient list. -/
noncomputable def orbitWordDivisor (θ : labels → ℤ) (P : FinPlace H) :
    FinPlace H →₀ ℤ :=
  ∑ s : G, θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) •
    New.BrumerStark.divAct s (Finsupp.single P (1 : ℤ))

lemma divAct_apply_native (g : G) (d : FinPlace H →₀ ℤ) (w : FinPlace H) :
    New.BrumerStark.divAct g d w = d (g⁻¹ • w) := by
  have hw : w = New.BrumerStark.primeAct g (New.BrumerStark.primeAct g⁻¹ w) :=
    (New.BrumerStark.primeAct_apply_inv g w).symm
  calc
    New.BrumerStark.divAct g d w =
        New.BrumerStark.divAct g d
          (New.BrumerStark.primeAct g (New.BrumerStark.primeAct g⁻¹ w)) :=
      congrArg (New.BrumerStark.divAct g d) hw
    _ = d (New.BrumerStark.primeAct g⁻¹ w) :=
      New.BrumerStark.divAct_apply g d (New.BrumerStark.primeAct g⁻¹ w)
    _ = d (g⁻¹ • w) := by rw [primeAct_eq_native]

/-- On a free prime orbit, the coefficient at `s • P` is exactly the
coefficient of `s` in `inverseClassTheta θ`. -/
theorem orbitWordDivisor_apply_of_free
    (θ : labels → ℤ) (P : FinPlace H)
    (hsplit : ∀ g : G, g • P = P → g = 1) (s : G) :
    orbitWordDivisor (E := E) b θ P (s • P) =
      θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) := by
  classical
  unfold orbitWordDivisor
  change (Finsupp.applyAddHom (s • P)) (∑ s : G,
    θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) •
      New.BrumerStark.divAct s (Finsupp.single P (1 : ℤ))) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, map_zsmul]
  refine (Finset.sum_eq_single (M := ℤ) s ?_ (by simp)).trans ?_
  · intro t _ hts
    rw [divAct_apply_native]
    have hne : t⁻¹ • (s • P) ≠ P := by
      rw [← mul_smul]
      intro hfix
      exact hts (inv_mul_eq_one.mp (hsplit (t⁻¹ * s) hfix))
    simp [hne]
  · rw [divAct_apply_native]
    simp

/-- An honest equation-(11) principal-divisor relation gives the original
integer coefficient at every point of the selected inverse orbit. -/
theorem valuation_orbitWordDivisor_of_free
    {T : Set (FinPlace H)} (θ : labels → ℤ) (P : FinPlace H)
    (hsplit : ∀ g : G, g • P = P → g = 1)
    (u : New.BrumerStark.smoothUnits H T)
    (h11 : New.BrumerStark.divMap H T (Additive.ofMul u) =
      orbitWordDivisor (E := E) b θ P) (s : G) :
    -(((s • P).valuation H ((u : Hˣ) : H)).log) =
      θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) := by
  rw [← ordAt_eq_neg_log_valuation]
  change New.BrumerStark.divMap H T (Additive.ofMul u) (s • P) = _
  rw [h11]
  exact orbitWordDivisor_apply_of_free (E := E) b θ P hsplit s

/-- Forward comparison: equation (11) on `word(θ) • P` implies the genuine
inverse-orbit character sum, term by term. -/
theorem sum_character_mul_neg_log_valuation_eq_word
    {T : Set (FinPlace H)} (θ : labels → ℤ) (P : FinPlace H)
    (hsplit : ∀ g : G, g • P = P → g = 1)
    (u : New.BrumerStark.smoothUnits H T)
    (h11 : New.BrumerStark.divMap H T (Additive.ofMul u) =
      orbitWordDivisor (E := E) b θ P) (χ : G →* ℂˣ) :
    (∑ s : G, (χ s : ℂ) *
      (-(((s • P).valuation H ((u : Hˣ) : H)).log : ℤ) : ℂ)) =
      ∑ s : G, (χ s : ℂ) *
        (θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) : ℂ) := by
  apply Finset.sum_congr rfl
  intro s _
  have hv := valuation_orbitWordDivisor_of_free (E := E) b θ P hsplit u h11 s
  have hc := congrArg (fun n : ℤ ↦ (χ s : ℂ) * (n : ℂ)) hv
  simpa only [Int.cast_neg] using hc

/-- The trivial-character coefficient sum vanishes for a `c`-even dyadic word.
This is the combinatorial content of the depleted trivial-character value. -/
theorem sum_coefficients_eq_zero_of_c_even
    (θ : labels → ℤ)
    (heven : ∀ s : G,
      θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) +
        θ ((layerLabelEquiv (ℓ := 2) (E := E) b
          (s * layerConjugation 2 E b)).val) = 0) :
    (∑ s : G, (θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)) = 0 := by
  let c : G := layerConjugation 2 E b
  let S : ℂ := ∑ s : G, (θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ)
  have hshift :
      (∑ s : G, (θ ((layerLabelEquiv (ℓ := 2) (E := E) b (s * c)).val) : ℂ)) = S := by
    refine Fintype.sum_equiv (Equiv.mulRight c) _ _ fun s ↦ rfl
  have hSS : S + S = 0 := by
    calc
      S + S = S + ∑ s : G,
          (θ ((layerLabelEquiv (ℓ := 2) (E := E) b (s * c)).val) : ℂ) :=
        congrArg (S + ·) hshift.symm
      _ = ∑ s : G,
          ((θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) : ℂ) +
            (θ ((layerLabelEquiv (ℓ := 2) (E := E) b (s * c)).val) : ℂ)) :=
        Finset.sum_add_distrib.symm
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        exact_mod_cast heven s
  have htwo : (2 : ℂ) * S = 0 := by linear_combination hSS
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- The same vanishing for the inverse-label coefficients occurring in the
actual word divisor. -/
theorem sum_inverseLabel_coefficients_eq_zero_of_c_even
    (θ : labels → ℤ)
    (heven : ∀ s : G,
      θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) +
        θ ((layerLabelEquiv (ℓ := 2) (E := E) b
          (s * layerConjugation 2 E b)).val) = 0) :
    (∑ s : G, (θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) : ℂ)) = 0 := by
  have hzero := sum_coefficients_eq_zero_of_c_even (E := E) b θ heven
  rw [← Equiv.sum_comp (Equiv.inv G)] at hzero
  simpa using hzero

/-- Consequently the genuine unit-side character reading is already zero at
the trivial character, before the analytic Euler factor is invoked. -/
theorem trivial_character_valuation_sum_eq_zero_of_c_even
    {T : Set (FinPlace H)} (θ : labels → ℤ) (P : FinPlace H)
    (hsplit : ∀ g : G, g • P = P → g = 1)
    (u : New.BrumerStark.smoothUnits H T)
    (h11 : New.BrumerStark.divMap H T (Additive.ofMul u) =
      orbitWordDivisor (E := E) b θ P)
    (heven : ∀ s : G,
      θ ((layerLabelEquiv (ℓ := 2) (E := E) b s).val) +
        θ ((layerLabelEquiv (ℓ := 2) (E := E) b
          (s * layerConjugation 2 E b)).val) = 0) :
    (∑ s : G, ((-(((s • P).valuation H ((u : Hˣ) : H)).log : ℤ)) : ℂ)) = 0 := by
  have hmain := sum_character_mul_neg_log_valuation_eq_word (E := E) b θ P hsplit u h11
    (1 : G →* ℂˣ)
  have hzero := sum_inverseLabel_coefficients_eq_zero_of_c_even (E := E) b θ heven
  rw [show (∑ s : G, ((-(((s • P).valuation H ((u : Hˣ) : H)).log : ℤ)) : ℂ)) =
      ∑ s : G, (θ (((layerLabelEquiv (ℓ := 2) (E := E) b s).val)⁻¹) : ℂ) by
    simpa using hmain]
  exact hzero

#print axioms DKSW.ThetaDivisor.ordAt_eq_neg_log_valuation
#print axioms DKSW.ThetaDivisor.primeAct_eq_native
#print axioms DKSW.ThetaDivisor.layerWord_eq_inverseClassTheta
#print axioms DKSW.ThetaDivisor.divAct_apply_native
#print axioms DKSW.ThetaDivisor.orbitWordDivisor_apply_of_free
#print axioms DKSW.ThetaDivisor.valuation_orbitWordDivisor_of_free
#print axioms DKSW.ThetaDivisor.sum_character_mul_neg_log_valuation_eq_word
#print axioms DKSW.ThetaDivisor.sum_coefficients_eq_zero_of_c_even
#print axioms DKSW.ThetaDivisor.sum_inverseLabel_coefficients_eq_zero_of_c_even
#print axioms DKSW.ThetaDivisor.trivial_character_valuation_sum_eq_zero_of_c_even

end DKSW.ThetaDivisor
