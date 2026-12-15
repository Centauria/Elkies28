import K28QuadraticSupport
import K28ClassTwoTorsionBridge
import K28Audit.AxiomCheck

/-!
# The ideal-class correction of an everywhere-even Kummer radicand

A radicand whose valuation is even at every finite place has a genuine square
root divisor at the level of fractional ideals.  Its class is two-torsion.  The
proof makes no assertion that this ideal is principal.
-/

open New NumberField IsDedekindDomain UniqueFactorizationMonoid IntermediateField
open scoped nonZeroDivisors

namespace Elkies28.K28QuadraticIdealCorrection

noncomputable section

open Elkies28.K28UniversalPrincipalRelations

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]

/-- A choice of integer half for each exponent. -/
noncomputable def halfExponents (e : HeightOneSpectrum R →₀ ℤ) :
    HeightOneSpectrum R →₀ ℤ :=
  e.mapRange (fun n : ℤ => n / 2) (by norm_num)

@[simp] theorem halfExponents_apply (e : HeightOneSpectrum R →₀ ℤ)
    (v : HeightOneSpectrum R) : halfExponents e v = e v / 2 := by
  simp [halfExponents]

/-- Everywhere-even principal exponents have a genuine fractional-ideal
half.  This construction does not assert that the half is principal. -/
theorem exists_fractionalIdeal_sq_of_even_principalExponents
    (a : Kˣ)
    (ha : ∀ v : HeightOneSpectrum R, Even (principalExponents (K := K) a v)) :
    ∃ J : (FractionalIdeal R⁰ K)ˣ,
      toPrincipalIdeal R K a = J ^ 2 := by
  classical
  let e : HeightOneSpectrum R →₀ ℤ := principalExponents (K := K) a
  let J : (FractionalIdeal R⁰ K)ˣ :=
    (FractionalIdeal.factorization (R := R) (K := K)).symm
      (Multiplicative.ofAdd (halfExponents e))
  have hJ : (FractionalIdeal.factorization (R := R) (K := K)) J =
      Multiplicative.ofAdd (halfExponents e) := by
    simpa only [J] using
      (FractionalIdeal.factorization (R := R) (K := K)).apply_symm_apply
        (Multiplicative.ofAdd (halfExponents e))
  refine ⟨J, ?_⟩
  apply (FractionalIdeal.factorization (R := R) (K := K)).injective
  change Multiplicative.ofAdd e =
    (FractionalIdeal.factorization (R := R) (K := K)) (J ^ 2)
  rw [map_pow, hJ, ← ofAdd_nsmul]
  change e = 2 • halfExponents e
  ext v
  have hv : Even (e v) := ha v
  obtain ⟨n, hn⟩ := hv
  simp only [halfExponents_apply, Finsupp.smul_apply, nsmul_eq_mul]
  omega

/-- Valuation parity at one finite place is precisely evenness of the
signed exponent of the principal fractional ideal. -/
theorem even_principalExponents_of_even_valuation
    {K : Type*} [Field K] [NumberField K]
    (a : Kˣ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : Even ((v.valuation K (a : K)).log)) :
    Even (principalExponents (K := K) a v) := by
  rw [principalExponents_apply]
  rw [SUnitGroup.valuation_eq_exp_neg_count (K := K) a v,
    WithZero.log_exp] at hv
  simpa only [neg_neg] using hv.neg

/-- An ordinary class-character radicand has an explicit two-torsion ideal
correction.  Principality of this correction is deliberately not assumed. -/
theorem exists_twoTorsion_correction_of_classCharacter
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : K28Backward.classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (K28Backward.classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤) :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K) = (J : FractionalIdeal (𝓞 K)⁰ K) ^ 2 ∧
      (ClassGroup.mk K J) ^ 2 = 1 := by
  obtain ⟨J, hJ⟩ := exists_fractionalIdeal_sq_of_even_principalExponents a
    (fun v => even_principalExponents_of_even_valuation a
      (K28Backward.even_valuation_of_classCharacter_all_places hκ2 hα hαtop v))
  refine ⟨J, (toPrincipalIdeal_eq_iff).mp hJ, ?_⟩
  rw [← map_pow, ← hJ, ClassGroup.mk_toPrincipalIdeal]

assert_axioms_only exists_fractionalIdeal_sq_of_even_principalExponents
assert_axioms_only even_principalExponents_of_even_valuation
assert_axioms_only exists_twoTorsion_correction_of_classCharacter
#print sig exists_twoTorsion_correction_of_classCharacter

end
end Elkies28.K28QuadraticIdealCorrection
