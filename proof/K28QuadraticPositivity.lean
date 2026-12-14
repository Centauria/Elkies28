import K28QuadraticRepresentation
import K28QuadraticInfinity
import K28Audit.AxiomCheck

open scoped NumberField Classical
open New NumberField NumberField.ComplexEmbedding IsDedekindDomain QuotientGroup IntermediateField

noncomputable section

namespace K28Backward

/-- A quadratic Kummer character vanishing on all complex conjugations has a
 totally positive radicand, including when the character is trivial. -/
theorem isTotallyPositive_of_forall_complexConj_eq_zero
    {K : Type} [Field K] [EmbeddedNumberField K] {a : Kˣ}
    (hconj : ∀ (c : Gal(New.Ω/K)), New.IsComplexConj c →
      (New.quadQZChar a : Gal(New.Ω/K) → New.QZ) c = 0) :
    New.IsTotallyPositive a.val := by
  classical
  intro φ
  let j : New.Ω →+* ℂ := lift New.Ω (Complex.ofRealHom.comp φ)
  have hj_alg : j.comp (algebraMap K New.Ω) = Complex.ofRealHom.comp φ :=
    lift_comp_algebraMap New.Ω (Complex.ofRealHom.comp φ)
  have h_agree : j.comp (algebraMap K New.Ω) =
      (star j).comp (algebraMap K New.Ω) := by
    ext x
    have hx : j (algebraMap K New.Ω x) = (φ x : ℂ) := RingHom.congr_fun hj_alg x
    change j (algebraMap K New.Ω x) = star (j (algebraMap K New.Ω x))
    rw [hx]
    simp
  obtain ⟨c, hc⟩ := New.exists_apply_smul_eq_of_comp_algebraMap_eq
    Gal(New.Ω/K) (K := K) j (star j) h_agree
  have hc0 : (New.quadQZChar a : Gal(New.Ω/K) → New.QZ) c = 0 :=
    hconj c ⟨j, hc⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K New.Ω a.val) zero_lt_two
  have hfix : c • s = s := by
    by_contra hne
    have hquad := New.quadQZChar_apply_of_sq_eq hs c
    rw [hc0, if_neg hne] at hquad
    have hzero : New.QZ.ofZMod 2 (1 : ZMod 2) = 0 := hquad.symm
    exact one_ne_zero (New.QZ.ofZMod_injective (n := 2)
      (hzero.trans (map_zero _).symm))
  have hstar : star (j s) = j s := (hc s).symm.trans (congrArg j hfix)
  have him : (j s).im = 0 := Complex.conj_eq_iff_im.1 hstar
  have hsq : j s ^ 2 = (φ a.val : ℂ) := by
    rw [← map_pow, hs]
    exact RingHom.congr_fun hj_alg a.val
  have hre : (j s).re ^ 2 = φ a.val := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re, him] using h
  have hne : φ a.val ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors φ φ.injective
    (mem_nonZeroDivisors_of_ne_zero a.ne_zero)
  exact lt_of_le_of_ne (hre ▸ sq_nonneg _) hne.symm

/-- Every Kummer radical produced by an ordinary quadratic ideal-class
 character is totally positive.  No nontriviality or positivity premise is needed. -/
theorem isTotallyPositive_of_classCharacter
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤) :
    New.IsTotallyPositive a.val := by
  apply isTotallyPositive_of_forall_complexConj_eq_zero (a := a)
  intro c hc
  rw [← galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop]
  exact galoisQZOfClassCharacter_complexConj κ hc

#print sig K28Backward.isTotallyPositive_of_forall_complexConj_eq_zero
#print sig K28Backward.isTotallyPositive_of_classCharacter
assert_axioms_only K28Backward.isTotallyPositive_of_forall_complexConj_eq_zero
assert_axioms_only K28Backward.isTotallyPositive_of_classCharacter

end K28Backward
