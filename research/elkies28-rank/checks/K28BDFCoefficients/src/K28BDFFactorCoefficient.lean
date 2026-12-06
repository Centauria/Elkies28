import K28BDFPrimeCoefficient

/-!
# Polynomial-factor form of BDF inertia coefficients

Kummer--Dedekind reindexes the actual finite-place coefficient as a filtered
sum of degrees of monic factors modulo `p`.  This file does not compute any
particular factor list or assert a finite BDF threshold.
-/

open scoped NumberField BigOperators
open IsDedekindDomain Polynomial

namespace Elkies28.K28BDFFactorCoefficient

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime]

/-- The prime-over-`p` package attached to a genuine finite place containing `p`. -/
def overOfMem (v : New.FinPlace K) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
  let pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hpZ_max : pZ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.2 (by simpa using (Fact.out : p.Prime))).irreducible
  have hle : pZ ≤ v.asIdeal.under ℤ :=
    (Ideal.span_singleton_le_iff_mem _).2 (by simpa using hv)
  have hunder : pZ = v.asIdeal.under ℤ :=
    hpZ_max.eq_of_le (Ideal.IsPrime.comap _).ne_top hle
  exact ⟨v.asIdeal, v.isPrime, ⟨hunder⟩⟩

/-- The normalized factor corresponding to a finite place under Kummer--Dedekind. -/
noncomputable def factorOfMem (θ : 𝓞 K)
    (hpExp : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (v : New.FinPlace K) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    NumberField.RingOfIntegers.monicFactorsMod θ p :=
  NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpExp (overOfMem v hv)

lemma factorOfMem_mem (θ : 𝓞 K)
    (hpExp : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (v : New.FinPlace K) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    (factorOfMem θ hpExp v hv : (ZMod p)[X]) ∈
      NumberField.RingOfIntegers.monicFactorsMod θ p :=
  (factorOfMem θ hpExp v hv).2

lemma factorOfMem_inertiaDeg (θ : 𝓞 K)
    (hpExp : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (v : New.FinPlace K) (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    v.asIdeal.inertiaDeg ℤ = (factorOfMem θ hpExp v hv : (ZMod p)[X]).natDegree := by
  exact NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply
    hpExp (overOfMem v hv)

lemma factorOfMem_injective (θ : 𝓞 K)
    (hpExp : ¬p ∣ NumberField.RingOfIntegers.exponent θ) :
    Function.Injective (fun (w : {v : New.FinPlace K // (p : 𝓞 K) ∈ v.asIdeal}) ↦
      factorOfMem θ hpExp w.1 w.2) := by
  intro v w h
  apply Subtype.ext
  have h' := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpExp).injective h
  exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h')

lemma factorOfMem_surjective (θ : 𝓞 K)
    (hpExp : ¬p ∣ NumberField.RingOfIntegers.exponent θ)
    (Q : NumberField.RingOfIntegers.monicFactorsMod θ p) :
    ∃ v : {v : New.FinPlace K // (p : 𝓞 K) ∈ v.asIdeal},
      factorOfMem θ hpExp v.1 v.2 = Q := by
  let P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
    (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpExp).symm Q
  have hpZ_ne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [NeZero.ne p]
  let v : New.FinPlace K :=
    ⟨P.1, P.2.1, Ideal.ne_bot_of_mem_primesOver hpZ_ne P.2⟩
  have hp_mem : (p : ℤ) ∈ P.1.under ℤ := by
    rw [← P.2.2.over]
    exact Ideal.subset_span rfl
  have hv : (p : 𝓞 K) ∈ v.asIdeal := by simpa using hp_mem
  refine ⟨⟨v, hv⟩, ?_⟩
  have hP : P = overOfMem v hv := by apply Subtype.ext; rfl
  rw [factorOfMem, ← hP]
  exact (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hpExp).apply_symm_apply Q

/-- The same coefficient as in `K28BDFPrimeCoefficient`, computed directly
from normalized polynomial factors. -/
def polynomialCoefficient (θ : 𝓞 K) (e : ℕ) : ℕ :=
  ∑ Q ∈ (NumberField.RingOfIntegers.monicFactorsMod θ p).filter
    (fun Q ↦ Q.natDegree ∣ e), Q.natDegree

theorem coefficient_eq_polynomialCoefficient (θ : 𝓞 K)
    (hpExp : ¬p ∣ NumberField.RingOfIntegers.exponent θ) (e : ℕ) :
    Elkies28.K28BDFPrimeCoefficient.coefficient K p e =
      polynomialCoefficient (p := p) θ e := by
  unfold K28BDFPrimeCoefficient.coefficient polynomialCoefficient
  refine Finset.sum_bij (fun v hv ↦
    (factorOfMem θ hpExp v ((New.mem_finPlacesAbove_iff (Fact.out : p.Prime)).mp
      (Finset.mem_of_mem_filter v hv)) : (ZMod p)[X])) ?_ ?_ ?_ ?_
  · intro v hv
    have hv' := (Finset.mem_of_mem_filter v hv)
    rw [New.mem_finPlacesAbove_iff (Fact.out : p.Prime)] at hv'
    apply Finset.mem_filter.mpr
    refine ⟨factorOfMem_mem θ hpExp v hv', ?_⟩
    rw [← factorOfMem_inertiaDeg θ hpExp v hv']
    exact (Finset.mem_filter.mp hv).2
  · intro v hv w hw heq
    have hv' := (Finset.mem_of_mem_filter v hv)
    have hw' := (Finset.mem_of_mem_filter w hw)
    rw [New.mem_finPlacesAbove_iff (Fact.out : p.Prime)] at hv' hw'
    have hfac : factorOfMem θ hpExp v hv' = factorOfMem θ hpExp w hw' :=
      Subtype.ext heq
    have hsub : (⟨v, hv'⟩ : {v : New.FinPlace K // (p : 𝓞 K) ∈ v.asIdeal}) =
        ⟨w, hw'⟩ := (factorOfMem_injective θ hpExp) hfac
    exact congrArg Subtype.val hsub
  · intro Q hQ
    obtain ⟨Qmem, Qdvd⟩ := Finset.mem_filter.mp hQ
    let Q' : NumberField.RingOfIntegers.monicFactorsMod θ p := ⟨Q, Qmem⟩
    obtain ⟨v, hv⟩ := factorOfMem_surjective θ hpExp Q'
    have hv' := v.2
    refine ⟨v.1, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨(New.mem_finPlacesAbove_iff (Fact.out : p.Prime)).mpr hv', ?_⟩
      rw [factorOfMem_inertiaDeg θ hpExp v.1 hv', hv]
      exact Qdvd
    · exact congrArg Subtype.val hv
  · intro v hv
    exact factorOfMem_inertiaDeg θ hpExp v _

#print sig coefficient_eq_polynomialCoefficient
#print axioms factorOfMem_injective
#print axioms factorOfMem_surjective
#print axioms coefficient_eq_polynomialCoefficient

end
end Elkies28.K28BDFFactorCoefficient
