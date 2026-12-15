import K28CompactRoot
import K28GlobalPrime
import K28RootDatum
import K28RawPrimeLookupFinal
import K28Audit.AxiomCheck

/-!
# From prime norm to a retained translated root

The main bridge uses the genuine Kummer--Dedekind equivalence.  Prime absolute
norm identifies the rational fibre and forces residue degree one; the equivalent
normalized factor is therefore linear.  No external root audit is used here.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.RouteE

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum
open Elkies28.K28CompactRoot Elkies28.K28OrdinaryPresentation

/-- Lightweight form of the class of a genuine maximal-order prime. -/
abbrev ordinaryClassOfPrime (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    Additive (ClassGroup (𝓞 K28Cubic.K)) := Additive.ofMul v.classGroupMk

/-- Name used by the generated certificate interface. -/
abbrev hEval_Raw (p : ℕ) (t : ZMod p) : ZMod p := K28RawSegment.hEval p t

/-- A genuine height-one prime of prime absolute norm is the
Kummer--Dedekind prime attached to a translated root modulo that prime. -/
theorem exists_primeOfRoot_of_absNorm_prime
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) [Fact p.Prime]
    (hexp : ¬ p ∣ RingOfIntegers.exponent theta)
    (habs : v.asIdeal.absNorm = p) :
    ∃ t : ZMod p, ∃ ht : hEval_Raw p t = 0,
      v.asIdeal = (primeOfRoot p t hexp ht).asIdeal := by
  let q : ℕ := (v.asIdeal.under ℤ).absNorm
  have hq : q.Prime := Nat.absNorm_under_prime v.asIdeal
  have hqp : q = p := by
    apply ((Nat.dvd_prime (Fact.out : p.Prime)).mp ?_).resolve_left hq.ne_one
    rw [← habs]
    exact Int.absNorm_under_dvd_absNorm v.asIdeal
  letI : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    ⟨by
      simpa only [hqp] using
        (Ideal.over_def v.asIdeal (Ideal.span {(q : ℤ)}))⟩
  have hf : v.asIdeal.inertiaDeg ℤ = 1 := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    change p ^ v.asIdeal.inertiaDeg ℤ = p ^ 1
    rw [Ideal.pow_inertiaDeg p v.asIdeal, habs, pow_one]
  let P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.asIdeal, v.isPrime, inferInstance⟩
  let E : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) ≃
      RingOfIntegers.monicFactorsMod theta p :=
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp
  let Q := E P
  have hdeg : (Q : (ZMod p)[X]).natDegree = 1 := by
    have hi := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hexp P
    change v.asIdeal.inertiaDeg ℤ = (Q : (ZMod p)[X]).natDegree at hi
    exact hi.symm.trans hf
  have hQmem := Q.property
  rw [RingOfIntegers.mem_monicFactorsMod_iff] at hQmem
  let t : ZMod p := -((Q : (ZMod p)[X]).coeff 0)
  have hQt : (Q : (ZMod p)[X]) = X - C t := by
    rw [hQmem.2.1.eq_X_add_C hdeg]
    simp [t, sub_eq_add_neg]
  have hroot : (K28Cubic.h.map (Int.castRingHom (ZMod p))).IsRoot t := by
    rw [← K28PrimeThree.minpoly_theta]
    apply Polynomial.dvd_iff_isRoot.mp
    rw [← hQt]
    exact hQmem.2.2
  have ht : hEval_Raw p t = 0 := by
    simpa [hEval_Raw, K28RawSegment.hEval, Polynomial.IsRoot, K28Cubic.h,
      eval_add, eval_mul, eval_pow, eval_X, eval_C, Polynomial.eval_map,
      eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] using hroot
  have hfactor :
      (⟨X - C t, linear_mem_monicFactorsMod p t ht⟩ :
        RingOfIntegers.monicFactorsMod theta p) = E P := by
    apply Subtype.ext
    exact hQt.symm
  refine ⟨t, ht, ?_⟩
  have hprime : primeOfRoot p t hexp ht = v := by
    apply HeightOneSpectrum.ext
    change ((E.symm ⟨X - C t, linear_mem_monicFactorsMod p t ht⟩ :
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) : Ideal (𝓞 K28Cubic.K)) =
        v.asIdeal
    rw [hfactor, Equiv.symm_apply_apply]
  exact congrArg HeightOneSpectrum.asIdeal hprime.symm

/-- The compact root constructor and the checked-in Datum constructor define
exactly the same genuine prime, independently of proof terms for their fields. -/
theorem primeOfRoot_eq_datum (d : Datum) (t : ZMod d.rationalPrime)
    (htd : (d.translatedRoot : ZMod d.rationalPrime) = t)
    (ht : hEval_Raw d.rationalPrime t = 0) :
    letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
    primeOfRoot d.rationalPrime t d.exponent ht = d.primeIdeal := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  subst t
  apply HeightOneSpectrum.ext
  change ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent).symm
    ⟨X - C (d.translatedRoot : ZMod d.rationalPrime),
      linear_mem_monicFactorsMod _ _ ht⟩).1 =
    ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent).symm
    ⟨(linearLift d.translatedRoot).map (Int.castRingHom (ZMod d.rationalPrime)),
      linearLift_mem _ _ d.root⟩).1
  have heq :
      (⟨X - C (d.translatedRoot : ZMod d.rationalPrime),
        linear_mem_monicFactorsMod _ _ ht⟩ :
        RingOfIntegers.monicFactorsMod theta d.rationalPrime) =
      (⟨(linearLift d.translatedRoot).map (Int.castRingHom (ZMod d.rationalPrime)),
        linearLift_mem _ _ d.root⟩ :
        RingOfIntegers.monicFactorsMod theta d.rationalPrime) := by
    apply Subtype.ext
    exact (linearLift_map d.rationalPrime d.translatedRoot).symm
  rw [heq]

/-- Identify a retained ordinary class with the class of any root constructor
whose Datum is present at the corresponding real raw coordinate. -/
theorem ordinaryClass_eq_primeOfRoot_of_datum
    (d : Datum) (hc : K28Column.ofDatum d ∈ rawData)
    (i : Fin 92945) (hi : d.rawColumn = i.val)
    (j : Fin 92638) (hj : FullData.keep j = i)
    (t : ZMod d.rationalPrime)
    (htd : (d.translatedRoot : ZMod d.rationalPrime) = t)
    (ht : hEval_Raw d.rationalPrime t = 0) :
    letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
    ordinaryClass j = ordinaryClassOfPrime
      (primeOfRoot d.rationalPrime t d.exponent ht) := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  change Additive.ofMul (rawPrime (FullData.keep j)).classGroupMk =
    Additive.ofMul (primeOfRoot d.rationalPrime t d.exponent ht).classGroupMk
  rw [hj]
  rw [K28RawPrimeLookup.rawPrime_of_mem hc i hi]
  rw [primeOfRoot_eq_datum d t htd ht]
  rfl

#print sig exists_primeOfRoot_of_absNorm_prime
#print sig primeOfRoot_eq_datum
#print sig ordinaryClass_eq_primeOfRoot_of_datum
assert_axioms_only exists_primeOfRoot_of_absNorm_prime
assert_axioms_only primeOfRoot_eq_datum
assert_axioms_only ordinaryClass_eq_primeOfRoot_of_datum

end
end Elkies28.RouteE
