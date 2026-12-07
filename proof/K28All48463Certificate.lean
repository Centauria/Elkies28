import K28Small48463Certificate
import K28Ramified48463Chi110
import K28Ramified48463Chi101
import K28ActualCharacterData

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28Small48463.All48463

noncomputable section

open Elkies28.K28ActualCharacterData

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩
local instance : (Ideal.span {(48463 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 48463

open Elkies28.K28Small48463.Ramified
open Elkies28.K28Small48463.Simple

/-- The actual field unit used for χ110, at the repeated place over 48463. -/
theorem chi110Unit_small48463_ramified_isSquare :
    IsSquare (algebraMap K28Cubic.K (New.LocField Prime48463Root5956.w) chi110Unit.val) := by
  rw [chi110Unit_value]
  exact Prime48463Root5956.chi110_small48463_ramified_isSquare

/-- The actual field unit used for χ101, at the repeated place over 48463. -/
theorem chi101Unit_small48463_ramified_isSquare :
    IsSquare (algebraMap K28Cubic.K (New.LocField Prime48463Root5956.w) chi101Unit.val) := by
  rw [chi101Unit_value]
  exact Prime48463Root5956.chi101_small48463_ramified_isSquare

lemma ramified_ne_simple : Prime48463Root5956.w.asIdeal ≠ Prime48463Root36551.v.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) => I.ramificationIdx ℤ) h
  rw [Prime48463Root5956.w_ramification, Prime48463Root36551.v_ramification] at he
  omega

/-- The explicit simple and repeated primes exhaust the genuine maximal-order
fibre.  The cardinality input is the project's theorem, not a norm test. -/
theorem primesOver_eq_pair :
    (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) =
      {Prime48463Root5956.w.asIdeal, Prime48463Root36551.v.asIdeal} := by
  have hw : Prime48463Root5956.w.asIdeal ∈
      (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) := Prime48463Root5956.prime_mem
  have hv : Prime48463Root36551.v.asIdeal ∈
      (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) := Prime48463Root36551.prime_mem
  have hcard : ((Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact Elkies28.K28RepeatedRoots.Big48463.card_primesOver
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact hw
    · exact hv
  · rw [hcard, Set.ncard_pair ramified_ne_simple]
  · exact IsDedekindDomain.primesOver_finite _ _

/-- Both actual character units are squares at EVERY genuine place over 48463.
There is no abstract-prime or norm-divisibility bridge in this statement. -/
theorem chi110Unit_small48463_isSquare
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hp : v.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)})) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val) := by
  have hv : v.asIdeal ∈ (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.isPrime, hp⟩
  rw [primesOver_eq_pair] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with hw | hs
  · rw [show v = Prime48463Root5956.w from HeightOneSpectrum.ext hw]
    exact chi110Unit_small48463_ramified_isSquare
  · rw [show v = Prime48463Root36551.v from HeightOneSpectrum.ext hs]
    exact Prime48463Root36551.chi110Unit_small48463_simple_isSquare

/-- χ101 at every genuine place over 48463. -/
theorem chi101Unit_small48463_isSquare
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hp : v.asIdeal.LiesOver (Ideal.span {(48463 : ℤ)})) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val) := by
  have hv : v.asIdeal ∈ (Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ⟨v.isPrime, hp⟩
  rw [primesOver_eq_pair] at hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with hw | hs
  · rw [show v = Prime48463Root5956.w from HeightOneSpectrum.ext hw]
    exact chi101Unit_small48463_ramified_isSquare
  · rw [show v = Prime48463Root36551.v from HeightOneSpectrum.ext hs]
    exact Prime48463Root36551.chi101Unit_small48463_simple_isSquare

#print sig chi110Unit_small48463_ramified_isSquare
#print axioms chi110Unit_small48463_ramified_isSquare
#print sig chi101Unit_small48463_ramified_isSquare
#print axioms chi101Unit_small48463_ramified_isSquare
#print sig primesOver_eq_pair
#print axioms primesOver_eq_pair
#print sig chi110Unit_small48463_isSquare
#print axioms chi110Unit_small48463_isSquare
#print sig chi101Unit_small48463_isSquare
#print axioms chi101Unit_small48463_isSquare

end
end Elkies28.K28Small48463.All48463
