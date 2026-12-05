import K28Cubic
import PrattCertificates
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

open Polynomial NumberField

namespace Elkies28.K28IndexCertificate

/-- Prime factors, with multiplicity, of the externally named integer `c1`.
This is only an integer factorization: we do not identify `c1` with the
polynomial-order index. -/
def c1Factors : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 5, 7, 7, 11, 13, 13, 17, 17, 19]

/-- Prime factors, with multiplicity, of the externally named `Dfield`. -/
def namedDfieldFactors : List ℕ :=
  [2, 2, 2, 17, 19, 48463, 20650099, ElkiesBK.P1, ElkiesBK.P2]

/-- Prime factors of the monic polynomial discriminant `c1^2 * Dfield`. -/
def polyDiscFactors : List ℕ := c1Factors ++ c1Factors ++ namedDfieldFactors

/-- The seven possible primes whose squares can divide the polynomial discriminant. -/
def indexPrimeCandidates : List ℕ := [2, 5, 7, 11, 13, 17, 19]

theorem c1_natAbs_eq_prod : K28Cubic.c1.natAbs = c1Factors.prod := by
  norm_num [K28Cubic.c1, c1Factors]

theorem namedDfield_natAbs_eq_prod :
    K28Cubic.Dfield.natAbs = namedDfieldFactors.prod := by
  norm_num [K28Cubic.Dfield, namedDfieldFactors, ElkiesBK.P1, ElkiesBK.P2]

theorem polyDisc_natAbs_eq_prod :
    (K28Cubic.c1 ^ 2 * K28Cubic.Dfield).natAbs = polyDiscFactors.prod := by
  rw [Int.natAbs_mul, Int.natAbs_pow, c1_natAbs_eq_prod, namedDfield_natAbs_eq_prod]
  simp [polyDiscFactors, List.prod_append, pow_two, Nat.mul_assoc]

theorem c1Factors_prime : ∀ q ∈ c1Factors, q.Prime := by
  decide

theorem namedDfieldFactors_prime : ∀ q ∈ namedDfieldFactors, q.Prime := by
  intro q hq
  simp only [namedDfieldFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Elkies28.Pratt.prime_P1
    | exact Elkies28.Pratt.prime_P2
    | norm_num

theorem polyDiscFactors_prime : ∀ q ∈ polyDiscFactors, q.Prime := by
  intro q hq
  simp only [polyDiscFactors, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · exact c1Factors_prime q hq
  · exact c1Factors_prime q hq
  · exact namedDfieldFactors_prime q hq

/-- Arithmetic input for the index restriction.  Note that only square
 divisibility is assumed; no maximal-order discriminant identity is used. -/
theorem mem_indexPrimeCandidates_of_prime_sq_dvd {p : ℕ} (hp : p.Prime)
    (hdiv : (p : ℤ) ^ 2 ∣ K28Cubic.c1 ^ 2 * K28Cubic.Dfield) :
    p ∈ indexPrimeCandidates := by
  have hsqZ : ((p ^ 2 : ℕ) : ℤ) ∣ K28Cubic.c1 ^ 2 * K28Cubic.Dfield := by
    simpa only [Nat.cast_pow] using hdiv
  have hsqN : p ^ 2 ∣ (K28Cubic.c1 ^ 2 * K28Cubic.Dfield).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hsqZ)
  have hpN : p ∣ (K28Cubic.c1 ^ 2 * K28Cubic.Dfield).natAbs :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsqN
  rw [polyDisc_natAbs_eq_prod] at hpN
  have hmem := Elkies28.Pratt.mem_of_prime_dvd_prod hp polyDiscFactors
    polyDiscFactors_prime hpN
  have hc1 {q : ℕ} (hq : q ∈ c1Factors) : q ∈ indexPrimeCandidates := by
    simp only [c1Factors, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [indexPrimeCandidates, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hd {q : ℕ} (hq : q ∈ namedDfieldFactors) :
      q ∈ indexPrimeCandidates ∨ q = 48463 ∨ q = 20650099 ∨
        q = ElkiesBK.P1 ∨ q = ElkiesBK.P2 := by
    simp only [namedDfieldFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [indexPrimeCandidates, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  simp only [polyDiscFactors, List.mem_append] at hmem
  have hcases : p ∈ indexPrimeCandidates ∨ p = 48463 ∨ p = 20650099 ∨
      p = ElkiesBK.P1 ∨ p = ElkiesBK.P2 := by
    rcases hmem with (h | h) | h
    · exact Or.inl (hc1 h)
    · exact Or.inl (hc1 h)
    · exact hd h
  rcases hcases with hgood | rfl | rfl | rfl | rfl
  · exact hgood
  · exfalso
    norm_num [K28Cubic.c1, K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hdiv
  · exfalso
    norm_num [K28Cubic.c1, K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hdiv
  · exfalso
    norm_num [K28Cubic.c1, K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hdiv
  · exfalso
    norm_num [K28Cubic.c1, K28Cubic.Dfield, ElkiesBK.P1, ElkiesBK.P2] at hdiv

#print axioms Elkies28.K28IndexCertificate.c1_natAbs_eq_prod
#print axioms Elkies28.K28IndexCertificate.namedDfield_natAbs_eq_prod
#print axioms Elkies28.K28IndexCertificate.polyDisc_natAbs_eq_prod
#print axioms Elkies28.K28IndexCertificate.polyDiscFactors_prime
#print axioms Elkies28.K28IndexCertificate.mem_indexPrimeCandidates_of_prime_sq_dvd

end Elkies28.K28IndexCertificate
