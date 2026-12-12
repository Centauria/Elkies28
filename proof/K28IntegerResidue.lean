import K28FundamentalRegulator
import K28Audit.AxiomCheck

/-!
# Prime saturation of a finite-index subgroup

A p-saturated subgroup has index coprime to p.  No numerical saturation or
actual K28 unit object is declared or assumed in this module.
-/

namespace Elkies28.K28PrimeSaturation

/-- Cauchy's theorem contradicts closure under a root of every p-th power
lying in the subgroup when p divides the finite index. -/
theorem prime_not_dvd_index_of_pow_mem {G : Type*} [CommGroup G]
    (H : Subgroup G) [H.FiniteIndex] {p : ℕ} [hp : Fact p.Prime]
    (hs : ∀ w : G, w ^ p ∈ H → w ∈ H) : ¬ p ∣ H.index := by
  classical
  intro hpind
  obtain ⟨x : G ⧸ H, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ H) p hpind
  have hxpow : x ^ p = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hxne : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hx
    exact hp.out.ne_one hx.symm
  obtain ⟨w : G, hw⟩ := QuotientGroup.mk_surjective x
  have hw_pow : w ^ p ∈ H := by
    apply (QuotientGroup.eq_one_iff (x := w ^ p)).mp
    rw [QuotientGroup.mk_pow, hw]
    exact hxpow
  have hwH := hs w hw_pow
  have hq : x = 1 := by rw [← hw, QuotientGroup.eq_one_iff]; exact hwH
  exact hxne hq

#print sig Elkies28.K28PrimeSaturation.prime_not_dvd_index_of_pow_mem
#print axioms Elkies28.K28PrimeSaturation.prime_not_dvd_index_of_pow_mem
assert_axioms_only Elkies28.K28PrimeSaturation.prime_not_dvd_index_of_pow_mem

end Elkies28.K28PrimeSaturation
