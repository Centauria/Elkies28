import New.Congruences.FirstOrder.RibetLayerMinus

/-!
# Non-vacuity of the DKSW smoothing-prime hypotheses

A prime above a sufficiently large rational prime satisfies the literal
large-residue-characteristic condition and is away from two.  This is a reverse
control on quantifier vacuity only; it constructs no completely split prime and
no Brumer--Stark unit.
-/
noncomputable section
open scoped Classical
open New NumberField

namespace DKSW.SemanticAudit

variable (F : Type*) [Field F] [NumberField F]

/-- Explicit large-prime control, with the rational residue characteristic
retained as a witness. -/
theorem exists_place_above_large_prime (N : ℕ) :
    ∃ q : FinPlace F, ∃ r : ℕ, N < r ∧ r.Prime ∧
      (r : 𝓞 F) ∈ q.asIdeal ∧ (2 : 𝓞 F) ∉ q.asIdeal := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max (N + 1) 3)
  have hrN : N < r := by omega
  have hr2 : 2 < r := by omega
  letI : Fact r.Prime := ⟨hrp⟩
  obtain ⟨q, hq⟩ := FinPlace.exists_natCast_mem F r
  refine ⟨q, r, hrN, hrp, hq, ?_⟩
  intro h2
  have hrs : r ∣ 2 := (q.natCast_mem_iff_dvd hq).mp h2
  have hrle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hrs
  omega

/-- The exact large-residue-characteristic and away-from-two hypotheses used
for `q` in `DKSWDyadicUnits` can always be realized. -/
theorem exists_dksw_smoothing_place :
    ∃ q : FinPlace F, (2 : 𝓞 F) ∉ q.asIdeal ∧
      (∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal →
        Module.finrank ℚ F + 1 < r) := by
  obtain ⟨q, r, hr, hrp, hqr, hq2⟩ :=
    exists_place_above_large_prime F (Module.finrank ℚ F + 1)
  refine ⟨q, hq2, fun s hsp hsq ↦ ?_⟩
  letI : Fact r.Prime := ⟨hrp⟩
  have hrs : r ∣ s := (q.natCast_mem_iff_dvd hqr).mp hsq
  have hle : r ≤ s := Nat.le_of_dvd hsp.pos hrs
  omega

#print axioms exists_place_above_large_prime
#print axioms exists_dksw_smoothing_place

end DKSW.SemanticAudit
