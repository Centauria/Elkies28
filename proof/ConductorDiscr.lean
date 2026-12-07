import K28PrimeThree

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Module

namespace Elkies28.ConductorDiscr

noncomputable section

set_option maxHeartbeats 800000

variable {K : Type*} [Field K] [NumberField K]

/-- The conductor exponent is exactly the additive annihilator exponent of the
quotient of the maximal order by the generated order. -/
theorem exponent_eq_addExponent (θ : 𝓞 K) :
    RingOfIntegers.exponent θ =
      AddMonoid.exponent ((𝓞 K) ⧸ (Algebra.adjoin ℤ {θ}).toSubmodule) := by
  change NumberField.RingOfIntegers.exponent θ = _
  rw [NumberField.RingOfIntegers.exponent_eq_sInf, AddMonoid.exponent_eq_sInf]
  congr 1
  ext d
  constructor
  · rintro ⟨hd, hθ⟩
    refine ⟨hd, ?_⟩
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul _ d x, Submodule.Quotient.mk_eq_zero,
        Subalgebra.mem_toSubmodule]
      have hm := mem_conductor_iff.mp hθ x
      simpa [nsmul_eq_mul] using hm
  · rintro ⟨hd, hθ⟩
    refine ⟨hd, mem_conductor_iff.mpr ?_⟩
    intro x
    have hm := hθ (Submodule.Quotient.mk x)
    rw [← Submodule.Quotient.mk_smul _ d x, Submodule.Quotient.mk_eq_zero,
      Subalgebra.mem_toSubmodule] at hm
    simpa [nsmul_eq_mul] using hm

/-- The absolute discriminant of any full-rank sublattice basis is the square
of its quotient cardinality times the field discriminant. -/
theorem discr_lattice_eq_card_sq_mul_discr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (N : Submodule ℤ (𝓞 K)) (bN : Basis ι ℤ N) :
    Algebra.discr ℤ (fun i => (bN i : 𝓞 K)) =
      (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 * NumberField.discr K := by
  have hcard : (b.det (fun i => (bN i : 𝓞 K))).natAbs =
      Nat.card ((𝓞 K) ⧸ N) := Submodule.natAbs_det_basis_change b N bN
  have hd : (b.det (fun i => (bN i : 𝓞 K))) ^ 2 = (Nat.card ((𝓞 K) ⧸ N) : ℤ) ^ 2 := by
    rcases Int.natAbs_eq_iff.mp hcard with h | h <;> rw [h] <;> ring
  calc
    Algebra.discr ℤ (fun i => (bN i : 𝓞 K)) =
        (b.det (fun i => (bN i : 𝓞 K))) ^ 2 * Algebra.discr ℤ b := by
      have h := Algebra.discr_of_matrix_vecMul (A := ℤ) (b : ι → 𝓞 K)
        (b.toMatrix (fun i => (bN i : 𝓞 K)))
      rw [b.toMatrix_map_vecMul] at h
      simpa only [Module.Basis.det_apply] using h
    _ = _ := by rw [hd, NumberField.discr_eq_discr K b]

/-- In particular, a prime dividing the additive quotient exponent also has
its square dividing the discriminant of any full-rank sublattice basis. -/
theorem pow_two_dvd_discr_lattice_of_prime_dvd_addExponent
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ (𝓞 K)) (N : Submodule ℤ (𝓞 K)) (bN : Basis ι ℤ N)
    (p : ℕ) (hp : p ∣ AddMonoid.exponent ((𝓞 K) ⧸ N)) :
    (p : ℤ) ^ 2 ∣ Algebra.discr ℤ (fun i => (bN i : 𝓞 K)) := by
  letI : Finite ((𝓞 K) ⧸ N) := Submodule.finiteQuotientOfFreeOfRankEq N
    ((Module.finrank_eq_card_basis bN).trans (Module.finrank_eq_card_basis b).symm)
  rw [discr_lattice_eq_card_sq_mul_discr b N bN]
  apply dvd_mul_of_dvd_left _ (NumberField.discr K)
  apply pow_dvd_pow_of_dvd _ 2
  obtain ⟨g, hg⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := (𝓞 K) ⧸ N))
  exact Int.natCast_dvd_natCast.mpr
    (hp.trans (hg ▸ addOrderOf_dvd_natCard g))

/-- Casting an integer trace matrix of the maximal order to `ℚ` gives the
rational trace matrix of the same elements. -/
theorem map_discr_ringOfIntegers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → 𝓞 K) :
    algebraMap ℤ ℚ (Algebra.discr ℤ v) =
      Algebra.discr ℚ (fun i => (v i : K)) := by
  rw [Algebra.discr_def, RingHom.map_det, Algebra.discr_def]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply]
  calc
    _ = algebraMap ℤ ℚ ((Algebra.intTrace ℤ (𝓞 K)) (v i * v j)) := by
      rw [Algebra.intTrace_eq_trace]
    _ = (Algebra.trace ℚ K) (algebraMap (𝓞 K) K (v i * v j)) :=
      Algebra.algebraMap_intTrace _
    _ = _ := by rfl

end
end Elkies28.ConductorDiscr
