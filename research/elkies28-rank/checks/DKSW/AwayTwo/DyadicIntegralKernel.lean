import Mathlib

open scoped TensorProduct

namespace DKSW.SourceAnnihilation

/-- A pure tensor killed by the scalar extension `ℤ → ℤ₂` is already killed
by an integral scalar prime to two.  The proof uses only flatness of `ℤ₂` and
the equational criterion; in particular, `Q` need not be finite. -/
theorem exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero
    {Q : Type*} [AddCommGroup Q] {q : Q}
    (hq : (1 : ℤ_[2]) ⊗ₜ[ℤ] q = 0) :
    ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧ m • q = 0 := by
  let m : Unit → Q := fun _ ↦ q
  let n : Unit → ℤ_[2] := fun _ ↦ 1
  have hm : Function.Injective
      (LinearMap.rTensor ℤ_[2] (Submodule.span ℤ (Set.range m)).subtype) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hcomm : q ⊗ₜ[ℤ] (1 : ℤ_[2]) = 0 := by
    have h := congrArg (TensorProduct.comm ℤ ℤ_[2] Q) hq
    simpa using h
  have hsum : ∑ i, m i ⊗ₜ[ℤ] n i = (0 : Q ⊗[ℤ] ℤ_[2]) := by
    simpa [m, n] using hcomm
  obtain ⟨k, a, y, ha, hrel⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective ℤ hm hsum
  have hone : (1 : ℤ_[2]) = ∑ j, a () j • y j := by
    simpa using ha ()
  have hkill (j : Fin k) : a () j • q = 0 := by
    simpa using hrel j
  have hex : ∃ j, ¬ (2 : ℤ) ∣ a () j := by
    by_contra h
    simp only [not_exists, not_not] at h
    have htwo : (2 : ℤ_[2]) ∣ 1 := by
      choose b hb using h
      refine ⟨∑ j, (b j : ℤ_[2]) * y j, ?_⟩
      rw [hone, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hb j]
      simp [zsmul_eq_mul, mul_assoc]
    obtain ⟨z, hz⟩ := htwo
    have hp : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
      rw [show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, map_natCast]
      decide
    have hz' := congrArg PadicInt.toZMod hz
    rw [map_one, map_mul, hp, zero_mul] at hz'
    exact zero_ne_one hz'.symm
  obtain ⟨j, hj⟩ := hex
  exact ⟨a () j, hj, hkill j⟩

/-- Conversely, any annihilator not divisible by two already kills the
`ℤ₂`-tensor, because its cast to `ℤ₂` is a unit. -/
theorem one_tmul_eq_zero_of_not_two_dvd_zsmul_eq_zero
    {Q : Type*} [AddCommGroup Q] {q : Q} {m : ℤ}
    (hm : ¬ (2 : ℤ) ∣ m) (hmq : m • q = 0) :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] q = 0 := by
  have hc : IsCoprime m (2 : ℤ) := by
    simpa using Int.prime_two.irreducible.coprime_pow_of_not_dvd 1 hm
  have hu : IsUnit (m : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_intCast_eq_one_iff.mpr hc)
  apply (hu.smul_eq_zero).mp
  rw [Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul, hmq,
    TensorProduct.tmul_zero]

/-- Exact integral characterization of the kernel of `q ↦ 1 ⊗ q` over `ℤ₂`. -/
theorem one_tmul_eq_zero_iff_exists_not_two_dvd_zsmul_eq_zero
    {Q : Type*} [AddCommGroup Q] {q : Q} :
    (1 : ℤ_[2]) ⊗ₜ[ℤ] q = 0 ↔
      ∃ m : ℤ, ¬ (2 : ℤ) ∣ m ∧ m • q = 0 := by
  constructor
  · exact exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero
  · rintro ⟨m, hm, hmq⟩
    exact one_tmul_eq_zero_of_not_two_dvd_zsmul_eq_zero hm hmq

/-- An odd annihilator and a power-of-two annihilator have no loss of
integrality between them: their coprimality forces the element itself to
vanish. -/
theorem zsmul_eq_zero_of_not_two_dvd_of_two_pow_zsmul_eq_zero
    {Q : Type*} [AddCommGroup Q] {q : Q} {m : ℤ}
    (hm : ¬ (2 : ℤ) ∣ m) (hmq : m • q = 0)
    (N : ℕ) (hN : ((2 : ℤ) ^ N) • q = 0) : q = 0 := by
  obtain ⟨a, b, hab⟩ := Int.prime_two.irreducible.coprime_pow_of_not_dvd N hm
  calc
    q = 1 • q := (one_smul ℤ q).symm
    _ = (a * m + b * (2 : ℤ) ^ N) • q := by rw [hab]
    _ = a • (m • q) + b • (((2 : ℤ) ^ N) • q) := by
      rw [add_smul, mul_smul, mul_smul]
    _ = 0 := by rw [hmq, hN]; simp

#print axioms exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero
#print axioms one_tmul_eq_zero_of_not_two_dvd_zsmul_eq_zero
#print axioms one_tmul_eq_zero_iff_exists_not_two_dvd_zsmul_eq_zero
#print axioms zsmul_eq_zero_of_not_two_dvd_of_two_pow_zsmul_eq_zero

end DKSW.SourceAnnihilation
