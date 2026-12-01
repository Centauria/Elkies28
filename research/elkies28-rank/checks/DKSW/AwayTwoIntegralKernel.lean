import DyadicIntegralKernel

/-!
# The complementary away-from-two integral kernel

The equational criterion over `ℤ[1/2]` and clearing finitely many denominators
turn away-from-two tensor vanishing into an actual power-of-two annihilator.
Together with the dyadic characterization this recovers integral vanishing.
-/
noncomputable section

open scoped TensorProduct

namespace DKSW.SourceAnnihilation

local notation "A" => Localization.Away (2 : ℤ)

/-- Tensor vanishing after inverting two is witnessed by an actual
power-of-two integral annihilator. -/
theorem exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero
    {Q : Type*} [AddCommGroup Q] {q : Q}
    (hq : (1 : A) ⊗ₜ[ℤ] q = 0) :
    ∃ N : ℕ, ((2 : ℤ) ^ N) • q = 0 := by
  have hinj : Function.Injective (algebraMap ℤ A) :=
    IsLocalization.injective A
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (2 : ℤ) ≠ 0))
  let _ : CharZero A := ⟨by
    intro m n h
    have hi : (m : ℤ) = (n : ℤ) := hinj (by simpa using h)
    exact_mod_cast hi⟩
  let _ : Module.Flat ℤ A := inferInstance
  let m : Unit → Q := fun _ ↦ q
  let n : Unit → A := fun _ ↦ 1
  have hm : Function.Injective
      (LinearMap.rTensor A (Submodule.span ℤ (Set.range m)).subtype) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hcomm : q ⊗ₜ[ℤ] (1 : A) = 0 := by
    have h := congrArg (TensorProduct.comm ℤ A Q) hq
    simpa using h
  have hsum : ∑ i, m i ⊗ₜ[ℤ] n i = (0 : Q ⊗[ℤ] A) := by
    simpa [m, n] using hcomm
  obtain ⟨k, a, y, ha, hrel⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective ℤ hm hsum
  have hone : (1 : A) = ∑ j, a () j • y j := by
    simpa using ha ()
  have hkill (j : Fin k) : a () j • q = 0 := by
    simpa using hrel j
  choose e b hy using fun j ↦ IsLocalization.Away.surj (2 : ℤ) (y j)
  let N := Finset.univ.sup e
  let b' : Fin k → ℤ := fun j ↦ b j * (2 : ℤ) ^ (N - e j)
  have heN (j : Fin k) : e j ≤ N := Finset.le_sup (Finset.mem_univ j)
  have hyN (j : Fin k) :
      y j * algebraMap ℤ A ((2 : ℤ) ^ N) = algebraMap ℤ A (b' j) := by
    have hpow : (algebraMap ℤ A (2 : ℤ)) ^ N =
        (algebraMap ℤ A (2 : ℤ)) ^ e j * (algebraMap ℤ A (2 : ℤ)) ^ (N - e j) := by
      rw [← pow_add, Nat.add_sub_of_le (heN j)]
    change y j * algebraMap ℤ A ((2 : ℤ) ^ N) =
      algebraMap ℤ A (b j * (2 : ℤ) ^ (N - e j))
    calc
      y j * algebraMap ℤ A ((2 : ℤ) ^ N) = y j * (algebraMap ℤ A (2 : ℤ)) ^ N := by
        rw [map_pow]
      _ = y j * ((algebraMap ℤ A (2 : ℤ)) ^ e j *
          (algebraMap ℤ A (2 : ℤ)) ^ (N - e j)) := by rw [hpow]
      _ = (y j * (algebraMap ℤ A (2 : ℤ)) ^ e j) *
          (algebraMap ℤ A (2 : ℤ)) ^ (N - e j) := by rw [mul_assoc]
      _ = algebraMap ℤ A (b j) * (algebraMap ℤ A (2 : ℤ)) ^ (N - e j) := by
        rw [hy j]
      _ = algebraMap ℤ A (b j * (2 : ℤ) ^ (N - e j)) := by rw [map_mul, map_pow]
  have hmul := congrArg (fun z : A ↦ z * algebraMap ℤ A ((2 : ℤ) ^ N)) hone
  have hAlg : algebraMap ℤ A ((2 : ℤ) ^ N) =
      algebraMap ℤ A (∑ j, a () j * b' j) := by
    calc
      algebraMap ℤ A ((2 : ℤ) ^ N) =
          (∑ j, a () j • y j) * algebraMap ℤ A ((2 : ℤ) ^ N) := by
        simpa using hmul
      _ = ∑ j, algebraMap ℤ A (a () j * b' j) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [zsmul_eq_mul, mul_assoc, hyN j]
        simpa only [eq_intCast] using
          (map_mul (algebraMap ℤ A) (a () j) (b' j)).symm
      _ = algebraMap ℤ A (∑ j, a () j * b' j) := by rw [map_sum]
  have hInt : (2 : ℤ) ^ N = ∑ j, a () j * b' j := hinj hAlg
  refine ⟨N, ?_⟩
  rw [hInt, Finset.sum_smul]
  apply Finset.sum_eq_zero
  intro j hj
  rw [mul_comm, mul_smul, hkill, smul_zero]

/-- The two displayed scalar extensions jointly reflect integral zero. -/
theorem zsmul_zero_of_dyadic_and_awayTwo_one_tmul_eq_zero
    {Q : Type*} [AddCommGroup Q] {q : Q}
    (h₂ : (1 : ℤ_[2]) ⊗ₜ[ℤ] q = 0)
    (haw : (1 : A) ⊗ₜ[ℤ] q = 0) : q = 0 := by
  obtain ⟨m, hm, hmq⟩ := exists_not_two_dvd_zsmul_eq_zero_of_one_tmul_eq_zero h₂
  obtain ⟨N, hN⟩ := exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero haw
  exact zsmul_eq_zero_of_not_two_dvd_of_two_pow_zsmul_eq_zero hm hmq N hN

#print axioms exists_two_pow_zsmul_eq_zero_of_one_tmul_eq_zero
#print axioms zsmul_zero_of_dyadic_and_awayTwo_one_tmul_eq_zero

end DKSW.SourceAnnihilation
