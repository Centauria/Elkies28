import K28BDFQuadraticZeroFree
import New.Reduction.Zeros.PrimeError

/-!
# Prime-power arithmetic for the K28 quadratic BDF obstruction

The prime sum in BDF's Theorem 2.1, grouped by the integer `n = N𝔭^m`,
uses `New.vonMangoldtK`.  Its character twist uses `New.vonMangoldtRay`.
The general statements prove their coincidence below an arbitrary cutoff `T`;
the old `200440` declarations remain as specializations.  The setting is a
quadratic obstruction character of the genuine K28 cubic field.  No class
generation or analytic zero-free input is assumed.
-/

open scoped NumberField
open IsDedekindDomain
open New

namespace Elkies28.BDFExact

noncomputable section

/-- If a ray character is trivial on every prime ideal of norm `< T`, then
its grouped prime-power weights agree with the untwisted weights below `T`.
The sum ranges over the prime ideals above `n.minFac`, exactly as in the
pinned `New.vonMangoldtRay` and `New.vonMangoldtK` definitions. -/
theorem vonMangoldtRay_eq_vonMangoldtK_of_small
    (K : Type) [Field K] [NumberField K] {m : Ideal (𝓞 K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) (T n : ℕ)
    (hχ : ∀ v : New.FinPlace K, v.asIdeal.absNorm < T → χ v.asIdeal = 1)
    (hn : n < T) :
    New.vonMangoldtRay K χ n = (New.vonMangoldtK K n : ℂ) := by
  by_cases hn0 : n = 0
  · subst n
    simp
  rw [New.vonMangoldtRay, New.vonMangoldtK, ite_eq_right hn0, ite_eq_right hn0,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
  split_ifs with hex
  · obtain ⟨j, hj, hpow⟩ := hex
    have hlog : Nat.log 𝔮.q n = j := by
      rw [← hpow, Nat.log_pow 𝔮.one_lt_q]
    have hdvd : 𝔮.q ∣ n := by
      rw [← hpow]
      exact dvd_pow_self 𝔮.q hj
    have hqn : 𝔮.q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    have hqT : 𝔮.asIdeal.absNorm < T := by
      change 𝔮.q < T
      omega
    rw [hlog, hχ 𝔮 hqT, one_pow, one_mul]
  · simp

/-- Literal K28/`200440` instantiation, using the prime evaluations supplied
by the existing quadratic BDF obstruction branch. -/
theorem k28_vonMangoldtRay_eq_of_small (T : ℕ) {m : Ideal (𝓞 K28Cubic.K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m)
    (hχ : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < T → χ v.asIdeal = 1)
    {n : ℕ} (hn : n < T) :
    New.vonMangoldtRay K28Cubic.K χ n = (New.vonMangoldtK K28Cubic.K n : ℂ) :=
  vonMangoldtRay_eq_vonMangoldtK_of_small K28Cubic.K χ T n hχ hn

theorem k28_vonMangoldtRay_eq_200440 {m : Ideal (𝓞 K28Cubic.K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m)
    (hχ : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < 200440 → χ v.asIdeal = 1)
    {n : ℕ} (hn : n < 200440) :
    New.vonMangoldtRay K28Cubic.K χ n = (New.vonMangoldtK K28Cubic.K n : ℂ) :=
  k28_vonMangoldtRay_eq_of_small 200440 χ hχ hn

/-- From an actual nontrivial quadratic K28 ideal-class obstructor, construct
its genuine ray character and prove the complete prime-power coincidence below
the BDF threshold.  No `Re > 1/2` assertion is made. -/
theorem k28_vonMangoldtRay_of_quadraticClassObstructor (T : ℕ)
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1)
    (hκsmall : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < T → κ v.classGroupMk = 1) :
    ∃ (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
      m = ⊤ ∧ ¬ χ.IsPrincipal ∧
      ∀ n : ℕ, n < T →
        New.vonMangoldtRay K28Cubic.K χ n = (New.vonMangoldtK K28Cubic.K n : ℂ) := by
  obtain ⟨m, hm, χ, hmtop, hχnon, hprime, -⟩ :=
    K28Backward.k28_ray_class_dictionary hκ2 hκ
  refine ⟨m, hm, χ, hmtop, hχnon, fun n hn ↦ ?_⟩
  apply k28_vonMangoldtRay_eq_of_small T χ ?_ hn
  intro v hv
  rw [hprime v, hκsmall v hv]
  simp

theorem k28_200440_vonMangoldtRay_of_quadraticClassObstructor
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1)
    (hκsmall : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < 200440 → κ v.classGroupMk = 1) :
    ∃ (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
      m = ⊤ ∧ ¬ χ.IsPrincipal ∧
      ∀ n : ℕ, n < 200440 →
        New.vonMangoldtRay K28Cubic.K χ n = (New.vonMangoldtK K28Cubic.K n : ℂ) :=
  k28_vonMangoldtRay_of_quadraticClassObstructor 200440
    hκ2 hκ hκsmall

/-- The prime-power part of `S(T)` in BDF equation (14), grouped by the
integer norm `n = N𝔭^m`.  The factor two is included. -/
def bdfPrimePowerSum (K : Type) [Field K] [NumberField K] (T : ℕ) : ℝ :=
  2 * ∑ n ∈ Finset.range T,
    New.vonMangoldtK K n * (1 - Real.log n / Real.log T) / Real.sqrt n

/-- The character-twisted prime-power sum occurring in BDF's Theorem 2.1,
with the same tent and square-root norm factors as `bdfPrimePowerSum`. -/
def bdfRayPrimePowerSum (K : Type) [Field K] [NumberField K]
    {m : Ideal (𝓞 K)} (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (T : ℕ) : ℂ :=
  2 * ∑ n ∈ Finset.range T,
    New.vonMangoldtRay K χ n *
      (((1 - Real.log n / Real.log T) / Real.sqrt n : ℝ) : ℂ)

/-- Tent-weighted form of the prime-power coincidence. -/
theorem bdfRayPrimePowerSum_eq_of_small
    (K : Type) [Field K] [NumberField K] {m : Ideal (𝓞 K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K m) (T : ℕ)
    (hχ : ∀ v : New.FinPlace K, v.asIdeal.absNorm < T → χ v.asIdeal = 1) :
    bdfRayPrimePowerSum K χ T = (bdfPrimePowerSum K T : ℂ) := by
  unfold bdfRayPrimePowerSum bdfPrimePowerSum
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [vonMangoldtRay_eq_vonMangoldtK_of_small K χ T n hχ (Finset.mem_range.mp hn)]
  norm_cast
  ring

/-- The literal equation-(14) prime-power part for the actual K28 cutoff. -/
theorem k28_bdfRayPrimePowerSum_eq_of_small (T : ℕ) {m : Ideal (𝓞 K28Cubic.K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m)
    (hχ : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < T → χ v.asIdeal = 1) :
    bdfRayPrimePowerSum K28Cubic.K χ T =
      (bdfPrimePowerSum K28Cubic.K T : ℂ) :=
  bdfRayPrimePowerSum_eq_of_small K28Cubic.K χ T hχ

theorem k28_bdfRayPrimePowerSum_eq_200440 {m : Ideal (𝓞 K28Cubic.K)}
    (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m)
    (hχ : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < 200440 → χ v.asIdeal = 1) :
    bdfRayPrimePowerSum K28Cubic.K χ 200440 =
      (bdfPrimePowerSum K28Cubic.K 200440 : ℂ) :=
  k28_bdfRayPrimePowerSum_eq_of_small 200440 χ hχ

/-- A directly consumable obstruction-branch producer for the complete finite
BDF prime-power sum, including its factor two, tent weights and norm roots. -/
theorem k28_bdfPrimePowerSum_of_quadraticClassObstructor (T : ℕ)
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1)
    (hκsmall : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < T → κ v.classGroupMk = 1) :
    ∃ (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
      m = ⊤ ∧ ¬ χ.IsPrincipal ∧
      bdfRayPrimePowerSum K28Cubic.K χ T =
        (bdfPrimePowerSum K28Cubic.K T : ℂ) := by
  obtain ⟨m, hm, χ, hmtop, hχnon, hprime, -⟩ :=
    K28Backward.k28_ray_class_dictionary hκ2 hκ
  refine ⟨m, hm, χ, hmtop, hχnon, ?_⟩
  apply k28_bdfRayPrimePowerSum_eq_of_small T χ
  intro v hv
  rw [hprime v, hκsmall v hv]
  simp

theorem k28_200440_bdfPrimePowerSum_of_quadraticClassObstructor
    {κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1)
    (hκsmall : ∀ v : New.FinPlace K28Cubic.K,
      v.asIdeal.absNorm < 200440 → κ v.classGroupMk = 1) :
    ∃ (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
      (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
      m = ⊤ ∧ ¬ χ.IsPrincipal ∧
      bdfRayPrimePowerSum K28Cubic.K χ 200440 =
        (bdfPrimePowerSum K28Cubic.K 200440 : ℂ) :=
  k28_bdfPrimePowerSum_of_quadraticClassObstructor 200440
    hκ2 hκ hκsmall

#print sig vonMangoldtRay_eq_vonMangoldtK_of_small
#print sig k28_vonMangoldtRay_eq_200440
#print sig k28_200440_vonMangoldtRay_of_quadraticClassObstructor
#print sig bdfRayPrimePowerSum_eq_of_small
#print sig k28_bdfRayPrimePowerSum_eq_200440
#print sig k28_200440_bdfPrimePowerSum_of_quadraticClassObstructor

#print axioms vonMangoldtRay_eq_vonMangoldtK_of_small
#print axioms k28_vonMangoldtRay_eq_200440
#print axioms k28_200440_vonMangoldtRay_of_quadraticClassObstructor
#print axioms bdfRayPrimePowerSum_eq_of_small
#print axioms k28_bdfRayPrimePowerSum_eq_200440
#print axioms k28_200440_bdfPrimePowerSum_of_quadraticClassObstructor

assert_axioms_only k28_vonMangoldtRay_eq_of_small
assert_axioms_only k28_vonMangoldtRay_of_quadraticClassObstructor
assert_axioms_only k28_bdfRayPrimePowerSum_eq_of_small
assert_axioms_only k28_bdfPrimePowerSum_of_quadraticClassObstructor

end
end Elkies28.BDFExact
