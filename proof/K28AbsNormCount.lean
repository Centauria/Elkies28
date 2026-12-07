import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Int

/-! The multiplicity of a rational prime in an absolute ideal norm determines the
height-one count when only one prime above it divides the ideal and that prime
has norm equal to the rational prime itself. -/

open scoped nonZeroDivisors
open NumberField IsDedekindDomain

namespace Elkies28.K28AbsNormCount

variable {K : Type*} [Field K] [NumberField K]

/-- The fractional-ideal count of a nonzero integral ideal is its integral ideal multiplicity. -/
theorem count_coeIdeal_eq_multiplicity
    (v : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) =
      (multiplicity v.asIdeal I : ℤ) := by
  classical
  rw [FractionalIdeal.count_coeIdeal K v hI,
    Ideal.count_associates_factors_eq hI v.isPrime v.ne_bot,
    UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors v.prime.irreducible,
    normalize_eq]

/-- Remove the exact power of `v` from `I`. The residual ideal has norm prime to `p`,
since otherwise it has another prime divisor above `p` and hence one dividing `I`. -/
theorem count_coeIdeal_eq_multiplicity_absNorm_of_unique
    (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime]
    {I : Ideal (𝓞 K)} (hI : I ≠ 0) (hnorm : v.asIdeal.absNorm = p)
    (hunique : ∀ w : HeightOneSpectrum (𝓞 K),
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → I ≤ w.asIdeal → w = v) :
    FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) =
      (multiplicity p I.absNorm : ℤ) := by
  obtain ⟨n, J, hJ, h⟩ := WfDvdMonoid.max_power_factor hI v.prime.irreducible
  have hm : multiplicity v.asIdeal I = n := by
    apply multiplicity_eq_of_dvd_of_not_dvd ⟨J, h⟩
    rw [h, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero n v.prime.ne_zero)]
    exact hJ
  have hJ0 : J ≠ 0 := fun hz => hI (by simp [h, hz])
  have hpJ : ¬p ∣ J.absNorm := by
    intro hdvd
    obtain ⟨P, hP, hover, hPJ⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (Fact.out : p.Prime) J hdvd
    let : P.IsMaximal := hP
    let w : HeightOneSpectrum (𝓞 K) := ⟨P, hP.isPrime, NeZero.ne P⟩
    have hPI : P ∣ I := by
      rw [h]
      exact dvd_mul_of_dvd_right hPJ _
    have hw : w = v := hunique w hover (Ideal.dvd_iff_le.mp hPI)
    exact hJ (hw ▸ (show w.asIdeal ∣ J from hPJ))
  have hN : I.absNorm = p ^ n * J.absNorm := by rw [h, map_mul, map_pow, hnorm]
  rw [count_coeIdeal_eq_multiplicity v hI, hm, hN,
    Nat.multiplicity_mul (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (Ideal.absNorm_eq_zero_iff.not.mpr hJ0),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hpJ, add_zero]

/-- Principal-ideal form of the exact absolute-norm count bridge. In the membership
case it suffices to show that no other height-one prime above `p` contains `x`. -/
theorem count_spanSingleton_algebraMap_eq_multiplicity_absNorm_of_unique
    (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime]
    {x : 𝓞 K} (hx : x ≠ 0) (hnorm : v.asIdeal.absNorm = p)
    (hunique : ∀ w : HeightOneSpectrum (𝓞 K),
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → x ∈ w.asIdeal → w = v) :
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x)) =
        (multiplicity p (Ideal.span {x}).absNorm : ℤ) := by
  rw [← FractionalIdeal.coeIdeal_span_singleton]
  exact count_coeIdeal_eq_multiplicity_absNorm_of_unique v p
    (by simpa [Ideal.zero_eq_bot] using hx) hnorm
    (fun w hw hle => hunique w hw ((Ideal.span_singleton_le_iff_mem _).mp hle))

/-- An algebraic integer outside a height-one prime has count zero there. -/
theorem count_spanSingleton_algebraMap_eq_zero_of_notMem
    (v : HeightOneSpectrum (𝓞 K)) {x : 𝓞 K} (hnot : x ∉ v.asIdeal) :
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x)) = 0 := by
  have hx : x ≠ 0 := fun h => hnot (h ▸ v.asIdeal.zero_mem)
  have hI : (Ideal.span {x} : Ideal (𝓞 K)) ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  rw [← FractionalIdeal.coeIdeal_span_singleton, count_coeIdeal_eq_multiplicity v hI,
    multiplicity_eq_zero_of_not_dvd (fun hdvd => hnot (Ideal.dvd_span_singleton.mp hdvd)),
    Nat.cast_zero]

/-- If `p` does not divide the principal ideal norm, its count at every prime over `p`
is zero. No norm or uniqueness hypothesis on the prime over `p` is required. -/
theorem count_spanSingleton_algebraMap_eq_zero_of_not_dvd_absNorm
    (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) {x : 𝓞 K}
    (hover : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)})
    (hnot : ¬p ∣ (Ideal.span {x}).absNorm) :
    FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K x)) = 0 := by
  apply count_spanSingleton_algebraMap_eq_zero_of_notMem v
  intro hx
  have hp := Int.absNorm_under_dvd_absNorm v.asIdeal
  rw [hover, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one] at hp
  exact hnot (hp.trans (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hx)))

end Elkies28.K28AbsNormCount
