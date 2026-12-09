import NonScalar.QuadraticScaledLocal

/-!
# The divisible mid-local cases above seven and thirteen

When `p` divides both `b` and `s = a*c1-b*k`, write the scaled row as
`x = p*y`.  The genuine fibre factorization is `span p = P*Q`; it is not
`P*Q^2`.  Thus norm digit five for `x` gives norm digit two for `y`.  A
second-order residue certificate gives `y ∉ P`, so the full two-prime fibre
forces `y` to have exact order one at `Q`.  Multiplication by `p` then gives
`x` exact orders one at `P` and two at `Q`.

The second-order hypothesis is stated as nondivisibility of the original
transport residue by `p^2`.  This is equivalent to nondivisibility of the
quotient residue by `p`, and avoids integer division in the public API.
-/

open scoped Pointwise BigOperators nonZeroDivisors
open Polynomial hiding eta
open NumberField
namespace Elkies28.NonScalar.QuadraticDivisibleLocal

open Elkies28 K28Cubic
open Elkies28.K28RowSixteen Elkies28.K28PrimeThree
open Elkies28.K28EtaGenerator
open Elkies28.K28SmallResidueTwo
open Elkies28.NonScalar.QuadraticScaledLocal
open IsDedekindDomain UniqueFactorizationMonoid

noncomputable section

private abbrev O := 𝓞 K28Cubic.K
private abbrev z (a : ℤ) : O := algebraMap ℤ O a

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

local instance : Seven.vOne.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) :=
  Seven.primeOne.2.2
local instance : Seven.vTwo.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) :=
  Seven.primeTwo.2.2
local instance : Thirteen.vOne.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) :=
  Thirteen.primeOne.2.2
local instance : Thirteen.vTwo.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) :=
  Thirteen.primeTwo.2.2

set_option maxHeartbeats 1200000

/-- A linear expression in the original theta coordinates. -/
private abbrev midLinear (s b : ℤ) : O := (s : O) - (b : O) * theta

/-- Its residue after scalar clearing and substituting `eta = r`. -/
private def midLinearResidue (s b r : ℤ) : ℤ :=
  s * midD - b * (midC0 + r * midC1 + r ^ 2)

private theorem mid_eta_theta_identity :
    (midD : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ =
      midC0 + midC1 * xi + xi ^ 2 := by
  have hr := K28PrimeThree.root_cubic
  simp only [K28Cubic.cubA, K28Cubic.cubC] at hr
  simp only [midD, midC0, midC1, xi, xiD, K28Cubic.c1, K28Cubic.k]
  field_simp
  linear_combination ((6873035683991893674993858498 : K28Cubic.K) -
    AdjoinRoot.root K28Cubic.hQ) * hr

private theorem midLinearEtaCoeff (s b : ℤ) :
    midLinear s b * z midD = z s * z midD -
      z b * (z midC0 + z midC1 * eta + eta ^ 2) := by
  apply NumberField.RingOfIntegers.coe_injective (K := K28Cubic.K)
  change (midLinear s b : K28Cubic.K) * (midD : K28Cubic.K) =
    (s : K28Cubic.K) * (midD : K28Cubic.K) -
      (b : K28Cubic.K) * ((midC0 : K28Cubic.K) +
        (midC1 : K28Cubic.K) * xi + xi ^ 2)
  simp only [midLinear, z, map_sub, map_mul, map_intCast,
    K28PrimeThree.theta_coe, K28EtaGenerator.eta_coe]
  push_cast
  linear_combination -(b : K28Cubic.K) * mid_eta_theta_identity

private theorem map_int_not_mem {p : ℤ} {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {p})) {a : ℤ} (ha : ¬p ∣ a) :
    z a ∉ v.asIdeal := by
  letI := hv
  intro h
  exact ha (Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver v.asIdeal (Ideal.span {p}) a).mpr h))

private theorem midLinear_not_mem_of_eta_residue
    {p r : ℤ} {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {p})) (hr : eta - z r ∈ v.asIdeal)
    {s b : ℤ} (ha : ¬p ∣ midLinearResidue s b r) : midLinear s b ∉ v.asIdeal := by
  intro hm
  have hxD : midLinear s b * z midD ∈ v.asIdeal :=
    v.asIdeal.mul_mem_right _ hm
  rw [midLinearEtaCoeff] at hxD
  have hS : (z midC0 + z midC1 * eta + eta ^ 2) -
      z (midC0 + r * midC1 + r ^ 2) ∈ v.asIdeal := by
    have he : (z midC0 + z midC1 * eta + eta ^ 2) -
        z (midC0 + r * midC1 + r ^ 2) =
        (eta - z r) * (eta + z r + z midC1) := by
      simp only [z, map_add, map_sub, map_mul, map_pow]
      ring
    rw [he]
    exact v.asIdeal.mul_mem_right _ hr
  have hB : z (midLinearResidue s b r) ∈ v.asIdeal := by
    have hadd := v.asIdeal.add_mem hxD (v.asIdeal.mul_mem_left (z b) hS)
    convert hadd using 1 <;>
      simp only [midLinearResidue, z, map_add, map_sub, map_mul, map_pow] <;> ring
  exact map_int_not_mem hv ha hB

private theorem seven_eta_eq : Elkies28.K28PrimeSeven.eta = eta := by
  rfl

private theorem seven_eta_sub_three_mem : eta - z 3 ∈ Seven.vOne.asIdeal := by
  have h : eta + 4 ∈ Seven.vOne.asIdeal := by
    rw [Seven.vOne_eq_span]
    exact Ideal.subset_span (by simp [Seven.Qone, aeval_def, ← seven_eta_eq])
  have hp : (7 : O) ∈ Seven.vOne.asIdeal := by
    rw [Seven.vOne_eq_span]
    exact Ideal.subset_span (by simp)
  convert Seven.vOne.asIdeal.sub_mem h hp using 1 <;> simp [z] <;> ring

private theorem thirteen_eta_sub_four_mem : eta - z 4 ∈ Thirteen.vOne.asIdeal := by
  have h : eta + 9 ∈ Thirteen.vOne.asIdeal := by
    rw [Thirteen.vOne_eq_span]
    exact Ideal.subset_span (by simp [Thirteen.Qone, aeval_def])
  have hp : (13 : O) ∈ Thirteen.vOne.asIdeal := by
    rw [Thirteen.vOne_eq_span]
    exact Ideal.subset_span (by simp)
  convert Thirteen.vOne.asIdeal.sub_mem h hp using 1 <;> simp [z] <;> ring

private theorem seven_fibre_full (w : HeightOneSpectrum O)
    (hover : w.asIdeal.under ℤ = Ideal.span {(7 : ℤ)}) :
    w = Seven.vOne ∨ w = Seven.vTwo := by
  have hw : w.asIdeal ∈ (Ideal.span {(7 : ℤ)}).primesOver O :=
    ⟨w.isPrime, ⟨hover.symm⟩⟩
  rw [Seven.primesOverSeven_eq_pair] at hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with hw | hw
  · exact Or.inl (HeightOneSpectrum.ext hw)
  · exact Or.inr (HeightOneSpectrum.ext hw)

private theorem thirteen_fibre_full (w : HeightOneSpectrum O)
    (hover : w.asIdeal.under ℤ = Ideal.span {(13 : ℤ)}) :
    w = Thirteen.vOne ∨ w = Thirteen.vTwo := by
  have hw : w.asIdeal ∈ (Ideal.span {(13 : ℤ)}).primesOver O :=
    ⟨w.isPrime, ⟨hover.symm⟩⟩
  rw [Thirteen.primesOverThirteen_eq_pair] at hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with hw | hw
  · exact Or.inl (HeightOneSpectrum.ext hw)
  · exact Or.inr (HeightOneSpectrum.ext hw)

private theorem seven_linear_ne_quadratic : Seven.vOne ≠ Seven.vTwo := by
  intro h
  exact Seven.primeOne_ideal_ne_primeTwo_ideal (congrArg HeightOneSpectrum.asIdeal h)

private theorem thirteen_linear_ne_quadratic : Thirteen.vOne ≠ Thirteen.vTwo := by
  intro h
  exact Thirteen.primeOne_ideal_ne_primeTwo_ideal (congrArg HeightOneSpectrum.asIdeal h)

private theorem seven_linear_absNorm : Seven.vOne.asIdeal.absNorm = 7 ^ 1 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (7 : ℤ), Seven.vOne_inertia]
  norm_num

private theorem seven_quadratic_absNorm : Seven.vTwo.asIdeal.absNorm = 7 ^ 2 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (7 : ℤ), Seven.vTwo_inertia]
  norm_num

private theorem thirteen_linear_absNorm : Thirteen.vOne.asIdeal.absNorm = 13 ^ 1 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (13 : ℤ), Thirteen.vOne_inertia]
  norm_num

private theorem thirteen_quadratic_absNorm : Thirteen.vTwo.asIdeal.absNorm = 13 ^ 2 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (13 : ℤ), Thirteen.vTwo_inertia]
  norm_num

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [Module.Free ℤ R] [Module.Finite ℤ R]

/-- Exact residual count at the second place of a full two-prime fibre. -/
private theorem exists_exact_twoFibre_count (P Q : HeightOneSpectrum R)
    {p fP fQ a : ℕ} (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ fP) (hQN : Q.asIdeal.absNorm = p ^ fQ)
    {I : Ideal R} (hI : I ≠ 0) (ha : P.asIdeal ^ a ∣ I)
    (ha' : ¬P.asIdeal ^ (a + 1) ∣ I) :
    ∃ m, Q.asIdeal ^ m ∣ I ∧ (¬Q.asIdeal ^ (m + 1) ∣ I) ∧
      p ^ (fP * a + fQ * m) ∣ I.absNorm ∧
        (¬p ^ (fP * a + fQ * m + 1) ∣ I.absNorm) := by
  obtain ⟨J, hIJ⟩ := ha
  have hPJ : ¬P.asIdeal ∣ J := by
    intro h
    apply ha'
    rw [hIJ, pow_succ]
    exact mul_dvd_mul_left _ h
  have hJ0 : J ≠ 0 := fun hz => hI (by simp [hIJ, hz])
  obtain ⟨m, T, hQT, hJT⟩ := WfDvdMonoid.max_power_factor hJ0 Q.irreducible
  have hT0 : T ≠ 0 := fun hz => hJ0 (by simp [hJT, hz])
  have hPT : ¬P.asIdeal ∣ T := by
    intro h
    apply hPJ
    rw [hJT]
    exact dvd_mul_of_dvd_right h _
  have hQP : ¬Q.asIdeal ∣ P.asIdeal := by
    intro h
    exact hPQ (HeightOneSpectrum.ext
      (P.isMaximal.eq_of_le Q.isPrime.ne_top (Ideal.dvd_iff_le.mp h)))
  have hres : ¬Q.asIdeal ∣ P.asIdeal ^ a * T := by
    intro h
    exact hQP (Q.prime.dvd_of_dvd_pow ((Q.prime.dvd_or_dvd h).resolve_right hQT))
  have hI' : I = Q.asIdeal ^ m * (P.asIdeal ^ a * T) := by
    rw [hIJ, hJT, mul_left_comm]
  have hQ' : ¬Q.asIdeal ^ (m + 1) ∣ I := by
    rw [hI', pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m Q.prime.ne_zero)]
    exact hres
  have hNT : ¬p ∣ T.absNorm := by
    intro h
    obtain ⟨M, hM, hMbelow, hMT⟩ :=
      Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp T h
    have hMbot : M ≠ ⊥ := by
      intro hbot
      have hzero : M = 0 := hbot.trans Ideal.zero_eq_bot.symm
      rw [hzero, zero_dvd_iff] at hMT
      exact hT0 hMT
    let w : HeightOneSpectrum R := ⟨M, hM.isPrime, hMbot⟩
    have hwT : w.asIdeal ∣ T := hMT
    rcases hfull w hMbelow with hw | hw
    · exact hPT (by simpa only [hw] using hwT)
    · exact hQT (by simpa only [hw] using hwT)
  have hN : I.absNorm = p ^ (fP * a + fQ * m) * T.absNorm := by
    simp only [hIJ, hJT, map_mul, map_pow, hPN, hQN, pow_add, pow_mul, mul_assoc]
  refine ⟨m, ⟨P.asIdeal ^ a * T, hI'⟩, hQ', ⟨T.absNorm, hN⟩, ?_⟩
  rw [hN, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
  exact hNT

private theorem twoFibre_count_residual_of_dvd_norm (P Q : HeightOneSpectrum R)
    {p fP fQ a b : ℕ} (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ fP) (hQN : Q.asIdeal.absNorm = p ^ fQ)
    (hfQ : 0 < fQ) {x : R} (hx : x ≠ 0)
    (ha : x ∈ P.asIdeal ^ a) (ha' : x ∉ P.asIdeal ^ (a + 1))
    (hN : p ^ (fP * a + fQ * b) ∣ (Ideal.span {x}).absNorm)
    (hN' : ¬p ^ (fP * a + fQ * b + 1) ∣ (Ideal.span {x}).absNorm) :
    x ∈ Q.asIdeal ^ b ∧ x ∉ Q.asIdeal ^ (b + 1) := by
  have hI : (Ideal.span {x} : Ideal R) ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  obtain ⟨m, hm, hm', hd, hd'⟩ := exists_exact_twoFibre_count P Q hp hPQ hfull
    hPN hQN hI (Ideal.dvd_span_singleton.mpr ha)
    (fun h => ha' (Ideal.dvd_span_singleton.mp h))
  have hmb : m = b := Nat.eq_of_mul_eq_mul_left hfQ
    (Nat.add_left_cancel ((multiplicity_eq_of_dvd_of_not_dvd hd hd').symm.trans
      (multiplicity_eq_of_dvd_of_not_dvd hN hN')))
  subst m
  exact ⟨Ideal.dvd_span_singleton.mp hm, fun h => hm' (Ideal.dvd_span_singleton.mpr h)⟩

/-- Generic two-place `(1,2)` theorem.  If `x = p*y`, the genuine fibre is
`span p = P*Q`, `y` misses `P`, and `x` has exact norm digit five, then `x`
has exact orders one at `P` and two at `Q`. -/
theorem twoFibre_exact_one_two_of_quotient (P Q : HeightOneSpectrum R)
    {p : ℕ} (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ 1) (hQN : Q.asIdeal.absNorm = p ^ 2)
    (hpO : Ideal.span {(p : R)} = P.asIdeal * Q.asIdeal)
    {x y : R} (hy : y ≠ 0) (hxy : x = (p : R) * y) (hyP : y ∉ P.asIdeal)
    (hN : p ^ 5 ∣ (Ideal.span {x}).absNorm)
    (hN' : ¬p ^ 6 ∣ (Ideal.span {x}).absNorm) :
    x ∈ P.asIdeal ^ 1 ∧ x ∉ P.asIdeal ^ 2 ∧
      x ∈ Q.asIdeal ^ 2 ∧ x ∉ Q.asIdeal ^ 3 := by
  have hxI : Ideal.span {x} = Ideal.span {(p : R)} * Ideal.span {y} := by
    rw [hxy, Ideal.span_singleton_mul_span_singleton]
  have hnorm : (Ideal.span {x}).absNorm = p ^ 3 * (Ideal.span {y}).absNorm := by
    rw [hxI, hpO, map_mul, map_mul, hPN, hQN]
    ring
  have hNy : p ^ 2 ∣ (Ideal.span {y}).absNorm := by
    rw [hnorm] at hN
    apply (mul_dvd_mul_iff_left (pow_ne_zero 3 hp.ne_zero)).mp
    convert hN using 1 <;> ring
  have hNy' : ¬p ^ 3 ∣ (Ideal.span {y}).absNorm := by
    intro hn
    apply hN'
    rw [hnorm]
    have hh := mul_dvd_mul_left (p ^ 3) hn
    convert hh using 1 <;> ring
  have hyQ : y ∈ Q.asIdeal ^ 1 ∧ y ∉ Q.asIdeal ^ 2 := by
    have h := twoFibre_count_residual_of_dvd_norm (a := 0) (b := 1) P Q hp hPQ hfull
      hPN hQN (by norm_num) hy (by simp) (by simpa using hyP)
      (by simpa using hNy) (by simpa using hNy')
    simpa using h
  obtain ⟨T, hT⟩ := Ideal.dvd_span_singleton.mpr hyQ.1
  have hQT : ¬Q.asIdeal ∣ T := by
    intro h
    apply hyQ.2
    apply Ideal.dvd_span_singleton.mp
    rw [hT, pow_one, pow_two]
    exact mul_dvd_mul_left _ h
  have hPnotQ : ¬P.asIdeal ∣ Q.asIdeal := by
    intro h
    apply hPQ
    exact HeightOneSpectrum.ext
      (Q.isMaximal.eq_of_le P.isPrime.ne_top (Ideal.dvd_iff_le.mp h)).symm
  have hQnotP : ¬Q.asIdeal ∣ P.asIdeal := by
    intro h
    apply hPQ
    exact HeightOneSpectrum.ext
      (P.isMaximal.eq_of_le Q.isPrime.ne_top (Ideal.dvd_iff_le.mp h))
  have hxPQT : Ideal.span {x} = P.asIdeal * (Q.asIdeal ^ 2 * T) := by
    rw [hxy, ← Ideal.span_singleton_mul_span_singleton, hpO, hT]
    simp only [pow_one, pow_two]
    ac_rfl
  have hxQ : Ideal.span {x} = Q.asIdeal ^ 2 * (P.asIdeal * T) := by
    rw [hxPQT]
    ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Ideal.dvd_span_singleton.mp
    rw [hxPQT]
    exact ⟨Q.asIdeal ^ 2 * T, by simp only [pow_one]⟩
  · intro hm
    have hd := Ideal.dvd_span_singleton.mpr hm
    rw [hxPQT, pow_two, mul_dvd_mul_iff_left P.prime.ne_zero] at hd
    rcases P.prime.dvd_or_dvd hd with hdQ | hdT
    · exact hPnotQ (P.prime.dvd_of_dvd_pow hdQ)
    · apply hyP
      apply Ideal.dvd_span_singleton.mp
      rw [hT, pow_one]
      exact dvd_mul_of_dvd_right hdT _
  · apply Ideal.dvd_span_singleton.mp
    rw [hxQ]
    exact ⟨P.asIdeal * T, rfl⟩
  · intro hm
    have hd := Ideal.dvd_span_singleton.mpr hm
    have hpow : Q.asIdeal ^ 3 = Q.asIdeal ^ 2 * Q.asIdeal := by rw [pow_succ]
    rw [hxQ, hpow, mul_dvd_mul_iff_left (pow_ne_zero 2 Q.prime.ne_zero)] at hd
    exact (Q.prime.dvd_or_dvd hd).elim hQnotP hQT

/-- Common arbitrary-row wrapper for the actual degree-one/quadratic fibres. -/
private theorem scaledRaw_exact_of_divisible_aux
    (P Q : HeightOneSpectrum O) (p : ℕ) (r : ℤ) (hp : p.Prime)
    (hv : P.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum O,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ 1) (hQN : Q.asIdeal.absNorm = p ^ 2)
    (hpO : Ideal.span {(p : O)} = P.asIdeal * Q.asIdeal)
    (hr : eta - z r ∈ P.asIdeal) (a b : ℤ)
    (hb : (p : ℤ) ∣ b) (hs : (p : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(p : ℤ) ^ 2 ∣ midResidue a b r)
    (hN : p ^ 5 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm)
    (hN' : ¬p ^ 6 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm) :
    scaledRaw a b ∈ P.asIdeal ^ 1 ∧ scaledRaw a b ∉ P.asIdeal ^ 2 ∧
      scaledRaw a b ∈ Q.asIdeal ^ 2 ∧ scaledRaw a b ∉ Q.asIdeal ^ 3 := by
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨s', hs'⟩ := hs
  let y : O := midLinear s' b'
  have hxy : scaledRaw a b = (p : O) * y := by
    rw [scaledRaw, hs', hb']
    simp only [y, midLinear, z]
    push_cast
    ring
  have hy : y ≠ 0 := by
    intro h
    apply hx
    rw [hxy, h, mul_zero]
  have hyP : y ∉ P.asIdeal := by
    dsimp only [y]
    apply midLinear_not_mem_of_eta_residue hv hr
    intro hq
    apply hcert
    obtain ⟨t, ht⟩ := hq
    have hres : midResidue a b r = (p : ℤ) * midLinearResidue s' b' r := by
      simp only [midResidue, midLinearResidue]
      linear_combination midD * hs' - (midC0 + r * midC1 + r ^ 2) * hb'
    refine ⟨t, ?_⟩
    rw [hres, ht]
    ring
  exact twoFibre_exact_one_two_of_quotient P Q hp hPQ hfull hPN hQN hpO
    hy hxy hyP hN hN'

/-- Arbitrary `a,b`: in the divisible seven case, exact norm digit five and
nondivisibility of the transported residue by `7^2` give exact orders `(1,2)`. -/
theorem seven_scaledRaw_exact_of_divisible (a b : ℤ)
    (hb : (7 : ℤ) ∣ b) (hs : (7 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(7 : ℤ) ^ 2 ∣ midResidue a b 3)
    (hN : 7 ^ 5 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm)
    (hN' : ¬7 ^ 6 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm) :
    scaledRaw a b ∈ Seven.vOne.asIdeal ^ 1 ∧
      scaledRaw a b ∉ Seven.vOne.asIdeal ^ 2 ∧
      scaledRaw a b ∈ Seven.vTwo.asIdeal ^ 2 ∧
      scaledRaw a b ∉ Seven.vTwo.asIdeal ^ 3 := by
  exact scaledRaw_exact_of_divisible_aux Seven.vOne Seven.vTwo 7 3 (by norm_num)
    Seven.primeOne.2.2 seven_linear_ne_quadratic seven_fibre_full
    seven_linear_absNorm seven_quadratic_absNorm Seven.seven_ideal_factorization
    seven_eta_sub_three_mem a b hb hs hx hcert hN hN'

/-- Arbitrary `a,b`: in the divisible thirteen case, exact norm digit five and
nondivisibility of the transported residue by `13^2` give exact orders `(1,2)`. -/
theorem thirteen_scaledRaw_exact_of_divisible (a b : ℤ)
    (hb : (13 : ℤ) ∣ b) (hs : (13 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(13 : ℤ) ^ 2 ∣ midResidue a b 4)
    (hN : 13 ^ 5 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm)
    (hN' : ¬13 ^ 6 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm) :
    scaledRaw a b ∈ Thirteen.vOne.asIdeal ^ 1 ∧
      scaledRaw a b ∉ Thirteen.vOne.asIdeal ^ 2 ∧
      scaledRaw a b ∈ Thirteen.vTwo.asIdeal ^ 2 ∧
      scaledRaw a b ∉ Thirteen.vTwo.asIdeal ^ 3 := by
  exact scaledRaw_exact_of_divisible_aux Thirteen.vOne Thirteen.vTwo 13 4 (by norm_num)
    Thirteen.primeOne.2.2 thirteen_linear_ne_quadratic thirteen_fibre_full
    thirteen_linear_absNorm thirteen_quadratic_absNorm Thirteen.thirteen_ideal_factorization
    thirteen_eta_sub_four_mem a b hb hs hx hcert hN hN'

/-- Ideal-divisibility form used by `ScaledFactorization`, above seven. -/
theorem seven_quadratic_sq_dvd_span_of_divisible (a b : ℤ)
    (hb : (7 : ℤ) ∣ b) (hs : (7 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(7 : ℤ) ^ 2 ∣ midResidue a b 3)
    (hN : 7 ^ 5 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm)
    (hN' : ¬7 ^ 6 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm) :
    Seven.vTwo.asIdeal ^ 2 ∣ Ideal.span {scaledRaw a b} := by
  exact Ideal.dvd_span_singleton.mpr
    (seven_scaledRaw_exact_of_divisible a b hb hs hx hcert hN hN').2.2.1

/-- Ideal-divisibility form used by `ScaledFactorization`, above thirteen. -/
theorem thirteen_quadratic_sq_dvd_span_of_divisible (a b : ℤ)
    (hb : (13 : ℤ) ∣ b) (hs : (13 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(13 : ℤ) ^ 2 ∣ midResidue a b 4)
    (hN : 13 ^ 5 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm)
    (hN' : ¬13 ^ 6 ∣ (Ideal.span {scaledRaw a b} : Ideal O).absNorm) :
    Thirteen.vTwo.asIdeal ^ 2 ∣ Ideal.span {scaledRaw a b} := by
  exact Ideal.dvd_span_singleton.mpr
    (thirteen_scaledRaw_exact_of_divisible a b hb hs hx hcert hN hN').2.2.1

#print axioms twoFibre_exact_one_two_of_quotient
#print axioms seven_scaledRaw_exact_of_divisible
#print axioms thirteen_scaledRaw_exact_of_divisible
#print axioms seven_quadratic_sq_dvd_span_of_divisible
#print axioms thirteen_quadratic_sq_dvd_span_of_divisible

end
end Elkies28.NonScalar.QuadraticDivisibleLocal
