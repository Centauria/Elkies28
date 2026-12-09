import K28RowSixteenNorm
import K28SmallResidueThirteen
import K28PrimeFromLinearFactor
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

set_option maxHeartbeats 1200000

/-!
# Row 16 at the split places above 7, 11, and 13

The quadratic places have inertia degree two.  At each rational prime below,
the degree-one place does not contain the row-16 scaled raw element.  The
complete two-prime fibre and the absolute norm therefore determine the exact
power of the quadratic place: two at 7 and 13, and one at 11.
-/

open scoped Pointwise BigOperators nonZeroDivisors
open Polynomial hiding eta
open NumberField
namespace K28NonScalar.Row16Mid

open Elkies28 K28Cubic
open Elkies28.K28RowSixteen Elkies28.K28PrimeThree
open Elkies28.K28EtaGenerator
open Elkies28.K28SmallResidueTwo
open IsDedekindDomain UniqueFactorizationMonoid

noncomputable section

private abbrev O := 𝓞 K28Cubic.K
private abbrev z (a : ℤ) : O := algebraMap ℤ O a

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

local instance : Seven.vOne.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) :=
  Seven.primeOne.2.2
local instance : Seven.vTwo.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) :=
  Seven.primeTwo.2.2
local instance : Eleven.vOne.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) :=
  Eleven.primeOne.2.2
local instance : Eleven.vTwo.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) :=
  Eleven.primeTwo.2.2
local instance : Thirteen.vOne.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) :=
  Thirteen.primeOne.2.2
local instance : Thirteen.vTwo.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}) :=
  Thirteen.primeTwo.2.2

/-- The norm of the actual scaled raw row-16 element. -/
theorem norm_scaledRaw :
    Algebra.norm ℤ (scaledRaw (-14788602452739) 1) =
      Elkies28.K28RowSixteen.row16Norm := by
  rw [← row16_eq_scaledRaw]
  exact Elkies28.K28RowSixteen.norm_row16

/-- The scaled raw element is nonzero, as seen from its norm. -/
theorem scaledRaw_ne_zero : scaledRaw (-14788602452739) 1 ≠ 0 := by
  intro h
  have hn := congrArg (Algebra.norm ℤ) h
  rw [norm_scaledRaw, Algebra.norm_zero] at hn
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    cubA, cubC] at hn

/-- Absolute norm of the principal ideal used in all three local counts. -/
theorem absNorm_span_scaledRaw :
    (Ideal.span {scaledRaw (-14788602452739) 1} : Ideal O).absNorm =
      Elkies28.K28RowSixteen.row16Norm.natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_scaledRaw]

private theorem seven_pow_four_dvd_absNorm :
    7 ^ 4 ∣ (Ideal.span {scaledRaw (-14788602452739) 1} : Ideal O).absNorm := by
  rw [absNorm_span_scaledRaw]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    cubA, cubC]

private theorem not_seven_pow_five_dvd_absNorm :
    ¬7 ^ 5 ∣ (Ideal.span {scaledRaw (-14788602452739) 1} : Ideal O).absNorm := by
  rw [absNorm_span_scaledRaw]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    cubA, cubC]

private theorem eleven_pow_two_dvd_absNorm :
    11 ^ 2 ∣ (Ideal.span {scaledRaw (-14788602452739) 1} : Ideal O).absNorm := by
  rw [absNorm_span_scaledRaw]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    cubA, cubC]

private theorem not_eleven_pow_three_dvd_absNorm :
    ¬11 ^ 3 ∣ (Ideal.span {scaledRaw (-14788602452739) 1} : Ideal O).absNorm := by
  rw [absNorm_span_scaledRaw]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    cubA, cubC]

private theorem thirteen_pow_four_dvd_absNorm :
    13 ^ 4 ∣ (Ideal.span {scaledRaw (-14788602452739) 1} : Ideal O).absNorm := by
  rw [absNorm_span_scaledRaw]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    cubA, cubC]

private theorem not_thirteen_pow_five_dvd_absNorm :
    ¬13 ^ 5 ∣ (Ideal.span {scaledRaw (-14788602452739) 1} : Ideal O).absNorm := by
  rw [absNorm_span_scaledRaw]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    cubA, cubC]

/-- A rational integer in a prime above `p` is divisible by `p`. -/
private theorem map_int_not_mem {p : ℤ} {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {p})) {a : ℤ} (ha : ¬p ∣ a) :
    z a ∉ v.asIdeal := by
  letI := hv
  intro h
  exact ha (Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver v.asIdeal (Ideal.span {p}) a).mpr h))

/-- The common transport denominator for the genuine eta primes at 7, 11, 13. -/
private def midD : ℤ := -69043295714402138353376748510210837676894689434302674
private def midC0 : ℤ :=
  -477846132838016545483767311994021463925059998869756371697804672685402165684154843
private def midC1 : ℤ := 1286292667421777548566287022027195060870

/-- Characteristic-zero transport identity; no theta prime is selected. -/
private theorem mid_eta_theta_identity :
    (midD : K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ =
      midC0 + midC1 * xi + xi ^ 2 := by
  have hr := K28PrimeThree.root_cubic
  simp only [K28Cubic.cubA, K28Cubic.cubC] at hr
  simp only [midD, midC0, midC1, xi, xiD, K28Cubic.c1, K28Cubic.k]
  field_simp
  linear_combination ((6873035683991893674993858498 : K28Cubic.K) -
    AdjoinRoot.root K28Cubic.hQ) * hr

private theorem scaledRaw_mul_midD (a : ℤ) :
    scaledRaw a 1 * z midD = z a * z (midD * K28Cubic.c1) -
      (z (midD * K28Cubic.k + midC0) + z midC1 * eta + eta ^ 2) := by
  apply NumberField.RingOfIntegers.coe_injective (K := K28Cubic.K)
  change (scaledRaw a 1 : K28Cubic.K) * (midD : K28Cubic.K) =
    (a : K28Cubic.K) * ((midD * K28Cubic.c1 : ℤ) : K28Cubic.K) -
      (((midD * K28Cubic.k + midC0 : ℤ) : K28Cubic.K) +
        (midC1 : K28Cubic.K) * xi + xi ^ 2)
  simp only [scaledRaw, map_sub, map_mul, map_intCast, K28PrimeThree.theta_coe,
    K28EtaGenerator.eta_coe]
  push_cast
  linear_combination -mid_eta_theta_identity

/-- Nonmembership at a degree-one eta prime follows by transporting the element
back to an explicit integer.  Unlike a congruence-only argument, this does not
need to cancel the transport denominator. -/
private theorem scaledRaw_not_mem_of_eta_residue
    {p r : ℤ} {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {p})) (hr : eta - z r ∈ v.asIdeal)
    {a : ℤ}
    (ha : ¬p ∣ a * midD * K28Cubic.c1 -
      (midD * K28Cubic.k + midC0 + r * midC1 + r ^ 2)) :
    scaledRaw a 1 ∉ v.asIdeal := by
  intro hm
  have hxD : scaledRaw a 1 * z midD ∈ v.asIdeal :=
    v.asIdeal.mul_mem_right _ hm
  rw [scaledRaw_mul_midD] at hxD
  have hS : (z (midD * K28Cubic.k + midC0) + z midC1 * eta + eta ^ 2) -
      z (midD * K28Cubic.k + midC0 + r * midC1 + r ^ 2) ∈ v.asIdeal := by
    have he : (z (midD * K28Cubic.k + midC0) + z midC1 * eta + eta ^ 2) -
        z (midD * K28Cubic.k + midC0 + r * midC1 + r ^ 2) =
        (eta - z r) * (eta + z r + z midC1) := by
      simp only [z, map_add, map_sub, map_mul, map_pow]
      ring
    rw [he]
    exact v.asIdeal.mul_mem_right _ hr
  have hB : z (a * midD * K28Cubic.c1 -
      (midD * K28Cubic.k + midC0 + r * midC1 + r ^ 2)) ∈ v.asIdeal := by
    have hadd := v.asIdeal.add_mem hxD hS
    convert hadd using 1 <;>
      simp only [z, map_add, map_sub, map_mul, map_pow] <;> ring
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

private theorem eleven_eta_add_three_mem : eta - z (-3) ∈ Eleven.vOne.asIdeal := by
  have h : eta + 3 ∈ Eleven.vOne.asIdeal := by
    rw [Eleven.vOne_eq_span]
    exact Ideal.subset_span (by simp [Eleven.Qone, aeval_def])
  convert h using 1 <;> simp [z] <;> ring

private theorem thirteen_eta_sub_four_mem : eta - z 4 ∈ Thirteen.vOne.asIdeal := by
  have h : eta + 9 ∈ Thirteen.vOne.asIdeal := by
    rw [Thirteen.vOne_eq_span]
    exact Ideal.subset_span (by simp [Thirteen.Qone, aeval_def])
  have hp : (13 : O) ∈ Thirteen.vOne.asIdeal := by
    rw [Thirteen.vOne_eq_span]
    exact Ideal.subset_span (by simp)
  convert Thirteen.vOne.asIdeal.sub_mem h hp using 1 <;> simp [z] <;> ring

/-- At the degree-one place above 7, the row has local exponent zero. -/
theorem scaledRaw_not_mem_seven_linear :
    scaledRaw (-14788602452739) 1 ∉ Seven.vOne.asIdeal := by
  exact scaledRaw_not_mem_of_eta_residue Seven.primeOne.2.2
    seven_eta_sub_three_mem (by norm_num [midD, midC0, midC1, c1, k])

/-- At the degree-one place above 11, the row has local exponent zero. -/
theorem scaledRaw_not_mem_eleven_linear :
    scaledRaw (-14788602452739) 1 ∉ Eleven.vOne.asIdeal := by
  exact scaledRaw_not_mem_of_eta_residue Eleven.primeOne.2.2
    eleven_eta_add_three_mem (by norm_num [midD, midC0, midC1, c1, k])

/-- At the degree-one place above 13, the row has local exponent zero. -/
theorem scaledRaw_not_mem_thirteen_linear :
    scaledRaw (-14788602452739) 1 ∉ Thirteen.vOne.asIdeal := by
  exact scaledRaw_not_mem_of_eta_residue Thirteen.primeOne.2.2
    thirteen_eta_sub_four_mem (by norm_num [midD, midC0, midC1, c1, k])

/-- The two genuine height-one primes above 7 are exactly the registered ones. -/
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

/-- The two genuine height-one primes above 11 are exactly the registered ones. -/
private theorem eleven_fibre_full (w : HeightOneSpectrum O)
    (hover : w.asIdeal.under ℤ = Ideal.span {(11 : ℤ)}) :
    w = Eleven.vOne ∨ w = Eleven.vTwo := by
  have hw : w.asIdeal ∈ (Ideal.span {(11 : ℤ)}).primesOver O :=
    ⟨w.isPrime, ⟨hover.symm⟩⟩
  rw [Eleven.primesOverEleven_eq_pair] at hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with hw | hw
  · exact Or.inl (HeightOneSpectrum.ext hw)
  · exact Or.inr (HeightOneSpectrum.ext hw)

/-- The two genuine height-one primes above 13 are exactly the registered ones. -/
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

private theorem eleven_linear_ne_quadratic : Eleven.vOne ≠ Eleven.vTwo := by
  intro h
  exact Eleven.primeOne_ideal_ne_primeTwo_ideal (congrArg HeightOneSpectrum.asIdeal h)

private theorem thirteen_linear_ne_quadratic : Thirteen.vOne ≠ Thirteen.vTwo := by
  intro h
  exact Thirteen.primeOne_ideal_ne_primeTwo_ideal (congrArg HeightOneSpectrum.asIdeal h)

private theorem seven_linear_absNorm : Seven.vOne.asIdeal.absNorm = 7 ^ 1 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (7 : ℤ), Seven.vOne_inertia]
  norm_num

private theorem seven_quadratic_absNorm : Seven.vTwo.asIdeal.absNorm = 7 ^ 2 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (7 : ℤ), Seven.vTwo_inertia]
  norm_num

private theorem eleven_linear_absNorm : Eleven.vOne.asIdeal.absNorm = 11 ^ 1 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (11 : ℤ), Eleven.vOne_inertia]
  norm_num

private theorem eleven_quadratic_absNorm : Eleven.vTwo.asIdeal.absNorm = 11 ^ 2 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (11 : ℤ), Eleven.vTwo_inertia]
  norm_num

private theorem thirteen_linear_absNorm : Thirteen.vOne.asIdeal.absNorm = 13 ^ 1 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (13 : ℤ), Thirteen.vOne_inertia]
  norm_num

private theorem thirteen_quadratic_absNorm : Thirteen.vTwo.asIdeal.absNorm = 13 ^ 2 := by
  rw [← Ideal.natAbs_pow_inertiaDeg (13 : ℤ), Thirteen.vTwo_inertia]
  norm_num

/- A two-prime fibre with an exact contribution at `P` has its residual count at
`Q` detected by the absolute norm.  This is the general ideal calculation used
for the three specializations below. -/
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [Module.Free ℤ R] [Module.Finite ℤ R]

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

/-- Exact quadratic-prime membership above 7: exponent two, not three. -/
theorem scaledRaw_seven_quadratic_exact :
    scaledRaw (-14788602452739) 1 ∈ Seven.vTwo.asIdeal ^ 2 ∧
      scaledRaw (-14788602452739) 1 ∉ Seven.vTwo.asIdeal ^ 3 := by
  refine twoFibre_count_residual_of_dvd_norm (a := 0) (b := 2) Seven.vOne Seven.vTwo
    (by norm_num) seven_linear_ne_quadratic seven_fibre_full
    seven_linear_absNorm seven_quadratic_absNorm (by norm_num)
    scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_seven_linear) ?_ ?_
  · simpa using seven_pow_four_dvd_absNorm
  · simpa using not_seven_pow_five_dvd_absNorm

/-- Exact quadratic-prime membership above 11: exponent one, not two. -/
theorem scaledRaw_eleven_quadratic_exact :
    scaledRaw (-14788602452739) 1 ∈ Eleven.vTwo.asIdeal ∧
      scaledRaw (-14788602452739) 1 ∉ Eleven.vTwo.asIdeal ^ 2 := by
  have h := twoFibre_count_residual_of_dvd_norm (a := 0) (b := 1) Eleven.vOne Eleven.vTwo
    (by norm_num) eleven_linear_ne_quadratic eleven_fibre_full
    eleven_linear_absNorm eleven_quadratic_absNorm (by norm_num)
    scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_eleven_linear)
    (by simpa using eleven_pow_two_dvd_absNorm)
    (by simpa using not_eleven_pow_three_dvd_absNorm)
  simpa [pow_one] using h

/-- Exact quadratic-prime membership above 13: exponent two, not three. -/
theorem scaledRaw_thirteen_quadratic_exact :
    scaledRaw (-14788602452739) 1 ∈ Thirteen.vTwo.asIdeal ^ 2 ∧
      scaledRaw (-14788602452739) 1 ∉ Thirteen.vTwo.asIdeal ^ 3 := by
  refine twoFibre_count_residual_of_dvd_norm (a := 0) (b := 2) Thirteen.vOne Thirteen.vTwo
    (by norm_num) thirteen_linear_ne_quadratic thirteen_fibre_full
    thirteen_linear_absNorm thirteen_quadratic_absNorm (by norm_num)
    scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_thirteen_linear) ?_ ?_
  · simpa using thirteen_pow_four_dvd_absNorm
  · simpa using not_thirteen_pow_five_dvd_absNorm

/-- Ideal-divisibility form of the quadratic local contribution at 7. -/
theorem seven_quadratic_sq_dvd_span :
    Seven.vTwo.asIdeal ^ 2 ∣ Ideal.span {scaledRaw (-14788602452739) 1} :=
  Ideal.dvd_span_singleton.mpr scaledRaw_seven_quadratic_exact.1

/-- Ideal-divisibility form of the quadratic local contribution at 11. -/
theorem eleven_quadratic_dvd_span :
    Eleven.vTwo.asIdeal ∣ Ideal.span {scaledRaw (-14788602452739) 1} :=
  Ideal.dvd_span_singleton.mpr scaledRaw_eleven_quadratic_exact.1

/-- Ideal-divisibility form of the quadratic local contribution at 13. -/
theorem thirteen_quadratic_sq_dvd_span :
    Thirteen.vTwo.asIdeal ^ 2 ∣ Ideal.span {scaledRaw (-14788602452739) 1} :=
  Ideal.dvd_span_singleton.mpr scaledRaw_thirteen_quadratic_exact.1

/-- The degree-one prime above 7 does not divide the principal ideal. -/
theorem seven_linear_not_dvd_span :
    ¬Seven.vOne.asIdeal ∣ Ideal.span {scaledRaw (-14788602452739) 1} := by
  exact fun h => scaledRaw_not_mem_seven_linear (Ideal.dvd_span_singleton.mp h)

/-- The degree-one prime above 11 does not divide the principal ideal. -/
theorem eleven_linear_not_dvd_span :
    ¬Eleven.vOne.asIdeal ∣ Ideal.span {scaledRaw (-14788602452739) 1} := by
  exact fun h => scaledRaw_not_mem_eleven_linear (Ideal.dvd_span_singleton.mp h)

/-- The degree-one prime above 13 does not divide the principal ideal. -/
theorem thirteen_linear_not_dvd_span :
    ¬Thirteen.vOne.asIdeal ∣ Ideal.span {scaledRaw (-14788602452739) 1} := by
  exact fun h => scaledRaw_not_mem_thirteen_linear (Ideal.dvd_span_singleton.mp h)

/-- Local factor equality at the quadratic place above 7. -/
theorem seven_quadratic_intValuation :
    Seven.vTwo.intValuation (scaledRaw (-14788602452739) 1) =
      WithZero.exp (-(2 : ℤ)) := by
  exact Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    Seven.vTwo scaledRaw_ne_zero scaledRaw_seven_quadratic_exact.1
    (by simpa using scaledRaw_seven_quadratic_exact.2)

/-- Local factor equality at the quadratic place above 11. -/
theorem eleven_quadratic_intValuation :
    Eleven.vTwo.intValuation (scaledRaw (-14788602452739) 1) =
      WithZero.exp (-(1 : ℤ)) := by
  exact Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    Eleven.vTwo scaledRaw_ne_zero (by simpa using scaledRaw_eleven_quadratic_exact.1)
    scaledRaw_eleven_quadratic_exact.2

/-- Local factor equality at the quadratic place above 13. -/
theorem thirteen_quadratic_intValuation :
    Thirteen.vTwo.intValuation (scaledRaw (-14788602452739) 1) =
      WithZero.exp (-(2 : ℤ)) := by
  exact Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    Thirteen.vTwo scaledRaw_ne_zero scaledRaw_thirteen_quadratic_exact.1
    (by simpa using scaledRaw_thirteen_quadratic_exact.2)

/-- Fractional-ideal count used directly by global ideal/norm assembly at 7. -/
theorem seven_quadratic_count :
    FractionalIdeal.count K28Cubic.K Seven.vTwo
      (FractionalIdeal.spanSingleton O⁰
        (algebraMap O K28Cubic.K (scaledRaw (-14788602452739) 1))) = (2 : ℤ) := by
  exact Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    Seven.vTwo scaledRaw_ne_zero scaledRaw_seven_quadratic_exact.1
    (by simpa using scaledRaw_seven_quadratic_exact.2)

/-- Fractional-ideal count used directly by global ideal/norm assembly at 11. -/
theorem eleven_quadratic_count :
    FractionalIdeal.count K28Cubic.K Eleven.vTwo
      (FractionalIdeal.spanSingleton O⁰
        (algebraMap O K28Cubic.K (scaledRaw (-14788602452739) 1))) = (1 : ℤ) := by
  exact Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    Eleven.vTwo scaledRaw_ne_zero (by simpa using scaledRaw_eleven_quadratic_exact.1)
    scaledRaw_eleven_quadratic_exact.2

/-- Fractional-ideal count used directly by global ideal/norm assembly at 13. -/
theorem thirteen_quadratic_count :
    FractionalIdeal.count K28Cubic.K Thirteen.vTwo
      (FractionalIdeal.spanSingleton O⁰
        (algebraMap O K28Cubic.K (scaledRaw (-14788602452739) 1))) = (2 : ℤ) := by
  exact Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    Thirteen.vTwo scaledRaw_ne_zero scaledRaw_thirteen_quadratic_exact.1
    (by simpa using scaledRaw_thirteen_quadratic_exact.2)

/-- The degree-one local factor above 7 is one. -/
theorem seven_linear_intValuation :
    Seven.vOne.intValuation (scaledRaw (-14788602452739) 1) = 1 := by
  have h := Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    (n := 0) Seven.vOne scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_seven_linear)
  simpa using h

/-- The degree-one local factor above 11 is one. -/
theorem eleven_linear_intValuation :
    Eleven.vOne.intValuation (scaledRaw (-14788602452739) 1) = 1 := by
  have h := Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    (n := 0) Eleven.vOne scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_eleven_linear)
  simpa using h

/-- The degree-one local factor above 13 is one. -/
theorem thirteen_linear_intValuation :
    Thirteen.vOne.intValuation (scaledRaw (-14788602452739) 1) = 1 := by
  have h := Elkies28.ParityCertificate.intValuation_eq_exp_neg_of_mem_pow_not_mem_pow_succ
    (n := 0) Thirteen.vOne scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_thirteen_linear)
  simpa using h

/-- The degree-one fractional-ideal count above 7 is zero. -/
theorem seven_linear_count :
    FractionalIdeal.count K28Cubic.K Seven.vOne
      (FractionalIdeal.spanSingleton O⁰
        (algebraMap O K28Cubic.K (scaledRaw (-14788602452739) 1))) = (0 : ℤ) := by
  exact Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    (n := 0) Seven.vOne scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_seven_linear)

/-- The degree-one fractional-ideal count above 11 is zero. -/
theorem eleven_linear_count :
    FractionalIdeal.count K28Cubic.K Eleven.vOne
      (FractionalIdeal.spanSingleton O⁰
        (algebraMap O K28Cubic.K (scaledRaw (-14788602452739) 1))) = (0 : ℤ) := by
  exact Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    (n := 0) Eleven.vOne scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_eleven_linear)

/-- The degree-one fractional-ideal count above 13 is zero. -/
theorem thirteen_linear_count :
    FractionalIdeal.count K28Cubic.K Thirteen.vOne
      (FractionalIdeal.spanSingleton O⁰
        (algebraMap O K28Cubic.K (scaledRaw (-14788602452739) 1))) = (0 : ℤ) := by
  exact Elkies28.ParityCertificate.count_spanSingleton_algebraMap_eq_natCast_of_mem_pow_not_mem_pow_succ
    (n := 0) Thirteen.vOne scaledRaw_ne_zero (by simp)
    (by simpa using scaledRaw_not_mem_thirteen_linear)

#print sig K28NonScalar.Row16Mid.seven_quadratic_sq_dvd_span
#print sig K28NonScalar.Row16Mid.eleven_quadratic_dvd_span
#print sig K28NonScalar.Row16Mid.thirteen_quadratic_sq_dvd_span
#print sig K28NonScalar.Row16Mid.seven_linear_not_dvd_span
#print sig K28NonScalar.Row16Mid.eleven_linear_not_dvd_span
#print sig K28NonScalar.Row16Mid.thirteen_linear_not_dvd_span
#print sig K28NonScalar.Row16Mid.scaledRaw_seven_quadratic_exact
#print sig K28NonScalar.Row16Mid.scaledRaw_eleven_quadratic_exact
#print sig K28NonScalar.Row16Mid.scaledRaw_thirteen_quadratic_exact
#print sig K28NonScalar.Row16Mid.scaledRaw_not_mem_seven_linear
#print sig K28NonScalar.Row16Mid.scaledRaw_not_mem_eleven_linear
#print sig K28NonScalar.Row16Mid.scaledRaw_not_mem_thirteen_linear
#print sig K28NonScalar.Row16Mid.seven_quadratic_intValuation
#print sig K28NonScalar.Row16Mid.eleven_quadratic_intValuation
#print sig K28NonScalar.Row16Mid.thirteen_quadratic_intValuation
#print sig K28NonScalar.Row16Mid.seven_linear_intValuation
#print sig K28NonScalar.Row16Mid.eleven_linear_intValuation
#print sig K28NonScalar.Row16Mid.thirteen_linear_intValuation
#print sig K28NonScalar.Row16Mid.seven_quadratic_count
#print sig K28NonScalar.Row16Mid.eleven_quadratic_count
#print sig K28NonScalar.Row16Mid.thirteen_quadratic_count
#print sig K28NonScalar.Row16Mid.seven_linear_count
#print sig K28NonScalar.Row16Mid.eleven_linear_count
#print sig K28NonScalar.Row16Mid.thirteen_linear_count
#print axioms K28NonScalar.Row16Mid.seven_quadratic_sq_dvd_span
#print axioms K28NonScalar.Row16Mid.eleven_quadratic_dvd_span
#print axioms K28NonScalar.Row16Mid.thirteen_quadratic_sq_dvd_span
#print axioms K28NonScalar.Row16Mid.seven_linear_not_dvd_span
#print axioms K28NonScalar.Row16Mid.eleven_linear_not_dvd_span
#print axioms K28NonScalar.Row16Mid.thirteen_linear_not_dvd_span
#print axioms K28NonScalar.Row16Mid.scaledRaw_seven_quadratic_exact
#print axioms K28NonScalar.Row16Mid.scaledRaw_eleven_quadratic_exact
#print axioms K28NonScalar.Row16Mid.scaledRaw_thirteen_quadratic_exact
#print axioms K28NonScalar.Row16Mid.scaledRaw_not_mem_seven_linear
#print axioms K28NonScalar.Row16Mid.scaledRaw_not_mem_eleven_linear
#print axioms K28NonScalar.Row16Mid.scaledRaw_not_mem_thirteen_linear
#print axioms K28NonScalar.Row16Mid.seven_quadratic_intValuation
#print axioms K28NonScalar.Row16Mid.eleven_quadratic_intValuation
#print axioms K28NonScalar.Row16Mid.thirteen_quadratic_intValuation
#print axioms K28NonScalar.Row16Mid.seven_linear_intValuation
#print axioms K28NonScalar.Row16Mid.eleven_linear_intValuation
#print axioms K28NonScalar.Row16Mid.thirteen_linear_intValuation
#print axioms K28NonScalar.Row16Mid.seven_quadratic_count
#print axioms K28NonScalar.Row16Mid.eleven_quadratic_count
#print axioms K28NonScalar.Row16Mid.thirteen_quadratic_count
#print axioms K28NonScalar.Row16Mid.seven_linear_count
#print axioms K28NonScalar.Row16Mid.eleven_linear_count
#print axioms K28NonScalar.Row16Mid.thirteen_linear_count

end
end K28NonScalar.Row16Mid
