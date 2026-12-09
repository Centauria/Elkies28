import K28RowSixteenNorm
import K28Special
import K28MaximalClosure
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

open scoped Pointwise BigOperators

namespace K28NonScalar.Row16TwoThree

open Elkies28 Elkies28.K28Special K28Cubic
open Elkies28.K28RowSixteen Elkies28.K28PrimeThree
open Elkies28.K28DyadicRelation Elkies28.K28PrimeTwo
open Elkies28.K28GlobalPrime Elkies28.K28Column
open Elkies28.K28Special.Two K28NonScalar
open NumberField IsDedekindDomain Polynomial

set_option maxRecDepth 4000

noncomputable section

private abbrev O := NumberField.RingOfIntegers K28Cubic.K

local instance : dyadicThetaIdeal.IsPrime := isPrime_dyadicThetaIdeal
local instance : thetaAddOneIdeal.IsPrime := thetaAddOneIdeal_mem.1
local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  ((Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (by norm_num : Prime (2 : ℤ))).isMaximal (by simp)

/- The following general fibre count is kept here so this certificate depends
only on registered, already auditable project modules. -/
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [Module.Free ℤ R] [Module.Finite ℤ R]

private theorem exists_exact_twoFibre_count (P Q : HeightOneSpectrum R) {p fP fQ a : ℕ}
    (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ fP) (hQN : Q.asIdeal.absNorm = p ^ fQ)
    {I : Ideal R} (hI : I ≠ 0) (ha : P.asIdeal ^ a ∣ I)
    (ha' : ¬P.asIdeal ^ (a + 1) ∣ I) :
    ∃ m, Q.asIdeal ^ m ∣ I ∧ (¬Q.asIdeal ^ (m + 1) ∣ I) ∧
      p ^ (fP * a + fQ * m) ∣ I.absNorm ∧ (¬p ^ (fP * a + fQ * m + 1) ∣ I.absNorm) := by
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
    obtain ⟨M, hM, hMbelow, hMT⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp T h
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

private theorem twoFibre_count_residual (P Q : HeightOneSpectrum R) {p fP fQ a b : ℕ}
    (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ fP) (hQN : Q.asIdeal.absNorm = p ^ fQ) (hfQ : 0 < fQ)
    {x : R} (hx : x ≠ 0) (ha : x ∈ P.asIdeal ^ a) (ha' : x ∉ P.asIdeal ^ (a + 1))
    (hN : multiplicity p (Ideal.span {x}).absNorm = fP * a + fQ * b) :
    x ∈ Q.asIdeal ^ b ∧ x ∉ Q.asIdeal ^ (b + 1) := by
  have hI : (Ideal.span {x} : Ideal R) ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  obtain ⟨m, hm, hm', hd, hd'⟩ := exists_exact_twoFibre_count P Q hp hPQ hfull hPN hQN hI
    (Ideal.dvd_span_singleton.mpr ha) (fun h => ha' (Ideal.dvd_span_singleton.mp h))
  have hmb : m = b := Nat.eq_of_mul_eq_mul_left hfQ
    (Nat.add_left_cancel ((multiplicity_eq_of_dvd_of_not_dvd hd hd').symm.trans hN))
  subst m
  exact ⟨Ideal.dvd_span_singleton.mp hm, fun h => hm' (Ideal.dvd_span_singleton.mpr h)⟩

private theorem twoFibre_count_residual_of_dvd_norm (P Q : HeightOneSpectrum R)
    {p fP fQ a b : ℕ} (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ fP) (hQN : Q.asIdeal.absNorm = p ^ fQ) (hfQ : 0 < fQ)
    {x : R} (hx : x ≠ 0) (ha : x ∈ P.asIdeal ^ a) (ha' : x ∉ P.asIdeal ^ (a + 1))
    (hN : p ^ (fP * a + fQ * b) ∣ (Ideal.span {x}).absNorm)
    (hN' : ¬p ^ (fP * a + fQ * b + 1) ∣ (Ideal.span {x}).absNorm) :
    x ∈ Q.asIdeal ^ b ∧ x ∉ Q.asIdeal ^ (b + 1) :=
  twoFibre_count_residual P Q hp hPQ hfull hPN hQN hfQ hx ha ha'
    (multiplicity_eq_of_dvd_of_not_dvd hN hN')

private theorem scaled_eq_row16 :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 = row16 :=
  row16_eq_scaledRaw.symm

/-- The norm used below is the norm of the actual scaled raw element. -/
theorem norm_scaledRaw_row16 :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1) = row16Norm := by
  rw [scaled_eq_row16, norm_row16]

theorem scaledRaw_row16_ne_zero :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ≠ 0 := by
  intro h
  have hn := congrArg (Algebra.norm ℤ) h
  rw [norm_scaledRaw_row16, Algebra.norm_zero] at hn
  norm_num [row16Norm, row16Constant, cubA, cubC] at hn

theorem absNorm_span_scaledRaw_row16 :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1}).absNorm =
      row16Norm.natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_scaledRaw_row16]

/-- Independent norm arithmetic: the dyadic valuation is exactly twenty. -/
theorem two_pow_twenty_dvd_absNorm_span_scaledRaw_row16 :
    2 ^ 20 ∣ (Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1}).absNorm := by
  rw [absNorm_span_scaledRaw_row16]
  norm_num [row16Norm, row16Constant, cubA, cubC]

theorem not_two_pow_twenty_one_dvd_absNorm_span_scaledRaw_row16 :
    ¬2 ^ 21 ∣ (Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1}).absNorm := by
  rw [absNorm_span_scaledRaw_row16]
  norm_num [row16Norm, row16Constant, cubA, cubC]

/-- Independent norm arithmetic: the valuation at three is exactly one. -/
theorem three_dvd_absNorm_span_scaledRaw_row16 :
    3 ∣ (Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1}).absNorm := by
  rw [absNorm_span_scaledRaw_row16]
  norm_num [row16Norm, row16Constant, cubA, cubC]

theorem not_nine_dvd_absNorm_span_scaledRaw_row16 :
    ¬3 ^ 2 ∣ (Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1}).absNorm := by
  rw [absNorm_span_scaledRaw_row16]
  norm_num [row16Norm, row16Constant, cubA, cubC]

private theorem dyadicThetaPrime_ne_thetaAddOnePrime_local :
    dyadicThetaPrime ≠ thetaAddOnePrime := by
  intro h
  have hi : dyadicThetaIdeal = thetaAddOneIdeal := congrArg HeightOneSpectrum.asIdeal h
  have ht : theta ∈ thetaAddOneIdeal := by
    rw [← hi]
    exact theta_mem_dyadicThetaIdeal
  have hsub := thetaAddOneIdeal.sub_mem thetaAddOne_mem ht
  have hone : (1 : O) ∈ thetaAddOneIdeal := by simpa using hsub
  exact thetaAddOnePrime.isPrime.ne_top (thetaAddOneIdeal.eq_top_iff_one.mpr hone)

private theorem dyadicThetaIdeal_ne_thetaAddOneIdeal_local :
    dyadicThetaIdeal ≠ thetaAddOneIdeal := by
  intro h
  apply dyadicThetaPrime_ne_thetaAddOnePrime_local
  exact HeightOneSpectrum.ext h

private theorem primesOver_two_eq_dyadic_pair_local :
    ((Ideal.span {(2 : ℤ)}).primesOver O : Set (Ideal O)) =
      {dyadicThetaIdeal, thetaAddOneIdeal} := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact dyadicThetaIdeal_mem_primesOver_two
    · exact thetaAddOneIdeal_mem
  · rw [← Nat.card_coe_set_eq, Elkies28.K28PrimeTwo.card_primesOver_two,
      Set.ncard_pair dyadicThetaIdeal_ne_thetaAddOneIdeal_local]
  · exact IsDedekindDomain.primesOver_finite (Ideal.span {(2 : ℤ)}) O

private theorem dyadicTheta_isUnramifiedAt_local :
    Algebra.IsUnramifiedAt ℤ dyadicThetaIdeal := by
  apply (not_dvd_differentIdeal_iff (A := ℤ) (B := O)).mp
  intro hdvd
  have hnot : aeval theta (derivative (minpoly ℤ theta)) ∉ dyadicThetaIdeal := by
    intro hd
    have hdeq : aeval theta (derivative (minpoly ℤ theta)) =
        3 * theta ^ 2 + (K28Cubic.cubA : O) := by
      apply RingOfIntegers.coe_injective
      change ((aeval theta (derivative (minpoly ℤ theta)) : O) : K28Cubic.K) = _
      rw [coe_aeval_derivative_theta]
      simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, theta_coe]
    rw [hdeq] at hd
    have hA : (K28Cubic.cubA : O) ∈ dyadicThetaIdeal := by
      have ht2 : theta ^ 2 ∈ dyadicThetaIdeal := by
        rw [pow_two]
        exact mul_mem theta_mem_dyadicThetaIdeal theta_mem_dyadicThetaIdeal
      have ht : 3 * theta ^ 2 ∈ dyadicThetaIdeal :=
        dyadicThetaIdeal.mul_mem_left 3 ht2
      have hs := dyadicThetaIdeal.sub_mem hd ht
      simpa using hs
    have h2 : (2 : O) ∈ dyadicThetaIdeal := two_mem_dyadicThetaIdeal
    have hodd : K28Cubic.cubA =
        2 * (-17838011036067134742251740630523149111937982499714628002) + 1 := by
      norm_num [K28Cubic.cubA]
    have hodd' : (K28Cubic.cubA : O) =
        2 * (-17838011036067134742251740630523149111937982499714628002 : O) + 1 := by
      exact_mod_cast hodd
    rw [hodd'] at hA
    have hz : (2 : O) *
        (-17838011036067134742251740630523149111937982499714628002 : O) ∈
        dyadicThetaIdeal := dyadicThetaIdeal.mul_mem_right _ h2
    have hs := dyadicThetaIdeal.sub_mem hA hz
    have hone : (1 : O) ∈ dyadicThetaIdeal := by simpa using hs
    exact isPrime_dyadicThetaIdeal.ne_top (dyadicThetaIdeal.eq_top_iff_one.mpr hone)
  exact hnot (Ideal.dvd_iff_le.mp hdvd
    (aeval_derivative_mem_differentIdeal ℤ ℚ K28Cubic.K theta theta_generates))

private theorem dyadicTheta_ramification_local :
    dyadicThetaIdeal.ramificationIdx ℤ = 1 := by
  letI : Algebra.IsUnramifiedAt ℤ dyadicThetaIdeal := dyadicTheta_isUnramifiedAt_local
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

private theorem thetaAddOne_not_unramifiedAt_local :
    ¬Algebra.IsUnramifiedAt ℤ thetaAddOneIdeal := by
  intro hu
  have hn : ¬(2 : ℤ) ∣ NumberField.discr K28Cubic.K := by
    apply (NumberField.not_dvd_discr_iff_forall_mem K28Cubic.K O
      (by norm_num : Prime (2 : ℤ))).mpr
    intro R hR h2
    have hm : R ∈ (Ideal.span {(2 : ℤ)}).primesOver O :=
      ⟨hR, (Ideal.liesOver_span_iff hR.ne_top (by norm_num)).mpr h2⟩
    rw [primesOver_two_eq_dyadic_pair_local] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact dyadicTheta_isUnramifiedAt_local
    · exact hu
  apply hn
  rw [← Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr]
  norm_num [K28Cubic.Dfield]

private theorem thetaAddOne_ramification_local :
    thetaAddOneIdeal.ramificationIdx ℤ = 2 := by
  have hfactor : Ideal.span {(2 : O)} =
      dyadicThetaIdeal ^ dyadicThetaIdeal.ramificationIdx ℤ *
        thetaAddOneIdeal ^ thetaAddOneIdeal.ramificationIdx ℤ := by
    have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
      (R := O) (S := ℤ) (p := Ideal.span {(2 : ℤ)}) (by simp)
    rw [Ideal.map_span] at hmap
    simp only [Set.image_singleton, map_ofNat] at hmap
    simpa [primesOver_two_eq_dyadic_pair_local,
      dyadicThetaIdeal_ne_thetaAddOneIdeal_local] using hmap
  have hn := congrArg Ideal.absNorm hfactor
  rw [← Nat.cast_ofNat] at hn
  letI : thetaAddOneIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := thetaAddOneIdeal_mem.2
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, K28Cubic.finrank_K,
    map_mul, map_pow, map_pow, absNorm_dyadicThetaIdeal,
    ← Ideal.pow_inertiaDeg 2 thetaAddOneIdeal, ← pow_mul, ← pow_add] at hn
  have he : 1 + thetaAddOneIdeal.inertiaDeg ℤ *
      thetaAddOneIdeal.ramificationIdx ℤ = 3 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa [dyadicTheta_ramification_local] using hn.symm
  have hprod : thetaAddOneIdeal.inertiaDeg ℤ *
      thetaAddOneIdeal.ramificationIdx ℤ = 2 := by omega
  have hrle : thetaAddOneIdeal.ramificationIdx ℤ ≤ 2 := by
    apply Nat.le_of_dvd (by decide : 0 < 2)
    exact ⟨thetaAddOneIdeal.inertiaDeg ℤ, by rw [mul_comm]; exact hprod.symm⟩
  have hrne : thetaAddOneIdeal.ramificationIdx ℤ ≠ 1 := by
    intro hr
    letI : Algebra.IsUnramifiedAt ℤ thetaAddOneIdeal := by
      apply (Ideal.ramificationIdx_eq_one_iff (q := thetaAddOneIdeal) (R := ℤ)).mp
      rw [hr]
    exact thetaAddOne_not_unramifiedAt_local inferInstance
  have hr0 : thetaAddOneIdeal.ramificationIdx ℤ ≠ 0 := by
    intro hr
    rw [hr, mul_zero] at hprod
    norm_num at hprod
  omega

private theorem span_two_eq_sq_mul_local : Ideal.span {(2 : O)} =
    thetaAddOneIdeal ^ 2 * dyadicThetaIdeal := by
  have hfactor : Ideal.span {(2 : O)} =
      dyadicThetaIdeal ^ dyadicThetaIdeal.ramificationIdx ℤ *
        thetaAddOneIdeal ^ thetaAddOneIdeal.ramificationIdx ℤ := by
    have hmap := Ideal.map_algebraMap_eq_finsetProd_pow
      (R := O) (S := ℤ) (p := Ideal.span {(2 : ℤ)}) (by simp)
    rw [Ideal.map_span] at hmap
    simp only [Set.image_singleton, map_ofNat] at hmap
    simpa [primesOver_two_eq_dyadic_pair_local,
      dyadicThetaIdeal_ne_thetaAddOneIdeal_local] using hmap
  rw [dyadicTheta_ramification_local, thetaAddOne_ramification_local] at hfactor
  simp only [pow_one] at hfactor
  rw [hfactor]
  ac_rfl

private theorem scaled_not_mem_dyadicThetaIdeal :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ dyadicThetaIdeal := by
  rw [scaled_eq_row16]
  intro h
  have hsO : (row16Constant : O) ∈ dyadicThetaIdeal := by
    have hm := dyadicThetaIdeal.add_mem h theta_mem_dyadicThetaIdeal
    simpa only [row16, sub_add_cancel] using hm
  letI : dyadicThetaIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    dyadicThetaIdeal_mem_primesOver_two.2
  have hu : row16Constant ∈ Ideal.under ℤ dyadicThetaIdeal :=
    (Ideal.mem_under ℤ dyadicThetaIdeal).2 (by simpa using hsO)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(2 : ℤ)}) (P := dyadicThetaIdeal),
    Ideal.mem_span_singleton] at hu
  norm_num [row16Constant] at hu

/-- The simple dyadic fibre has exponent zero. -/
theorem scaledRaw_row16_not_dvd_dyadicThetaIdeal :
    ¬dyadicThetaIdeal ∣
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} := by
  rw [Ideal.dvd_span_singleton]
  exact scaled_not_mem_dyadicThetaIdeal

private theorem thetaAddOne_absNorm : thetaAddOneIdeal.absNorm = 2 := by
  have hn := congrArg Ideal.absNorm span_two_eq_sq_mul_local
  rw [← Nat.cast_ofNat] at hn
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, K28Cubic.finrank_K,
    map_mul, map_pow, absNorm_dyadicThetaIdeal] at hn
  norm_num at hn ⊢
  nlinarith

/-- Absolute norm of the ramified dyadic height-one prime. -/
theorem thetaAddOnePrime_absNorm :
    Elkies28.K28Special.Two.thetaAddOnePrime.asIdeal.absNorm = 2 := by
  change thetaAddOneIdeal.absNorm = 2
  exact thetaAddOne_absNorm

private theorem primesOver_two_complete (w : HeightOneSpectrum O)
    (hw : w.asIdeal.under ℤ = Ideal.span {(2 : ℤ)}) :
    w = dyadicThetaPrime ∨ w = thetaAddOnePrime := by
  have hm : w.asIdeal ∈ (Ideal.span {(2 : ℤ)}).primesOver O :=
    ⟨w.isPrime, ⟨hw.symm⟩⟩
  rw [primesOver_two_eq_dyadic_pair_local] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with h | h
  · exact Or.inl (HeightOneSpectrum.ext h)
  · exact Or.inr (HeightOneSpectrum.ext h)

/-- At two, the actual scaled element has order twenty at the ramified prime. -/
theorem scaledRaw_row16_at_thetaAddOneIdeal :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∈ thetaAddOneIdeal ^ 20 ∧
      Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ thetaAddOneIdeal ^ 21 := by
  have hx := twoFibre_count_residual_of_dvd_norm dyadicThetaPrime thetaAddOnePrime
    (x := Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1)
    (fP := 1) (fQ := 1) (a := 0) (b := 20)
    Nat.prime_two dyadicThetaPrime_ne_thetaAddOnePrime_local primesOver_two_complete
    (by simpa using absNorm_dyadicThetaIdeal)
    (by
      change thetaAddOneIdeal.absNorm = 2 ^ 1
      simpa using thetaAddOne_absNorm)
    (by norm_num) scaledRaw_row16_ne_zero
    (by simp) (by simpa using scaled_not_mem_dyadicThetaIdeal)
    (by simpa using two_pow_twenty_dvd_absNorm_span_scaledRaw_row16)
    (by simpa using not_two_pow_twenty_one_dvd_absNorm_span_scaledRaw_row16)
  refine ⟨hx.1, ?_⟩
  change scaledRaw (-14788602452739) 1 ∉ thetaAddOnePrime.asIdeal ^ 21
  exact hx.2

/-- Ideal-divisibility form of the exact dyadic order. -/
theorem thetaAddOneIdeal_pow_twenty_dvd_span_scaledRaw_row16 :
    thetaAddOneIdeal ^ 20 ∣
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} := by
  exact Ideal.dvd_span_singleton.2 scaledRaw_row16_at_thetaAddOneIdeal.1

theorem not_thetaAddOneIdeal_pow_twenty_one_dvd_span_scaledRaw_row16 :
    ¬thetaAddOneIdeal ^ 21 ∣
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} := by
  rw [Ideal.dvd_span_singleton]
  exact scaledRaw_row16_at_thetaAddOneIdeal.2

/-- A genuine local ideal equality above two, with neither dyadic prime left
in the complementary factor. -/
theorem span_scaledRaw_row16_dyadic_factorization :
    ∃ J : Ideal O,
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} =
        thetaAddOneIdeal ^ 20 * J ∧
      ¬thetaAddOneIdeal ∣ J ∧ ¬dyadicThetaIdeal ∣ J := by
  obtain ⟨J, hJ⟩ := thetaAddOneIdeal_pow_twenty_dvd_span_scaledRaw_row16
  refine ⟨J, hJ, ?_, ?_⟩
  · intro hRJ
    apply not_thetaAddOneIdeal_pow_twenty_one_dvd_span_scaledRaw_row16
    rw [hJ, pow_succ]
    exact mul_dvd_mul_left _ hRJ
  · intro hSJ
    apply scaledRaw_row16_not_dvd_dyadicThetaIdeal
    rw [hJ]
    exact dvd_mul_of_dvd_right hSJ _

private theorem theta_sub_mem_globalPrime_three (t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0) :
    theta - (t : O) ∈
      (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal := by
  change theta - (t : O) ∈
    (Elkies28.K28GlobalPrime.primeOver 3 t
      Elkies28.K28PrimeThree.not_three_dvd_exponent ht).1
  rw [Elkies28.K28GlobalPrime.primeOver_eq_span 3 t
    Elkies28.K28PrimeThree.not_three_dvd_exponent ht]
  apply Ideal.subset_span
  simp [Elkies28.K28GlobalPrime.linearLift]

private theorem globalPrime_three_under (t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0) :
    (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal.under ℤ =
      Ideal.span {(3 : ℤ)} := by
  exact (Elkies28.K28GlobalPrime.primeOver 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).2.2.over.symm

private theorem intCast_mem_globalPrime_three (t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0) (z : ℤ) (hz : 3 ∣ z) :
    (z : O) ∈
      (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal := by
  have hu : z ∈
      (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal.under ℤ := by
    rw [globalPrime_three_under, Ideal.mem_span_singleton]
    exact hz
  exact (Ideal.mem_under ℤ _).1 hu

private theorem globalPrime_three_absNorm (t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0) :
    (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal.absNorm = 3 := by
  change (Elkies28.K28GlobalPrime.primeOver 3 t
    Elkies28.K28PrimeThree.not_three_dvd_exponent ht).1.absNorm = 3
  letI : (Elkies28.K28GlobalPrime.primeOver 3 t
      Elkies28.K28PrimeThree.not_three_dvd_exponent ht).1.LiesOver
      (Ideal.span {(3 : ℤ)}) :=
    (Elkies28.K28GlobalPrime.primeOver 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).2.2
  rw [← Ideal.pow_inertiaDeg 3
    (Elkies28.K28GlobalPrime.primeOver 3 t
      Elkies28.K28PrimeThree.not_three_dvd_exponent ht).1,
    Elkies28.K28GlobalPrime.primeOver_inertia 3 t
      Elkies28.K28PrimeThree.not_three_dvd_exponent ht, pow_one]

private theorem scaled_not_mem_globalPrime_three_of_not_dvd (t : ℤ)
    (ht : Elkies28.K28GlobalPrime.hEval 3 (t : ZMod 3) = 0) (hdiv : ¬3 ∣ row16Constant - t) :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∉
      (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal := by
  rw [scaled_eq_row16]
  intro h
  have hsum := (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal.add_mem
    h (theta_sub_mem_globalPrime_three t ht)
  have hint : ((row16Constant - t : ℤ) : O) ∈
      (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal := by
    convert hsum using 1 <;> simp only [row16] <;> push_cast <;> ring
  have hu : row16Constant - t ∈
      (Elkies28.K28GlobalPrime.prime 3 t Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal.under ℤ :=
    (Ideal.mem_under ℤ _).2 (by simpa using hint)
  rw [globalPrime_three_under, Ideal.mem_span_singleton] at hu
  exact hdiv hu

private theorem scaled_mem_globalPrime_three_zero
    (ht : Elkies28.K28GlobalPrime.hEval 3 ((0 : ℤ) : ZMod 3) = 0) :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∈
      (Elkies28.K28GlobalPrime.prime 3 0 Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal := by
  rw [scaled_eq_row16]
  have hs := intCast_mem_globalPrime_three 0 ht row16Constant (by norm_num [row16Constant])
  have hθ : theta ∈
      (Elkies28.K28GlobalPrime.prime 3 0 Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal := by
    simpa using theta_sub_mem_globalPrime_three 0 ht
  exact (Elkies28.K28GlobalPrime.prime 3 0 Elkies28.K28PrimeThree.not_three_dvd_exponent ht).asIdeal.sub_mem hs hθ

/-- At three, scaled belongs to the prime corresponding to theta-root zero. -/
theorem scaledRaw_row16_mem_column004 :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∈ column004.prime.asIdeal := by
  exact scaled_mem_globalPrime_three_zero (by decide)

theorem column004_prime_dvd_span_scaledRaw_row16 :
    column004.prime.asIdeal ∣
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} := by
  exact Ideal.dvd_span_singleton.2 scaledRaw_row16_mem_column004

/-- Exact norm excludes the square at the occupied split prime. -/
private theorem column004_absNorm : column004.prime.asIdeal.absNorm = 3 := by
  exact globalPrime_three_absNorm 0 (by decide)

theorem scaledRaw_row16_not_mem_column004_sq :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ column004.prime.asIdeal ^ 2 := by
  intro h
  have hd := Ideal.absNorm_dvd_norm_of_mem h
  rw [norm_scaledRaw_row16] at hd
  have hn : ((3 ^ 2 : ℕ) : ℤ) ∣ row16Norm := by
    simpa only [map_pow, column004_absNorm, Nat.cast_pow] using hd
  norm_num [row16Norm, row16Constant, cubA, cubC] at hn

theorem not_column004_prime_sq_dvd_span_scaledRaw_row16 :
    ¬column004.prime.asIdeal ^ 2 ∣
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} := by
  rw [Ideal.dvd_span_singleton]
  exact scaledRaw_row16_not_mem_column004_sq

/-- The other two split primes at three do not occur. -/
theorem scaledRaw_row16_not_mem_column003 :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ column003.prime.asIdeal := by
  exact scaled_not_mem_globalPrime_three_of_not_dvd 1 (by decide) (by norm_num [row16Constant])

theorem scaledRaw_row16_not_mem_column002 :
    Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1 ∉ column002.prime.asIdeal := by
  exact scaled_not_mem_globalPrime_three_of_not_dvd 2 (by decide) (by norm_num [row16Constant])

theorem not_column003_prime_dvd_span_scaledRaw_row16 :
    ¬column003.prime.asIdeal ∣
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} := by
  rw [Ideal.dvd_span_singleton]
  exact scaledRaw_row16_not_mem_column003

theorem not_column002_prime_dvd_span_scaledRaw_row16 :
    ¬column002.prime.asIdeal ∣
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} := by
  rw [Ideal.dvd_span_singleton]
  exact scaledRaw_row16_not_mem_column002

/-- A genuine local ideal equality above three: precisely the theta-root-zero
prime occurs, to the first power. -/
theorem span_scaledRaw_row16_three_factorization :
    ∃ J : Ideal O,
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw (-14788602452739) 1} =
        column004.prime.asIdeal * J ∧
      ¬column004.prime.asIdeal ∣ J ∧
      ¬column003.prime.asIdeal ∣ J ∧ ¬column002.prime.asIdeal ∣ J := by
  obtain ⟨J, hJ⟩ := column004_prime_dvd_span_scaledRaw_row16
  refine ⟨J, hJ, ?_, ?_, ?_⟩
  · intro h0
    apply not_column004_prime_sq_dvd_span_scaledRaw_row16
    rw [hJ, pow_two]
    exact mul_dvd_mul_left _ h0
  · intro h1
    apply not_column003_prime_dvd_span_scaledRaw_row16
    rw [hJ]
    exact dvd_mul_of_dvd_right h1 _
  · intro h2
    apply not_column002_prime_dvd_span_scaledRaw_row16
    rw [hJ]
    exact dvd_mul_of_dvd_right h2 _

end

end K28NonScalar.Row16TwoThree

#print sig K28NonScalar.Row16TwoThree.thetaAddOnePrime_absNorm
#print sig K28NonScalar.Row16TwoThree.scaledRaw_row16_at_thetaAddOneIdeal
#print sig K28NonScalar.Row16TwoThree.span_scaledRaw_row16_dyadic_factorization
#print sig K28NonScalar.Row16TwoThree.scaledRaw_row16_mem_column004
#print sig K28NonScalar.Row16TwoThree.scaledRaw_row16_not_mem_column004_sq
#print sig K28NonScalar.Row16TwoThree.scaledRaw_row16_not_mem_column003
#print sig K28NonScalar.Row16TwoThree.scaledRaw_row16_not_mem_column002
#print sig K28NonScalar.Row16TwoThree.span_scaledRaw_row16_three_factorization

#print axioms K28NonScalar.Row16TwoThree.thetaAddOnePrime_absNorm
#print axioms K28NonScalar.Row16TwoThree.span_scaledRaw_row16_dyadic_factorization
#print axioms K28NonScalar.Row16TwoThree.span_scaledRaw_row16_three_factorization
#print axioms K28NonScalar.Row16TwoThree.scaledRaw_row16_at_thetaAddOneIdeal
#print axioms K28NonScalar.Row16TwoThree.scaledRaw_row16_not_mem_column004_sq
