import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! If the fibre over a rational prime has two height-one primes, removing the
known exact power at one of them lets the rational norm certify the other. -/

open IsDedekindDomain

namespace K28NonScalar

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

/-- Recover the exact second ideal-power count from the norm multiplicity and the first count. -/
theorem twoFibre_count_residual (P Q : HeightOneSpectrum R) {p fP fQ a b : ℕ}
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

/-- The exact norm multiplicity can instead be certified by divisibility and nondivisibility. -/
theorem twoFibre_count_residual_of_dvd_norm (P Q : HeightOneSpectrum R) {p fP fQ a b : ℕ}
    (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ fP) (hQN : Q.asIdeal.absNorm = p ^ fQ) (hfQ : 0 < fQ)
    {x : R} (hx : x ≠ 0) (ha : x ∈ P.asIdeal ^ a) (ha' : x ∉ P.asIdeal ^ (a + 1))
    (hN : p ^ (fP * a + fQ * b) ∣ (Ideal.span {x}).absNorm)
    (hN' : ¬p ^ (fP * a + fQ * b + 1) ∣ (Ideal.span {x}).absNorm) :
    x ∈ Q.asIdeal ^ b ∧ x ∉ Q.asIdeal ^ (b + 1) :=
  twoFibre_count_residual P Q hp hPQ hfull hPN hQN hfQ hx ha ha'
    (multiplicity_eq_of_dvd_of_not_dvd hN hN')

/-- For a lower membership bound at the second prime, only divisibility of the norm is needed. -/
theorem twoFibre_mem_pow_residual_of_dvd_norm (P Q : HeightOneSpectrum R) {p fP fQ a b : ℕ}
    (hp : p.Prime) (hPQ : P ≠ Q)
    (hfull : ∀ w : HeightOneSpectrum R,
      w.asIdeal.under ℤ = Ideal.span {(p : ℤ)} → w = P ∨ w = Q)
    (hPN : P.asIdeal.absNorm = p ^ fP) (hQN : Q.asIdeal.absNorm = p ^ fQ) (hfQ : 0 < fQ)
    {x : R} (hx : x ≠ 0) (ha : x ∈ P.asIdeal ^ a) (ha' : x ∉ P.asIdeal ^ (a + 1))
    (hN : p ^ (fP * a + fQ * b) ∣ (Ideal.span {x}).absNorm) : x ∈ Q.asIdeal ^ b := by
  have hI : (Ideal.span {x} : Ideal R) ≠ 0 := by simpa [Ideal.zero_eq_bot] using hx
  obtain ⟨m, hm, _, _, hd'⟩ := exists_exact_twoFibre_count P Q hp hPQ hfull hPN hQN hI
    (Ideal.dvd_span_singleton.mpr ha) (fun h => ha' (Ideal.dvd_span_singleton.mp h))
  have hle : fP * a + fQ * b ≤ fP * a + fQ * m := le_of_not_gt fun h =>
    hd' ((pow_dvd_pow p (Nat.succ_le_of_lt h)).trans hN)
  have hb : b ≤ m := (Nat.mul_le_mul_left_iff hfQ).mp (Nat.add_le_add_iff_left.mp hle)
  exact Ideal.dvd_span_singleton.mp ((pow_dvd_pow _ hb).trans hm)

end K28NonScalar
