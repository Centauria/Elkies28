import RouteE.ThreePointConcavity
import K28Audit.AxiomCheck

/-!
# Consequences of a paired-zero logarithmic-derivative expansion

This file deliberately separates the elementary positivity and three-point
arguments from the analytic Hadamard factorization theorem.  The latter is an
explicit hypothesis: `PairedZeroLogDerivRepresentation`.  In particular, no
claim is made that the finite-truncation/Borel--Caratheodory argument proves a
vanishing remainder.
-/

noncomputable section

open scoped BigOperators

namespace Elkies28.RouteE

/-- The logarithmic derivative of `(1 + z^2 / γ^2)^m`. -/
def pairedZeroTerm (m : ℕ) (γ : ℝ) (z : ℂ) : ℂ :=
  (m : ℂ) * (2 * z / (z ^ 2 + (γ : ℂ) ^ 2))

/-- The required absolutely convergent, paired-zero expansion on the open
right half-plane.  `m₀` is half the order of the central zero. -/
def PairedZeroLogDerivRepresentation (E : ℂ → ℂ) (m₀ : ℕ)
    {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ) : Prop :=
  ∀ {z : ℂ}, 0 < z.re →
    Summable (fun i => pairedZeroTerm (m i) (γ i) z) ∧
      logDeriv E z = ((2 * m₀ : ℕ) : ℂ) / z +
        ∑' i, pairedZeroTerm (m i) (γ i) z

lemma pairedZeroTerm_eq (m : ℕ) (γ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    pairedZeroTerm m γ z =
      (m : ℂ) * (1 / (z - (γ : ℂ) * Complex.I) +
        1 / (z + (γ : ℂ) * Complex.I)) := by
  have hminus : z - (γ : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, Complex.zero_re] at hre
    linarith
  have hplus : z + (γ : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, Complex.zero_re] at hre
    linarith
  have h₁ : z ^ 2 + (γ : ℂ) ^ 2 =
      (z - (γ : ℂ) * Complex.I) * (z + (γ : ℂ) * Complex.I) := by
    simp only [sub_mul, mul_add, mul_assoc]
    ring_nf
    simp [Complex.I_sq]
  have hden : z ^ 2 + (γ : ℂ) ^ 2 ≠ 0 := by
    rw [h₁]
    exact mul_ne_zero hminus hplus
  rw [pairedZeroTerm]
  field_simp [hden, hminus, hplus]
  ring_nf
  simp [Complex.I_sq]

lemma re_pairedZeroTerm_nonneg (m : ℕ) (γ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    0 ≤ (pairedZeroTerm m γ z).re := by
  rw [pairedZeroTerm_eq m γ hz]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, Complex.add_re, one_div, Complex.inv_re]
  have hminus : 0 ≤ (z - (γ : ℂ) * Complex.I).re /
      Complex.normSq (z - (γ : ℂ) * Complex.I) := by
    apply div_nonneg
    · simpa using hz.le
    · exact Complex.normSq_nonneg _
  have hplus : 0 ≤ (z + (γ : ℂ) * Complex.I).re /
      Complex.normSq (z + (γ : ℂ) * Complex.I) := by
    apply div_nonneg
    · simpa using hz.le
    · exact Complex.normSq_nonneg _
  exact mul_nonneg (by positivity) (add_nonneg hminus hplus)

lemma re_centralTerm_nonneg (m₀ : ℕ) {z : ℂ} (hz : 0 < z.re) :
    0 ≤ ((((2 * m₀ : ℕ) : ℂ) / z).re) := by
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  exact div_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- Every zero pair makes a nonnegative contribution to the real part of the
logarithmic derivative in the right half-plane. -/
theorem re_logDeriv_nonneg_of_pairedZero {E : ℂ → ℂ} {m₀ : ℕ}
    {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (h : PairedZeroLogDerivRepresentation E m₀ γ m)
    {z : ℂ} (hz : 0 < z.re) : 0 ≤ (logDeriv E z).re := by
  obtain ⟨hs, heq⟩ := h hz
  rw [heq, Complex.add_re, Complex.re_tsum hs]
  apply add_nonneg (re_centralTerm_nonneg m₀ hz)
  exact tsum_nonneg fun i => re_pairedZeroTerm_nonneg (m i) (γ i) hz

/-- The real value of a paired-zero contribution at a positive real point. -/
def realPairedZeroTerm (m : ℕ) (γ x : ℝ) : ℝ :=
  (m : ℝ) * (2 * x / (x ^ 2 + γ ^ 2))

lemma pairedZeroTerm_ofReal (m : ℕ) (γ x : ℝ) :
    pairedZeroTerm m γ (x : ℂ) = (realPairedZeroTerm m γ x : ℂ) := by
  unfold pairedZeroTerm realPairedZeroTerm
  norm_cast

lemma pairedZeroTerm_sub {mH mK : ℕ} (γ : ℝ) (z : ℂ)
    (h : mK ≤ mH) :
    pairedZeroTerm (mH - mK) γ z =
      pairedZeroTerm mH γ z - pairedZeroTerm mK γ z := by
  unfold pairedZeroTerm
  rw [Nat.cast_sub h]
  ring

set_option maxHeartbeats 800000 in
/-- Subtract two paired-zero expansions with the same zero locations. -/
theorem logDeriv_sub_eq_of_pairedZero
    {EH EK : ℂ → ℂ} {m₀H m₀K : ℕ}
    {ι : Type*} {γ : ι → ℝ} {mH mK : ι → ℕ}
    (hH : PairedZeroLogDerivRepresentation EH m₀H γ mH)
    (hK : PairedZeroLogDerivRepresentation EK m₀K γ mK)
    (hm₀ : m₀K ≤ m₀H) (hm : ∀ i, mK i ≤ mH i)
    {z : ℂ} (hz : 0 < z.re) :
    Summable (fun i => pairedZeroTerm (mH i - mK i) (γ i) z) ∧
      logDeriv EH z - logDeriv EK z =
        (((2 * (m₀H - m₀K) : ℕ) : ℂ) / z) +
          ∑' i, pairedZeroTerm (mH i - mK i) (γ i) z := by
  obtain ⟨hsH, hreprH⟩ := hH hz
  obtain ⟨hsK, hreprK⟩ := hK hz
  have hsD : Summable (fun i => pairedZeroTerm (mH i - mK i) (γ i) z) := by
    apply (hsH.sub hsK).congr
    intro i
    exact (pairedZeroTerm_sub (γ i) z (hm i)).symm
  have hsum : (∑' i, pairedZeroTerm (mH i - mK i) (γ i) z) =
      (∑' i, pairedZeroTerm (mH i) (γ i) z) -
        ∑' i, pairedZeroTerm (mK i) (γ i) z := by
    rw [← hsH.tsum_sub hsK]
    apply tsum_congr
    intro i
    exact pairedZeroTerm_sub (γ i) z (hm i)
  refine ⟨hsD, ?_⟩
  have heq : logDeriv EH z - logDeriv EK z =
      (((2 * (m₀H - m₀K) : ℕ) : ℂ) / z) +
        ∑' i, pairedZeroTerm (mH i - mK i) (γ i) z := by
    rw [hreprH, hreprK, hsum]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm₀]
    ring
  exact heq

/-- Real-part nonnegativity of any function equal to a central term and an
absolutely summable paired-zero sum. -/
theorem re_nonneg_of_pairedZero_eq {F : ℂ → ℂ} {m₀ : ℕ}
    {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ} {z : ℂ}
    (hs : Summable (fun i => pairedZeroTerm (m i) (γ i) z))
    (h : F z = (((2 * m₀ : ℕ) : ℂ) / z) +
      ∑' i, pairedZeroTerm (m i) (γ i) z)
    (hz : 0 < z.re) : 0 ≤ (F z).re := by
  rw [h, Complex.add_re, Complex.re_tsum hs]
  exact add_nonneg (re_centralTerm_nonneg m₀ hz)
    (tsum_nonneg fun i => re_pairedZeroTerm_nonneg (m i) (γ i) hz)

set_option maxHeartbeats 800000 in
/-- Nonnegativity for a difference of logarithmic derivatives.  The
multiplicity inequalities are exactly what makes subtraction of the two zero
series legitimate and termwise nonnegative. -/
theorem re_logDeriv_sub_nonneg_of_pairedZero
    {EH EK : ℂ → ℂ} {m₀H m₀K : ℕ}
    {ι : Type*} {γ : ι → ℝ} {mH mK : ι → ℕ}
    (hH : PairedZeroLogDerivRepresentation EH m₀H γ mH)
    (hK : PairedZeroLogDerivRepresentation EK m₀K γ mK)
    (hm₀ : m₀K ≤ m₀H) (hm : ∀ i, mK i ≤ mH i)
    {z : ℂ} (hz : 0 < z.re) :
    0 ≤ (logDeriv EH z - logDeriv EK z).re := by
  obtain ⟨hsD, heq⟩ := logDeriv_sub_eq_of_pairedZero
    (EH := EH) (EK := EK) (γ := γ) (mH := mH) (mK := mK)
    (m₀H := m₀H) (m₀K := m₀K) (z := z) hH hK hm₀ hm hz
  exact re_nonneg_of_pairedZero_eq
    (F := fun w => logDeriv EH w - logDeriv EK w)
    (m₀ := m₀H - m₀K) (γ := γ) (m := fun i => mH i - mK i) (z := z)
    hsD heq hz

/-- A purely real three-point consequence of the paired-zero expansion.
Here `L x` is the real part of the logarithmic derivative at the centered
point `x`; the three arguments are `1/2`, `3/5`, and `1`. -/
theorem threePoint_of_realZeroSum {L : ℝ → ℝ} {m₀ : ℕ}
    {ι : Type*} (γ : ι → ℝ) (m : ι → ℕ)
    (h : ∀ {x : ℝ}, 0 < x →
      Summable (fun i => realPairedZeroTerm (m i) (γ i) x) ∧
        L x = ((2 * m₀ : ℕ) : ℝ) / x +
          ∑' i, realPairedZeroTerm (m i) (γ i) x) :
    L (1 / 2) ≤ (45 / 32) * L (3 / 5) - (11 / 32) * L 1 := by
  let a : ι → ℝ → ℝ := fun i x =>
    (m i : ℝ) * (x ^ 2 / (x ^ 2 + (γ i) ^ 2))
  have hsA {x : ℝ} (hx : 0 < x) : Summable (fun i => a i x) := by
    apply ((h hx).1.mul_left (x / 2)).congr
    intro i
    dsimp [a, realPairedZeroTerm]
    ring
  have hscaled {x : ℝ} (hx : 0 < x) :
      x * L x = (2 * m₀ : ℕ) + 2 * ∑' i, a i x := by
    obtain ⟨-, hL⟩ := h hx
    rw [hL, mul_add]
    have hcentral : x * (((2 * m₀ : ℕ) : ℝ) / x) = (2 * m₀ : ℕ) := by
      field_simp [hx.ne']
    have hsumscale : x * (∑' i, realPairedZeroTerm (m i) (γ i) x) =
        2 * ∑' i, a i x := by
      calc
        x * (∑' i, realPairedZeroTerm (m i) (γ i) x) =
            ∑' i, x * realPairedZeroTerm (m i) (γ i) x := tsum_mul_left.symm
        _ = ∑' i, 2 * a i x := by
          apply tsum_congr
          intro i
          dsimp [a, realPairedZeroTerm]
          ring
        _ = 2 * ∑' i, a i x := tsum_mul_left
    rw [hcentral, hsumscale]
  have hgap : 0 ≤ (∑' i, a i (3 / 5)) -
      (64 / 75) * (∑' i, a i (1 / 2)) -
      (11 / 75) * (∑' i, a i 1) := by
    have hs0 : Summable (fun i => a i (1 / 2)) := hsA (by norm_num)
    have hs1 : Summable (fun i => a i (3 / 5)) := hsA (by norm_num)
    have hs2 : Summable (fun i => a i 1) := hsA (by norm_num)
    have hhas : HasSum
        (fun i => a i (3 / 5) - (64 / 75) * a i (1 / 2) -
          (11 / 75) * a i 1)
        ((∑' i, a i (3 / 5)) - (64 / 75) * (∑' i, a i (1 / 2)) -
          (11 / 75) * (∑' i, a i 1)) :=
      (hs1.hasSum.sub (HasSum.mul_left (64 / 75 : ℝ) hs0.hasSum)).sub
        (HasSum.mul_left (11 / 75 : ℝ) hs2.hasSum)
    rw [← hhas.tsum_eq]
    apply tsum_nonneg
    intro i
    have hgap_i := threePoint_zero_gap ((γ i) ^ 2) (sq_nonneg (γ i))
    have hm := mul_nonneg (Nat.cast_nonneg (m i) : (0 : ℝ) ≤ (m i : ℝ)) hgap_i
    norm_num [a] at hm ⊢
    nlinarith [hm]
  have h0 := hscaled (x := 1 / 2) (by norm_num)
  have h1 := hscaled (x := 3 / 5) (by norm_num)
  have h2 := hscaled (x := 1) (by norm_num)
  norm_num at h0 h1 h2 ⊢
  linarith

set_option maxHeartbeats 800000 in
/-- The three-point inequality for a centered entire function having the
paired-zero representation.  At `E = centeredXi F`, the displayed arguments
correspond to the original abscissas `1`, `11/10`, and `3/2`. -/
theorem threePoint_logDeriv_of_pairedZero {E : ℂ → ℂ} {m₀ : ℕ}
    {ι : Type*} {γ : ι → ℝ} {m : ι → ℕ}
    (h : PairedZeroLogDerivRepresentation E m₀ γ m) :
    (logDeriv E ((1 / 2 : ℝ) : ℂ)).re ≤
      (45 / 32) * (logDeriv E ((3 / 5 : ℝ) : ℂ)).re -
        (11 / 32) * (logDeriv E ((1 : ℝ) : ℂ)).re := by
  let L : ℝ → ℝ := fun x => (logDeriv E (x : ℂ)).re
  have hreal : ∀ {x : ℝ}, 0 < x →
      Summable (fun i => realPairedZeroTerm (m i) (γ i) x) ∧
        L x = ((2 * m₀ : ℕ) : ℝ) / x +
          ∑' i, realPairedZeroTerm (m i) (γ i) x := by
    intro x hx
    have hxc : 0 < (x : ℂ).re := by simpa
    obtain ⟨hs, heq⟩ := h hxc
    have hsc : Summable (fun i =>
        ((realPairedZeroTerm (m i) (γ i) x : ℝ) : ℂ)) := by
      apply hs.congr
      intro i
      exact pairedZeroTerm_ofReal (m i) (γ i) x
    have hsreal : Summable (fun i => realPairedZeroTerm (m i) (γ i) x) :=
      Complex.summable_ofReal.mp hsc
    refine ⟨hsreal, ?_⟩
    change (logDeriv E (x : ℂ)).re = _
    rw [heq, Complex.add_re, Complex.re_tsum hs]
    simp only [pairedZeroTerm_ofReal, Complex.ofReal_re]
    congr 1
    norm_cast
  exact threePoint_of_realZeroSum γ m hreal

assert_axioms_only pairedZeroTerm
assert_axioms_only PairedZeroLogDerivRepresentation
assert_axioms_only pairedZeroTerm_eq
assert_axioms_only re_pairedZeroTerm_nonneg
assert_axioms_only re_centralTerm_nonneg
assert_axioms_only re_logDeriv_nonneg_of_pairedZero
assert_axioms_only realPairedZeroTerm
assert_axioms_only pairedZeroTerm_ofReal
assert_axioms_only pairedZeroTerm_sub
assert_axioms_only logDeriv_sub_eq_of_pairedZero
assert_axioms_only re_nonneg_of_pairedZero_eq
assert_axioms_only re_logDeriv_sub_nonneg_of_pairedZero
assert_axioms_only threePoint_of_realZeroSum
assert_axioms_only threePoint_logDeriv_of_pairedZero

end Elkies28.RouteE
