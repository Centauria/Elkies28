import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# A Padé/Bezout certificate for shifted Krylov vectors

The polynomial argument is stated over an arbitrary field.  The sequence is
truncated to `N` coefficients.  If a nonzero relation of length `d` existed,
reflecting its coefficient polynomial would give a second Padé approximant.
Bezout's identity and the two degree bounds rule this out.
-/

namespace KrylovCert

open scoped BigOperators Polynomial
open Polynomial

/-- The polynomial containing the first `N` terms of a sequence. -/
noncomputable def seqPoly {K : Type*} [Semiring K] (N : ℕ) (b : ℕ → K) : K[X] :=
  ∑ i ∈ Finset.range N, Polynomial.monomial i (b i)

/-- The polynomial formed from the coefficients of `f` below `N`. -/
noncomputable def truncate {K : Type*} [Semiring K] (N : ℕ) (f : K[X]) : K[X] :=
  seqPoly N f.coeff

@[simp]
lemma coeff_seqPoly {K : Type*} [Semiring K] (N : ℕ) (b : ℕ → K) (n : ℕ) :
    (seqPoly N b).coeff n = if n < N then b n else 0 := by
  classical
  by_cases hn : n < N
  · rw [seqPoly, finsetSum_coeff]
    rw [Finset.sum_eq_single n]
    · simp [hn]
    · intro i hi hin
      simp [coeff_monomial, hin]
    · simp [hn]
  · rw [seqPoly, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_zero]
    · simp [hn]
    · intro i hi
      have hin : i ≠ n := by
        intro h
        subst h
        exact hn (Finset.mem_range.mp hi)
      simp [hin]

@[simp]
lemma coeff_truncate {K : Type*} [Semiring K] (N : ℕ) (f : K[X]) (n : ℕ) :
    (truncate N f).coeff n = if n < N then f.coeff n else 0 := by
  simp [truncate]

lemma degree_seqPoly_lt {K : Type*} [Semiring K] {N : ℕ} (b : ℕ → K) :
    (seqPoly N b).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  simp [Nat.not_lt.mpr hn]

lemma degree_truncate_lt {K : Type*} [Semiring K] (N : ℕ) (f : K[X]) :
    (truncate N f).degree < N := by
  exact degree_seqPoly_lt _

lemma X_pow_dvd_sub_truncate {K : Type*} [Ring K] (N : ℕ) (f : K[X]) :
    (X : K[X]) ^ N ∣ f - truncate N f := by
  rw [X_pow_dvd_iff]
  intro n hn
  simp [hn]

/-- A degree-`d` Padé certificate with a Bezout identity excludes every
nonzero reflected relation whose coefficients vanish in the top `d` positions. -/
theorem no_reflected_relation_of_pade
    {K : Type*} [Field K] {d N : ℕ} {A R P C U V : K[X]}
    (hN : 2 * d - 1 ≤ N)
    (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : (X : K[X]) ^ N ∣ R * A - P)
    (hbezout : R * U + P * V = 1)
    (hCdeg : C.natDegree < d) (hC0 : C ≠ 0)
    (hrelation : ∀ n, d - 1 ≤ n → n < N →
      ((C.reflect (d - 1)) * A).coeff n = 0) : False := by
  have hd : 0 < d := by omega
  have hR0 : R ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hRdeg
    omega
  let CR := C.reflect (d - 1)
  let P₁ := truncate N (CR * A)
  have hCR0 : CR ≠ 0 := by
    simp [CR, hC0]
  have hCRle : CR.natDegree ≤ d - 1 := by
    exact natDegree_reflect_le.trans (max_le le_rfl (by omega))
  have hP₁deg : P₁.degree < (d - 1 : ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro n hn
    by_cases hnN : n < N
    · have hc := hrelation n hn hnN
      simpa [P₁, hnN] using hc
    · simp [P₁, hnN]
  have hmod₁ : (X : K[X]) ^ N ∣ CR * A - P₁ := by
    exact X_pow_dvd_sub_truncate N (CR * A)
  have hdivcross : (X : K[X]) ^ N ∣ R * P₁ - CR * P := by
    have h₁ := hmod₁.mul_left R
    have h₂ := hpade.mul_left CR
    convert h₂.sub h₁ using 1 <;> ring
  have hPdeg' : P.degree < (d : ℕ) := by
    by_cases hP0 : P = 0
    · simp [hP0, hd]
    · exact (natDegree_lt_iff_degree_lt hP0).mp hPdeg
  have hRdeg' : R.degree = (d : ℕ) := by
    rw [degree_eq_natDegree hR0, hRdeg]
  have hCRdeg' : CR.degree ≤ (d - 1 : ℕ) := by
    rw [degree_eq_natDegree hCR0]
    exact_mod_cast hCRle
  have hprod₁ : (R * P₁).degree < (N : ℕ) := by
    calc
      (R * P₁).degree ≤ R.degree + P₁.degree := degree_mul_le _ _
      _ < (d : ℕ) + (d - 1 : ℕ) :=
        WithBot.add_lt_add_of_le_of_lt (degree_ne_bot.mpr hR0) hRdeg'.le hP₁deg
      _ = ((2 * d - 1 : ℕ) : WithBot ℕ) := by
        norm_cast
        omega
      _ ≤ (N : ℕ) := by exact_mod_cast hN
  have hprod₂ : (CR * P).degree < (N : ℕ) := by
    calc
      (CR * P).degree ≤ CR.degree + P.degree := degree_mul_le _ _
      _ < (d - 1 : ℕ) + (d : ℕ) :=
        WithBot.add_lt_add_of_le_of_lt (degree_ne_bot.mpr hCR0) hCRdeg' hPdeg'
      _ = ((2 * d - 1 : ℕ) : WithBot ℕ) := by
        norm_cast
        omega
      _ ≤ (N : ℕ) := by exact_mod_cast hN
  have hcross : R * P₁ = CR * P := by
    have hzero : R * P₁ - CR * P = 0 := by
      apply eq_zero_of_dvd_of_degree_lt hdivcross
      rw [degree_X_pow]
      exact (degree_sub_le _ _).trans_lt (max_lt hprod₁ hprod₂)
    exact sub_eq_zero.mp hzero
  have hdiv : R ∣ CR := by
    refine ⟨CR * U + P₁ * V, ?_⟩
    calc
      CR = CR * 1 := by ring
      _ = CR * (R * U + P * V) := by rw [hbezout]
      _ = R * (CR * U) + CR * P * V := by ring
      _ = R * (CR * U) + R * P₁ * V := by rw [hcross]
      _ = R * (CR * U + P₁ * V) := by ring
  have hle := natDegree_le_of_dvd hdiv hCR0
  rw [hRdeg] at hle
  have hCRlt : CR.natDegree < d := lt_of_le_of_lt hCRle (by omega)
  omega

/-- Coefficients of a reflected length-`d` relation against a truncated
sequence, in the range relevant to the certificate. -/
lemma coeff_reflect_seqPoly_mul {K : Type*} [Semiring K]
    {d N i : ℕ} (c b : ℕ → K) (hd : 0 < d) (hi : i < d) (hN : 2 * d - 1 ≤ N) :
    (((seqPoly d c).reflect (d - 1)) * seqPoly N b).coeff (d - 1 + i) =
      ∑ j ∈ Finset.range d, c j * b (i + j) := by
  classical
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range d ⊆ Finset.range (d - 1 + i + 1) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [← Finset.sum_range_reflect (fun j => c j * b (i + j)) d]
    apply Finset.sum_congr rfl
    intro k hk
    have hkd : k < d := Finset.mem_range.mp hk
    rw [coeff_reflect, revAt_le (show k ≤ d - 1 by omega)]
    simp only [coeff_seqPoly]
    rw [if_pos (by omega : d - 1 - k < d), if_pos (by omega : d - 1 + i - k < N)]
    congr 2 <;> omega
  · intro k hklarge hk
    have hkd : k ≥ d := by
      simp only [Finset.mem_range] at hk
      omega
    rw [coeff_reflect, revAt_eq_self_of_lt (show d - 1 < k by omega)]
    simp [coeff_seqPoly, Nat.not_lt.mpr hkd]

/-- Sequence-level form of the reversed Padé/Bezout contradiction. -/
theorem no_seq_relation_of_pade
    {K : Type*} [Field K] {d N : ℕ} {b c : ℕ → K} {R P U V : K[X]}
    (hN : N = 2 * d - 1)
    (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : (X : K[X]) ^ N ∣ R * seqPoly N b - P)
    (hbezout : R * U + P * V = 1)
    (hc : ∃ j, j < d ∧ c j ≠ 0)
    (hrel : ∀ i, i < d → ∑ j ∈ Finset.range d, c j * b (i + j) = 0) : False := by
  let C := seqPoly d c
  have hd : 0 < d := by omega
  have hC0 : C ≠ 0 := by
    obtain ⟨j, hjd, hcj⟩ := hc
    intro hzero
    have h := congrArg (fun f : K[X] => f.coeff j) hzero
    simp [C, hjd, hcj] at h
  have hCdeg : C.natDegree < d := by
    exact (natDegree_lt_iff_degree_lt hC0).mpr (degree_seqPoly_lt c)
  apply no_reflected_relation_of_pade (A := seqPoly N b) (by omega) hRdeg hPdeg hpade
    hbezout hCdeg hC0
  intro n hn hnN
  let i := n - (d - 1)
  have hdn : d - 1 + d = 2 * d - 1 := by omega
  have hi : i < d := by
    dsimp [i]
    apply (Nat.sub_lt_iff_lt_add hn).2
    calc
      n < 2 * d - 1 := by simpa [hN] using hnN
      _ = d + (d - 1) := by omega
  have hni : d - 1 + i = n := by dsimp [i]; omega
  rw [← hni, coeff_reflect_seqPoly_mul c b hd hi (by omega)]
  exact hrel i hi

/-- Applying further matrix steps preserves a linear relation. -/
lemma iterates_linear_combination_eq_zero
    {K n : Type*} [Field K] [Fintype n] {d : ℕ}
    (S : Matrix n n K) (w : ℕ → n → K)
    (hw : ∀ i, w (i + 1) = S.mulVec (w i))
    (g : Fin d → K) (hzero : ∑ j, g j • w j.val = 0) (i : ℕ) :
    ∑ j, g j • w (i + j.val) = 0 := by
  induction i with
  | zero => simpa using hzero
  | succ i ih =>
      calc
        (∑ j, g j • w (i + 1 + j.val)) =
            ∑ j, S.mulVec (g j • w (i + j.val)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [show i + 1 + j.val = (i + j.val) + 1 by omega, hw,
            Matrix.mulVec_smul]
        _ = S.mulVec (∑ j, g j • w (i + j.val)) := by
          rw [Matrix.mulVec_sum]
        _ = 0 := by rw [ih, Matrix.mulVec_zero]

/-- The Padé/Bezout certificate proves linear independence of the first `d`
vectors of an arbitrary matrix Krylov orbit. -/
theorem linearIndependent_iterates_of_pade
    {K n : Type*} [Field K] [Fintype n] {d N : ℕ}
    (S : Matrix n n K) (w : ℕ → n → K) (u : n → K)
    (hw : ∀ i, w (i + 1) = S.mulVec (w i))
    (R P U V : K[X])
    (hN : N = 2 * d - 1)
    (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : (X : K[X]) ^ N ∣ R * seqPoly N (fun i => u ⬝ᵥ w i) - P)
    (hbezout : R * U + P * V = 1) :
    LinearIndependent K (fun j : Fin d => w j.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hzero k
  by_contra hgk
  let c : ℕ → K := fun j => if hj : j < d then g ⟨j, hj⟩ else 0
  apply no_seq_relation_of_pade (b := fun i => u ⬝ᵥ w i) (c := c)
    hN hRdeg hPdeg hpade hbezout
  · exact ⟨k.val, k.isLt, by simpa [c] using hgk⟩
  · intro i hi
    have hlin := iterates_linear_combination_eq_zero S w hw g hzero i
    have hdot := congrArg (fun z : n → K => u ⬝ᵥ z) hlin
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at hdot
    rw [Finset.sum_fin_eq_sum_range] at hdot
    simpa [c] using hdot

/-- Unshifted certificate interface: the sequence is `u ⬝ᵥ vᵢ` and the
conclusion is linear independence of `v₀, …, v_{d-1}`. -/
theorem unshifted_linearIndependent_of_pade
    {K n : Type*} [Field K] [Fintype n] {d N : ℕ}
    (S : Matrix n n K) (v : ℕ → n → K) (u : n → K)
    (hv : ∀ i, v (i + 1) = S.mulVec (v i))
    (R P U V : K[X])
    (hN : N = 2 * d - 1)
    (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : (X : K[X]) ^ N ∣ R * seqPoly N (fun i => u ⬝ᵥ v i) - P)
    (hbezout : R * U + P * V = 1) :
    LinearIndependent K (fun j : Fin d => v j.val) := by
  exact linearIndependent_iterates_of_pade S v u hv R P U V hN hRdeg hPdeg hpade hbezout

/-- The shifted Krylov vectors `v₁, …, v_d` are linearly independent. -/
theorem shifted_linearIndependent_of_pade
    {K n : Type*} [Field K] [Fintype n] {d N : ℕ}
    (S : Matrix n n K) (v : ℕ → n → K) (u : n → K)
    (hv : ∀ i, v (i + 1) = S.mulVec (v i))
    (R P U V : K[X])
    (hN : N = 2 * d - 1)
    (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : (X : K[X]) ^ N ∣ R * seqPoly N (fun i => u ⬝ᵥ v (i + 1)) - P)
    (hbezout : R * U + P * V = 1) :
    LinearIndependent K (fun j : Fin d => v (j.val + 1)) := by
  let w : ℕ → n → K := fun i => v (i + 1)
  have hw : ∀ i, w (i + 1) = S.mulVec (w i) := by
    intro i
    dsimp [w]
    rw [show i + 1 + 1 = (i + 1) + 1 by rfl, hv]
  exact linearIndependent_iterates_of_pade S w u hw R P U V hN hRdeg hPdeg hpade hbezout

/-- Consequently the dimension `d` is at most the matrix rank. -/
theorem shifted_rank_le_of_pade
    {K n : Type*} [Field K] [Fintype n] {d N : ℕ}
    (S : Matrix n n K) (v : ℕ → n → K) (u : n → K)
    (hv : ∀ i, v (i + 1) = S.mulVec (v i))
    (R P U V : K[X])
    (hN : N = 2 * d - 1)
    (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : (X : K[X]) ^ N ∣ R * seqPoly N (fun i => u ⬝ᵥ v (i + 1)) - P)
    (hbezout : R * U + P * V = 1) : d ≤ S.rank := by
  classical
  have hli := shifted_linearIndependent_of_pade S v u hv R P U V hN hRdeg hPdeg hpade hbezout
  let w' : Fin d → LinearMap.range S.mulVecLin := fun j =>
    ⟨v (j.val + 1), ⟨v j.val, by simpa [Matrix.mulVecLin_apply] using (hv j.val).symm⟩⟩
  have hli' : LinearIndependent K w' := by
    apply LinearIndependent.of_comp (LinearMap.range S.mulVecLin).subtype
    simpa [w', Function.comp_def] using hli
  have hcard := hli'.fintype_card_le_finrank
  simpa [Matrix.rank, w'] using hcard

/-- Carryless multiplication, recursing on the binary representation of the
second operand.  Each step is one natural-number XOR and one shift. -/
def clMul (a : Nat) : Nat → Nat :=
  Nat.binaryRec 0 (fun bit _ ih => (if bit then a else 0) ^^^ (ih <<< 1))

/-- The polynomial represented by a natural-number bitset. -/
noncomputable def bitPoly : Nat → (ZMod 2)[X] :=
  Nat.binaryRec 0 (fun bit _ p => (if bit then 1 else 0) + X * p)

@[simp] theorem clMul_zero_right (a : Nat) : clMul a 0 = 0 := rfl

@[simp] theorem bitPoly_zero : bitPoly 0 = 0 := rfl

@[simp] theorem clMul_bit (a : Nat) (bit : Bool) (n : Nat) :
    clMul a (Nat.bit bit n) = (if bit then a else 0) ^^^ (clMul a n <<< 1) := by
  apply Nat.binaryRec_eq
  left
  simp [clMul]

@[simp] theorem bitPoly_bit (bit : Bool) (n : Nat) :
    bitPoly (Nat.bit bit n) = (if bit then 1 else 0) + X * bitPoly n := by
  apply Nat.binaryRec_eq
  left
  simp [bitPoly]

private theorem shiftLeft_one_eq_bit_false (n : Nat) : n <<< 1 = Nat.bit false n := by
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

@[simp] theorem bitPoly_shiftLeft_one (n : Nat) : bitPoly (n <<< 1) = X * bitPoly n := by
  rw [shiftLeft_one_eq_bit_false, bitPoly_bit]
  simp

/-- XOR of bitsets is addition of their binary polynomials. -/
@[simp] theorem bitPoly_xor (m n : Nat) : bitPoly (m ^^^ n) = bitPoly m + bitPoly n := by
  induction m using Nat.binaryRec generalizing n with
  | zero => simp [bitPoly]
  | bit b m ihm =>
    induction n using Nat.binaryRec with
    | zero => simp [bitPoly]
    | bit c n _ =>
      rw [Nat.xor_bit, bitPoly_bit, bitPoly_bit, bitPoly_bit, ihm]
      have h1 : (1 : (ZMod 2)[X]) + 1 = 0 := CharTwo.add_self_eq_zero 1
      have h2 : (2 : (ZMod 2)[X]) = 0 := by
        calc
          (2 : (ZMod 2)[X]) = 1 + 1 := one_add_one_eq_two.symm
          _ = 0 := h1
      cases b <;> cases c <;> simp <;> try ring
      rw [h2, zero_add]

/-- Soundness of the executable carryless product. -/
@[simp] theorem bitPoly_clMul (a b : Nat) : bitPoly (clMul a b) = bitPoly a * bitPoly b := by
  induction b using Nat.binaryRec with
  | zero => simp [clMul, bitPoly]
  | bit c b ih =>
    rw [clMul_bit, bitPoly_xor, bitPoly_shiftLeft_one, bitPoly_bit, ih]
    cases c <;> simp <;> ring

end KrylovCert
