import FlatLead
import Transcript
import KrylovBits

/-!
# Triangular quotient Krylov certificates

This module separates the linear-algebra soundness theorem from the executable
`Nat`-bitmask circuit.  The matrix theorem is over an arbitrary field.  The
circuit specializes to `ZMod 2` and packs a time coordinate in each bit of a
natural number.

The rank theorem deliberately assumes linear independence of the **shifted**
Krylov family `v 1, ..., v d`.  Independence of `v 0, ..., v (d-1)` alone is
not sufficient: a cyclic nilpotent shift is a counterexample.  A reversed-Padé
certificate with the appropriate degree and coprimality conditions can supply
the shifted hypothesis, but that proof is outside this module.
-/

namespace Elkies28.QuotientCircuit

open Matrix
open Elkies28.RankCert2

variable {K : Type*} [Field K]

/-- The residual rows, before composing with the extension. -/
def residualMatrix {m n d : Nat} (M : Matrix (Fin m) (Fin n) K) (σ : Fin d → Fin m) :
    Matrix (Fin d) (Fin n) K := M.submatrix σ id

/-- The induced action on the free-coordinate space. -/
def quotientAction {m n d : Nat} (M : Matrix (Fin m) (Fin n) K) (σ : Fin d → Fin m)
    (E : (Fin d → K) →ₗ[K] (Fin n → K)) : (Fin d → K) →ₗ[K] (Fin d → K) :=
  (residualMatrix M σ).mulVecLin.comp E

@[simp] theorem quotientAction_apply {m n d : Nat} (M : Matrix (Fin m) (Fin n) K)
    (σ : Fin d → Fin m) (E : (Fin d → K) →ₗ[K] (Fin n → K)) (x : Fin d → K) :
    quotientAction M σ E x = residualMatrix M σ *ᵥ E x := rfl

/-- A square matrix whose rows are the shifted Krylov vectors. -/
def shiftedMatrix {d : Nat} (v : Nat → Fin d → K) : Matrix (Fin d) (Fin d) K :=
  fun i j => v (i.val + 1) j

/-- Dot product commutes with a finite sum of scalar multiples. -/
theorem sum_smul_dotProduct {ι n : Type*} [Fintype ι] [Fintype n]
    (g : ι → K) (P : ι → n → K) (x : n → K) :
    (∑ i, g i • P i) ⬝ᵥ x = ∑ i, g i * (P i ⬝ᵥ x) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

/-- A coefficient vector annihilating every shifted Krylov vector is zero.
This is the dual (row-combination) form of shifted Krylov independence. -/
theorem eq_zero_of_shifted_dotProduct {d : Nat} (v : Nat → Fin d → K)
    (hli : LinearIndependent K (fun i : Fin d => v (i.val + 1)))
    (a : Fin d → K) (ha : ∀ i : Fin d, a ⬝ᵥ v (i.val + 1) = 0) : a = 0 := by
  have hcols : LinearIndependent K (shiftedMatrix v).col :=
    Matrix.linearIndependent_col_iff_row.mpr hli
  have hinj : Function.Injective (shiftedMatrix v).mulVec :=
    Matrix.mulVec_injective_iff.mpr hcols
  have hzero : (shiftedMatrix v).mulVec a = 0 := by
    funext i
    simpa only [shiftedMatrix, Matrix.mulVec, dotProduct, Pi.zero_apply, mul_comm] using ha i
  apply hinj
  simpa using hzero

/-- Distinct-leading-column independence for an arbitrary linear order encoded
by natural keys.  The key map must be injective; the lead map is then injective
as well. -/
theorem linearIndependent_of_key_leads {p n : Nat} (P : Fin p → (Fin n → K))
    (π : Fin p → Fin n) (key : Fin n → Nat)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → P i j = 0)
    (hnz : ∀ i, P i (π i) ≠ 0) : LinearIndependent K P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum q
  by_contra hgq
  let s : Finset (Fin p) := Finset.univ.filter fun i => g i ≠ 0
  have hs : s.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgq⟩⟩
  obtain ⟨i, his, hmin⟩ := s.exists_min_image (fun i => key (π i)) hs
  have hgi : g i ≠ 0 := (Finset.mem_filter.mp his).2
  have heval := congrFun hsum (π i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hsumi : (∑ j, g j * P j (π i)) = g i * P i (π i) := by
    apply Finset.sum_eq_single i
    · intro b _ hbi
      by_cases hgb : g b = 0
      · simp [hgb]
      · have hbs : b ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩
        have hle : key (π i) ≤ key (π b) := hmin b hbs
        have hne : π i ≠ π b := by
          intro h
          exact hbi (hinj h).symm
        have hlt : key (π i) < key (π b) :=
          lt_of_le_of_ne hle (fun heq => hne (hkey heq))
        rw [hzero b (π i) hlt, mul_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsumi] at heval
  exact hgi ((mul_eq_zero.mp heval).resolve_right (hnz i))

/-- Uniqueness of an extension with prescribed free and dropped coordinates.
The original pivot equations determine every remaining coordinate, by induction
from the largest triangular key downwards. -/
theorem eq_zero_of_triangular_kernel {m n p d q : Nat}
    (M : Matrix (Fin m) (Fin n) K) (ρ : Fin p → Fin m) (π : Fin p → Fin n)
    (free : Fin d → Fin n) (drops : Fin q → Fin n) (key : Fin n → Nat)
    (hkey : Function.Injective key)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hcover : ∀ j, (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j))
    (y : Fin n → K) (hpivot : ∀ i, M.row (ρ i) ⬝ᵥ y = 0)
    (hfree : ∀ c, y (free c) = 0) (hdrops : ∀ c, y (drops c) = 0) : y = 0 := by
  classical
  have hAll : ∀ i, y (π i) = 0 := by
    intro i
    by_contra hyi
    let s : Finset (Fin p) := Finset.univ.filter fun a => y (π a) ≠ 0
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩
    obtain ⟨a, has, hmax⟩ := s.exists_max_image (fun a => key (π a)) hs
    have hya : y (π a) ≠ 0 := (Finset.mem_filter.mp has).2
    have hsum : (∑ j, M (ρ a) j * y j) = M (ρ a) (π a) * y (π a) := by
      apply Finset.sum_eq_single (π a)
      · intro b _ hba
        by_cases hMb : M (ρ a) b = 0
        · simp [hMb]
        · have hge : key (π a) ≤ key b := by
            by_contra h
            exact hMb (hzero a b (by omega))
          have hgt : key (π a) < key b :=
            lt_of_le_of_ne hge (fun heq => hba (hkey heq).symm)
          have hyb : y b = 0 := by
            rcases hcover b with hf | hd | hp
            · obtain ⟨c, rfl⟩ := hf
              exact hfree c
            · obtain ⟨c, rfl⟩ := hd
              exact hdrops c
            · obtain ⟨k, rfl⟩ := hp
              by_contra hyk
              have hkmem : k ∈ s :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyk⟩
              have hle := hmax k hkmem
              omega
          simp [hyb]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    have heq : M (ρ a) (π a) * y (π a) = 0 := by
      have h := hpivot a
      change (∑ j, M (ρ a) j * y j) = 0 at h
      rwa [hsum] at h
    exact hya ((mul_eq_zero.mp heq).resolve_left (hnz a))
  funext j
  rcases hcover j with hf | hd | hp
  · obtain ⟨c, rfl⟩ := hf
    exact hfree c
  · obtain ⟨c, rfl⟩ := hd
    exact hdrops c
  · obtain ⟨i, rfl⟩ := hp
    exact hAll i

/-- **No-E Padé propagation.**  A reversed-Padé/no-relation certificate for the
shifted scalar sequence `u · v 1, u · v 2, ...` implies independence of the
shifted Krylov vectors.  The proof uses only the actual extended vectors `z`:
triangular uniqueness propagates a vector relation through the residual action,
and a pointwise application of `u` then contradicts the scalar Padé theorem. -/
theorem shifted_linearIndependent_of_pade_z {m n p d q N : Nat}
    (M : Matrix (Fin m) (Fin n) K) (ρ : Fin p → Fin m) (π : Fin p → Fin n)
    (σ : Fin d → Fin m) (free : Fin d → Fin n) (drops : Fin q → Fin n)
    (key : Fin n → Nat) (z : Nat → Fin n → K) (v : Nat → Fin d → K)
    (u : Fin d → K) (R P U V : Polynomial K)
    (hkey : Function.Injective key)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hcover : ∀ j, (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j))
    (hpivot : ∀ (i : Fin p) (k : Nat), k < 2 * d → M.row (ρ i) ⬝ᵥ z k = 0)
    (haction : ∀ k < 2 * d - 1, residualMatrix M σ *ᵥ z k = v (k + 1))
    (hfree : ∀ k < 2 * d, ∀ c, z k (free c) = v k c)
    (hdrops : ∀ k < 2 * d, ∀ c, z k (drops c) = 0)
    (hN : N = 2 * d - 1) (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : Polynomial.X ^ N ∣
      R * KrylovCert.seqPoly N (fun i => u ⬝ᵥ v (i + 1)) - P)
    (hbezout : R * U + P * V = 1) :
    LinearIndependent K (fun i : Fin d => v (i.val + 1)) := by
  classical
  by_cases hd0 : d = 0
  · cases hd0
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact Fin.elim0 i
  · rw [Fintype.linearIndependent_iff]
    intro c hrel q
    by_contra hcq
    let c' : Nat → K := fun j => if h : j < d then c ⟨j, h⟩ else 0
    let b : Nat → K := fun i => u ⬝ᵥ v (i + 1)
    let CZ : Nat → (Fin n → K) := fun r => ∑ j : Fin d, c j • z (r + j.val)
    let CV : Nat → (Fin d → K) := fun r => ∑ j : Fin d, c j • v (r + j.val)
    have hCV1 : CV 1 = 0 := by
      simpa only [CV, Nat.one_add] using hrel
    have hzeroCZ : ∀ r, r < d → CV (r + 1) = 0 → CZ (r + 1) = 0 := by
      intro r hr hCV
      apply eq_zero_of_triangular_kernel M ρ π free drops key hkey hzero hnz hcover
      · intro i
        change M.row (ρ i) ⬝ᵥ (∑ j : Fin d, c j • z (r + 1 + j.val)) = 0
        rw [dotProduct_comm, sum_smul_dotProduct]
        apply Finset.sum_eq_zero
        intro j _
        rw [dotProduct_comm, hpivot i (r + 1 + j.val) (by omega), mul_zero]
      · intro fc
        have hv := congrFun hCV fc
        change (∑ j : Fin d, c j • z (r + 1 + j.val)) (free fc) = 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp only [CV, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
        calc
          (∑ j : Fin d, c j * z (r + 1 + j.val) (free fc)) =
              ∑ j : Fin d, c j * v (r + 1 + j.val) fc := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hfree (r + 1 + j.val) (by omega) fc]
          _ = 0 := hv
      · intro dc
        change (∑ j : Fin d, c j • z (r + 1 + j.val)) (drops dc) = 0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro j _
        rw [hdrops (r + 1 + j.val) (by omega) dc, mul_zero]
    have hprop : ∀ r, r < d → CZ r = 0 → CV (r + 1) = 0 := by
      intro r hr hz
      funext a
      change (∑ j : Fin d, c j • v (r + 1 + j.val)) a = 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (∑ j : Fin d, c j * v (r + 1 + j.val) a) =
            ∑ j : Fin d, c j * ((residualMatrix M σ *ᵥ z (r + j.val)) a) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show r + 1 + j.val = r + j.val + 1 by omega,
            ← haction (r + j.val) (by omega)]
        _ = ∑ j : Fin d, c j * (M.row (σ a) ⬝ᵥ z (r + j.val)) := rfl
        _ = M.row (σ a) ⬝ᵥ CZ r := by
          rw [← dotProduct_comm (CZ r) (M.row (σ a)), sum_smul_dotProduct]
          apply Finset.sum_congr rfl
          intro j _
          rw [dotProduct_comm]
        _ = 0 := by rw [hz]; simp
    have hpair : ∀ r, r < d → CV (r + 1) = 0 ∧ CZ (r + 1) = 0 := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨by simpa using hCV1,
          hzeroCZ 0 (Nat.pos_of_ne_zero hd0) (by simpa using hCV1)⟩
      | succ r ih =>
        intro hr
        have prev := ih (by omega)
        have hvnext : CV (r + 1 + 1) = 0 := hprop (r + 1) hr prev.2
        exact ⟨hvnext, hzeroCZ (r + 1) hr hvnext⟩
    have hseq : ∀ i < d, ∑ j ∈ Finset.range d, c' j * b (i + j) = 0 := by
      intro i hi
      have hv := congrArg (fun y : Fin d → K => u ⬝ᵥ y) (hpair i hi).1
      have hv' : CV (i + 1) ⬝ᵥ u = 0 := by
        rw [dotProduct_comm]
        simpa using hv
      simp only [CV] at hv'
      rw [sum_smul_dotProduct] at hv'
      have hfin : ∑ j : Fin d, c j * b (i + j.val) = 0 := by
        calc
          (∑ j : Fin d, c j * b (i + j.val)) =
              ∑ j : Fin d, c j * (v (i + 1 + j.val) ⬝ᵥ u) := by
            apply Finset.sum_congr rfl
            intro j _
            apply congrArg (fun y : K => c j * y)
            change u ⬝ᵥ v (i + j.val + 1) = v (i + 1 + j.val) ⬝ᵥ u
            rw [show i + j.val + 1 = i + 1 + j.val by omega]
            exact dotProduct_comm _ _
          _ = 0 := hv'
      rw [← Fin.sum_univ_eq_sum_range (fun j => c' j * b (i + j)) d]
      simpa [c'] using hfin
    have hc' : ∃ j < d, c' j ≠ 0 :=
      ⟨q.val, q.isLt, by simpa [c'] using hcq⟩
    have hpade' : Polynomial.X ^ N ∣ R * KrylovCert.seqPoly N b - P := hpade
    exact (KrylovCert.no_seq_relation_of_pade hN hRdeg hPdeg hpade' hbezout hc' hseq).elim

/-- Independence of the selected pivot and residual rows.  Applying a vanishing
combination to every extended vector kills the pivot part.  On the first `d`
Krylov inputs it then says that the residual coefficient vector annihilates
`v 1, ..., v d`; shifted independence forces that coefficient vector to be zero.
Finally the distinct-leading-column argument kills the pivot coefficients. -/
theorem independent_triangular_quotient_rows {m n p d : Nat}
    (M : Matrix (Fin m) (Fin n) K) (ρ : Fin p → Fin m) (π : Fin p → Fin n)
    (σ : Fin d → Fin m) (E : (Fin d → K) →ₗ[K] (Fin n → K))
    (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), j.val < (π i).val → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (v : Nat → Fin d → K)
    (hpivot : ∀ (i : Fin p) (k : Nat), k < d → M.row (ρ i) ⬝ᵥ E (v k) = 0)
    (haction : ∀ i < d, quotientAction M σ E (v i) = v (i + 1))
    (hshift : LinearIndependent K (fun i : Fin d => v (i.val + 1))) :
    LinearIndependent K (Sum.elim (fun i => M.row (ρ i)) (fun c => M.row (σ c))) := by
  classical
  let P : Fin p → (Fin n → K) := fun i => M.row (ρ i)
  let R : Fin d → (Fin n → K) := fun c => M.row (σ c)
  have hP : LinearIndependent K P :=
    linearIndependent_of_leads P π hinj hzero hnz
  rw [Fintype.linearIndependent_iff]
  intro g hsum q
  have hsplit : (∑ i, g (Sum.inl i) • P i) + (∑ c, g (Sum.inr c) • R c) = 0 := by
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, P, R] using hsum
  have hres : ∀ k : Fin d,
      (∑ c, g (Sum.inr c) • R c) ⬝ᵥ E (v k.val) = 0 := by
    intro k
    have h := congrArg (fun z : Fin n → K => z ⬝ᵥ E (v k.val)) hsplit
    have hp : (∑ i, g (Sum.inl i) • P i) ⬝ᵥ E (v k.val) = 0 := by
      rw [sum_smul_dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      have hi : P i ⬝ᵥ E (v k.val) = 0 := hpivot i k.val k.isLt
      rw [hi, mul_zero]
    simp only [dotProduct, Pi.add_apply, Pi.zero_apply, add_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_const_zero] at h
    change (∑ i, g (Sum.inl i) • P i) ⬝ᵥ E (v k.val) +
      (∑ c, g (Sum.inr c) • R c) ⬝ᵥ E (v k.val) = 0 at h
    rw [hp, zero_add] at h
    exact h
  have hann : ∀ i : Fin d, (fun c => g (Sum.inr c)) ⬝ᵥ v (i.val + 1) = 0 := by
    intro i
    have hi := hres i
    rw [sum_smul_dotProduct] at hi
    change (fun c => g (Sum.inr c)) ⬝ᵥ quotientAction M σ E (v i.val) = 0 at hi
    rw [haction i.val i.isLt] at hi
    exact hi
  have hgR : (fun c => g (Sum.inr c)) = 0 :=
    eq_zero_of_shifted_dotProduct v hshift _ hann
  have hRzero : (∑ c, g (Sum.inr c) • R c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have hc : g (Sum.inr c) = 0 := congrFun hgR c
    rw [hc, zero_smul]
  have hPzero : (∑ i, g (Sum.inl i) • P i) = 0 := by
    rw [hRzero, add_zero] at hsplit
    exact hsplit
  cases q with
  | inl i => exact Fintype.linearIndependent_iff.mp hP _ hPzero i
  | inr c => exact congrFun hgR c

/-- Extension-free and arbitrary-key form of the quotient rank argument.
`z t` are actual extended vectors in the original column space; no linearity of
an extension map is needed. -/
theorem independent_triangular_quotient_rows_z_key {m n p d : Nat}
    (M : Matrix (Fin m) (Fin n) K) (ρ : Fin p → Fin m) (π : Fin p → Fin n)
    (σ : Fin d → Fin m) (key : Fin n → Nat)
    (z : Nat → Fin n → K) (v : Nat → Fin d → K)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hpivot : ∀ (i : Fin p) (k : Nat), k < d → M.row (ρ i) ⬝ᵥ z k = 0)
    (haction : ∀ i < d, residualMatrix M σ *ᵥ z i = v (i + 1))
    (hshift : LinearIndependent K (fun i : Fin d => v (i.val + 1))) :
    LinearIndependent K (Sum.elim (fun i => M.row (ρ i)) (fun c => M.row (σ c))) := by
  classical
  let P : Fin p → (Fin n → K) := fun i => M.row (ρ i)
  let R : Fin d → (Fin n → K) := fun c => M.row (σ c)
  have hP : LinearIndependent K P :=
    linearIndependent_of_key_leads P π key hkey hinj hzero hnz
  rw [Fintype.linearIndependent_iff]
  intro g hsum q
  have hsplit : (∑ i, g (Sum.inl i) • P i) + (∑ c, g (Sum.inr c) • R c) = 0 := by
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, P, R] using hsum
  have hres : ∀ k : Fin d, (∑ c, g (Sum.inr c) • R c) ⬝ᵥ z k.val = 0 := by
    intro k
    have h := congrArg (fun y : Fin n → K => y ⬝ᵥ z k.val) hsplit
    have hp : (∑ i, g (Sum.inl i) • P i) ⬝ᵥ z k.val = 0 := by
      rw [sum_smul_dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      rw [hpivot i k.val k.isLt, mul_zero]
    simp only [dotProduct, Pi.add_apply, Pi.zero_apply, add_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_const_zero] at h
    change (∑ i, g (Sum.inl i) • P i) ⬝ᵥ z k.val +
      (∑ c, g (Sum.inr c) • R c) ⬝ᵥ z k.val = 0 at h
    rw [hp, zero_add] at h
    exact h
  have hann : ∀ i : Fin d, (fun c => g (Sum.inr c)) ⬝ᵥ v (i.val + 1) = 0 := by
    intro i
    have hi := hres i
    rw [sum_smul_dotProduct] at hi
    change (fun c => g (Sum.inr c)) ⬝ᵥ (residualMatrix M σ *ᵥ z i.val) = 0 at hi
    rw [haction i.val i.isLt] at hi
    exact hi
  have hgR : (fun c => g (Sum.inr c)) = 0 :=
    eq_zero_of_shifted_dotProduct v hshift _ hann
  have hRzero : (∑ c, g (Sum.inr c) • R c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    have hc : g (Sum.inr c) = 0 := congrFun hgR c
    rw [hc, zero_smul]
  have hPzero : (∑ i, g (Sum.inl i) • P i) = 0 := by
    rw [hRzero, add_zero] at hsplit
    exact hsplit
  cases q with
  | inl i => exact Fintype.linearIndependent_iff.mp hP _ hPzero i
  | inr c => exact congrFun hgR c

/-- Rank lower bound for actual extended vectors and arbitrary column keys. -/
theorem rank_ge_of_triangular_quotient_z_key {m n p d : Nat}
    (M : Matrix (Fin m) (Fin n) K) (ρ : Fin p → Fin m) (π : Fin p → Fin n)
    (σ : Fin d → Fin m) (key : Fin n → Nat)
    (z : Nat → Fin n → K) (v : Nat → Fin d → K)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hpivot : ∀ (i : Fin p) (k : Nat), k < d → M.row (ρ i) ⬝ᵥ z k = 0)
    (haction : ∀ i < d, residualMatrix M σ *ᵥ z i = v (i + 1))
    (hshift : LinearIndependent K (fun i : Fin d => v (i.val + 1))) : p + d ≤ M.rank := by
  classical
  let W : (Fin p ⊕ Fin d) → (Fin n → K) :=
    Sum.elim (fun i => M.row (ρ i)) (fun c => M.row (σ c))
  have hW : LinearIndependent K W :=
    independent_triangular_quotient_rows_z_key M ρ π σ key z v hkey hinj hzero hnz
      hpivot haction hshift
  have hspan : Submodule.span K (Set.range W) ≤ Submodule.span K (Set.range M.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i => exact Submodule.subset_span ⟨ρ i, rfl⟩
    | inr c => exact Submodule.subset_span ⟨σ c, rfl⟩
  have hcard : Module.finrank K (Submodule.span K (Set.range W)) = p + d := by
    rw [finrank_span_eq_card hW]
    simp
  have hmono := Submodule.finrank_mono hspan
  rw [hcard, ← M.rank_eq_finrank_span_row] at hmono
  exact hmono

/-- Natural-column-order corollary of the extension-free theorem. -/
theorem rank_ge_of_triangular_quotient_z {m n p d : Nat}
    (M : Matrix (Fin m) (Fin n) K) (ρ : Fin p → Fin m) (π : Fin p → Fin n)
    (σ : Fin d → Fin m) (z : Nat → Fin n → K) (v : Nat → Fin d → K)
    (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), j.val < (π i).val → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hpivot : ∀ (i : Fin p) (k : Nat), k < d → M.row (ρ i) ⬝ᵥ z k = 0)
    (haction : ∀ i < d, residualMatrix M σ *ᵥ z i = v (i + 1))
    (hshift : LinearIndependent K (fun i : Fin d => v (i.val + 1))) : p + d ≤ M.rank :=
  rank_ge_of_triangular_quotient_z_key M ρ π σ Fin.val z v Fin.val_injective hinj
    hzero hnz hpivot haction hshift

/-- Rank lower bound from a triangular quotient Krylov certificate. -/
theorem rank_ge_of_triangular_quotient {m n p d : Nat}
    (M : Matrix (Fin m) (Fin n) K) (ρ : Fin p → Fin m) (π : Fin p → Fin n)
    (σ : Fin d → Fin m) (E : (Fin d → K) →ₗ[K] (Fin n → K))
    (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), j.val < (π i).val → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (v : Nat → Fin d → K)
    (hpivot : ∀ (i : Fin p) (k : Nat), k < d → M.row (ρ i) ⬝ᵥ E (v k) = 0)
    (haction : ∀ i < d, quotientAction M σ E (v i) = v (i + 1))
    (hshift : LinearIndependent K (fun i : Fin d => v (i.val + 1))) :
    p + d ≤ M.rank := by
  classical
  let W : (Fin p ⊕ Fin d) → (Fin n → K) :=
    Sum.elim (fun i => M.row (ρ i)) (fun c => M.row (σ c))
  have hW : LinearIndependent K W :=
    independent_triangular_quotient_rows M ρ π σ E hinj hzero hnz v hpivot haction hshift
  have hspan : Submodule.span K (Set.range W) ≤ Submodule.span K (Set.range M.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl i => exact Submodule.subset_span ⟨ρ i, rfl⟩
    | inr c => exact Submodule.subset_span ⟨σ c, rfl⟩
  have hcard : Module.finrank K (Submodule.span K (Set.range W)) = p + d := by
    rw [finrank_span_eq_card hW]
    simp
  have hmono := Submodule.finrank_mono hspan
  rw [hcard, ← M.rank_eq_finrank_span_row] at hmono
  exact hmono

/-! ## Packed GF(2) circuit

A row instruction is just its list of original column indices.  Duplicates are
allowed by the semantics and cancel, as they do under XOR.  Out-of-range columns
are semantically zero; consequently the state specification below also requires
all such state values to be zero.  This is useful for the twenty dropped columns:
they are simply never given a nonzero packed evaluation.
-/

section PackedCircuit

open Elkies28.Transcript

/-- One original coordinate, or zero if the supplied numeral is out of range. -/
def columnVec (n c : Nat) : Fin n → ZMod 2 :=
  if h : c < n then Pi.single ⟨c, h⟩ 1 else 0

/-- The GF(2) row encoded by a sparse instruction list. -/
def sparseRow (n : Nat) (cols : List Nat) : Fin n → ZMod 2 :=
  (cols.map (columnVec n)).sum

/-- Evaluation of a sparse instruction list; out-of-range columns are zero. -/
def sparseSum (n : Nat) (cols : List Nat) (z : Fin n → ZMod 2) : ZMod 2 :=
  (cols.map fun c => if h : c < n then z ⟨c, h⟩ else 0).sum

@[simp] theorem sparseRow_dotProduct (n : Nat) (cols : List Nat) (z : Fin n → ZMod 2) :
    sparseRow n cols ⬝ᵥ z = sparseSum n cols z := by
  induction cols with
  | nil => simp [sparseRow, sparseSum]
  | cons c cs ih =>
    change (columnVec n c + sparseRow n cs) ⬝ᵥ z =
      (if h : c < n then z ⟨c, h⟩ else 0) + sparseSum n cs z
    rw [add_dotProduct, ih]
    by_cases hc : c < n <;>
      simp [columnVec, hc, single_dotProduct]

/-- XOR all packed values referenced by one sparse row instruction. -/
def xorRow (state : Nat → Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => state c ^^^ xorRow state cs

/-- The executable XOR fold agrees with sparse GF(2) evaluation at every packed time. -/
theorem maskVec_xorRow_apply {steps n d : Nat}
    (E : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (v : Nat → Fin d → ZMod 2)
    (state : Nat → Nat)
    (hstate : ∀ c : Nat, maskVec steps (state c) = fun t =>
      if h : c < n then E (v t.val) ⟨c, h⟩ else 0)
    (cols : List Nat) (t : Fin steps) :
    maskVec steps (xorRow state cols) t = sparseSum n cols (E (v t.val)) := by
  induction cols with
  | nil => simp [xorRow, sparseSum, maskVec]
  | cons c cs ih =>
    simp only [xorRow, maskVec_add, Pi.add_apply, ih, sparseSum, List.map_cons, List.sum_cons]
    rw [congrFun (hstate c) t]

/-- The low `width` bits, represented without a large exponent in the checker. -/
def timeMask (width : Nat) : Nat := (1 <<< width) - 1

@[simp] theorem timeMask_eq (width : Nat) : timeMask width = 2 ^ width - 1 := by
  simp [timeMask, Nat.shiftLeft_eq]

/-- Check a packed zero equation on the low `width` bits. -/
def checkZero (width bits : Nat) : Bool := (bits &&& timeMask width) == 0

/-- Check equality of two packed values on the low `width` bits. -/
def checkNext (width a b : Nat) : Bool :=
  (a &&& timeMask width) == (b &&& timeMask width)

theorem checkZero_sound {width bits : Nat} (h : checkZero width bits = true) :
    bits &&& (2 ^ width - 1) = 0 := by
  simpa only [checkZero, timeMask_eq, beq_iff_eq] using h

theorem checkNext_sound {width a b : Nat} (h : checkNext width a b = true) :
    a &&& (2 ^ width - 1) = b &&& (2 ^ width - 1) := by
  simpa only [checkNext, timeMask_eq, beq_iff_eq] using h

theorem maskVec_eq_zero_of_checkZero {steps width bits : Nat}
    (h : checkZero width bits = true) (j : Fin steps) (hj : j.val < width) :
    maskVec steps bits j = 0 := by
  have hz := testBit_eq_false_of_land_eq_zero (checkZero_sound h) hj
  simp [maskVec, hz]

theorem maskVec_eq_of_checkNext {steps width a b : Nat}
    (h : checkNext width a b = true) (j : Fin steps) (hj : j.val < width) :
    maskVec steps a j = maskVec steps b j := by
  have hb := congrArg (fun z : Nat => z.testBit j.val) (checkNext_sound h)
  simp only [Nat.testBit_land, testBit_two_pow_sub_one _ _ hj, Bool.and_true] at hb
  simp only [maskVec, hb]

@[simp] theorem maskVec_shiftRight {steps : Nat} (x : Nat) (j : Fin steps)
    (hj : j.val + 1 < steps) :
    maskVec steps (x >>> 1) j = maskVec steps x ⟨j.val + 1, hj⟩ := by
  simp [maskVec, Nat.testBit_shiftRight, Nat.add_comm]

/-- A successful packed pivot equation implies the actual matrix row vanishes on
an extended Krylov vector. -/
theorem pivot_check_sound {m n p d : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (E : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (v : Nat → Fin d → ZMod 2) (state : Nat → Nat) (pivotRows : Nat → List Nat)
    (i : Fin p) (hrow : M.row (ρ i) = sparseRow n (pivotRows i.val))
    (hstate : ∀ c : Nat, maskVec (2 * d) (state c) = fun t =>
      if h : c < n then E (v t.val) ⟨c, h⟩ else 0)
    (hcheck : checkZero (2 * d) (xorRow state (pivotRows i.val)) = true)
    {t : Nat} (ht : t < 2 * d) : M.row (ρ i) ⬝ᵥ E (v t) = 0 := by
  have hm := maskVec_xorRow_apply E v state hstate (pivotRows i.val) ⟨t, ht⟩
  have hz := maskVec_eq_zero_of_checkZero hcheck ⟨t, ht⟩ (by simpa using ht)
  rw [hrow, sparseRow_dotProduct]
  rw [← hm]
  exact hz

/-- A successful packed residual equation implies one coordinate of the actual
quotient action equation. -/
theorem residual_check_sound {m n d : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (σ : Fin d → Fin m) (E : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (v : Nat → Fin d → ZMod 2) (state x : Nat → Nat) (residualRows : Nat → List Nat)
    (c : Fin d) (hrow : M.row (σ c) = sparseRow n (residualRows c.val))
    (hstate : ∀ col : Nat, maskVec (2 * d) (state col) = fun t =>
      if h : col < n then E (v t.val) ⟨col, h⟩ else 0)
    (hx : maskVec (2 * d) (x c.val) = fun t => v t.val c)
    (hcheck : checkNext (2 * d - 1) (xorRow state (residualRows c.val))
      (x c.val >>> 1) = true)
    {t : Nat} (ht : t < 2 * d - 1) :
    (residualMatrix M σ *ᵥ E (v t)) c = v (t + 1) c := by
  have ht0 : t < 2 * d := by omega
  have ht1 : t + 1 < 2 * d := by omega
  have hm := maskVec_xorRow_apply E v state hstate (residualRows c.val) ⟨t, ht0⟩
  have heq := maskVec_eq_of_checkNext hcheck ⟨t, ht0⟩ (by simpa using ht)
  have hshift := maskVec_shiftRight (steps := 2 * d) (x c.val) ⟨t, ht0⟩ ht1
  have hnext : maskVec (2 * d) (x c.val >>> 1) ⟨t, ht0⟩ = v (t + 1) c := by
    rw [hshift]
    exact congrFun hx ⟨t + 1, ht1⟩
  calc
    (residualMatrix M σ *ᵥ E (v t)) c = M.row (σ c) ⬝ᵥ E (v t) := rfl
    _ = sparseSum n (residualRows c.val) (E (v t)) := by rw [hrow, sparseRow_dotProduct]
    _ = maskVec (2 * d) (xorRow state (residualRows c.val)) ⟨t, ht0⟩ := hm.symm
    _ = maskVec (2 * d) (x c.val >>> 1) ⟨t, ht0⟩ := heq
    _ = v (t + 1) c := hnext

/-- One sparse sweep over all pivot and residual incidences.  State lookup is an
arbitrary function: an instance can use a depth-17 tree or generated direct
definitions, and no `Array`/`List` lookup is imposed by this interface. -/
def circuitOK (p d : Nat) (state x : Nat → Nat) (pivotRows residualRows : Nat → List Nat) : Bool :=
  FlatLead.scan (fun i => checkZero (2 * d) (xorRow state (pivotRows i))) 0 p &&
  FlatLead.scan (fun c => checkNext (2 * d - 1) (xorRow state (residualRows c))
    (x c >>> 1)) 0 d

/-- Complete checker soundness: all `2*d` pivot evaluations and all `2*d-1`
successive quotient action equations hold in the original GF(2) matrix. -/
theorem circuitOK_sound {m n p d : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (σ : Fin d → Fin m)
    (E : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (v : Nat → Fin d → ZMod 2)
    (state x : Nat → Nat) (pivotRows residualRows : Nat → List Nat)
    (hprow : ∀ i, M.row (ρ i) = sparseRow n (pivotRows i.val))
    (hrrow : ∀ c, M.row (σ c) = sparseRow n (residualRows c.val))
    (hstate : ∀ c : Nat, maskVec (2 * d) (state c) = fun t =>
      if h : c < n then E (v t.val) ⟨c, h⟩ else 0)
    (hx : ∀ c : Fin d, maskVec (2 * d) (x c.val) = fun t => v t.val c)
    (hcheck : circuitOK p d state x pivotRows residualRows = true) :
    (∀ (i : Fin p) (t : Nat), t < 2 * d → M.row (ρ i) ⬝ᵥ E (v t) = 0) ∧
    (∀ t < 2 * d - 1, quotientAction M σ E (v t) = v (t + 1)) := by
  rw [circuitOK, Bool.and_eq_true] at hcheck
  constructor
  · intro i t ht
    exact pivot_check_sound M ρ E v state pivotRows i (hprow i) hstate
      (FlatLead.scan_fin hcheck.1 i) ht
  · intro t ht
    funext c
    exact residual_check_sound M σ E v state x residualRows c (hrrow c) hstate (hx c)
      (FlatLead.scan_fin hcheck.2 c) ht

/-- End-to-end rank certificate.  The reversed-Padé/Krylov development only
needs to supply `hshift`; the circuit and this theorem supply everything else. -/
theorem rank_ge_of_circuit {m n p d : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m)
    (E : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (v : Nat → Fin d → ZMod 2)
    (state x : Nat → Nat) (pivotRows residualRows : Nat → List Nat)
    (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), j.val < (π i).val → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hshift : LinearIndependent (ZMod 2) (fun i : Fin d => v (i.val + 1)))
    (hprow : ∀ i, M.row (ρ i) = sparseRow n (pivotRows i.val))
    (hrrow : ∀ c, M.row (σ c) = sparseRow n (residualRows c.val))
    (hstate : ∀ c : Nat, maskVec (2 * d) (state c) = fun t =>
      if h : c < n then E (v t.val) ⟨c, h⟩ else 0)
    (hx : ∀ c : Fin d, maskVec (2 * d) (x c.val) = fun t => v t.val c)
    (hcheck : circuitOK p d state x pivotRows residualRows = true) : p + d ≤ M.rank := by
  have hs := circuitOK_sound M ρ σ E v state x pivotRows residualRows
    hprow hrrow hstate hx hcheck
  apply rank_ge_of_triangular_quotient M ρ π σ E hinj hzero hnz v
  · intro i k hk
    exact hs.1 i k (by omega)
  · intro k hk
    exact hs.2 k (by omega)
  · exact hshift

/-- The actual original-column vector encoded by a packed state at time `t`. -/
def packedVector (n : Nat) (state : Nat → Nat) (t : Nat) : Fin n → ZMod 2 :=
  fun j => if (state j.val).testBit t then 1 else 0

/-- The free-coordinate vector encoded by the supplied packets `x`. -/
def freeVector {d : Nat} (x : Nat → Nat) (t : Nat) : Fin d → ZMod 2 :=
  fun c => if (x c.val).testBit t then 1 else 0

@[simp] theorem maskVec_packedVector {n steps : Nat} (state : Nat → Nat) (j : Fin n)
    (t : Fin steps) : maskVec steps (state j.val) t = packedVector n state t.val j := rfl

@[simp] theorem maskVec_freeVector {d steps : Nat} (x : Nat → Nat) (c : Fin d)
    (t : Fin steps) : maskVec steps (x c.val) t = freeVector x t.val c := rfl

theorem packedVector_free {n d : Nat} (state : Nat → Nat) (free : Fin d → Fin n)
    (x : Nat → Nat) (hfree : ∀ c, state (free c).val = x c.val) (t : Nat) (c : Fin d) :
    packedVector n state t (free c) = freeVector x t c := by
  simp [packedVector, freeVector, hfree]

/-- XOR correctness without any abstract extension or separately supplied state
specification.  Every instruction column is required to be in range. -/
theorem maskVec_xorRow_packed {steps n : Nat} (state : Nat → Nat) (cols : List Nat)
    (hvalid : ∀ c ∈ cols, c < n) (t : Fin steps) :
    maskVec steps (xorRow state cols) t = sparseSum n cols (packedVector n state t.val) := by
  induction cols with
  | nil => simp [xorRow, sparseSum, maskVec]
  | cons c cs ih =>
    have hc : c < n := hvalid c (by simp)
    have hcs : ∀ b ∈ cs, b < n := by intro b hb; exact hvalid b (by simp [hb])
    simp only [xorRow, maskVec_add, Pi.add_apply, ih hcs, sparseSum, List.map_cons,
      List.sum_cons, hc, dite_true]
    rfl

/-- The packed checker directly proves equations for the vectors decoded from
`state` and `x`; there is no existential or classical extension in this API. -/
theorem circuitOK_sound_packed {m n p d : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (σ : Fin d → Fin m)
    (state x : Nat → Nat) (pivotRows residualRows : Nat → List Nat)
    (hprow : ∀ i, M.row (ρ i) = sparseRow n (pivotRows i.val))
    (hrrow : ∀ c, M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivotRows i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (hcheck : circuitOK p d state x pivotRows residualRows = true) :
    (∀ (i : Fin p) (t : Nat), t < 2 * d →
      M.row (ρ i) ⬝ᵥ packedVector n state t = 0) ∧
    (∀ t < 2 * d - 1, residualMatrix M σ *ᵥ packedVector n state t = freeVector x (t + 1)) := by
  rw [circuitOK, Bool.and_eq_true] at hcheck
  constructor
  · intro i t ht
    have hm := maskVec_xorRow_packed (steps := 2 * d) state (pivotRows i.val)
      (hpvalid i) ⟨t, ht⟩
    have hz := maskVec_eq_zero_of_checkZero (FlatLead.scan_fin hcheck.1 i) ⟨t, ht⟩
      (by simpa using ht)
    rw [hprow i, sparseRow_dotProduct, ← hm]
    exact hz
  · intro t ht
    funext c
    have ht0 : t < 2 * d := by omega
    have ht1 : t + 1 < 2 * d := by omega
    have hm := maskVec_xorRow_packed (steps := 2 * d) state (residualRows c.val)
      (hrvalid c) ⟨t, ht0⟩
    have heq := maskVec_eq_of_checkNext (FlatLead.scan_fin hcheck.2 c) ⟨t, ht0⟩
      (by simpa using ht)
    have hshift := maskVec_shiftRight (steps := 2 * d) (x c.val) ⟨t, ht0⟩ ht1
    calc
      (residualMatrix M σ *ᵥ packedVector n state t) c =
          M.row (σ c) ⬝ᵥ packedVector n state t := rfl
      _ = sparseSum n (residualRows c.val) (packedVector n state t) := by
        rw [hrrow c, sparseRow_dotProduct]
      _ = maskVec (2 * d) (xorRow state (residualRows c.val)) ⟨t, ht0⟩ := hm.symm
      _ = maskVec (2 * d) (x c.val >>> 1) ⟨t, ht0⟩ := heq
      _ = freeVector x (t + 1) c := by rw [hshift]; rfl

/-- End-to-end rank bound directly from decoded packed vectors, with arbitrary
column-order keys. -/
theorem rank_ge_of_packed_circuit_key {m n p d : Nat}
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m) (key : Fin n → Nat)
    (state x : Nat → Nat) (pivotRows residualRows : Nat → List Nat)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hshift : LinearIndependent (ZMod 2) (fun i : Fin d => freeVector (d := d) x (i.val + 1)))
    (hprow : ∀ i, M.row (ρ i) = sparseRow n (pivotRows i.val))
    (hrrow : ∀ c, M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivotRows i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (hcheck : circuitOK p d state x pivotRows residualRows = true) : p + d ≤ M.rank := by
  have hs := circuitOK_sound_packed M ρ σ state x pivotRows residualRows
    hprow hrrow hpvalid hrvalid hcheck
  apply rank_ge_of_triangular_quotient_z_key M ρ π σ key
    (packedVector n state) (freeVector x) hkey hinj hzero hnz
  · intro i k hk
    exact hs.1 i k (by omega)
  · intro k hk
    exact hs.2 k (by omega)
  · exact hshift

/-! ### Threaded logarithmic-depth state

`NatTree` is a little-endian binary trie.  At depth 17 it addresses 131072
columns, enough for the 92618-column instance.  `treeUpdate` copies only the
path being changed.  In particular, pivot solving never re-evaluates an earlier
pivot definition recursively. -/
inductive NatTree where
  | empty
  | leaf (value : Nat)
  | node (left right : NatTree)

def treeLeft : NatTree → NatTree
  | .node l _ => l
  | _ => .empty

def treeRight : NatTree → NatTree
  | .node _ r => r
  | _ => .empty

def treeLookup (depth : Nat) (t : NatTree) (k : Nat) : Nat :=
  match depth, t with
  | 0, .leaf value => value
  | 0, _ => 0
  | _ + 1, .node l r =>
      if k % 2 = 0 then treeLookup (depth - 1) l (k / 2)
      else treeLookup (depth - 1) r (k / 2)
  | _ + 1, _ => 0

def treeUpdate (depth : Nat) (t : NatTree) (k value : Nat) : NatTree :=
  match depth with
  | 0 => .leaf value
  | d + 1 =>
      if k % 2 = 0 then
        .node (treeUpdate d (treeLeft t) (k / 2) value) (treeRight t)
      else
        .node (treeLeft t) (treeUpdate d (treeRight t) (k / 2) value)

@[simp] theorem treeLookup_empty (depth k : Nat) : treeLookup depth .empty k = 0 := by
  cases depth <;> rfl

theorem treeLookup_succ_even {depth : Nat} (t : NatTree) (k : Nat) (hk : k % 2 = 0) :
    treeLookup (depth + 1) t k = treeLookup depth (treeLeft t) (k / 2) := by
  cases t <;> simp [treeLookup, treeLeft, hk]

theorem treeLookup_succ_odd {depth : Nat} (t : NatTree) (k : Nat) (hk : k % 2 ≠ 0) :
    treeLookup (depth + 1) t k = treeLookup depth (treeRight t) (k / 2) := by
  cases t <;> simp [treeLookup, treeRight, hk]

theorem treeLookup_update_same (depth : Nat) (t : NatTree) (k value : Nat)
    (hk : k < 2 ^ depth) : treeLookup depth (treeUpdate depth t k value) k = value := by
  induction depth generalizing t k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst k
    rfl
  | succ d ih =>
    have hkd : k / 2 < 2 ^ d := by
      rw [pow_succ] at hk
      omega
    by_cases hpar : k % 2 = 0
    · simp [treeUpdate, treeLookup, hpar, ih _ _ hkd]
    · simp [treeUpdate, treeLookup, hpar, ih _ _ hkd]

theorem treeLookup_update_ne (depth : Nat) (t : NatTree) (k l value : Nat)
    (hk : k < 2 ^ depth) (hl : l < 2 ^ depth) (hkl : k ≠ l) :
    treeLookup depth (treeUpdate depth t l value) k = treeLookup depth t k := by
  induction depth generalizing t k l with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    have hl0 : l = 0 := by simpa using hl
    subst k
    subst l
    exact (hkl rfl).elim
  | succ d ih =>
    have hkd : k / 2 < 2 ^ d := by rw [pow_succ] at hk; omega
    have hld : l / 2 < 2 ^ d := by rw [pow_succ] at hl; omega
    by_cases hkpar : k % 2 = 0
    · rw [treeLookup_succ_even t k hkpar]
      by_cases hlpar : l % 2 = 0
      · have hdiv : k / 2 ≠ l / 2 := by
          intro hdiv
          apply hkl
          have hkdecomp := Nat.div_add_mod k 2
          have hldecomp := Nat.div_add_mod l 2
          omega
        simp [treeUpdate, treeLookup, hkpar, hlpar, ih _ _ _ hkd hld hdiv]
      · simp [treeUpdate, treeLookup, hkpar, hlpar]
    · rw [treeLookup_succ_odd t k hkpar]
      by_cases hlpar : l % 2 = 0
      · simp [treeUpdate, treeLookup, hkpar, hlpar]
      · have hdiv : k / 2 ≠ l / 2 := by
          intro hdiv
          apply hkl
          have hkdecomp := Nat.div_add_mod k 2
          have hldecomp := Nat.div_add_mod l 2
          have hkmod := Nat.mod_lt k (by decide : 0 < 2)
          have hlmod := Nat.mod_lt l (by decide : 0 < 2)
          omega
        simp [treeUpdate, treeLookup, hkpar, hlpar, ih _ _ _ hkd hld hdiv]

/-- One reverse-back-substitution instruction: the pivot column itself is not
in `rest`, and the new pivot packet is the XOR of all packets in `rest`. -/
structure PivotInstr where
  pivot : Nat
  rest : List Nat

def solveOne (depth : Nat) (t : NatTree) (ins : PivotInstr) : NatTree :=
  treeUpdate depth t ins.pivot (xorRow (treeLookup depth t) ins.rest)

/-- `Solved` is the full-width packed equation `pivot = XOR rest`. -/
def Solved (depth : Nat) (t : NatTree) (ins : PivotInstr) : Prop :=
  treeLookup depth t ins.pivot = xorRow (treeLookup depth t) ins.rest

theorem xorRow_congr {cols : List Nat} {f g : Nat → Nat}
    (h : ∀ c ∈ cols, f c = g c) : xorRow f cols = xorRow g cols := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ∈ c :: cs := by simp
    have hcs : ∀ b ∈ cs, f b = g b := by intro b hb; exact h b (by simp [hb])
    simp only [xorRow, h c hc, ih hcs]

theorem solved_solveOne (depth : Nat) (t : NatTree) (ins : PivotInstr)
    (hp : ins.pivot < 2 ^ depth) (hpnot : ins.pivot ∉ ins.rest)
    (hrest : ∀ c ∈ ins.rest, c < 2 ^ depth) : Solved depth (solveOne depth t ins) ins := by
  unfold Solved solveOne
  rw [treeLookup_update_same _ _ _ _ hp]
  apply xorRow_congr
  intro c hc
  symm
  apply treeLookup_update_ne
  · exact hrest c hc
  · exact hp
  · intro heq
    apply hpnot
    simpa [← heq] using hc

theorem solved_update_of_avoid (depth : Nat) (t : NatTree) (ins : PivotInstr)
    (k value : Nat) (hk : k < 2 ^ depth)
    (havoid : k ∉ ins.pivot :: ins.rest)
    (hbound : ∀ c ∈ ins.pivot :: ins.rest, c < 2 ^ depth)
    (hs : Solved depth t ins) : Solved depth (treeUpdate depth t k value) ins := by
  have hp : treeLookup depth (treeUpdate depth t k value) ins.pivot =
      treeLookup depth t ins.pivot := by
    apply treeLookup_update_ne
    · exact hbound ins.pivot (by simp)
    · exact hk
    · intro heq
      exact havoid (by simp [← heq])
  have hr : xorRow (treeLookup depth (treeUpdate depth t k value)) ins.rest =
      xorRow (treeLookup depth t) ins.rest := by
    apply xorRow_congr
    intro c hc
    apply treeLookup_update_ne
    · exact hbound c (by simp [hc])
    · exact hk
    · intro heq
      exact havoid (by simp [hc, ← heq])
  unfold Solved
  rw [hp, hr]
  exact hs

/-- Process rows `steps-1, ..., 0`.  The tree is threaded linearly through the
updates; no packed state for an earlier time is stored or recomputed. -/
def solveReverse (depth : Nat) (pivots : Nat → Nat) (rests : Nat → List Nat) :
    Nat → NatTree → NatTree
  | 0, t => t
  | steps + 1, t =>
      solveReverse depth pivots rests steps
        (solveOne depth t ⟨pivots steps, rests steps⟩)

def SolvedAt (depth : Nat) (t : NatTree) (pivots : Nat → Nat)
    (rests : Nat → List Nat) (i : Nat) : Prop :=
  Solved depth t ⟨pivots i, rests i⟩

theorem solved_solveReverse_preserved {depth : Nat} (pivots : Nat → Nat)
    (rests : Nat → List Nat) (i steps : Nat) (t : NatTree)
    (havoid : ∀ j < steps, pivots j ∉ pivots i :: rests i)
    (hpivbound : ∀ j < steps, pivots j < 2 ^ depth)
    (hbound : ∀ c ∈ pivots i :: rests i, c < 2 ^ depth)
    (hs : SolvedAt depth t pivots rests i) :
    SolvedAt depth (solveReverse depth pivots rests steps t) pivots rests i := by
  induction steps generalizing t with
  | zero => exact hs
  | succ p ih =>
    rw [solveReverse]
    apply ih
    · intro j hj
      exact havoid j (by omega)
    · intro j hj
      exact hpivbound j (by omega)
    · apply solved_update_of_avoid
      · exact hpivbound p (by omega)
      · exact havoid p (by omega)
      · exact hbound
      · exact hs

theorem solveReverse_solved {depth : Nat} (pivots : Nat → Nat)
    (rests : Nat → List Nat) (steps : Nat) (t : NatTree)
    (horder : ∀ i < steps, ∀ j, j < i → pivots j ∉ pivots i :: rests i)
    (hself : ∀ i < steps, pivots i ∉ rests i)
    (hbound : ∀ i < steps, ∀ c, c ∈ pivots i :: rests i → c < 2 ^ depth)
    (i : Nat) (hi : i < steps) :
    SolvedAt depth (solveReverse depth pivots rests steps t) pivots rests i := by
  induction steps generalizing t i with
  | zero => omega
  | succ p ih =>
    rw [solveReverse]
    by_cases hip : i = p
    · subst i
      apply solved_solveReverse_preserved
      · intro j hj
        exact horder p (by omega) j hj
      · intro j hj
        exact hbound j (by omega) (pivots j) (by simp)
      · exact hbound p (by omega)
      · apply solved_solveOne
        · exact hbound p (by omega) (pivots p) (by simp)
        · exact hself p (by omega)
        · intro c hc
          exact hbound p (by omega) c (by simp [hc])
    · have hip' : i < p := by omega
      exact ih (solveOne depth t ⟨pivots p, rests p⟩)
        (fun k hk j hj => horder k (by omega) j hj)
        (fun k hk => hself k (by omega))
        (fun k hk => hbound k (by omega)) i hip'

theorem checkZero_of_solvedAt {depth width : Nat} (t : NatTree)
    (pivots : Nat → Nat) (rests : Nat → List Nat) (i : Nat)
    (hs : SolvedAt depth t pivots rests i) :
    checkZero width (xorRow (treeLookup depth t) (pivots i :: rests i)) = true := by
  have hx : xorRow (treeLookup depth t) (pivots i :: rests i) = 0 := by
    simp only [xorRow]
    rw [show treeLookup depth t (pivots i) = xorRow (treeLookup depth t) (rests i) from hs]
    exact Nat.xor_self _
  simp [checkZero, hx]

/-- The full executable pass.  It computes the final packed pivot state once,
then checks all residual action rows in that same state. -/
def machineOK (depth p d : Nat) (pivots : Nat → Nat) (rests residualRows : Nat → List Nat)
    (initial : NatTree) (x : Nat → Nat) : Bool :=
  let final := solveReverse depth pivots rests p initial
  FlatLead.scan
    (fun c => checkNext (2 * d - 1)
      (xorRow (treeLookup depth final) (residualRows c)) (x c >>> 1)) 0 d

/-- Soundness of the threaded state pass, without constructing an extension. -/
theorem machineOK_sound {m n p d depth : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (σ : Fin d → Fin m)
    (pivots : Nat → Nat) (rests residualRows : Nat → List Nat)
    (initial : NatTree) (x : Nat → Nat)
    (hprow : ∀ (i : Fin p), M.row (ρ i) = sparseRow n (pivots i.val :: rests i.val))
    (hrrow : ∀ (c : Fin d), M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivots i.val :: rests i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (horder : ∀ i < p, ∀ j, j < i → pivots j ∉ pivots i :: rests i)
    (hself : ∀ i < p, pivots i ∉ rests i)
    (hdepth : ∀ i < p, ∀ c, c ∈ pivots i :: rests i → c < 2 ^ depth)
    (hcheck : machineOK depth p d pivots rests residualRows initial x = true) :
    let final := solveReverse depth pivots rests p initial
    (∀ (i : Fin p) (t : Nat), t < 2 * d →
      M.row (ρ i) ⬝ᵥ packedVector n (treeLookup depth final) t = 0) ∧
    (∀ t < 2 * d - 1,
      residualMatrix M σ *ᵥ packedVector n (treeLookup depth final) t = freeVector x (t + 1)) := by
  dsimp only
  let final := solveReverse depth pivots rests p initial
  have hs : ∀ i < p, SolvedAt depth final pivots rests i := by
    intro i hi
    exact solveReverse_solved pivots rests p initial horder hself hdepth i hi
  constructor
  · intro i t ht
    have hm := maskVec_xorRow_packed (steps := 2 * d) (treeLookup depth final)
      (pivots i.val :: rests i.val) (hpvalid i) ⟨t, ht⟩
    have hc := checkZero_of_solvedAt (width := 2 * d) final pivots rests i.val (hs i.val i.isLt)
    have hz := maskVec_eq_zero_of_checkZero hc ⟨t, ht⟩ (by simpa using ht)
    rw [hprow i, sparseRow_dotProduct, ← hm]
    exact hz
  · intro t ht
    funext c
    have ht0 : t < 2 * d := by omega
    have ht1 : t + 1 < 2 * d := by omega
    have hm := maskVec_xorRow_packed (steps := 2 * d) (treeLookup depth final)
      (residualRows c.val) (hrvalid c) ⟨t, ht0⟩
    have heq := maskVec_eq_of_checkNext (FlatLead.scan_fin hcheck c) ⟨t, ht0⟩
      (by simpa using ht)
    have hshift := maskVec_shiftRight (steps := 2 * d) (x c.val) ⟨t, ht0⟩ ht1
    calc
      (residualMatrix M σ *ᵥ packedVector n (treeLookup depth final) t) c =
          M.row (σ c) ⬝ᵥ packedVector n (treeLookup depth final) t := rfl
      _ = sparseSum n (residualRows c.val) (packedVector n (treeLookup depth final) t) := by
        rw [hrrow c, sparseRow_dotProduct]
      _ = maskVec (2 * d) (xorRow (treeLookup depth final) (residualRows c.val)) ⟨t, ht0⟩ := hm.symm
      _ = maskVec (2 * d) (x c.val >>> 1) ⟨t, ht0⟩ := heq
      _ = freeVector x (t + 1) c := by rw [hshift]; rfl

/-- End-to-end soundness of the executable threaded machine. -/
theorem rank_ge_of_machine_key {m n p d depth : Nat}
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m) (key : Fin n → Nat)
    (pivots : Nat → Nat) (rests residualRows : Nat → List Nat)
    (initial : NatTree) (x : Nat → Nat)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hshift : LinearIndependent (ZMod 2) (fun i : Fin d => freeVector (d := d) x (i.val + 1)))
    (hprow : ∀ (i : Fin p), M.row (ρ i) = sparseRow n (pivots i.val :: rests i.val))
    (hrrow : ∀ (c : Fin d), M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivots i.val :: rests i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (horder : ∀ i < p, ∀ j, j < i → pivots j ∉ pivots i :: rests i)
    (hself : ∀ i < p, pivots i ∉ rests i)
    (hdepth : ∀ i < p, ∀ c, c ∈ pivots i :: rests i → c < 2 ^ depth)
    (hcheck : machineOK depth p d pivots rests residualRows initial x = true) : p + d ≤ M.rank := by
  let final := solveReverse depth pivots rests p initial
  have hs := machineOK_sound M ρ σ pivots rests residualRows initial x
    hprow hrrow hpvalid hrvalid horder hself hdepth hcheck
  apply rank_ge_of_triangular_quotient_z_key M ρ π σ key
    (packedVector n (treeLookup depth final)) (freeVector x) hkey hinj hzero hnz
  · intro i k hk
    exact hs.1 i k (by omega)
  · intro k hk
    exact hs.2 k (by omega)
  · exact hshift

/-- Load explicit `(column, packet)` assignments into an initially empty trie. -/
def treeLoadFrom (depth : Nat) (t : NatTree) : List (Nat × Nat) → NatTree
  | [] => t
  | e :: es => treeLoadFrom depth (treeUpdate depth t e.1 e.2) es

def treeLoad (depth : Nat) (entries : List (Nat × Nat)) : NatTree :=
  treeLoadFrom depth .empty entries

theorem treeLookup_loadFrom_not_mem {depth : Nat} (entries : List (Nat × Nat))
    (t : NatTree) (k : Nat) (hk : k < 2 ^ depth)
    (hb : ∀ e ∈ entries, e.1 < 2 ^ depth)
    (hnot : k ∉ entries.map Prod.fst) :
    treeLookup depth (treeLoadFrom depth t entries) k = treeLookup depth t k := by
  induction entries generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [treeLoadFrom]
    have hnot' : k ∉ l.map Prod.fst := by
      intro h
      exact hnot (by simp [h])
    rw [ih (treeUpdate depth t a.1 a.2) (fun e he => hb e (by simp [he])) hnot']
    apply treeLookup_update_ne
    · exact hk
    · exact hb a (by simp)
    · intro hka
      exact hnot (by simp [← hka])

theorem treeLookup_loadFrom_of_mem {depth : Nat} (entries : List (Nat × Nat))
    (t : NatTree) (k v : Nat) (hnd : (entries.map Prod.fst).Nodup)
    (hb : ∀ e ∈ entries, e.1 < 2 ^ depth) (he : (k, v) ∈ entries) :
    treeLookup depth (treeLoadFrom depth t entries) k = v := by
  induction entries generalizing t with
  | nil => simp at he
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hka : k = a.1
    · subst k
      have hva : v = a.2 := by
        have hea : (a.1, v) = a := by
          rcases List.mem_cons.mp he with h | h
          · exact h
          · exfalso
            apply hnd.1
            exact List.mem_map.mpr ⟨(a.1, v), h, rfl⟩
        exact congrArg Prod.snd hea
      subst v
      simp only [treeLoadFrom]
      rw [treeLookup_loadFrom_not_mem l (treeUpdate depth t a.1 a.2) a.1
        (hb a (by simp)) (fun e he => hb e (by simp [he])) hnd.1]
      exact treeLookup_update_same depth t a.1 a.2 (hb a (by simp))
    · have hetail : (k, v) ∈ l := by
        rcases List.mem_cons.mp he with h | h
        · exact (hka (congrArg Prod.fst h)).elim
        · exact h
      exact ih (treeUpdate depth t a.1 a.2) hnd.2
        (fun e he => hb e (by simp [he])) hetail

theorem treeLookup_load_of_mem {depth : Nat} (entries : List (Nat × Nat)) (k v : Nat)
    (hnd : (entries.map Prod.fst).Nodup)
    (hb : ∀ e ∈ entries, e.1 < 2 ^ depth) (he : (k, v) ∈ entries) :
    treeLookup depth (treeLoad depth entries) k = v :=
  treeLookup_loadFrom_of_mem entries .empty k v hnd hb he

theorem treeLookup_load_of_not_mem {depth : Nat} (entries : List (Nat × Nat)) (k : Nat)
    (hk : k < 2 ^ depth) (hb : ∀ e ∈ entries, e.1 < 2 ^ depth)
    (hnot : k ∉ entries.map Prod.fst) : treeLookup depth (treeLoad depth entries) k = 0 := by
  rw [treeLoad, treeLookup_loadFrom_not_mem entries .empty k hk hb hnot]
  exact treeLookup_empty depth k

/-- Computable initialization from free and dropped columns. -/
def freeEntries {d : Nat} (free : Fin d → Fin n) (x : Nat → Nat) : List (Nat × Nat) :=
  List.ofFn fun c => ((free c).val, x c.val)

def dropEntries {q : Nat} (drops : Fin q → Fin n) : List (Nat × Nat) :=
  List.ofFn fun c => ((drops c).val, 0)

theorem initialEntries_key_lt {n d q depth : Nat} (free : Fin d → Fin n)
    (drops : Fin q → Fin n) (x : Nat → Nat) (hn : n ≤ 2 ^ depth) :
    ∀ e ∈ freeEntries free x ++ dropEntries drops, e.1 < 2 ^ depth := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
    exact lt_of_lt_of_le (free c).isLt hn
  · obtain ⟨c, rfl⟩ := List.mem_ofFn.mp he
    exact lt_of_lt_of_le (drops c).isLt hn

def initialTree {d q : Nat} (depth : Nat) (free : Fin d → Fin n) (drops : Fin q → Fin n)
    (x : Nat → Nat) : NatTree :=
  treeLoad depth (freeEntries free x ++ dropEntries drops)

theorem treeLookup_initialTree_free {d q depth : Nat} (free : Fin d → Fin n)
    (drops : Fin q → Fin n) (x : Nat → Nat)
    (hnd : ((freeEntries free x ++ dropEntries drops).map Prod.fst).Nodup)
    (hb : ∀ e ∈ freeEntries free x ++ dropEntries drops, e.1 < 2 ^ depth) (c : Fin d) :
    treeLookup depth (initialTree depth free drops x) (free c).val = x c.val := by
  apply treeLookup_load_of_mem
  · exact hnd
  · exact hb
  · apply List.mem_append_left
    exact List.mem_ofFn.mpr ⟨c, rfl⟩

theorem treeLookup_initialTree_drop {d q depth : Nat} (free : Fin d → Fin n)
    (drops : Fin q → Fin n) (x : Nat → Nat)
    (hnd : ((freeEntries free x ++ dropEntries drops).map Prod.fst).Nodup)
    (hb : ∀ e ∈ freeEntries free x ++ dropEntries drops, e.1 < 2 ^ depth) (c : Fin q) :
    treeLookup depth (initialTree depth free drops x) (drops c).val = 0 := by
  apply treeLookup_load_of_mem
  · exact hnd
  · exact hb
  · apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨c, rfl⟩

/-- Columns never selected as pivots keep their initial packets throughout the
reverse solve. -/
theorem treeLookup_solveReverse_not_mem {depth : Nat} (pivots : Nat → Nat)
    (rests : Nat → List Nat) (steps : Nat) (t : NatTree) (k : Nat)
    (hk : k < 2 ^ depth) (hp : ∀ i < steps, pivots i < 2 ^ depth)
    (hnot : ∀ i < steps, pivots i ≠ k) :
    treeLookup depth (solveReverse depth pivots rests steps t) k = treeLookup depth t k := by
  induction steps generalizing t with
  | zero => rfl
  | succ p ih =>
    rw [solveReverse]
    rw [ih (solveOne depth t ⟨pivots p, rests p⟩)
      (fun i hi => hp i (by omega)) (fun i hi => hnot i (by omega))]
    exact treeLookup_update_ne depth t k (pivots p) _ hk (hp p (by omega))
      (hnot p (by omega)).symm

/-- Complete machine certificate with the Krylov side discharged by a shifted
reversed-Padé certificate.  Free and dropped columns are specified only in the
initial state; pivot avoidance proves that their packets persist. -/
theorem rank_ge_of_machine_pade_key {m n p d q N depth : Nat}
    (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m)
    (free : Fin d → Fin n) (drops : Fin q → Fin n) (key : Fin n → Nat)
    (u : Fin d → ZMod 2) (R P U V : Polynomial (ZMod 2))
    (pivots : Nat → Nat) (rests residualRows : Nat → List Nat)
    (initial : NatTree) (x : Nat → Nat)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hcover : ∀ j, (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j))
    (hN : N = 2 * d - 1) (hRdeg : R.natDegree = d) (hPdeg : P.natDegree < d)
    (hpade : Polynomial.X ^ N ∣
      R * KrylovCert.seqPoly N (fun i => u ⬝ᵥ freeVector x (i + 1)) - P)
    (hbezout : R * U + P * V = 1)
    (hprow : ∀ (i : Fin p), M.row (ρ i) = sparseRow n (pivots i.val :: rests i.val))
    (hrrow : ∀ (c : Fin d), M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivots i.val :: rests i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (horder : ∀ i < p, ∀ j, j < i → pivots j ∉ pivots i :: rests i)
    (hself : ∀ i < p, pivots i ∉ rests i)
    (hdepth : ∀ i < p, ∀ c, c ∈ pivots i :: rests i → c < 2 ^ depth)
    (hn : n ≤ 2 ^ depth)
    (hinitfree : ∀ c, treeLookup depth initial (free c).val = x c.val)
    (hinitdrop : ∀ c, treeLookup depth initial (drops c).val = 0)
    (hfreepivot : ∀ i < p, ∀ c, pivots i ≠ (free c).val)
    (hdroppivot : ∀ i < p, ∀ c, pivots i ≠ (drops c).val)
    (hcheck : machineOK depth p d pivots rests residualRows initial x = true) :
    p + d ≤ M.rank := by
  let final := solveReverse depth pivots rests p initial
  have hs := machineOK_sound M ρ σ pivots rests residualRows initial x
    hprow hrrow hpvalid hrvalid horder hself hdepth hcheck
  have hp : ∀ i < p, pivots i < 2 ^ depth := by
    intro i hi
    exact hdepth i hi (pivots i) (by simp)
  have hfreeLookup : ∀ c, treeLookup depth final (free c).val = x c.val := by
    intro c
    rw [show treeLookup depth final (free c).val = treeLookup depth initial (free c).val from
      treeLookup_solveReverse_not_mem pivots rests p initial (free c).val
        (lt_of_lt_of_le (free c).isLt hn) hp (fun i hi => hfreepivot i hi c)]
    exact hinitfree c
  have hdropLookup : ∀ c, treeLookup depth final (drops c).val = 0 := by
    intro c
    rw [show treeLookup depth final (drops c).val = treeLookup depth initial (drops c).val from
      treeLookup_solveReverse_not_mem pivots rests p initial (drops c).val
        (lt_of_lt_of_le (drops c).isLt hn) hp (fun i hi => hdroppivot i hi c)]
    exact hinitdrop c
  have hfree : ∀ k < 2 * d, ∀ c,
      packedVector n (treeLookup depth final) k (free c) = freeVector x k c := by
    intro k _ c
    exact packedVector_free (treeLookup depth final) free x hfreeLookup k c
  have hdrop : ∀ k < 2 * d, ∀ c,
      packedVector n (treeLookup depth final) k (drops c) = 0 := by
    intro k _ c
    simp [packedVector, hdropLookup c]
  have hli : LinearIndependent (ZMod 2) (fun i : Fin d => freeVector x (i.val + 1)) :=
    shifted_linearIndependent_of_pade_z M ρ π σ free drops key
      (packedVector n (treeLookup depth final)) (freeVector x) u R P U V
      hkey hzero hnz hcover hs.1 hs.2 hfree hdrop hN hRdeg hPdeg hpade hbezout
  apply rank_ge_of_triangular_quotient_z_key M ρ π σ key
    (packedVector n (treeLookup depth final)) (freeVector x) hkey hinj hzero hnz
  · intro i k hk
    exact hs.1 i k (by omega)
  · intro k hk
    exact hs.2 k (by omega)
  · exact hli

/-- The packed scalar observation obtained by XORing selected free packets. -/
def observationCode (x : Nat → Nat) (cols : List Nat) : Nat := xorRow x cols

/-- Drop time zero from a packed observation. -/
def shiftedObservationCode (x : Nat → Nat) (cols : List Nat) : Nat :=
  observationCode x cols >>> 1

/-- Drop time zero and retain exactly the `N` scalar observations used by the
Padé certificate.  The modulo makes the bit-polynomial bound automatic. -/
def shiftedObservationCodeMod (N : Nat) (x : Nat → Nat) (cols : List Nat) : Nat :=
  shiftedObservationCode x cols % 2 ^ N

/-- Bits of an observation code are exactly the corresponding sparse GF(2)
observations.  No per-time proof or polynomial evaluation is needed. -/
theorem observationCode_spec {d : Nat} (x : Nat → Nat) (cols : List Nat)
    (hvalid : ∀ c ∈ cols, c < d) (t : Nat) :
    (if (observationCode x cols).testBit t then (1 : ZMod 2) else 0) =
      sparseRow d cols ⬝ᵥ freeVector x t := by
  rw [sparseRow_dotProduct]
  induction cols with
  | nil => simp [observationCode, xorRow, sparseSum]
  | cons c cs ih =>
    have hc : c < d := hvalid c (by simp)
    have hcs : ∀ a ∈ cs, a < d := fun a ha => hvalid a (by simp [ha])
    have ih := ih hcs
    change (if (xorRow x (c :: cs)).testBit t then (1 : ZMod 2) else 0) =
      (if h : c < d then freeVector x t ⟨c, h⟩ else 0) + sparseSum d cs (freeVector x t)
    change (if (xorRow x cs).testBit t then (1 : ZMod 2) else 0) =
      sparseSum d cs (freeVector x t) at ih
    rw [xorRow, Nat.testBit_xor]
    simp only [hc, dite_true, freeVector]
    generalize hb : (xorRow x cs).testBit t = b
    rw [hb] at ih
    cases b <;> cases hxc : (x c).testBit t
    · simpa using ih
    · simpa using ih.symm
    · simpa using ih
    · rw [← ih]
      exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm

theorem shiftedObservationCode_spec {d : Nat} (x : Nat → Nat) (cols : List Nat)
    (hvalid : ∀ c ∈ cols, c < d) (t : Nat) :
    (if (shiftedObservationCode x cols).testBit t then (1 : ZMod 2) else 0) =
      sparseRow d cols ⬝ᵥ freeVector x (t + 1) := by
  rw [shiftedObservationCode, Nat.testBit_shiftRight]
  simpa [Nat.add_comm] using observationCode_spec x cols hvalid (t + 1)

theorem shiftedObservationCodeMod_spec {d N : Nat} (x : Nat → Nat) (cols : List Nat)
    (hvalid : ∀ c ∈ cols, c < d) (t : Nat) (ht : t < N) :
    (if (shiftedObservationCodeMod N x cols).testBit t then (1 : ZMod 2) else 0) =
      sparseRow d cols ⬝ᵥ freeVector x (t + 1) := by
  simp only [shiftedObservationCodeMod, Nat.testBit_mod_two_pow, ht]
  exact shiftedObservationCode_spec x cols hvalid t

/-- Pack all shifted scalar observations into the bit polynomial used by the
Nat Padé certificate. -/
theorem seqPoly_shiftedObservationCodeMod {d N : Nat} (x : Nat → Nat) (cols : List Nat)
    (hvalid : ∀ c ∈ cols, c < d) :
    KrylovCert.seqPoly N (fun i => sparseRow d cols ⬝ᵥ freeVector x (i + 1)) =
      KrylovCert.bitPoly (shiftedObservationCodeMod N x cols) := by
  apply KrylovCert.seqPoly_eq_bitPoly _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  intro i hi
  exact (shiftedObservationCodeMod_spec x cols hvalid i hi).symm

/-- The shifted Krylov independence side condition, certified entirely by Nat
size, XOR, carryless multiplication and remainder checks. -/
theorem shifted_linearIndependent_of_bits_z
    {m n p d q N : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m)
    (free : Fin d → Fin n) (drops : Fin q → Fin n) (key : Fin n → Nat)
    (z : Nat → Fin n → ZMod 2) (x : Nat → Nat) (cols : List Nat)
    (r pcode ub vb : Nat)
    (hkey : Function.Injective key)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hcover : ∀ j, (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j))
    (hpivot : ∀ (i : Fin p), ∀ k < 2 * d, M.row (ρ i) ⬝ᵥ z k = 0)
    (haction : ∀ k < 2 * d - 1, residualMatrix M σ *ᵥ z k = freeVector x (k + 1))
    (hfree : ∀ k < 2 * d, ∀ c, z k (free c) = freeVector x k c)
    (hdrops : ∀ k < 2 * d, ∀ c, z k (drops c) = 0)
    (hvalid : ∀ c ∈ cols, c < d)
    (hN : N = 2 * d - 1) (hsizeR : Nat.size r = d + 1)
    (hsizeP : Nat.size pcode ≤ d)
    (hpade : (KrylovCert.clMul r (shiftedObservationCodeMod N x cols) ^^^ pcode) % 2 ^ N = 0)
    (hbezout : KrylovCert.clMul r ub ^^^ KrylovCert.clMul pcode vb = 1) :
    LinearIndependent (ZMod 2) (fun i : Fin d => freeVector (d := d) x (i.val + 1)) := by
  classical
  by_cases hd0 : d = 0
  · cases hd0
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact Fin.elim0 i
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hRdeg : (KrylovCert.bitPoly r).natDegree = d := by
      rw [KrylovCert.natDegree_bitPoly, hsizeR]
      omega
    have hPdeg : (KrylovCert.bitPoly pcode).natDegree < d := by
      rw [KrylovCert.natDegree_bitPoly]
      by_cases hp0 : pcode = 0
      · subst pcode
        simp [hd]
      · have hspos : 0 < Nat.size pcode :=
          Nat.size_pos.mpr (Nat.pos_of_ne_zero hp0)
        omega
    apply shifted_linearIndependent_of_pade_z M ρ π σ free drops key z (freeVector x)
      (sparseRow d cols) (KrylovCert.bitPoly r) (KrylovCert.bitPoly pcode)
      (KrylovCert.bitPoly ub) (KrylovCert.bitPoly vb)
      hkey hzero hnz hcover hpivot haction hfree hdrops hN hRdeg hPdeg
    · rw [seqPoly_shiftedObservationCodeMod x cols hvalid]
      exact KrylovCert.pade_bitPoly_of_xor_mod_eq_zero hpade
    · exact KrylovCert.bezout_bitPoly_of_xor_eq_one hbezout

/-- Fully packed final rank theorem for an arbitrary supplied initial tree. -/
theorem rank_ge_of_machine_bits_key
    {m n p d q N depth : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m)
    (free : Fin d → Fin n) (drops : Fin q → Fin n) (key : Fin n → Nat)
    (pivots : Nat → Nat) (rests residualRows : Nat → List Nat)
    (initial : NatTree) (x : Nat → Nat) (cols : List Nat) (r pcode ub vb : Nat)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hcover : ∀ j, (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j))
    (hprow : ∀ (i : Fin p), M.row (ρ i) = sparseRow n (pivots i.val :: rests i.val))
    (hrrow : ∀ (c : Fin d), M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivots i.val :: rests i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (horder : ∀ i < p, ∀ j, j < i → pivots j ∉ pivots i :: rests i)
    (hself : ∀ i < p, pivots i ∉ rests i)
    (hdepth : ∀ i < p, ∀ c, c ∈ pivots i :: rests i → c < 2 ^ depth)
    (hn : n ≤ 2 ^ depth)
    (hinitfree : ∀ c, treeLookup depth initial (free c).val = x c.val)
    (hinitdrop : ∀ c, treeLookup depth initial (drops c).val = 0)
    (hfreepivot : ∀ i < p, ∀ c, pivots i ≠ (free c).val)
    (hdroppivot : ∀ i < p, ∀ c, pivots i ≠ (drops c).val)
    (hvalid : ∀ c ∈ cols, c < d)
    (hN : N = 2 * d - 1) (hsizeR : Nat.size r = d + 1)
    (hsizeP : Nat.size pcode ≤ d)
    (hpade : (KrylovCert.clMul r (shiftedObservationCodeMod N x cols) ^^^ pcode) % 2 ^ N = 0)
    (hbezout : KrylovCert.clMul r ub ^^^ KrylovCert.clMul pcode vb = 1)
    (hcheck : machineOK depth p d pivots rests residualRows initial x = true) :
    p + d ≤ M.rank := by
  let final := solveReverse depth pivots rests p initial
  have hs := machineOK_sound M ρ σ pivots rests residualRows initial x
    hprow hrrow hpvalid hrvalid horder hself hdepth hcheck
  have hp : ∀ i < p, pivots i < 2 ^ depth := by
    intro i hi
    exact hdepth i hi (pivots i) (by simp)
  have hfreeLookup : ∀ c, treeLookup depth final (free c).val = x c.val := by
    intro c
    rw [show treeLookup depth final (free c).val = treeLookup depth initial (free c).val from
      treeLookup_solveReverse_not_mem pivots rests p initial (free c).val
        (lt_of_lt_of_le (free c).isLt hn) hp (fun i hi => hfreepivot i hi c)]
    exact hinitfree c
  have hdropLookup : ∀ c, treeLookup depth final (drops c).val = 0 := by
    intro c
    rw [show treeLookup depth final (drops c).val = treeLookup depth initial (drops c).val from
      treeLookup_solveReverse_not_mem pivots rests p initial (drops c).val
        (lt_of_lt_of_le (drops c).isLt hn) hp (fun i hi => hdroppivot i hi c)]
    exact hinitdrop c
  have hfree : ∀ k < 2 * d, ∀ c,
      packedVector n (treeLookup depth final) k (free c) = freeVector x k c := by
    intro k _ c
    exact packedVector_free (treeLookup depth final) free x hfreeLookup k c
  have hdrop : ∀ k < 2 * d, ∀ c,
      packedVector n (treeLookup depth final) k (drops c) = 0 := by
    intro k _ c
    simp [packedVector, hdropLookup c]
  have hli : LinearIndependent (ZMod 2) (fun i : Fin d => freeVector x (i.val + 1)) :=
    shifted_linearIndependent_of_bits_z M ρ π σ free drops key
      (packedVector n (treeLookup depth final)) x cols r pcode ub vb
      hkey hzero hnz hcover hs.1 hs.2 hfree hdrop hvalid hN hsizeR hsizeP hpade hbezout
  apply rank_ge_of_triangular_quotient_z_key M ρ π σ key
    (packedVector n (treeLookup depth final)) (freeVector x) hkey hinj hzero hnz
  · intro i k hk
    exact hs.1 i k (by omega)
  · intro k hk
    exact hs.2 k (by omega)
  · exact hli

theorem rank_ge_of_initialTree_machine_bits_key
    {m n p d q N depth : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m)
    (free : Fin d → Fin n) (drops : Fin q → Fin n) (key : Fin n → Nat)
    (pivots : Nat → Nat) (rests residualRows : Nat → List Nat)
    (x : Nat → Nat) (cols : List Nat) (r pcode ub vb : Nat)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hcover : ∀ j, (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j))
    (hprow : ∀ (i : Fin p), M.row (ρ i) = sparseRow n (pivots i.val :: rests i.val))
    (hrrow : ∀ (c : Fin d), M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivots i.val :: rests i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (horder : ∀ i < p, ∀ j, j < i → pivots j ∉ pivots i :: rests i)
    (hself : ∀ i < p, pivots i ∉ rests i)
    (hdepth : ∀ i < p, ∀ c, c ∈ pivots i :: rests i → c < 2 ^ depth)
    (hn : n ≤ 2 ^ depth)
    (hnd : ((freeEntries free x ++ dropEntries drops).map Prod.fst).Nodup)
    (hfreepivot : ∀ i < p, ∀ c, pivots i ≠ (free c).val)
    (hdroppivot : ∀ i < p, ∀ c, pivots i ≠ (drops c).val)
    (hvalid : ∀ c ∈ cols, c < d)
    (hN : N = 2 * d - 1) (hsizeR : Nat.size r = d + 1)
    (hsizeP : Nat.size pcode ≤ d)
    (hpade : (KrylovCert.clMul r (shiftedObservationCodeMod N x cols) ^^^ pcode) % 2 ^ N = 0)
    (hbezout : KrylovCert.clMul r ub ^^^ KrylovCert.clMul pcode vb = 1)
    (hcheck : machineOK depth p d pivots rests residualRows
      (initialTree depth free drops x) x = true) : p + d ≤ M.rank := by
  let initial := initialTree depth free drops x
  let final := solveReverse depth pivots rests p initial
  have hs := machineOK_sound M ρ σ pivots rests residualRows initial x
    hprow hrrow hpvalid hrvalid horder hself hdepth hcheck
  have hb := initialEntries_key_lt free drops x hn
  have hp : ∀ i < p, pivots i < 2 ^ depth := by
    intro i hi
    exact hdepth i hi (pivots i) (by simp)
  have hfreeLookup : ∀ c, treeLookup depth final (free c).val = x c.val := by
    intro c
    rw [show treeLookup depth final (free c).val = treeLookup depth initial (free c).val from
      treeLookup_solveReverse_not_mem pivots rests p initial (free c).val
        (lt_of_lt_of_le (free c).isLt hn) hp (fun i hi => hfreepivot i hi c)]
    exact treeLookup_initialTree_free free drops x hnd hb c
  have hdropLookup : ∀ c, treeLookup depth final (drops c).val = 0 := by
    intro c
    rw [show treeLookup depth final (drops c).val = treeLookup depth initial (drops c).val from
      treeLookup_solveReverse_not_mem pivots rests p initial (drops c).val
        (lt_of_lt_of_le (drops c).isLt hn) hp (fun i hi => hdroppivot i hi c)]
    exact treeLookup_initialTree_drop free drops x hnd hb c
  have hfree : ∀ k < 2 * d, ∀ c,
      packedVector n (treeLookup depth final) k (free c) = freeVector x k c := by
    intro k _ c
    exact packedVector_free (treeLookup depth final) free x hfreeLookup k c
  have hdrop : ∀ k < 2 * d, ∀ c,
      packedVector n (treeLookup depth final) k (drops c) = 0 := by
    intro k _ c
    simp [packedVector, hdropLookup c]
  have hli : LinearIndependent (ZMod 2) (fun i : Fin d => freeVector x (i.val + 1)) :=
    shifted_linearIndependent_of_bits_z M ρ π σ free drops key
      (packedVector n (treeLookup depth final)) x cols r pcode ub vb
      hkey hzero hnz hcover hs.1 hs.2 hfree hdrop hvalid hN hsizeR hsizeP hpade hbezout
  apply rank_ge_of_triangular_quotient_z_key M ρ π σ key
    (packedVector n (treeLookup depth final)) (freeVector x) hkey hinj hzero hnz
  · intro i k hk
    exact hs.1 i k (by omega)
  · intro k hk
    exact hs.2 k (by omega)
  · exact hli

end PackedCircuit

/-- A linear-size certificate that the columns are partitioned into pivot, free,
and dropped classes.  Both inverse identities are checked; this avoids any
quadratic disjointness test. -/
def partitionCheck (cols : Nat) (classCode invClass : Nat → Nat) (c : Nat) : Bool :=
  decide (classCode c < cols) && decide (invClass c < cols) &&
    decide (invClass (classCode c) = c) && decide (classCode (invClass c) = c)

def partitionOK (cols : Nat) (classCode invClass : Nat → Nat) : Bool :=
  FlatLead.scan (partitionCheck cols classCode invClass) 0 cols

theorem partitionOK_sound {cols : Nat} {classCode invClass : Nat → Nat}
    (h : partitionOK cols classCode invClass = true) {c : Nat} (hc : c < cols) :
    classCode c < cols ∧ invClass c < cols ∧
      invClass (classCode c) = c ∧ classCode (invClass c) = c := by
  have hscan := FlatLead.scan_sound h (Nat.zero_le c) (by omega)
  simp only [partitionCheck, Bool.and_eq_true, decide_eq_true_eq] at hscan
  exact ⟨hscan.1.1.1, hscan.1.1.2, hscan.1.2, hscan.2⟩

theorem classCode_injective {n : Nat} {classCode invClass : Nat → Nat}
    (h : partitionOK n classCode invClass = true) :
    Function.Injective (fun j : Fin n => classCode j.val) := by
  intro a b hab
  apply Fin.ext
  have ha := (partitionOK_sound h a.isLt).2.2.1
  have hb := (partitionOK_sound h b.isLt).2.2.1
  exact ha.symm.trans ((congrArg invClass hab).trans hb)

theorem classCode_invClass_of_eq {n : Nat} {classCode invClass : Nat → Nat}
    (h : partitionOK n classCode invClass = true) {j : Fin n} {k : Nat}
    (hk : k < n) (hj : j.val = invClass k) : classCode j.val = k := by
  rw [hj]
  exact (partitionOK_sound h hk).2.2.2

theorem partition_coverage {n p d q : Nat} {classCode invClass : Nat → Nat}
    (hdim : p + d + q = n) (h : partitionOK n classCode invClass = true)
    {π : Fin p → Fin n} {free : Fin d → Fin n} {drops : Fin q → Fin n}
    (hpivot : ∀ i, (π i).val = invClass i.val)
    (hfree : ∀ c, (free c).val = invClass (p + c.val))
    (hdrop : ∀ c, (drops c).val = invClass (p + d + c.val)) (j : Fin n) :
    (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j) := by
  have hj := partitionOK_sound h j.isLt
  by_cases hp : classCode j.val < p
  · refine Or.inr (Or.inr ⟨⟨classCode j.val, hp⟩, ?_⟩)
    apply Fin.ext
    rw [hpivot]
    exact hj.2.2.1
  · by_cases hf : classCode j.val < p + d
    · refine Or.inl ⟨⟨classCode j.val - p, by omega⟩, ?_⟩
      apply Fin.ext
      rw [hfree]
      have heq : p + (classCode j.val - p) = classCode j.val := by omega
      rw [heq]
      exact hj.2.2.1
    · refine Or.inr (Or.inl ⟨⟨classCode j.val - (p + d), by omega⟩, ?_⟩)
      apply Fin.ext
      rw [hdrop]
      have heq : p + d + (classCode j.val - (p + d)) = classCode j.val := by omega
      rw [heq]
      exact hj.2.2.1

theorem initialEntries_nodup_of_partition {n p d q : Nat}
    {classCode invClass : Nat → Nat} (hdim : p + d + q = n)
    (h : partitionOK n classCode invClass = true)
    {free : Fin d → Fin n} {drops : Fin q → Fin n} {x : Nat → Nat}
    (hfree : ∀ c, (free c).val = invClass (p + c.val))
    (hdrop : ∀ c, (drops c).val = invClass (p + d + c.val)) :
    ((freeEntries free x ++ dropEntries drops).map Prod.fst).Nodup := by
  have hfreeCode : ∀ c : Fin d, classCode (free c).val = p + c.val := by
    intro c
    exact classCode_invClass_of_eq h (by omega) (hfree c)
  have hdropCode : ∀ c : Fin q, classCode (drops c).val = p + d + c.val := by
    intro c
    exact classCode_invClass_of_eq h (by omega) (hdrop c)
  have hfreeNodup : (List.ofFn (fun c : Fin d => (free c).val)).Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    apply Fin.ext
    have hc := congrArg classCode hab
    rw [hfreeCode, hfreeCode] at hc
    omega
  have hdropNodup : (List.ofFn (fun c : Fin q => (drops c).val)).Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    apply Fin.ext
    have hc := congrArg classCode hab
    rw [hdropCode, hdropCode] at hc
    omega
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · unfold freeEntries
    rw [List.map_ofFn]
    change (List.ofFn (fun c : Fin d => (free c).val)).Nodup
    exact hfreeNodup
  · unfold dropEntries
    rw [List.map_ofFn]
    change (List.ofFn (fun c : Fin q => (drops c).val)).Nodup
    exact hdropNodup
  · intro a ha b hb hab
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    rcases List.mem_ofFn.mp hw with ⟨c, rfl⟩
    rcases List.mem_map.mp hb with ⟨w, hw, rfl⟩
    rcases List.mem_ofFn.mp hw with ⟨e, rfl⟩
    have hc := congrArg classCode hab
    rw [hfreeCode, hdropCode] at hc
    omega

theorem free_ne_pivot_of_partition {n p d q : Nat} {classCode invClass : Nat → Nat}
    (hdim : p + d + q = n) (h : partitionOK n classCode invClass = true)
    {π : Fin p → Fin n} {free : Fin d → Fin n}
    (hpivot : ∀ i, (π i).val = invClass i.val)
    (hfree : ∀ c, (free c).val = invClass (p + c.val))
    (i : Fin p) (c : Fin d) : invClass i.val ≠ (free c).val := by
  intro heq
  have hc : classCode (free c).val = p + c.val :=
    classCode_invClass_of_eq h (by omega) (hfree c)
  have hi : classCode (invClass i.val) = i.val :=
    (partitionOK_sound h (by omega)).2.2.2
  rw [heq, hc] at hi
  omega

theorem drop_ne_pivot_of_partition {n p d q : Nat} {classCode invClass : Nat → Nat}
    (hdim : p + d + q = n) (h : partitionOK n classCode invClass = true)
    {drops : Fin q → Fin n}
    (hdrop : ∀ c, (drops c).val = invClass (p + d + c.val))
    (i : Fin p) (c : Fin q) : invClass i.val ≠ (drops c).val := by
  intro heq
  have hc : classCode (drops c).val = p + d + c.val :=
    classCode_invClass_of_eq h (by omega) (hdrop c)
  have hi : classCode (invClass i.val) = i.val :=
    (partitionOK_sound h (by omega)).2.2.2
  rw [heq, hc] at hi
  omega

end Elkies28.QuotientCircuit

#print axioms Elkies28.QuotientCircuit.eq_zero_of_shifted_dotProduct
#print axioms Elkies28.QuotientCircuit.independent_triangular_quotient_rows
#print axioms Elkies28.QuotientCircuit.rank_ge_of_triangular_quotient
#print axioms Elkies28.QuotientCircuit.maskVec_xorRow_apply
#print axioms Elkies28.QuotientCircuit.pivot_check_sound
#print axioms Elkies28.QuotientCircuit.residual_check_sound
#print axioms Elkies28.QuotientCircuit.circuitOK_sound
#print axioms Elkies28.QuotientCircuit.rank_ge_of_circuit
#print axioms Elkies28.QuotientCircuit.rank_ge_of_triangular_quotient_z_key
#print axioms Elkies28.QuotientCircuit.shifted_linearIndependent_of_pade_z
#print axioms Elkies28.QuotientCircuit.machineOK_sound
#print axioms Elkies28.QuotientCircuit.rank_ge_of_machine_key
#print axioms Elkies28.QuotientCircuit.rank_ge_of_machine_pade_key
#print axioms Elkies28.QuotientCircuit.observationCode_spec
#print axioms Elkies28.QuotientCircuit.seqPoly_shiftedObservationCodeMod
#print axioms Elkies28.QuotientCircuit.shifted_linearIndependent_of_bits_z
#print axioms Elkies28.QuotientCircuit.rank_ge_of_initialTree_machine_bits_key
