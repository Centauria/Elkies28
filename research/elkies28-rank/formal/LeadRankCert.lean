/-
# `Elkies28.LeadRankCert` — a kernel-checkable rank-certificate format for the KSW
relation matrix.

## Context

`Elkies28.ClassRankMatrix.twoRank_le_card_sub_of_le_rank` reduces the class-rank input
`hk` (`92618 ≤ rank M` for the mod-2 KSW relation matrix `M`, 149155 x 92638) to a
single finite statement about a concrete Boolean matrix.  What is missing is a *format*
in which that statement can be presented so that a kernel can check it.

This file supplies such a format: the **distinct-leading-column certificate**.  A
certificate is a family of rows `ρ i` of `M` together with declared leading columns
`π i` such that

* `π` is injective (the declared leads are pairwise distinct),
* row `ρ i` vanishes strictly before column `π i` (`j < π i → M (ρ i) j = 0`),
* row `ρ i` does not vanish at column `π i` (`M (ρ i) (π i) ≠ 0`).

Under those hypotheses the rows are linearly independent, hence `s ≤ M.rank`.  The point
of the format is that it is checked in `O(s * average support)` bit lookups on the sparse
payload — no `92618 x 92618` echelon basis (about 1 GB of witness data) is needed.

Nothing here claims that such a certificate of size 92618 exists or has been checked.  The
file proves the *soundness* of the format (unconditional, no extra axioms), and the
generated companion files check real certificates extracted from
`research/elkies28-rank/checks/FullMatrix/data/RelationReduced.csr`.
-/
import Mathlib

namespace Elkies28.LeadRankCert

variable {K : Type*} [Field K]

/-! ## 1. Soundness: distinct leading columns force independence -/

/-- **Distinct-leading-column certificate.**  If `v i` vanishes strictly before column
`π i` and is nonzero there, and the declared columns `π i` are pairwise distinct, then the
`v i` are linearly independent. -/
theorem linearIndependent_of_leads {s n : ℕ} (v : Fin s → Fin n → K) (π : Fin s → Fin n)
    (hinj : Function.Injective π)
    (hz : ∀ (i : Fin s) (j : Fin n), j.val < (π i).val → v i j = 0)
    (hnz : ∀ i, v i (π i) ≠ 0) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro t g hsum
  by_contra hcon
  -- an index of `t` with nonzero coefficient and minimal lead
  have hTne : (t.filter (fun i => g i ≠ 0)).Nonempty := by
    by_contra hemp
    apply hcon
    intro i hi
    by_contra hg
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨hi, hg⟩⟩
  obtain ⟨m, hmT, hmin⟩ := Finset.exists_min_image (t.filter (fun i => g i ≠ 0)) π hTne
  have hm : m ∈ t := (Finset.mem_filter.mp hmT).1
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hmT).2
  -- evaluate the vanishing relation at the column `π m`
  have heval : ∑ i ∈ t, g i * v i (π m) = 0 := by
    have h := congrFun hsum (π m)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  -- only the indices with nonzero coefficient contribute
  have hregroup : ∑ i ∈ t, g i * v i (π m)
      = ∑ i ∈ t.filter (fun i => g i ≠ 0), g i * v i (π m) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i hi hinot
    have hgi : g i = 0 := by
      by_contra hne
      exact hinot (Finset.mem_filter.mpr ⟨hi, hne⟩)
    rw [hgi, zero_mul]
  -- in that sum only the minimal index survives
  have hsingle : ∑ i ∈ t.filter (fun i => g i ≠ 0), g i * v i (π m)
      = g m * v m (π m) := by
    refine Finset.sum_eq_single m ?_ ?_
    · intro b hb hbm
      have hle : π m ≤ π b := hmin b hb
      have hne : π m ≠ π b := fun h => hbm (hinj h).symm
      have hlt : π m < π b := lt_of_le_of_ne hle hne
      have hzero : v b (π m) = 0 := hz b (π m) hlt
      rw [hzero, mul_zero]
    · intro hnotmem
      exact absurd hmT hnotmem
  rw [hregroup, hsingle] at heval
  have hvm : v m (π m) ≠ 0 := hnz m
  rcases mul_eq_zero.mp heval with h | h
  · exact hgm h
  · exact hvm h

/-- An independent family of rows of `M` bounds `M.rank` from below. -/
theorem le_rank_of_independent_rows {m n s : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (ρ : Fin s → Fin m) (h : LinearIndependent K (fun i => M.row (ρ i))) :
    s ≤ M.rank := by
  have hspan : Submodule.span K (Set.range (fun i => M.row (ρ i)))
      ≤ Submodule.span K (Set.range M.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨ρ i, rfl⟩
  have h1 : Module.finrank K (Submodule.span K (Set.range (fun i => M.row (ρ i)))) = s := by
    rw [finrank_span_eq_card h, Fintype.card_fin]
  have h2 : Module.finrank K (Submodule.span K (Set.range (fun i => M.row (ρ i))))
      ≤ Module.finrank K (Submodule.span K (Set.range M.row)) := Submodule.finrank_mono hspan
  have h3 : M.rank = Module.finrank K (Submodule.span K (Set.range M.row)) :=
    Matrix.rank_eq_finrank_span_row M
  omega

/-- **Rank lower bound from a lead certificate.** -/
theorem rank_ge_of_lead_cert {m n s : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (ρ : Fin s → Fin m) (π : Fin s → Fin n)
    (hinj : Function.Injective π)
    (hz : ∀ (i : Fin s) (j : Fin n), j.val < (π i).val → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0) : s ≤ M.rank :=
  le_rank_of_independent_rows M ρ
    (linearIndependent_of_leads (fun i => M.row (ρ i)) π hinj hz hnz)

/-! ## 2. Negative controls: the hypotheses are indispensable -/

/-- **The leading-position hypothesis cannot be dropped.**  Distinct declared pivots at
which the rows are nonzero do *not* give independence: on the `2 x 2` matrix over
`ZMod 2` all of whose entries are `1`, both rows are nonzero and the columns `0, 1` are
distinct pivots, yet the two rows are equal and hence dependent.  This is the precise
sense in which "count the nonzero rows" is not a rank bound. -/
theorem distinct_nonzero_pivots_not_enough :
    ¬ ∀ (v : Fin 2 → Fin 2 → ZMod 2) (π : Fin 2 → Fin 2), Function.Injective π →
        (∀ i, v i (π i) ≠ 0) → LinearIndependent (ZMod 2) v := by
  intro h
  have hdep : ¬ LinearIndependent (ZMod 2) (fun (_ : Fin 2) (_ : Fin 2) => (1 : ZMod 2)) := by
    rw [linearIndependent_iff']
    intro hcontr
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        (1 : ZMod 2) • (fun (_ : Fin 2) => (1 : ZMod 2)) = 0 := by decide
    have := hcontr Finset.univ (fun _ => (1 : ZMod 2)) hsum 0 (Finset.mem_univ _)
    exact one_ne_zero this
  refine hdep (h (fun _ _ => (1 : ZMod 2)) (fun i => i) Function.injective_id ?_)
  intro i
  exact one_ne_zero

/-- **Nonzero rows alone do not bound the rank**: the all-ones `2 x 2` matrix over
`ZMod 2` has no zero row, but its rows are equal, so they are not independent. -/
theorem all_ones_rows_dependent :
    (∀ _i : Fin 2, (fun _ : Fin 2 => (1 : ZMod 2)) ≠ 0) ∧
      ¬ LinearIndependent (ZMod 2) (fun _ : Fin 2 => fun _ : Fin 2 => (1 : ZMod 2)) := by
  constructor
  · intro i h
    have := congrFun h 0
    simp at this
  · intro h
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        (1 : ZMod 2) • (fun (_ : Fin 2) => (1 : ZMod 2)) = 0 := by decide
    have := (linearIndependent_iff'.mp h) Finset.univ (fun _ => (1 : ZMod 2)) hsum 0
      (Finset.mem_univ _)
    exact one_ne_zero this

/-! ## 3. Support form: the shape in which the payload data is presented -/

/-- **Certificate from sparse supports.**  `l` lists the supports (sorted column
indices) of the selected rows in increasing order of their least column.  All four
hypotheses are decidable statements about the literal list `l`, so a concrete instance is
checked by `decide` on the data. -/
theorem linearIndependent_of_supports {n : ℕ} (l : List (List ℕ))
    (hne : ∀ i : Fin l.length, l.get i ≠ [])
    (hmin : ∀ i : Fin l.length, ∀ c ∈ l.get i, (l.get i).headD 0 ≤ c)
    (hinj : ∀ i j : Fin l.length, (l.get i).headD 0 = (l.get j).headD 0 → i = j)
    (hbdd : ∀ i : Fin l.length, (l.get i).headD 0 < n) (K : Type*) [Field K] :
    LinearIndependent K
      (fun i : Fin l.length => fun j : Fin n => if j.val ∈ l.get i then (1 : K) else 0) := by
  classical
  have hmem : ∀ i : Fin l.length, (l.get i).headD 0 ∈ l.get i := by
    intro i
    cases h : l.get i with
    | nil => exact absurd h (hne i)
    | cons a t => simp
  have hinj' : Function.Injective
      (fun i : Fin l.length => (⟨(l.get i).headD 0, hbdd i⟩ : Fin n)) := by
    intro i j hij
    exact hinj i j (by simpa using congrArg Fin.val hij)
  refine linearIndependent_of_leads _ (fun i => ⟨(l.get i).headD 0, hbdd i⟩) hinj' ?_ ?_
  · intro i j hj
    have hnot : ¬ (j.val ∈ l.get i) := by
      intro hmem'
      have h1 := hmin i j.val hmem'
      have h2 : j.val < (l.get i).headD 0 := hj
      omega
    rw [if_neg hnot]
  · intro i
    have hi := hmem i
    rw [if_pos hi]
    exact one_ne_zero

end Elkies28.LeadRankCert
