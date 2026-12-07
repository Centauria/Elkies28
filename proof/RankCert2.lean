/-
# `Elkies28.RankCert2` — the *row-space witness* rank-certificate format.

## Context

`Elkies28.LeadRankCert` (repository file `research/elkies28-rank/formal/LeadRankCert.lean`)
introduces the **distinct-leading-column certificate**: rows `ρ i` of `M` together with
declared leading columns `π i`, pairwise distinct, such that row `ρ i` vanishes strictly
before `π i` and is nonzero there.  Its limitation is structural: the witness vectors must
be *rows of `M` as given*.  In the KSW payload
(`checks/FullMatrix/data/RelationReduced.csr`, 149155 × 92638, sha256
`d41a44d0…23c94f2`) only **15520** distinct leading columns occur, although the matrix has
rank 92618, so that format cannot get past 15520 rows.

This file proves the soundness of the natural next format: the witness vectors may be any
vectors of the **row space** of `M` (i.e. arbitrary GF(2) combinations of rows), provided
they are distinct-leading.  That is exactly what a Gaussian-elimination transcript
produces, and it is what the companion script `scripts/cert_instance.py` emits
(`(source row, pivot vectors XORed in, resulting vector)` per pivot).

Main results, all unconditional and axiom-free apart from the Mathlib primitives:

* `rank_ge_of_witness_cert` — distinct leads + row-space membership ⇒ `s ≤ M.rank`;
* `rank_ge_of_row_cert` — the old format is the special case "witness = a row of `M`"
  (so the new format strictly generalises it);
* `row_lead_format_capped` — a concrete matrix where the **old** format can certify only
  1 while `rank = 2` (strictness, not just generality);
* `rank_ge_two_of_combined_witness` — the same matrix certified to rank 2 by the new
  format, using the combination `r₀ + r₁`;
* `witness_without_rowspace_says_nothing` — `hspan` is indispensable: without it the
  leading-position hypotheses are satisfied by vectors that are not in the row space at
  all, and the conclusion fails.  So the mathematical content of an elimination
  certificate is precisely row-space membership, i.e. the *size* of the transcript — the
  quantity measured in `report.md`.

No claim is made here that a witness family of size 92618 exists, has been checked, or can
be checked inside the kernel; see `report.md` for the measured cost obstruction.
-/
import Mathlib

namespace Elkies28.RankCert2

variable {K : Type*} [Field K]

/-! ## 1. Distinct leading positions force independence -/

/-- **Distinct-leading-position certificate.**  If `v i` vanishes strictly before column
`π i`, is nonzero there, and the declared columns are pairwise distinct, then the `v i` are
linearly independent.  (Same argument as `Elkies28.LeadRankCert.linearIndependent_of_leads`,
restated here so that this file is self-contained.) -/
theorem linearIndependent_of_leads {s n : ℕ} (v : Fin s → Fin n → K) (π : Fin s → Fin n)
    (hinj : Function.Injective π)
    (hz : ∀ (i : Fin s) (j : Fin n), j.val < (π i).val → v i j = 0)
    (hnz : ∀ i, v i (π i) ≠ 0) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro t g hsum
  by_contra hcon
  have hTne : (t.filter (fun i => g i ≠ 0)).Nonempty := by
    by_contra hemp
    apply hcon
    intro i hi
    by_contra hg
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨hi, hg⟩⟩
  obtain ⟨m, hmT, hmin⟩ := Finset.exists_min_image (t.filter (fun i => g i ≠ 0)) π hTne
  have hm : m ∈ t := (Finset.mem_filter.mp hmT).1
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hmT).2
  have heval : ∑ i ∈ t, g i * v i (π m) = 0 := by
    have h := congrFun hsum (π m)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  have hregroup : ∑ i ∈ t, g i * v i (π m)
      = ∑ i ∈ t.filter (fun i => g i ≠ 0), g i * v i (π m) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i hi hinot
    have hgi : g i = 0 := by
      by_contra hne
      exact hinot (Finset.mem_filter.mpr ⟨hi, hne⟩)
    rw [hgi, zero_mul]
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

/-! ## 2. Soundness of the row-space witness format -/

/-- **Row-space witness certificate.**  If each witness vector lies in the row space of `M`
and the witnesses form a distinct-leading-position certificate, then `s ≤ M.rank`.

Compared with `Elkies28.LeadRankCert.rank_ge_of_lead_cert`, the hypothesis
`M.row (ρ i) = v i` is replaced by the weaker `v i ∈ span (range M.row)`: the witnesses may
be elimination results rather than rows. -/
theorem rank_ge_of_witness_cert {m n s : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (v : Fin s → Fin n → K) (π : Fin s → Fin n)
    (hspan : ∀ i, v i ∈ Submodule.span K (Set.range M.row))
    (hinj : Function.Injective π)
    (hz : ∀ (i : Fin s) (j : Fin n), j.val < (π i).val → v i j = 0)
    (hnz : ∀ i, v i (π i) ≠ 0) : s ≤ M.rank := by
  have hLI : LinearIndependent K v := linearIndependent_of_leads v π hinj hz hnz
  have hspan' : Submodule.span K (Set.range v) ≤ Submodule.span K (Set.range M.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hspan i
  have h1 : Module.finrank K (Submodule.span K (Set.range v)) = s := by
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
  have h2 : Module.finrank K (Submodule.span K (Set.range v))
      ≤ Module.finrank K (Submodule.span K (Set.range M.row)) := Submodule.finrank_mono hspan'
  have h3 : M.rank = Module.finrank K (Submodule.span K (Set.range M.row)) :=
    Matrix.rank_eq_finrank_span_row M
  omega

/-- **The old format is the special case "witnesses are rows of `M`".** -/
theorem rank_ge_of_row_cert {m n s : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (ρ : Fin s → Fin m) (π : Fin s → Fin n)
    (hinj : Function.Injective π)
    (hz : ∀ (i : Fin s) (j : Fin n), j.val < (π i).val → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0) : s ≤ M.rank :=
  rank_ge_of_witness_cert M (fun i => M.row (ρ i)) π
    (fun i => Submodule.subset_span ⟨ρ i, rfl⟩) hinj hz hnz

/-! ## 3. The extension is strict, not merely formal

`Mtoy` has rows `r₀ = (1,1,0,0)` and `r₁ = (1,0,1,0)`.  Both rows have leading position `0`,
so *no* distinct-leading-column choice of rows can certify rank `2` for it, even though
`rank Mtoy = 2`.  The single combination `r₀ + r₁ = (0,1,1,0)` has leading position `1`, and
then `r₀, r₀+r₁` is a valid witness family. -/

/-- The toy matrix. -/
def Mtoy : Matrix (Fin 2) (Fin 4) (ZMod 2) := !![1, 1, 0, 0; 1, 0, 1, 0]

/-- The first witness: `r₀`. -/
def toyW0 : Fin 4 → ZMod 2 := fun j => Mtoy 0 j

/-- The second witness: `r₀ + r₁ = (0,1,1,0)`. -/
def toyW1 : Fin 4 → ZMod 2 := fun j => if j.val = 1 ∨ j.val = 2 then 1 else 0

/-- The declared leading positions: `0` and `1`. -/
def toyLead : Fin 2 → Fin 4 := fun i => if i = 0 then 0 else 1

/-- The witness family. -/
def toyV : Fin 2 → Fin 4 → ZMod 2 := fun i => if i = 0 then toyW0 else toyW1

/-- **The row-only format is capped at 1 for `Mtoy`.**  No choice of rows and declared
leading columns satisfies the row-only hypotheses for `s = 2`. -/
theorem row_lead_format_capped :
    ¬ ∃ (ρ : Fin 2 → Fin 2) (π : Fin 2 → Fin 4), Function.Injective π ∧
        (∀ (i : Fin 2) (j : Fin 4), j.val < (π i).val → Mtoy (ρ i) j = 0) ∧
        (∀ i, Mtoy (ρ i) (π i) ≠ 0) := by
  decide

/-- **The witness format certifies rank 2 for `Mtoy`.** -/
theorem rank_ge_two_of_combined_witness : 2 ≤ Mtoy.rank := by
  have hspan : ∀ i : Fin 2, toyV i ∈ Submodule.span (ZMod 2) (Set.range Mtoy.row) := by
    intro i
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · show toyW1 ∈ Submodule.span (ZMod 2) (Set.range Mtoy.row)
      have h : toyW1 = Mtoy.row 0 + Mtoy.row 1 := by
        funext j
        fin_cases j <;> decide
      rw [h]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hinj : Function.Injective toyLead := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [toyLead]
  have hleads : ∀ (i : Fin 2) (j : Fin 4), j.val < (toyLead i).val → toyV i j = 0 := by
    intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all [toyLead, toyV, toyW0, toyW1, Mtoy]
  have hnz : ∀ i : Fin 2, toyV i (toyLead i) ≠ 0 := by
    intro i
    fin_cases i <;> decide
  exact rank_ge_of_witness_cert Mtoy toyV toyLead hspan hinj hleads hnz

/-! ## 4. Row-space membership is indispensable -/

/-- **Without the row-space hypothesis the format proves nothing.**  The identity witnesses
on `Fin 2` satisfy every leading-position hypothesis (including distinctness and
nonvanishing), but they are not in the row space of the zero matrix, whose rank is `0`. -/
theorem witness_without_rowspace_says_nothing :
    ∃ (v : Fin 2 → Fin 2 → ZMod 2) (π : Fin 2 → Fin 2),
      Function.Injective π ∧
        (∀ (i : Fin 2) (j : Fin 2), j.val < (π i).val → v i j = 0) ∧
        (∀ i, v i (π i) ≠ 0) ∧
        ¬ (2 ≤ (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank) := by
  refine ⟨fun i j => if i = j then 1 else 0, fun i => i, Function.injective_id, ?_, ?_, ?_⟩
  · intro i j hj
    have hne : ¬ (i = j) := by
      rintro rfl
      exact absurd hj (by simp)
    simp [hne]
  · intro i
    simp
  · simp

end Elkies28.RankCert2

#print axioms Elkies28.RankCert2.rank_ge_of_witness_cert
#print axioms Elkies28.RankCert2.row_lead_format_capped
#print axioms Elkies28.RankCert2.rank_ge_two_of_combined_witness
#print axioms Elkies28.RankCert2.witness_without_rowspace_says_nothing
