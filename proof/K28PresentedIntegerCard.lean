import K28ActualOddPrimary
import K28PrimitiveIntSupport
import K28Audit.AxiomCheck

set_option maxRecDepth 100000

/-!
# The last algebraic bridge to the actual integer presentation

This file isolates the genuine numerical evidence still required by
`literal_presented_card_of_minor_bound`.  It intentionally proves no numerical
index from an external receipt.  The proposition `IntegerColumnEvidence` is a
**Prop hypothesis**, not a structure carrying the desired `Nat.card`, and none
of the theorems below assumes external coverage or a support-completeness
statement disguised as a definition.

A later literal-data module can discharge its premises independently:
exact determinant arithmetic and a completed sparse primitive row relation.
The determinant premise is deliberately retained until that arithmetic has an
actual kernel certificate (or a separately verified expansion of the selected
unit-reduction tape).

This file contains only generic bridge and paging semantics.  It does not
contain the complete q table, a completed column/support certificate, or the
primitive Bezout data.  Bounded scratch probes are recorded separately and do
not discharge the global premises.
-/

namespace Elkies28.K28PresentedIntegerCard

open scoped Matrix BigOperators
open Elkies28.K28IntegralKernelObstruction
open Elkies28.K28PrimitiveRowIndex
open Elkies28.K28SelectedRowLiteralData
open Elkies28.K28PrimitiveIntSupport

noncomputable section

/-- The exact column evidence needed for the existing minor-bound theorem.

This is a proposition containing bounded mathematical hypotheses.  It is not
intended to be instantiated from a determinant receipt.  A checked literal
`q : OrdinaryCoordinates`, a positive `d`, their primitive column identities,
and the determinant identity/full-support facts must be supplied separately.
-/
abbrev IntegerColumnEvidence : Prop :=
  ∃ (q : OrdinaryCoordinates) (d : ℤ),
    selectedMatrix.det = -d * (2 : ℤ) ^ 20 ∧
    (d * (2 : ℤ) ^ 20).natAbs < 2 ^ 21 * d.natAbs ∧
    0 < d ∧
    q ᵥ* selectedMatrix = d • FullData.A ⟨4, by decide⟩ ∧
    ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * q j = 1

/-- The direct determinant premise isolates what the integer core receipt by
itself cannot prove in Lean. -/
abbrev DeterminantEvidence (d : ℤ) : Prop :=
  selectedMatrix.det = -1048576 * d

/-- The numerical initial-segment consequence is stated separately so that a
future primitive-data module cannot accidentally weaken the nonvanishing or
sampled-column hypotheses required here. -/
theorem presented_card_of_integerColumnEvidence
    (hevidence : IntegerColumnEvidence) :
    Nat.card K28ModFourConsequence.Presented = 2 ^ 20 := by
  obtain ⟨q, d, hdet, hupper, hd, hrel, hprimitive⟩ := hevidence
  apply K28ActualOddPrimary.literal_presented_card_of_minor_bound
    selectedLiteral ⟨4, by decide⟩ q
    (d := d) ?_ ?_ hprimitive hd ?_
  · rw [hdet]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hd)) (by norm_num)
  · exact hrel
  · rw [hdet]
    have hneg : -d * (2 : ℤ) ^ 20 = -(d * (2 : ℤ) ^ 20) := by ring
    rw [hneg, Int.natAbs_neg]
    exact hupper

/-- The same terminal bound in the form useful for a generic checked numeric
certificate.  Unlike using external division, this asks Lean for the product
identity directly. -/
theorem presented_card_of_determinant_mul_eq
    {det d : ℤ}
    (hdet : selectedMatrix.det = det)
    (hproduct : det.natAbs = (2 ^ 20) * d.natAbs)
    (hrel : ∃ q : OrdinaryCoordinates,
      q ᵥ* selectedMatrix = d • FullData.A ⟨4, by decide⟩ ∧
      ∃ u : ℤ, ∃ v : Fin 92638 → ℤ, u * d + ∑ j, v j * q j = 1)
    (hd : 0 < d) :
    Nat.card K28ModFourConsequence.Presented = 2 ^ 20 := by
  obtain ⟨q, hcolumns, hprimitive⟩ := hrel
  apply K28ActualOddPrimary.literal_presented_card_of_minor_bound
    selectedLiteral ⟨4, by decide⟩ q
    (d := d) ?_ ?_ hprimitive hd ?_
  · rw [hdet, ← Int.natAbs_pos]
    rw [hproduct]
    exact Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (by omega))
  · exact hcolumns
  · rw [hdet, hproduct, show 2 ^ 20 = 1048576 by decide]
    rw [show 2 ^ 21 = 2 * 1048576 by decide]
    have hpos := Int.natAbs_pos.mpr (by omega : d ≠ 0)
    omega

/-- A sparse checker with complete support produces exactly the vector input,
not just a sum in one tested coordinate.  This is the necessary use of
`hfull`; `bounded_matrix_relation` alone is insufficient. -/
theorem selected_vecMul_of_sparse_complete
    {q : Nat → Int} {det : Int}
    (hchecked : ∀ column : Fin 92638,
      ∃ ts : List Term, blockOK q column.val ts det = true ∧
        (((ts.map sparseTerm).map Prod.fst).toFinset =
          columnSupport 92638 q (actualA · column.val))) :
    (fun j : Fin 92638 => q j.val) ᵥ* selectedMatrix =
      det • FullData.A ⟨4, by decide⟩ := by
  ext column
  rw [Matrix.vecMul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨ts, hblock, hfull⟩ := hchecked column
  exact full_selected_matrix_relation hblock hfull


/-- The shortest genuine support interface: check every actual sparse column,
then check **one** active-row incidence total.  The existing audited row
coverage translates that count into all `columnSupport` equalities.  No
coverage of unused rows or `Fin 92639` row-four extension is required.

The `terms` function is still an input to be constructed from the literal q
and packed rows; this theorem does not manufacture it or its total. -/
theorem selected_vecMul_of_sparse_count
    {q : Nat → Int} {det : Int} {terms : Nat → List Term}
    (hchecked : ∀ column : Fin 92638,
      blockOK q column.val (terms column.val) det = true)
    (htotal : ∑ column : Fin 92638, (terms column.val).length =
      ∑ slot : Fin 92638, if q slot.val = 0 then 0 else
        (rowProject (selectedLiteral slot)).length) :
    (fun j : Fin 92638 => q j.val) ᵥ* selectedMatrix =
      det • FullData.A ⟨4, by decide⟩ := by
  apply selected_vecMul_of_sparse_complete
  intro column
  refine ⟨terms column.val, hchecked column, ?_⟩
  apply support_complete (ts := fun j => (terms j).map sparseTerm)
  · intro j hj
    exact block_columnOK (hchecked ⟨j, hj⟩)
  · simp only [List.length_map]
    rw [← Fin.sum_univ_eq_sum_range (fun col => (terms col).length),
      ← Fin.sum_univ_eq_sum_range (fun slot =>
        if q slot = 0 then 0 else (rowSupport 92638 (actualA slot)).card), htotal]
    apply Finset.sum_congr rfl
    intro slot _
    have hslt : slot.val < 92638 := slot.isLt
    have heq : actualA slot.val = finDefault (FullData.A (selectedLiteral slot)) := by
      funext j
      simp only [actualA, finDefault, sourceRow]
      split <;> rfl
    by_cases hz : q slot.val = 0
    · simp [hz]
    · simp only [hz, ite_false]
      rw [heq]
      exact row_support_card (rowCoverage_all_selected slot)


/-! ## Paged concrete input and bounded arithmetic pages

The eventual coefficient source should be an Option table.  Entries not
mentioned must be zero by computation, not by an external assumption, and the
complete table must be identified with the abstract `q` used by the theorem.
Each giant integer belongs in one such coefficient entry; a `Term` otherwise
contains just a slot, position, field and its computed contribution.

The generic `SumPage` below has bounded fan-in and bounded leaf sizes by
construction.  Its soundness proof joins only local fold equations.  For the
actual 66,171-entry column, 64 pages of at most 1024 entries suffices.  This
is an arithmetic design, not an assertion that the full column has been
checked or that its support is complete.  All computations are ordinary
kernel-reducible Bool/Int expressions.
-/

/-- An accumulator fold agrees with the same fold starting at zero, plus the
initial accumulator.  This lemma is generic: it is proved once, not by
unfolding a large input page. -/
theorem int_foldl_add_init (xs : List Int) (a : Int) :
    xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (a + x), ih (0 + x)]
    simp only [zero_add]
    omega

/-- The fold of a concatenation is the sum of its two page folds. -/
theorem int_foldl_add_append (left right : List Int) :
    (left ++ right).foldl (· + ·) 0 =
      left.foldl (· + ·) 0 + right.foldl (· + ·) 0 := by
  rw [List.foldl_append, int_foldl_add_init]

/-- Arithmetic leaf check, separated from any support/count premise. -/
def intPageOK (xs : List Int) (rhs : Int) : Bool :=
  decide (xs.foldl (· + ·) 0 = rhs)

/-- One recursively balanced arithmetic page tree.  It has bounded fan-in and
bounded leaf size by construction, rather than a free global `List` claim. -/
inductive SumPage where
  | leaf (values : List Int)
  | node (left right : SumPage)
deriving Repr

/-- The list represented by a page tree, used only for proof and support
integration.  Arithmetic checking does not concatenate all term values. -/
def SumPage.values : SumPage → List Int
  | leaf xs => xs
  | node l r => l.values ++ r.values

/-- The ordinary semantic sum associated with a tree. -/
def SumPage.sum : SumPage → Int
  | leaf xs => xs.foldl (· + ·) 0
  | node l r => l.sum + r.sum

/-- All local leaf arithmetic is checked, with at most two additions per node.
An actual 66,171-entry column may use leaves of 256 or 512 values. -/
def SumPage.check (rhs : Int) : SumPage → Bool
  | leaf xs => intPageOK xs rhs
  | node l r => decide (l.sum + r.sum = rhs) && l.check l.sum && r.check r.sum

/-- The balanced predicate implies the precise represented-list sum, with no
unbounded arithmetic expression in its proof. -/
theorem sumPage_check_sound (rhs : Int) (p : SumPage)
    (h : p.check rhs = true) : p.values.foldl (· + ·) 0 = rhs := by
  induction p generalizing rhs with
  | leaf xs => exact of_decide_eq_true h
  | node l r ihl ihr =>
    simp only [SumPage.check, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [SumPage.values, int_foldl_add_append, ihl l.sum h.1.2, ihr r.sum h.2, h.1.1]

theorem sumPage_values_sum (p : SumPage) : p.values.foldl (· + ·) 0 = p.sum := by
  induction p with
  | leaf xs => rfl
  | node l r ihl ihr =>
    rw [SumPage.values, int_foldl_add_append, ihl, ihr, SumPage.sum]

/-- A checked tree always has the intended right-hand side. -/
theorem sumPage_check_sum (rhs : Int) (p : SumPage)
    (h : p.check rhs = true) : p.sum = rhs :=
  (sumPage_values_sum p).symm.trans (sumPage_check_sound rhs p h)

/-- No arithmetic page result is promoted to support equality here.  That
separate finite-support fact is supplied to `selected_vecMul_of_sparse_complete`. -/
theorem intPageOK_sound (xs : List Int) (rhs : Int)
    (h : intPageOK xs rhs = true) : xs.foldl (· + ·) 0 = rhs :=
  of_decide_eq_true h

#check SumPage.check
#check sumPage_check_sound
#check sumPage_check_sum

#check (selected_vecMul_of_sparse_count)
#check (presented_card_of_determinant_mul_eq)
#check (selected_vecMul_of_sparse_complete)
#print axioms presented_card_of_integerColumnEvidence
#print axioms presented_card_of_determinant_mul_eq
#print axioms selected_vecMul_of_sparse_complete
#print axioms selected_vecMul_of_sparse_count
#print sig presented_card_of_integerColumnEvidence
#print sig presented_card_of_determinant_mul_eq
#print sig selected_vecMul_of_sparse_complete
#print sig selected_vecMul_of_sparse_count
assert_axioms_only presented_card_of_integerColumnEvidence
  presented_card_of_determinant_mul_eq selected_vecMul_of_sparse_complete
  selected_vecMul_of_sparse_count

end
end Elkies28.K28PresentedIntegerCard
