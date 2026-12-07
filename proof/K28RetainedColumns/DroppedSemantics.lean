import K28RetainedColumns.DroppedChecks
import K28RetainedColumns.SemanticsCore

set_option maxRecDepth 12000

/-! Exact complement and cardinality semantics of the 307 dropped columns. -/

namespace Elkies28.K28RetainedColumns

open Elkies28.FlatLead Elkies28.PackedCSR

noncomputable section

/-- Checked properties of one dropped enumeration entry. -/
theorem droppedOK_parts (j : Fin 307) :
    droppedOriginalCode j.val < 92945 ∧
      droppedIndexCode (droppedOriginalCode j.val) = j.val ∧
      FullData.ExactInput.allowed (droppedOriginalCode j.val) = false := by
  have h := scan_fin Checks.dropped_data_all j
  rw [Checks.droppedOK, Bool.and_eq_true] at h
  have hdata := of_decide_eq_true h.1
  have hdrop : FullData.ExactInput.allowed (droppedOriginalCode j.val) = false := by
    simpa using h.2
  exact ⟨hdata.1, hdata.2, hdrop⟩

/-- The typed enumeration of the 307 original columns to delete. -/
def dropped (j : Fin 307) : Fin 92945 :=
  ⟨droppedOriginalCode j.val, (droppedOK_parts j).1⟩

/-- Injectivity follows from the checked inverse, not from an assumed list property. -/
theorem dropped_injective : Function.Injective dropped := by
  intro a b hab
  apply Fin.ext
  calc
    a.val = droppedIndexCode (droppedOriginalCode a.val) := (droppedOK_parts a).2.1.symm
    _ = droppedIndexCode (droppedOriginalCode b.val) := by
      rw [show droppedOriginalCode a.val = droppedOriginalCode b.val from congrArg Fin.val hab]
    _ = b.val := (droppedOK_parts b).2.1

/-- Every retained original column is admitted by the all-entry audit. -/
theorem allowed_true_of_mem_range (hrows : allRowsCheck = true) (c : Fin 92945)
    (hc : c ∈ Set.range FullData.keep) :
    FullData.ExactInput.allowed c.val = true := by
  obtain ⟨i, hi⟩ := (keep_exact_integer_of_allRows hrows c).mp hc
  apply allowed_of_mem_of_allRows hrows i
  by_contra hm
  exact hi (lookup_eq_zero_of_notMem hm)

/-- The typed dropped range is exactly the complement of the retained range. -/
theorem omitted_iff_dropped (hrows : allRowsCheck = true) (c : Fin 92945) :
    c ∉ Set.range FullData.keep ↔ c ∈ Set.range dropped := by
  constructor
  · intro hn
    have ha : FullData.ExactInput.allowed c.val = false := by
      cases h : FullData.ExactInput.allowed c.val with
      | false => rfl
      | true => exact (hn (mem_range_keep_of_allowed c h)).elim
    have hc := scan_fin Checks.dropped_roundtrip_all c
    simp only [Checks.droppedRoundTripCheck, ha, Bool.false_eq_true, ↓reduceIte] at hc
    have hp := of_decide_eq_true hc
    let j : Fin 307 := ⟨droppedIndexCode c.val, hp.1⟩
    exact ⟨j, Fin.ext hp.2⟩
  · rintro ⟨j, rfl⟩ hc
    have ht := allowed_true_of_mem_range hrows (dropped j) hc
    have hf : FullData.ExactInput.allowed (dropped j).val = false :=
      (droppedOK_parts j).2.2
    rw [hf] at ht
    exact Bool.noConfusion ht

/-- Set-level complement equation, before any counting. -/
theorem range_dropped_eq_compl (hrows : allRowsCheck = true) :
    Set.range dropped = (Set.range FullData.keep)ᶜ := by
  ext c
  exact (omitted_iff_dropped hrows c).symm

/-- A typed equivalence between retained omissions and `Fin 307`. -/
noncomputable def droppedEquivOmitted (hrows : allRowsCheck = true) :
    Fin 307 ≃ {c : Fin 92945 // c ∉ Set.range FullData.keep} := by
  let f : Fin 307 → {c : Fin 92945 // c ∉ Set.range FullData.keep} := fun j =>
    ⟨dropped j, (omitted_iff_dropped hrows (dropped j)).mpr ⟨j, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      exact dropped_injective (congrArg Subtype.val hab)
    · intro c
      obtain ⟨j, hj⟩ := (omitted_iff_dropped hrows c.val).mp c.property
      exact ⟨j, Subtype.ext hj⟩
  exact Equiv.ofBijective f hf

/-- The dropped range is also exactly the set of raw integer columns which are
zero on every one of the 149155 rows. -/
theorem zero_columns_eq_range_dropped (hrows : allRowsCheck = true) :
    {c : Fin 92945 | ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0} = Set.range dropped := by
  ext c
  change (∀ i : Fin 149155, (raw 131072 32 FullData.rowCode) i c = 0) ↔
    c ∈ Set.range dropped
  rw [← not_mem_range_iff_zero_of_allRows hrows c, omitted_iff_dropped hrows c]

/-- A typed equivalence between `Fin 307` and the genuinely zero columns. -/
noncomputable def droppedEquivZero (hrows : allRowsCheck = true) :
    Fin 307 ≃ {c : Fin 92945 // ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0} :=
  (droppedEquivOmitted hrows).trans (omittedEquivZeroOfAllRows hrows)

/-- Exactly 307 raw integer columns are zero on every actual row. -/
theorem zero_column_card (hrows : allRowsCheck = true) :
    Fintype.card {c : Fin 92945 // ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0} = 307 := by
  classical
  simpa only [Fintype.card_fin] using
    (Fintype.card_congr (droppedEquivZero hrows)).symm

end
end Elkies28.K28RetainedColumns

#print axioms Elkies28.K28RetainedColumns.droppedOK_parts
#print axioms Elkies28.K28RetainedColumns.dropped_injective
#print axioms Elkies28.K28RetainedColumns.allowed_true_of_mem_range
#print axioms Elkies28.K28RetainedColumns.omitted_iff_dropped
#print axioms Elkies28.K28RetainedColumns.range_dropped_eq_compl
#print axioms Elkies28.K28RetainedColumns.droppedEquivOmitted
#print axioms Elkies28.K28RetainedColumns.zero_columns_eq_range_dropped
#print axioms Elkies28.K28RetainedColumns.zero_column_card
