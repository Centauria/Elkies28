import FullData.Exact
import K28RetainedColumns.AllEntriesLogic

set_option Elab.async false
set_option maxRecDepth 4000

/-! Mathematical semantics of the all-entry and retained-order Boolean audits.
The finite audit proofs are supplied separately; the results in this file take
only those Boolean checks as arguments and contain no presentation assumption. -/

namespace Elkies28.K28RetainedColumns

open Elkies28.FlatLead Elkies28.PackedCSR

noncomputable section

/-- Every column appearing in a packed signed row is admitted when the complete
all-entry audit holds. -/
theorem allowed_of_mem_of_allRows (hrows : allRowsCheck = true) (i : Fin 149155) :
    ∀ c ∈ (decode 131072 32 (FullData.rowCode i.val)).map Prod.fst,
      FullData.ExactInput.allowed c = true := by
  have hi : rowAllAllowed i.val = true := by
    exact scan_fin hrows i
  exact allAllowedWords_sound hi

/-- The accepted round-trip audit turns admission into an explicit retained
index.  No inverse-table fact is taken on trust. -/
theorem mem_range_keep_of_allowed (c : Fin 92945)
    (ha : FullData.ExactInput.allowed c.val = true) : c ∈ Set.range FullData.keep := by
  have hc := scan_fin FullData.ExactChecks.exact_round_trip_all c
  simp only [FullData.ExactInput.roundTripCheck, ha, if_true,
    Bool.and_eq_true_iff] at hc
  have hinv : FullData.invCode c.val < 92638 := of_decide_eq_true hc.1
  have hkeep : FullData.keepCode (FullData.invCode c.val) = c.val :=
    of_decide_eq_true hc.2
  let j : Fin 92638 := ⟨FullData.invCode c.val, hinv⟩
  exact ⟨j, Fin.ext hkeep⟩

/-- Every accepted raw coordinate has a canonical retained inverse. -/
theorem exists_keep_inv_of_allowed {c : Nat}
    (ha : FullData.ExactInput.allowed c = true) :
    ∃ hi : FullData.invCode c < 92638,
      (FullData.keep ⟨FullData.invCode c, hi⟩).val = c := by
  have hc := FlatLead.scan_fin FullData.ExactChecks.exact_round_trip_all ⟨c,
    (Bool.and_eq_true_iff.mp ha) |>.1 |> of_decide_eq_true⟩
  simp only [FullData.ExactInput.roundTripCheck, ha, if_true,
    Bool.and_eq_true_iff] at hc
  have hi : FullData.invCode c < 92638 := of_decide_eq_true hc.1
  have hk : FullData.keepCode (FullData.invCode c) = c := of_decide_eq_true hc.2
  exact ⟨hi, hk⟩

/-- Every packed exponent in a row passing the full all-entry audit projects to
the retained matrix, including the non-odd exponents ignored by parity checks. -/
theorem raw_projectable_of_allRows (hrows : allRowsCheck = true)
    (i : Fin 149155) {e : Entry}
    (he : e ∈ decode 131072 32 (FullData.rowCode i.val)) :
    ∃ hi : FullData.invCode e.1 < 92638,
      (FullData.keep ⟨FullData.invCode e.1, hi⟩).val = e.1 :=
  exists_keep_inv_of_allowed (allowed_of_mem_of_allRows hrows i e.1
    (List.mem_map_of_mem he))

/-- Exact original-column semantics of retained indexing for the **signed
integer** matrix.  This strengthens `FullData.keep_exact`, whose right-hand side
only detects parity-active columns. -/
theorem keep_exact_integer_of_allRows (hrows : allRowsCheck = true) (c : Fin 92945) :
    c ∈ Set.range FullData.keep ↔ ∃ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c ≠ 0 := by
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := (FullData.keep_exact c).mp hc
    refine ⟨i, ?_⟩
    intro hz
    apply hi
    change (Int.castRingHom (ZMod 2))
      ((raw 131072 32 FullData.rowCode) i c) = 0
    rw [hz]
    exact map_zero _
  · rintro ⟨i, hi⟩
    apply mem_range_keep_of_allowed c
    apply allowed_of_mem_of_allRows hrows i
    by_contra hc
    exact hi (lookup_eq_zero_of_notMem hc)

/-- An original column is omitted exactly when its complete signed integer
column is zero. -/
theorem not_mem_range_iff_zero_of_allRows (hrows : allRowsCheck = true)
    (c : Fin 92945) :
    c ∉ Set.range FullData.keep ↔ ∀ i : Fin 149155,
      (raw 131072 32 FullData.rowCode) i c = 0 := by
  rw [keep_exact_integer_of_allRows hrows c]
  simp only [not_exists, ne_eq, not_not]

/-- The complete adjacent audit certifies strict original-column order. -/
theorem keep_strictMono_of_order (horder : keepOrderCheck = true) :
    StrictMono FullData.keep := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have hi := scan_fin horder i
  exact of_decide_eq_true hi

/-- The ordered original/retained equivalence induced by the complete order
audit.  Its forward map is definitionally `FullData.keep`. -/
noncomputable def retainedOrderIsoOfOrder (horder : keepOrderCheck = true) :
    Fin 92638 ≃o Set.range FullData.keep :=
  (keep_strictMono_of_order horder).orderIso FullData.keep

theorem retainedOrderIsoOfOrder_apply (horder : keepOrderCheck = true)
    (j : Fin 92638) :
    ((retainedOrderIsoOfOrder horder j : Set.range FullData.keep) : Fin 92945) =
      FullData.keep j := rfl

/-- Zero extension of a retained vector to all 92945 original coordinates. -/
noncomputable def zeroExtend (x : Fin 92638 → ℤ) : Fin 92945 → ℤ :=
  Function.extend FullData.keep x 0

@[simp] theorem zeroExtend_keep (x : Fin 92638 → ℤ) (j : Fin 92638) :
    zeroExtend x (FullData.keep j) = x j := by
  exact FullData.keep_injective.extend_apply x 0 j

@[simp] theorem zeroExtend_of_notMem (x : Fin 92638 → ℤ) (c : Fin 92945)
    (hc : c ∉ Set.range FullData.keep) : zeroExtend x c = 0 := by
  exact Function.extend_apply' (f := FullData.keep) x (fun _ => 0) c hc

/-- Every raw signed row is exactly the zero extension of its retained row.
Thus deletion changes neither the row's entries nor its row order. -/
theorem rawRow_eq_zeroExtend_of_allRows (hrows : allRowsCheck = true)
    (i : Fin 149155) :
    (raw 131072 32 FullData.rowCode).row i =
      zeroExtend (FullData.A.row i) := by
  funext c
  by_cases hc : c ∈ Set.range FullData.keep
  · obtain ⟨j, rfl⟩ := hc
    rw [zeroExtend_keep]
    rfl
  · rw [zeroExtend_of_notMem _ _ hc]
    exact (not_mem_range_iff_zero_of_allRows hrows c).mp hc i

/-- Equivalence of the omitted-column subtype with the subtype of genuinely
zero signed columns. -/
noncomputable def omittedEquivZeroOfAllRows (hrows : allRowsCheck = true) :
    {c : Fin 92945 // c ∉ Set.range FullData.keep} ≃
      {c : Fin 92945 // ∀ i : Fin 149155,
        (raw 131072 32 FullData.rowCode) i c = 0} :=
  Equiv.subtypeEquivProp (funext fun c => propext (not_mem_range_iff_zero_of_allRows hrows c))

end
end Elkies28.K28RetainedColumns

#print axioms Elkies28.K28RetainedColumns.allowed_of_mem_of_allRows
#print sig Elkies28.K28RetainedColumns.raw_projectable_of_allRows
#print axioms Elkies28.K28RetainedColumns.raw_projectable_of_allRows
#print axioms Elkies28.K28RetainedColumns.mem_range_keep_of_allowed
#print axioms Elkies28.K28RetainedColumns.keep_exact_integer_of_allRows
#print axioms Elkies28.K28RetainedColumns.not_mem_range_iff_zero_of_allRows
#print axioms Elkies28.K28RetainedColumns.keep_strictMono_of_order
#print axioms Elkies28.K28RetainedColumns.rawRow_eq_zeroExtend_of_allRows
