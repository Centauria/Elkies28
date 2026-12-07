import PackedCSR

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000

/-!
# Aggregate signed sparse CSR rows in an additive monoid
-/

open Elkies28.PackedCSR

namespace Elkies28.SparseCSR

noncomputable section

variable {n : ℕ} {M : Type*} [AddCommGroup M]

/-- The additive term carried by one packed signed CSR entry. -/
noncomputable def entryTerm (f : Fin n → M) (e : Entry) : M :=
  if h : e.1 < n then signed e.2 • f ⟨e.1, h⟩ else 0

/-- The full signed sum over all coordinates is the sum of the sparse entries. -/
theorem sum_lookup (f : Fin n → M) (es : List Entry) (hu : UniqueCols es)
    (hb : ∀ e ∈ es, e.1 < n) :
    ∑ c, lookup es c.val • f c = (es.map (entryTerm f)).sum := by
  induction es with
  | nil => simp [lookup, lookupField, signed]
  | cons e es ih =>
      have hu' := List.nodup_cons.mp hu
      have hb' : ∀ e' ∈ es, e'.1 < n := by
        intro e' he'
        exact hb e' (by simp [he'])
      have heb : e.1 < n := hb e (by simp)
      let c0 : Fin n := ⟨e.1, heb⟩
      have htail0 : lookup es c0.val = 0 := by
        apply lookup_eq_zero_of_notMem
        exact hu'.1
      have ih' := ih hu'.2 hb'
      rw [Fintype.sum_eq_add_sum_compl c0] at ih'
      rw [htail0, zero_smul, zero_add] at ih'
      rw [List.map_cons, List.sum_cons, Fintype.sum_eq_add_sum_compl c0]
      rw [← ih']
      have hhead : lookup (e :: es) c0.val • f c0 = entryTerm f e := by
        rw [lookup_eq_signed_of_mem hu (by simp)]
        simp [entryTerm, c0, heb]
      rw [hhead]
      have hcompl :
          (∑ c ∈ {c0}ᶜ, lookup (e :: es) c.val • f c) =
            ∑ c ∈ {c0}ᶜ, lookup es c.val • f c := by
        apply Finset.sum_congr rfl
        intro c hc
        have hc0 : c ≠ c0 := by simpa using hc
        have hne : c.val ≠ e.1 := by
          intro h
          exact hc0 (Fin.ext h)
        simp [lookup, lookupField, hne]
      exact congrArg (fun z => entryTerm f e + z) hcompl

#print sig Elkies28.SparseCSR.entryTerm
#print sig Elkies28.SparseCSR.sum_lookup
#print axioms Elkies28.SparseCSR.sum_lookup

end
end Elkies28.SparseCSR
