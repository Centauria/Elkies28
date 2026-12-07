import K28OrdinaryPresentation
import K28RetainedColumns

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Sparse semantics for scalar K28 relation rows

The decoded CSR entries determine a finite-support sum for the full raw class
map.  Zero-column deletion then transports it to the retained ordinary map.
-/

open NumberField IsDedekindDomain

namespace Elkies28.K28ScalarCSR

noncomputable section

open Elkies28.PackedCSR Elkies28.K28RetainedColumns
open Elkies28.K28OrdinaryPresentation

/-- A finite-support sum formula needing no decidable equality on the class group. -/
theorem sum_fintype_eq_list {w : ℕ} (x : Fin w → ℤ)
    (g : Fin w → Additive (ClassGroup (𝓞 K28Cubic.K))) (s : List (Fin w))
    (hs : s.Nodup) (hsupp : ∀ j, x j ≠ 0 → j ∈ s) :
    (∑ j, x j • g j) = (s.map fun j => x j • g j).sum := by
  classical
  calc
    (∑ j, x j • g j) = ∑ j ∈ s.toFinset, x j • g j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j hj hnot
      have hx : x j = 0 := by
        by_contra hn
        exact hnot (List.mem_toFinset.mpr (hsupp j hn))
      simp [hx]
    _ = (s.map fun j => x j • g j).sum := List.sum_toFinset _ hs

/-- The ordinary free-class map on all original columns, before zero deletion. -/
noncomputable def rawPi : (Fin 92945 → ℤ) →ₗ[ℤ]
    Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  ∑ j, (LinearMap.proj j).smulRight (rawClass j)

lemma rawPi_apply (x : Fin 92945 → ℤ) :
    rawPi x = ∑ j, x j • rawClass j := by
  simp only [rawPi, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

/-- Zero extension intertwines the original and retained ordinary maps. -/
theorem rawPi_zeroExtend (x : Fin 92638 → ℤ) :
    rawPi (zeroExtend x) = ordinaryPi x := by
  classical
  rw [rawPi_apply, ordinaryPi_apply]
  let s : Finset (Fin 92945) := Finset.univ.image FullData.keep
  calc
    (∑ c, zeroExtend x c • rawClass c) = ∑ c ∈ s, zeroExtend x c • rawClass c := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro c hc hnot
      have hn : c ∉ Set.range FullData.keep := by
        rintro ⟨j, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      rw [zeroExtend_of_notMem _ _ hn, zero_zsmul]
    _ = ∑ j : Fin 92638, zeroExtend x (FullData.keep j) • rawClass (FullData.keep j) := by
      apply Finset.sum_image
      intro a ha b hb hab
      exact FullData.keep_injective hab
    _ = ∑ j, x j • ordinaryClass j := by simp [rawClass, ordinaryClass, ordinaryPrime]

lemma nonzero_mem_decoded_columns {i : Fin 149155} {c : Fin 92945} :
    (PackedCSR.raw 131072 32 FullData.rowCode).row i c ≠ 0 →
      c.val ∈ (decode 131072 32 (FullData.rowCode i.val)).map Prod.fst := by
  intro hn
  by_contra hc
  exact hn (lookup_eq_zero_of_notMem hc)

/-- Three literal decoded entries turn a raw class relation into the retained
row relation.  The coefficients are signed-integer exponents, not parities. -/
theorem ordinaryPi_row_eq_zero_of_three {i : Fin 149155}
    (c0 c1 c2 : Fin 92945) (n0 n1 n2 : ℤ)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2)
    (hdecode : decode 131072 32 (FullData.rowCode i.val) =
      [(c0.val, encodeField n0), (c1.val, encodeField n1), (c2.val, encodeField n2)])
    (hrel : n0 • rawClass c0 + n1 • rawClass c1 + n2 • rawClass c2 = 0) :
    ordinaryPi (FullData.A.row i) = 0 := by
  classical
  have hv01 : c0.val ≠ c1.val := fun h => h01 (Fin.ext h)
  have hv02 : c0.val ≠ c2.val := fun h => h02 (Fin.ext h)
  have hv12 : c1.val ≠ c2.val := fun h => h12 (Fin.ext h)
  have hu : UniqueCols (decode 131072 32 (FullData.rowCode i.val)) := by
    rw [hdecode]
    simp [UniqueCols, List.nodup_cons, hv01, hv02, hv12]
  have hc0 : (PackedCSR.raw 131072 32 FullData.rowCode).row i c0 = n0 := by
    change lookup (decode 131072 32 (FullData.rowCode i.val)) c0.val = n0
    rw [lookup_eq_signed_of_mem hu (e := (c0.val, encodeField n0)) (by simp [hdecode]),
      signed_encodeField]
  have hc1 : (PackedCSR.raw 131072 32 FullData.rowCode).row i c1 = n1 := by
    change lookup (decode 131072 32 (FullData.rowCode i.val)) c1.val = n1
    rw [lookup_eq_signed_of_mem hu (e := (c1.val, encodeField n1)) (by simp [hdecode]),
      signed_encodeField]
  have hc2 : (PackedCSR.raw 131072 32 FullData.rowCode).row i c2 = n2 := by
    change lookup (decode 131072 32 (FullData.rowCode i.val)) c2.val = n2
    rw [lookup_eq_signed_of_mem hu (e := (c2.val, encodeField n2)) (by simp [hdecode]),
      signed_encodeField]
  have hraw : rawPi ((PackedCSR.raw 131072 32 FullData.rowCode).row i) = 0 := by
    rw [rawPi_apply]
    rw [sum_fintype_eq_list _ _ [c0, c1, c2] (by simp [h01, h02, h12])]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hc0, hc1, hc2]
      simpa [add_assoc] using hrel
    · intro j hn
      have hm := nonzero_mem_decoded_columns (i := i) (c := j) hn
      rw [hdecode] at hm
      simpa [Fin.ext_iff] using hm
  rw [← rawPi_zeroExtend]
  rwa [← rawRow_eq_zero_extend]

/-- Two literal decoded entries, used by the ramified scalar rows. -/
theorem ordinaryPi_row_eq_zero_of_two {i : Fin 149155}
    (c0 c1 : Fin 92945) (n0 n1 : ℤ)
    (h01 : c0 ≠ c1)
    (hdecode : decode 131072 32 (FullData.rowCode i.val) =
      [(c0.val, encodeField n0), (c1.val, encodeField n1)])
    (hrel : n0 • rawClass c0 + n1 • rawClass c1 = 0) :
    ordinaryPi (FullData.A.row i) = 0 := by
  classical
  have hv01 : c0.val ≠ c1.val := fun h => h01 (Fin.ext h)
  have hu : UniqueCols (decode 131072 32 (FullData.rowCode i.val)) := by
    rw [hdecode]
    simp [UniqueCols, List.nodup_cons, hv01]
  have hc0 : (PackedCSR.raw 131072 32 FullData.rowCode).row i c0 = n0 := by
    change lookup (decode 131072 32 (FullData.rowCode i.val)) c0.val = n0
    rw [lookup_eq_signed_of_mem hu (e := (c0.val, encodeField n0)) (by simp [hdecode]),
      signed_encodeField]
  have hc1 : (PackedCSR.raw 131072 32 FullData.rowCode).row i c1 = n1 := by
    change lookup (decode 131072 32 (FullData.rowCode i.val)) c1.val = n1
    rw [lookup_eq_signed_of_mem hu (e := (c1.val, encodeField n1)) (by simp [hdecode]),
      signed_encodeField]
  have hraw : rawPi ((PackedCSR.raw 131072 32 FullData.rowCode).row i) = 0 := by
    rw [rawPi_apply]
    rw [sum_fintype_eq_list _ _ [c0, c1] (by simp [h01])]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [hc0, hc1]
      simpa [add_assoc] using hrel
    · intro j hn
      have hm := nonzero_mem_decoded_columns (i := i) (c := j) hn
      rw [hdecode] at hm
      simpa [Fin.ext_iff] using hm
  rw [← rawPi_zeroExtend]
  rwa [← rawRow_eq_zero_extend]

end
end Elkies28.K28ScalarCSR

#print sig Elkies28.K28ScalarCSR.rawPi_zeroExtend
#print sig Elkies28.K28ScalarCSR.ordinaryPi_row_eq_zero_of_three
#print sig Elkies28.K28ScalarCSR.ordinaryPi_row_eq_zero_of_two
#print axioms Elkies28.K28ScalarCSR.rawPi_zeroExtend
#print axioms Elkies28.K28ScalarCSR.ordinaryPi_row_eq_zero_of_three
#print axioms Elkies28.K28ScalarCSR.ordinaryPi_row_eq_zero_of_two
