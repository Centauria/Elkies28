import DirectFinalProof
import K28Audit.AxiomCheck

/-! The checked rank witnesses of the existing Krylov proof have zero state
on its dropped coordinates. Thus the very same rank lower bound holds after
zeroing those columns; a null vector is determined by its dropped coordinates. -/

namespace Elkies28.K28ProjectedRank

open scoped BigOperators Matrix
open FinalProof QuotientCircuit

private theorem frame : FinalProof.FrameOK := ⟨partition_all, pivots_all, residuals_all⟩

private theorem class_dim : p + d + q = n := by decide +kernel

private def atClass (k : Fin n) : Fin n :=
  ⟨KrylovData.invClass k.val, (partitionOK_sound frame.partition k.isLt).2.1⟩

private theorem class_atClass (k : Fin n) : KrylovData.classCode (atClass k).val = k.val :=
  (partitionOK_sound frame.partition k.isLt).2.2.2

private def pivotCol (i : Fin p) : Fin n :=
  atClass ⟨i.val, by have := i.isLt; have := class_dim; omega⟩

private def freeCol (i : Fin d) : Fin n :=
  atClass ⟨p + i.val, by have := i.isLt; have := class_dim; omega⟩

/-- The twenty omitted columns, in the actual checked Krylov class order. -/
def dropCol (i : Fin 20) : Fin 92638 :=
  atClass ⟨92618 + i.val, by change 92618 + i.val < 92638; have := i.isLt; omega⟩

private theorem class_pivot (i : Fin p) : KrylovData.classCode (pivotCol i).val = i.val :=
  class_atClass _

private theorem class_free (i : Fin d) : KrylovData.classCode (freeCol i).val = p + i.val :=
  class_atClass _

/-- The dropped columns are exactly the last twenty classes of the checked order. -/
theorem class_drop (i : Fin 20) : KrylovData.classCode (dropCol i).val = 92618 + i.val :=
  class_atClass _

private theorem not_retained (t : Fin 20) : ¬ KrylovData.classCode (dropCol t).val < 92618 := by
  rw [class_drop]
  omega

/-- The indices in the dropped order, as used by the mod-four certificate. -/
theorem dropCol_eq_get : ∀ i : Fin 20,
    dropCol i = ([0, 5, 11, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28,
      29, 30, 32, 33] : List (Fin 92638))[i.val]'(by exact i.isLt) := by
  decide +kernel

private theorem dropCol_injective : Function.Injective dropCol := by
  intro i j e
  apply Fin.ext
  have h := congrArg (fun c : Fin n => KrylovData.classCode c.val) e
  rw [class_drop, class_drop] at h
  omega

private theorem exists_drop_of_not_retained (j : Fin n) (h : ¬ KrylovData.classCode j.val < 92618) :
    ∃ i : Fin 20, dropCol i = j := by
  have hj : KrylovData.classCode j.val < 92638 := (partitionOK_sound frame.partition j.isLt).1
  let i : Fin 20 := ⟨KrylovData.classCode j.val - 92618, by omega⟩
  refine ⟨i, classCode_injective frame.partition ?_⟩
  change KrylovData.classCode (dropCol i).val = KrylovData.classCode j.val
  rw [class_drop]
  dsimp [i]
  omega

private def masked : Matrix (Fin rows) (Fin n) (ZMod 2) :=
  fun i j => if KrylovData.classCode j.val < 92618 then M i j else 0

private theorem masked_mulVec_eq (x : Fin n → ZMod 2)
    (hx : ∀ j, ¬ KrylovData.classCode j.val < 92618 → x j = 0) :
    masked *ᵥ x = M *ᵥ x := by
  funext r
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : KrylovData.classCode j.val < 92618
  · simp [masked, hj]
  · rw [hx j hj, mul_zero, mul_zero]

private def state : Nat → Nat := classPacket p d KrylovData.classCode PivotPackets.lookup KrylovData.x
private def z := packedVector n state

private theorem z_zero_at_drop (k : Nat) (j : Fin n) (h : ¬ KrylovData.classCode j.val < 92618) :
    z k j = 0 := by
  have hh : p + d ≤ KrylovData.classCode j.val := Nat.le_of_not_gt h
  simp [z, packedVector, state, classPacket_drop _ _ _ hh]

private theorem masked_action (r : Fin rows) (k : Nat) :
    masked.row r ⬝ᵥ z k = M.row r ⬝ᵥ z k :=
  congrFun (masked_mulVec_eq (z k) (z_zero_at_drop k)) r

private theorem rowCert_parts {r : Nat} (h : rowCertOK r = true) :
    r < rows ∧ PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r) = true ∧
      PackedCSR.covers FullData.keep FullData.invCode
        (PackedCSR.decode 131072 32 (FullData.rowCode r)) = true := by
  simp only [rowCertOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem pivot_cert (i : Fin p) :
    rowCertOK (KrylovData.pivotRow i.val) = true ∧
      FlatLead.leadOK i.val (pivotCol i).val KrylovData.classCode (pivotCols i.val) = true := by
  simpa only [pivotCheck, pivotCol, atClass, pivotCols, Bool.and_eq_true] using
    FlatLead.scan_fin frame.pivotRows i

private def pRow (i : Fin p) : Fin rows :=
  ⟨KrylovData.pivotRow i.val, (rowCert_parts (pivot_cert i).1).1⟩

private def rRow (i : Fin d) : Fin rows :=
  ⟨KrylovData.residualRow i.val, (rowCert_parts (FlatLead.scan_fin frame.residualRows i)).1⟩

private theorem sparse_of_cert (r : Fin rows) (h : rowCertOK r.val = true) :
    M.row r = sparseRow n (support r.val) :=
  project_row_eq_sparse 131072 32 FullData.rowCode FullData.keep FullData.invCode r
    FullData.keep_injective (PackedCSR.rowOK_unique (rowCert_parts h).2.1) (rowCert_parts h).2.2

private theorem support_nodup {r : Nat} (h : rowCertOK r = true) : (support r).Nodup :=
  PackedCSR.nodup_projectedCols (PackedCSR.rowOK_unique (rowCert_parts h).2.1) (rowCert_parts h).2.2

private theorem pivot_zero (i : Fin p) (j : Fin n)
    (hj : KrylovData.classCode j.val < KrylovData.classCode (pivotCol i).val) : M (pRow i) j = 0 := by
  change M.row (pRow i) j = 0
  rw [sparse_of_cert (pRow i) (pivot_cert i).1]
  change sparseRow n (pivotCols i.val) j = 0
  rw [sparseRow_apply_of_nodup (pivotCols i.val) (support_nodup (pivot_cert i).1)]
  have hout : j.val ∉ pivotCols i.val := by
    intro hm
    exact (Nat.not_le_of_lt (by simpa only [class_pivot] using hj))
      (FlatLead.lead_priority (pivot_cert i).2 hm)
  simp [hout]

private theorem pivot_nonzero (i : Fin p) : M (pRow i) (pivotCol i) ≠ 0 := by
  change M.row (pRow i) (pivotCol i) ≠ 0
  rw [sparse_of_cert (pRow i) (pivot_cert i).1]
  change sparseRow n (pivotCols i.val) (pivotCol i) ≠ 0
  rw [sparseRow_apply_of_nodup (pivotCols i.val) (support_nodup (pivot_cert i).1)]
  simp [FlatLead.lead_mem (pivot_cert i).2]

/-- The same checked Krylov witness gives the rank bound after dropping columns. -/
private theorem full_column_mask_rank : 92618 ≤ masked.rank := by
  have hkey : Function.Injective (fun j : Fin n => KrylovData.classCode j.val) :=
    classCode_injective frame.partition
  have hs := circuitOK_sound_packed M pRow rRow state KrylovData.x pivotCols KrylovData.residualRows
    (fun i => sparse_of_cert (pRow i) (pivot_cert i).1)
    (fun c => sparse_of_cert (rRow c) (FlatLead.scan_fin frame.residualRows c))
    (fun i _ hm => GenericQuotient.support_lt (rowCert_parts (pivot_cert i).1).2.2 hm)
    (fun c _ hm => GenericQuotient.support_lt (rowCert_parts (FlatLead.scan_fin frame.residualRows c)).2.2 hm)
    (circuit_of_scans circuit_pivots_all circuit_residuals_all)
  have hcover := partition_coverage class_dim frame.partition
    (fun _ => rfl : ∀ i, (pivotCol i).val = KrylovData.invClass i.val)
    (fun _ => rfl : ∀ i, (freeCol i).val = KrylovData.invClass (p + i.val))
    (fun _ => rfl : ∀ i, (dropCol i).val = KrylovData.invClass (p + d + i.val))
  have hlin := shifted_linearIndependent_of_bits_z M pRow pivotCol rRow freeCol dropCol
    (fun j => KrylovData.classCode j.val) z KrylovData.x uCols
    KrylovData.rBits KrylovData.pBits KrylovData.bezoutRBits KrylovData.bezoutPBits
    hkey pivot_zero pivot_nonzero hcover hs.1 hs.2
    (fun k _ c => packedVector_free state freeCol KrylovData.x
      (fun c => classPacket_free _ _ _ (class_free c) c.isLt) k c)
    (fun k _ c => z_zero_at_drop k (dropCol c) (not_retained c))
    uCols_valid (by decide +kernel : N = 2 * d - 1) r_size_verified p_size_verified pade_verified bezout_verified
  change p + d ≤ masked.rank
  apply rank_ge_of_triangular_quotient_z_key masked pRow pivotCol rRow
    (fun j => KrylovData.classCode j.val) z (freeVector KrylovData.x) hkey ?_ ?_ ?_ ?_ ?_ hlin
  · intro i j h
    apply Fin.ext
    simpa only [class_pivot] using congrArg (fun c : Fin n => KrylovData.classCode c.val) h
  · intro i j h
    simp [masked, pivot_zero i j h]
  · intro i
    have hi : KrylovData.classCode (pivotCol i).val < 92618 := by
      rw [class_pivot]
      exact i.isLt.trans (by decide)
    simpa [masked, hi] using pivot_nonzero i
  · intro i k hk
    rw [masked_action]
    exact hs.1 i k (by change k < 2 * 9200; change k < 9200 at hk; omega)
  · intro k hk
    funext i
    change masked.row (rRow i) ⬝ᵥ z k = _
    rw [masked_action]
    exact congrFun (hs.2 k (by change k < 2 * 9200 - 1; change k < 9200 at hk; omega)) i

/-- If the nullity is at most the number of zero columns, their coordinate
selectors span the kernel. -/
private theorem eq_zero_of_masked_mulVec_zero {R C T : Type*} [Fintype C] [Fintype T]
    [DecidableEq C] [DecidableEq T] (B : Matrix R C (ZMod 2)) (drop : T → C)
    (hinj : Function.Injective drop) (hzero : ∀ r t, B r (drop t) = 0)
    (hfin : Module.finrank (ZMod 2) B.mulVecLin.ker ≤ Fintype.card T)
    (x : C → ZMod 2) (hx : B *ᵥ x = 0) (hd : ∀ t, x (drop t) = 0) : x = 0 := by
  let D : Matrix C T (ZMod 2) := fun j t => if j = drop t then 1 else 0
  have hD (v : T → ZMod 2) (t : T) : D.mulVecLin v (drop t) = v t := by
    change (∑ s : T, (if drop t = drop s then 1 else 0) * v s) = v t
    simp [hinj.eq_iff, ite_mul]
  have hi : Function.Injective D.mulVecLin := by
    intro v w h
    funext t
    simpa only [hD] using congrFun h (drop t)
  have hBD : B * D = 0 := by
    apply Matrix.ext
    intro r t
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = drop t
    · rw [hj, hzero, zero_mul]
    · simp [D, hj]
  have hDK : D.mulVecLin.range ≤ B.mulVecLin.ker := by
    rintro _ ⟨v, rfl⟩
    change B *ᵥ (D *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hBD, Matrix.zero_mulVec]
  have he : D.mulVecLin.range = B.mulVecLin.ker := Submodule.eq_of_le_of_finrank_le hDK (by
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_fintype_fun_eq_card]
    exact hfin)
  have hxD : x ∈ D.mulVecLin.range := he.symm ▸ (show x ∈ B.mulVecLin.ker from hx)
  obtain ⟨v, hv⟩ := hxD
  have hv0 : v = 0 := by
    funext t
    change v t = 0
    simpa only [hD, hd] using congrFun hv (drop t)
  simpa only [hv0, map_zero] using hv.symm

/-- If an exact mod-two null vector vanishes on the twenty dropped coordinates,
it vanishes everywhere. No signed nullity or integral rank is assumed here. -/
theorem eq_zero_of_mulVec_of_drop_zero (x : Fin 92638 → ZMod 2)
    (hx : (FullData.A.map (Int.castRingHom (ZMod 2))) *ᵥ x = 0)
    (hd : ∀ t, x (dropCol t) = 0) : x = 0 := by
  have hker := LinearMap.finrank_range_add_finrank_ker masked.mulVecLin
  change masked.rank + Module.finrank (ZMod 2) masked.mulVecLin.ker = _ at hker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
  have hdim : Module.finrank (ZMod 2) masked.mulVecLin.ker ≤ 20 := by
    have h := full_column_mask_rank
    change _ = 92638 at hker
    omega
  have hxdrop (j : Fin n) (hj : ¬ KrylovData.classCode j.val < 92618) : x j = 0 := by
    obtain ⟨t, rfl⟩ := exists_drop_of_not_retained j hj
    exact hd t
  have hxmask : masked *ᵥ x = 0 := (masked_mulVec_eq x hxdrop).trans hx
  exact eq_zero_of_masked_mulVec_zero masked dropCol dropCol_injective
    (fun r t => by simp [masked, not_retained t])
    (by simpa only [Fintype.card_fin] using hdim) x hxmask hd

end Elkies28.K28ProjectedRank

#print sig Elkies28.K28ProjectedRank.eq_zero_of_mulVec_of_drop_zero
#print sig Elkies28.K28ProjectedRank.dropCol_eq_get
assert_axioms_only Elkies28.K28ProjectedRank.eq_zero_of_mulVec_of_drop_zero
  Elkies28.K28ProjectedRank.class_drop Elkies28.K28ProjectedRank.dropCol_eq_get
