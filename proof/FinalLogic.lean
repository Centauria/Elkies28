import FinalInput
import DirectQuotient
import GenericQuotient

/-! The exact matrix rank argument, separated from computation of the closed
Boolean premises. These premises are explicit arguments; the concrete export
supplies the independently kernel-checked proofs. -/

namespace Elkies28.FinalProof

open Elkies28.QuotientCircuit

structure FrameOK : Prop where
  partition : partitionOK n KrylovData.classCode KrylovData.invClass = true
  pivotRows : pivotsVerified = true
  residualRows : residualsVerified = true

private theorem class_dim : p + d + q = n := by decide +kernel

private def columnOf (h : FrameOK) (k : Nat) (hk : k < n) : Fin n :=
  ⟨KrylovData.invClass k, (partitionOK_sound h.partition hk).2.1⟩

private theorem class_columnOf (h : FrameOK) (k : Nat) (hk : k < n) :
    KrylovData.classCode (columnOf h k hk).val = k :=
  (partitionOK_sound h.partition hk).2.2.2

private def pcol (h : FrameOK) (i : Fin p) : Fin n :=
  columnOf h i.val (by have := i.isLt; have := class_dim; omega)

private def fcol (h : FrameOK) (c : Fin d) : Fin n :=
  columnOf h (p + c.val) (by have := c.isLt; have := class_dim; omega)

private def dcol (h : FrameOK) (c : Fin q) : Fin n :=
  columnOf h (p + d + c.val) (by have := c.isLt; have := class_dim; omega)

private theorem pcol_class (h : FrameOK) (i : Fin p) :
    KrylovData.classCode (pcol h i).val = i.val := class_columnOf h _ _

private theorem fcol_class (h : FrameOK) (c : Fin d) :
    KrylovData.classCode (fcol h c).val = p + c.val := class_columnOf h _ _

private theorem dcol_class (h : FrameOK) (c : Fin q) :
    KrylovData.classCode (dcol h c).val = p + d + c.val := class_columnOf h _ _

private theorem rowOK_parts {r : Nat} (hr : rowCertOK r = true) :
    r < rows ∧ PackedCSR.rowOK 92945 131072 32 (FullData.rowCode r) = true ∧
      PackedCSR.covers FullData.keep FullData.invCode
        (PackedCSR.decode 131072 32 (FullData.rowCode r)) = true := by
  simp only [rowCertOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨hr.1.1, hr.1.2, hr.2⟩

/-- Use the entire projected support, without reordering its pivots. -/
def pivotCols (i : Nat) : List Nat := support (KrylovData.pivotRow i)

private theorem pivot_parts (h : FrameOK) (i : Fin p) :
    rowCertOK (KrylovData.pivotRow i.val) = true ∧
      FlatLead.leadOK i.val (pcol h i).val KrylovData.classCode (pivotCols i.val) = true := by
  have hi := FlatLead.scan_fin h.pivotRows i
  simpa only [pivotCheck, pcol, columnOf, pivotCols, Bool.and_eq_true] using hi

private theorem residual_ok (h : FrameOK) (c : Fin d) :
    rowCertOK (KrylovData.residualRow c.val) = true := FlatLead.scan_fin h.residualRows c

private def prow (h : FrameOK) (i : Fin p) : Fin rows :=
  ⟨KrylovData.pivotRow i.val, (rowOK_parts (pivot_parts h i).1).1⟩

private def rrow (h : FrameOK) (c : Fin d) : Fin rows :=
  ⟨KrylovData.residualRow c.val, (rowOK_parts (residual_ok h c)).1⟩

private theorem of_signed (r : Fin rows) (hr : rowCertOK r.val = true) :
    M.row r = sparseRow n (support r.val) :=
  project_row_eq_sparse 131072 32 FullData.rowCode FullData.keep FullData.invCode r
    FullData.keep_injective (PackedCSR.rowOK_unique (rowOK_parts hr).2.1) (rowOK_parts hr).2.2

private theorem nodup_support {r : Nat} (hr : rowCertOK r = true) : (support r).Nodup :=
  PackedCSR.nodup_projectedCols (PackedCSR.rowOK_unique (rowOK_parts hr).2.1)
    (rowOK_parts hr).2.2

private theorem valid_support {r c : Nat} (hr : rowCertOK r = true) (hc : c ∈ support r) :
    c < n := GenericQuotient.support_lt (rowOK_parts hr).2.2 hc

/-- No rank or state equation is assumed. Replaying the stated Boolean checks
at the concrete data gives the required theorem about the signed CSR. -/
theorem rank_ge_of_checked_direct (h : FrameOK) (y x : Nat → Nat) (cols : List Nat)
    (r pcode ub vb : Nat) (hvalid : ∀ c ∈ cols, c < d)
    (hsizeR : Nat.size r = d + 1) (hsizeP : Nat.size pcode ≤ d)
    (hpade : (KrylovCert.clMul r (shiftedObservationCodeMod N x cols) ^^^ pcode) % 2 ^ N = 0)
    (hbezout : KrylovCert.clMul r ub ^^^ KrylovCert.clMul pcode vb = 1)
    (hcheck : circuitOK p d (classPacket p d KrylovData.classCode y x) x
      pivotCols KrylovData.residualRows = true) :
    92618 ≤ (FullData.A.map (Int.castRingHom (ZMod 2))).rank := by
  change 92618 ≤ M.rank
  have hrank : p + d ≤ M.rank := by
    apply rank_ge_of_circuit_bits_key (N := N) M (prow h) (pcol h) (rrow h) (fcol h) (dcol h)
      (fun j => KrylovData.classCode j.val) (classPacket p d KrylovData.classCode y x) x
      pivotCols KrylovData.residualRows cols r pcode ub vb
    · exact classCode_injective h.partition
    · intro i j hij
      apply Fin.ext
      simpa only [pcol_class] using congrArg (fun c : Fin n => KrylovData.classCode c.val) hij
    · intro i j hj
      have hi := pivot_parts h i
      change M.row (prow h i) j = 0
      rw [of_signed (prow h i) hi.1]
      change sparseRow n (support (KrylovData.pivotRow i.val)) j = 0
      rw [sparseRow_apply_of_nodup _ (nodup_support hi.1)]
      have hn : j.val ∉ support (KrylovData.pivotRow i.val) := by
        intro hm
        exact (Nat.not_le_of_lt (by simpa only [pcol_class] using hj))
          (FlatLead.lead_priority hi.2 hm)
      simp [hn]
    · intro i
      have hi := pivot_parts h i
      change M.row (prow h i) (pcol h i) ≠ 0
      rw [of_signed (prow h i) hi.1]
      change sparseRow n (support (KrylovData.pivotRow i.val)) (pcol h i) ≠ 0
      rw [sparseRow_apply_of_nodup _ (nodup_support hi.1)]
      have hp : (pcol h i).val ∈ support (KrylovData.pivotRow i.val) := FlatLead.lead_mem hi.2
      simp [hp]
    · exact partition_coverage class_dim h.partition (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · exact fun i => of_signed (prow h i) (pivot_parts h i).1
    · exact fun c => of_signed (rrow h c) (residual_ok h c)
    · exact fun i _ hm => valid_support (pivot_parts h i).1 hm
    · exact fun c _ hm => valid_support (residual_ok h c) hm
    · exact fun c => classPacket_free _ _ _ (fcol_class h c) c.isLt
    · exact fun c => classPacket_drop _ _ _ (by rw [dcol_class]; omega)
    · exact hvalid
    · decide +kernel
    · exact hsizeR
    · exact hsizeP
    · exact hpade
    · exact hbezout
    · exact hcheck
  calc
    92618 = p + d := by decide +kernel
    _ ≤ M.rank := hrank

end Elkies28.FinalProof

#print axioms Elkies28.FinalProof.rank_ge_of_checked_direct
