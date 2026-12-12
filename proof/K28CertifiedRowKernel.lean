import DirectFinalProof
import K28LocalizedWeakEndpoint
import K28Audit.AxiomCheck

/-!
# The Krylov-certified pivot/residual rows have the full right kernel

This module applies `rank_ge_of_circuit_bits_key` directly to the selected
matrix of the 83,418 pivot rows and 9,200 residual rows.  It does not infer a
selected rank bound from the full matrix.  The selected family is this Krylov
family, not the earlier prefix/scalar-tail selection: an external source-data
probe reports only 56,541 rows below 77,103 and 8,382 rows at least 133,640.
No prefix identity is asserted or used here.

Every row equation below is derived from the original signed CSR through
`project_row_eq_sparse`, `rowOK_unique`, `covers`, and `FullData.keep_injective`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28CertifiedRowKernel

open Elkies28.FinalProof
open Elkies28.QuotientCircuit
open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28TwoLocal
open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedRows

noncomputable section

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

private def pivotCols (i : Nat) : List Nat := support (KrylovData.pivotRow i)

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

/-- The already checked concrete frame used by the direct final proof. -/
def checkedFrame : FrameOK := ⟨partition_all, pivots_all, residuals_all⟩

/-- The actual immutable Krylov row family: pivots followed by residuals. -/
def certifiedRow : Fin (p + d) → Fin rows :=
  Fin.addCases (motive := fun _ => Fin rows) (prow checkedFrame) (rrow checkedFrame)

@[simp] theorem certifiedRow_castAdd (i : Fin p) :
    certifiedRow (Fin.castAdd d i) = prow checkedFrame i := by
  exact Fin.addCases_left _

@[simp] theorem certifiedRow_natAdd (c : Fin d) :
    certifiedRow (Fin.natAdd p c) = rrow checkedFrame c := by
  exact Fin.addCases_right _

/-- The selected matrix on which the generic circuit theorem is replayed. -/
noncomputable def R : Matrix (Fin (p + d)) (Fin n) (ZMod 2) :=
  Amod.submatrix certifiedRow id

private theorem certified_pivot_row_signed (i : Fin p) :
    R.row (Fin.castAdd d i) = sparseRow n (pivotCols i.val) := by
  change Amod.row (certifiedRow (Fin.castAdd d i)) = _
  rw [certifiedRow_castAdd]
  exact of_signed (prow checkedFrame i) (pivot_parts checkedFrame i).1

private theorem certified_residual_row_signed (c : Fin d) :
    R.row (Fin.natAdd p c) = sparseRow n (KrylovData.residualRows c.val) := by
  change Amod.row (certifiedRow (Fin.natAdd p c)) = _
  rw [certifiedRow_natAdd]
  exact of_signed (rrow checkedFrame c) (residual_ok checkedFrame c)

/-- Replay the generic direct circuit theorem on the pivot/residual submatrix.
This is not a corollary of the full-matrix rank theorem. -/
theorem rank_ge_of_checked_direct_certifiedRows
    (y x : Nat → Nat) (cols : List Nat) (r pcode ub vb : Nat)
    (hvalid : ∀ c ∈ cols, c < d)
    (hsizeR : Nat.size r = d + 1) (hsizeP : Nat.size pcode ≤ d)
    (hpade : (KrylovCert.clMul r (shiftedObservationCodeMod N x cols) ^^^ pcode) % 2 ^ N = 0)
    (hbezout : KrylovCert.clMul r ub ^^^ KrylovCert.clMul pcode vb = 1)
    (hcheck : circuitOK p d (classPacket p d KrylovData.classCode y x) x
      pivotCols KrylovData.residualRows = true) :
    92618 ≤ R.rank := by
  have hrank : p + d ≤ R.rank := by
    apply rank_ge_of_circuit_bits_key (N := N) R (Fin.castAdd d) (pcol checkedFrame)
      (Fin.natAdd p) (fcol checkedFrame) (dcol checkedFrame)
      (fun j => KrylovData.classCode j.val) (classPacket p d KrylovData.classCode y x) x
      pivotCols KrylovData.residualRows cols r pcode ub vb
    · exact classCode_injective checkedFrame.partition
    · intro i j hij
      apply Fin.ext
      have hc := congrArg (fun c : Fin n => KrylovData.classCode c.val) hij
      rw [pcol_class checkedFrame i, pcol_class checkedFrame j] at hc
      exact hc
    · intro i j hj
      have hi := pivot_parts checkedFrame i
      change R.row (Fin.castAdd d i) j = 0
      rw [certified_pivot_row_signed]
      change sparseRow n (support (KrylovData.pivotRow i.val)) j = 0
      rw [sparseRow_apply_of_nodup _ (nodup_support hi.1)]
      have hn : j.val ∉ support (KrylovData.pivotRow i.val) := by
        intro hm
        exact (Nat.not_le_of_lt (by simpa only [pcol_class] using hj))
          (FlatLead.lead_priority hi.2 hm)
      simp [hn]
    · intro i
      have hi := pivot_parts checkedFrame i
      change R.row (Fin.castAdd d i) (pcol checkedFrame i) ≠ 0
      rw [certified_pivot_row_signed]
      change sparseRow n (support (KrylovData.pivotRow i.val)) (pcol checkedFrame i) ≠ 0
      rw [sparseRow_apply_of_nodup _ (nodup_support hi.1)]
      have hp : (pcol checkedFrame i).val ∈ support (KrylovData.pivotRow i.val) :=
        FlatLead.lead_mem hi.2
      simp [hp]
    · exact partition_coverage class_dim checkedFrame.partition
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · exact certified_pivot_row_signed
    · exact certified_residual_row_signed
    · exact fun i _ hm => valid_support (pivot_parts checkedFrame i).1 hm
    · exact fun c _ hm => valid_support (residual_ok checkedFrame c) hm
    · exact fun c => classPacket_free _ _ _ (fcol_class checkedFrame c) c.isLt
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
    _ ≤ R.rank := hrank

/-- The existing final circuit certificate, applied to the selected rows. -/
theorem rank_ge_92618_certifiedRows : 92618 ≤ R.rank :=
  rank_ge_of_checked_direct_certifiedRows PivotPackets.lookup KrylovData.x uCols
    KrylovData.rBits KrylovData.pBits KrylovData.bezoutRBits KrylovData.bezoutPBits
    uCols_valid r_size_verified p_size_verified pade_verified bezout_verified
    (circuit_of_scans circuit_pivots_all circuit_residuals_all)

/-- The selected circuit rank bound leaves at most twenty right-kernel dimensions. -/
theorem ker_R_finrank_le_twenty :
    Module.finrank (ZMod 2) (LinearMap.ker R.mulVecLin) ≤ 20 := by
  have hdecomp := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
  have hrank := rank_ge_92618_certifiedRows
  change 92618 ≤ Module.finrank (ZMod 2) (LinearMap.range R.mulVecLin) at hrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdecomp
  change Module.finrank (ZMod 2) (LinearMap.range R.mulVecLin) +
    Module.finrank (ZMod 2) (LinearMap.ker R.mulVecLin) = 92638 at hdecomp
  omega

/-- Restriction of the known full right-kernel parametrization to selected rows. -/
theorem Nrange_le_ker_R : LinearMap.range Nmod.mulVecLin ≤ LinearMap.ker R.mulVecLin := by
  rintro _ ⟨c, rfl⟩
  change R.mulVec (Nmod.mulVec c) = 0
  funext k
  change Amod.mulVec (Nmod.mulVec c) (certifiedRow k) = 0
  have hfull : Nmod.mulVecLin c ∈ LinearMap.ker Amod.mulVecLin := by
    rw [K28TwoLocal.ker_eq_Nrange]
    exact ⟨c, rfl⟩
  exact congrFun (LinearMap.mem_ker.mp hfull) (certifiedRow k)

/-- The certified selected rows already have exactly the twenty-dimensional Nmod range
as their right kernel. -/
theorem ker_R_eq_Nrange : LinearMap.ker R.mulVecLin = LinearMap.range Nmod.mulVecLin := by
  symm
  apply Submodule.eq_of_le_of_finrank_le Nrange_le_ker_R
  rw [K28TwoLocal.Nrange_finrank]
  exact ker_R_finrank_le_twenty

/-- In particular no information is lost by restricting Amod to the certified rows. -/
theorem ker_R_eq_ker_Amod : LinearMap.ker R.mulVecLin = LinearMap.ker Amod.mulVecLin := by
  rw [ker_R_eq_Nrange, K28TwoLocal.ker_eq_Nrange]

/-- The genuine selected-to-full right-kernel inclusion is now proved, not assumed. -/
theorem Amod_mulVec_eq_zero_of_R_mulVec_eq_zero (x : Fin 92638 → ZMod 2)
    (hx : R.mulVec x = 0) : Amod.mulVec x = 0 := by
  have hmem : x ∈ LinearMap.ker R.mulVecLin := hx
  rw [ker_R_eq_ker_Amod] at hmem
  exact hmem

/-- Ordinary principal relations required only on the actual Krylov row family. -/
def certifiedRowRelations : Prop :=
  ∀ k, Elkies28.K28OrdinaryPresentation.ordinaryPi
    (FullData.A.row (certifiedRow k)) = 0

/-- Selected ordinary relations give selected localized character equations. -/
theorem R_mulVec_characterEvaluation (χ : Character) (hrows : certifiedRowRelations) :
    R.mulVec (characterEvaluation χ) = 0 := by
  funext k
  change Amod.mulVec (characterEvaluation χ) (certifiedRow k) = 0
  exact Amod_mulVec_characterEvaluation_coordinate_of_row
    χ (certifiedRow k) (hrows k)

/-- The full localized-row obligation follows from the Krylov kernel certificate
and relations on the actual certified rows alone. -/
theorem localizedRowRelations_of_certifiedRows (hrows : certifiedRowRelations) :
    localizedRowRelations := by
  intro χ i
  have hA := Amod_mulVec_eq_zero_of_R_mulVec_eq_zero (characterEvaluation χ)
    (R_mulVec_characterEvaluation χ hrows)
  exact congrFun hA i

/-- Evaluated characters lie in Nmod range using only the certified row relations. -/
theorem characterEvaluation_range_le_Nrange_of_certifiedRows
    (hrows : certifiedRowRelations) :
    LinearMap.range characterEvaluation ≤ LinearMap.range Nmod.mulVecLin :=
  characterEvaluation_range_le_Nrange_of_localizedRows
    (localizedRowRelations_of_certifiedRows hrows)

/-- The small-localized class rank bound with the genuine evaluation defect. -/
theorem finrank_V0_le_fifteen_add_evaluationKernel_of_certifiedRows
    (hrows : certifiedRowRelations) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedWeakEndpoint.finrank_V0_le_fifteen_add_evaluationKernel_of_localizedRows
    (localizedRowRelations_of_certifiedRows hrows)

/-- Original-curve upper bound using only the actual Krylov row relations. -/
theorem rank_elkies28_le_twenty_eight_add_evaluationKernel_of_certifiedRows
    (hrows : certifiedRowRelations) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point ≤
      28 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_localizedRows
    (localizedRowRelations_of_certifiedRows hrows)

/-- Exact original rank after an independently supplied zero evaluation kernel. -/
theorem rank_elkies28_of_certifiedRows_and_zero_evaluationKernel
    (hrows : certifiedRowRelations)
    (hdefect : LinearMap.ker characterEvaluation = ⊥) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28LocalizedWeakEndpoint.rank_elkies28_of_localizedRows_and_zero_evaluationKernel
    (localizedRowRelations_of_certifiedRows hrows) hdefect

end
end Elkies28.K28CertifiedRowKernel

#print sig Elkies28.K28CertifiedRowKernel.certifiedRow
#print sig Elkies28.K28CertifiedRowKernel.R
#print sig Elkies28.K28CertifiedRowKernel.rank_ge_92618_certifiedRows
#print sig Elkies28.K28CertifiedRowKernel.ker_R_finrank_le_twenty
#print sig Elkies28.K28CertifiedRowKernel.Nrange_le_ker_R
#print sig Elkies28.K28CertifiedRowKernel.ker_R_eq_Nrange
#print sig Elkies28.K28CertifiedRowKernel.ker_R_eq_ker_Amod
#print sig Elkies28.K28CertifiedRowKernel.Amod_mulVec_eq_zero_of_R_mulVec_eq_zero
#print sig Elkies28.K28CertifiedRowKernel.certifiedRowRelations
#print sig Elkies28.K28CertifiedRowKernel.R_mulVec_characterEvaluation
#print sig Elkies28.K28CertifiedRowKernel.localizedRowRelations_of_certifiedRows
#print sig Elkies28.K28CertifiedRowKernel.characterEvaluation_range_le_Nrange_of_certifiedRows
#print sig Elkies28.K28CertifiedRowKernel.finrank_V0_le_fifteen_add_evaluationKernel_of_certifiedRows
#print sig Elkies28.K28CertifiedRowKernel.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_certifiedRows
#print sig Elkies28.K28CertifiedRowKernel.rank_elkies28_of_certifiedRows_and_zero_evaluationKernel

assert_axioms_only Elkies28.K28CertifiedRowKernel.rank_ge_92618_certifiedRows
assert_axioms_only Elkies28.K28CertifiedRowKernel.ker_R_finrank_le_twenty
assert_axioms_only Elkies28.K28CertifiedRowKernel.Nrange_le_ker_R
assert_axioms_only Elkies28.K28CertifiedRowKernel.ker_R_eq_Nrange
assert_axioms_only Elkies28.K28CertifiedRowKernel.ker_R_eq_ker_Amod
assert_axioms_only Elkies28.K28CertifiedRowKernel.Amod_mulVec_eq_zero_of_R_mulVec_eq_zero
assert_axioms_only Elkies28.K28CertifiedRowKernel.R_mulVec_characterEvaluation
assert_axioms_only Elkies28.K28CertifiedRowKernel.localizedRowRelations_of_certifiedRows
assert_axioms_only Elkies28.K28CertifiedRowKernel.characterEvaluation_range_le_Nrange_of_certifiedRows
assert_axioms_only Elkies28.K28CertifiedRowKernel.finrank_V0_le_fifteen_add_evaluationKernel_of_certifiedRows
assert_axioms_only Elkies28.K28CertifiedRowKernel.rank_elkies28_le_twenty_eight_add_evaluationKernel_of_certifiedRows
assert_axioms_only Elkies28.K28CertifiedRowKernel.rank_elkies28_of_certifiedRows_and_zero_evaluationKernel
