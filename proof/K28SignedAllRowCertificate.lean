import K28SignedSparse
import DirectFinalProof

/-!
# Signed-row right-kernel certificates

This file uses the literal, signed retained-column export from `K28SignedSparse`.
No raw-column support argument and no replacement of `FullData.A` is involved.
The exported pairs are deduplicated before summing.  This is only a defensive
bookkeeping step: membership, together with `mem_entries_iff`, determines both
the value and nonzeroness of every summand.
-/

namespace Elkies28.K28SignedAllRowCertificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open scoped BigOperators Matrix
open Elkies28.K28SignedSparse

/-- The signed exported row, with duplicate `(column, value)` pairs removed. -/
def row (i : Fin 149155) : List (Nat × ℤ) := (entries i.val).dedup

/-- The mod-two action of one literal signed sparse row on a retained vector. -/
def P (n : Fin 92638 → ZMod 2) (i : Fin 149155) : ZMod 2 :=
  ((row i).map (fun e => if hj : e.1 < 92638 then
    Int.castRingHom (ZMod 2) e.2 * n ⟨e.1, hj⟩ else 0)).sum

private theorem row_nodup (i : Fin 149155) : (row i).Nodup := List.nodup_dedup _

private theorem mem_row_iff (i : Fin 149155) (j : Nat) (v : ℤ) :
    (j, v) ∈ row i ↔ ∃ hj : j < 92638, FullData.A i ⟨j, hj⟩ = v ∧ v ≠ 0 := by
  rw [row, List.mem_dedup]
  exact mem_entries_iff i j v

private theorem P_eq_row_action (n : Fin 92638 → ZMod 2) (i : Fin 149155) :
    P n i = ∑ j : Fin 92638,
      Int.castRingHom (ZMod 2) (FullData.A i j) * n j := by
  classical
  let f : Fin 92638 → ZMod 2 := fun j =>
    Int.castRingHom (ZMod 2) (FullData.A i j) * n j
  let g : Nat × ℤ → ZMod 2 := fun e => if hj : e.1 < 92638 then
    Int.castRingHom (ZMod 2) e.2 * n ⟨e.1, hj⟩ else 0
  have hcoeff (e : Nat × ℤ) (he : e ∈ row i)
      (k : Fin 92638) (hk : k.val = e.1) : FullData.A i k = e.2 := by
    obtain ⟨_, hv, _⟩ := (mem_row_iff i e.1 e.2).mp he
    rw [← hv]
    congr
    exact Fin.ext hk
  have hterm (e : Nat × ℤ) (he : e ∈ row i) : g e =
      f ⟨e.1, ((mem_row_iff i e.1 e.2).mp he).choose⟩ := by
    obtain ⟨hj, hv, _⟩ := (mem_row_iff i e.1 e.2).mp he
    have hc : FullData.A i ⟨e.1, ((mem_row_iff i e.1 e.2).mp he).choose⟩ = e.2 :=
      hcoeff e he _ rfl
    simp [g, f, hj, hc]
  let cols : List (Fin 92638) := (row i).attach.map (fun e =>
    ⟨e.val.1, ((mem_row_iff i e.val.1 e.val.2).mp e.property).choose⟩)
  have hcols : cols.Nodup := by
    apply List.Nodup.map_on
    · intro a ha b hb hab
      apply Subtype.ext
      apply Prod.ext (congrArg Fin.val hab)
      obtain ⟨hja, _, _⟩ := (mem_row_iff i a.val.1 a.val.2).mp a.property
      obtain ⟨hjb, _, _⟩ := (mem_row_iff i b.val.1 b.val.2).mp b.property
      have hcol : a.val.1 = b.val.1 := congrArg Fin.val hab
      rw [← hcoeff a.val a.property ⟨a.val.1, hja⟩ rfl,
        ← hcoeff b.val b.property ⟨a.val.1, hja⟩ hcol]
    · exact (row_nodup i).attach
  rw [P]
  change ((row i).map g).sum = ∑ j, f j
  have hmap : ((row i).map g).sum = (cols.map f).sum := by
    unfold cols
    rw [List.map_map]
    apply congrArg List.sum
    conv_lhs => rw [← List.attach_map_subtype_val (row i)]
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    exact hterm e.val e.property
  rw [hmap]
  calc
    (cols.map f).sum = cols.toFinset.sum f := (List.sum_toFinset f hcols).symm
    _ = (Finset.univ.filter (fun j => FullData.A i j ≠ 0)).sum f := by
      apply Finset.sum_bij (fun j _ => j)
      · intro j hj
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hz
        have he := List.mem_toFinset.mp hj
        unfold cols at he
        obtain ⟨e, _, heq⟩ := List.mem_map.mp he
        have hval : j.val = e.val.1 := (congrArg Fin.val heq).symm
        obtain ⟨hj, hve, hne⟩ := (mem_row_iff i e.val.1 e.val.2).mp e.property
        apply hne
        exact (hcoeff e.val e.property j hval).symm.trans hz
      · intro a ha b hb hab
        exact hab
      · intro j hj
        have hz : FullData.A i j ≠ 0 := (Finset.mem_filter.mp hj).2
        have he : (j.val, FullData.A i j) ∈ row i :=
          (mem_row_iff i j.val (FullData.A i j)).mpr ⟨j.isLt, rfl, hz⟩
        have hmem : j ∈ cols := by
          unfold cols
          apply List.mem_map.mpr
          refine ⟨⟨(j.val, FullData.A i j), he⟩, List.mem_attach _ _, ?_⟩
          apply Fin.ext
          rfl
        exact ⟨j, List.mem_toFinset.mpr hmem, rfl⟩
      · intro j hj
        rfl
    _ = ∑ j, f j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      simp [not_not.mp hn]

/-- A vector killed by every actual signed sparse row is in the full right kernel. -/
theorem mulVec_eq_zero_of_P (n : Fin 92638 → ZMod 2)
    (h : ∀ i, P n i = 0) :
    (FullData.A.map (Int.castRingHom (ZMod 2))) *ᵥ n = 0 := by
  funext i
  change (∑ j : Fin 92638, Int.castRingHom (ZMod 2) (FullData.A i j) * n j) = 0
  exact (P_eq_row_action n i).symm.trans (h i)

/-- Matrix form of `mulVec_eq_zero_of_P`, for all twenty candidate columns. -/
theorem mul_eq_zero_of_P (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (h : ∀ i t, P (fun j => N j t) i = 0) :
    (FullData.A.map (Int.castRingHom (ZMod 2))) * N = 0 := by
  ext i t
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact (P_eq_row_action (fun j => N j t) i).symm.trans (h i t)

/-- Conversely, an already proved equation for the full matrix yields the new
signed sparse-row predicate.  The latter can therefore package an existing all-row
certificate without any raw retained-column argument in its statement. -/
theorem P_eq_zero_of_mul_eq_zero (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (h : (FullData.A.map (Int.castRingHom (ZMod 2))) * N = 0) (i : Fin 149155) (t : Fin 20) :
    P (fun j => N j t) i = 0 := by
  rw [P_eq_row_action]
  have ht := congrFun (congrFun h i) t
  rw [Matrix.mul_apply, Matrix.zero_apply] at ht
  exact ht

private theorem range_le_ker (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (h : (FullData.A.map (Int.castRingHom (ZMod 2))) * N = 0) :
    N.mulVecLin.range ≤ (FullData.A.map (Int.castRingHom (ZMod 2))).mulVecLin.ker := by
  rintro _ ⟨v, rfl⟩
  change (FullData.A.map (Int.castRingHom (ZMod 2))) *ᵥ (N *ᵥ v) = 0
  rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

private theorem range_finrank (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (free : Fin 20 → Fin 92638) (hminor : N.submatrix free id = 1) :
    Module.finrank (ZMod 2) N.mulVecLin.range = 20 := by
  have hi : Function.Injective N.mulVecLin := by
    intro v w h
    funext t
    have hv : N.mulVecLin v (free t) = v t := by
      change ((N.submatrix free id) *ᵥ v) t = v t
      rw [hminor, Matrix.one_mulVec]
    have hw : N.mulVecLin w (free t) = w t := by
      change ((N.submatrix free id) *ᵥ w) t = w t
      rw [hminor, Matrix.one_mulVec]
    rw [← hv, ← hw, h]
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- Twenty signed-row-certified columns with an identity minor exhaust the kernel. -/
theorem ker_eq_range_of_P (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (free : Fin 20 → Fin 92638)
    (h : ∀ i t, P (fun j => N j t) i = 0)
    (hminor : N.submatrix free id = 1) :
    (FullData.A.map (Int.castRingHom (ZMod 2))).mulVecLin.ker = N.mulVecLin.range := by
  have hle := range_le_ker N (mul_eq_zero_of_P N h)
  have hdim := LinearMap.finrank_range_add_finrank_ker
    (FullData.A.map (Int.castRingHom (ZMod 2))).mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hr : 92618 ≤ (FullData.A.map (Int.castRingHom (ZMod 2))).rank :=
    FinalProof.rank_ge_92618
  symm
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [range_finrank N free hminor]
  omega

/-- The matching exact rank, using the previously certified rank lower bound. -/
theorem rank_eq_92618_of_P (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (free : Fin 20 → Fin 92638)
    (h : ∀ i t, P (fun j => N j t) i = 0)
    (hminor : N.submatrix free id = 1) :
    (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker
    (FullData.A.map (Int.castRingHom (ZMod 2))).mulVecLin
  rw [← Matrix.rank, ker_eq_range_of_P N free h hminor, range_finrank N free hminor,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

/-- Existing full-matrix annihilation plus an identity minor can be repackaged as
an actual signed-`entries` certificate for the entire right kernel. -/
theorem ker_eq_range_of_mul_eq_zero (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (free : Fin 20 → Fin 92638)
    (h : (FullData.A.map (Int.castRingHom (ZMod 2))) * N = 0)
    (hminor : N.submatrix free id = 1) :
    (FullData.A.map (Int.castRingHom (ZMod 2))).mulVecLin.ker = N.mulVecLin.range :=
  ker_eq_range_of_P N free (P_eq_zero_of_mul_eq_zero N h) hminor

/-- Exact rank from the same signed-row packaging. -/
theorem rank_eq_92618_of_mul_eq_zero (N : Matrix (Fin 92638) (Fin 20) (ZMod 2))
    (free : Fin 20 → Fin 92638)
    (h : (FullData.A.map (Int.castRingHom (ZMod 2))) * N = 0)
    (hminor : N.submatrix free id = 1) :
    (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618 :=
  rank_eq_92618_of_P N free (P_eq_zero_of_mul_eq_zero N h) hminor

end Elkies28.K28SignedAllRowCertificate

assert_axioms_only Elkies28.K28SignedAllRowCertificate.mulVec_eq_zero_of_P
  Elkies28.K28SignedAllRowCertificate.mul_eq_zero_of_P
  Elkies28.K28SignedAllRowCertificate.ker_eq_range_of_P
  Elkies28.K28SignedAllRowCertificate.rank_eq_92618_of_P
  Elkies28.K28SignedAllRowCertificate.ker_eq_range_of_mul_eq_zero
  Elkies28.K28SignedAllRowCertificate.rank_eq_92618_of_mul_eq_zero
