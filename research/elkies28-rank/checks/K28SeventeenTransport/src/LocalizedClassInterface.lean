import ClassLocalization

set_option linter.style.haveILetI false

/-!
# Sound interface for localized factor-base presentations

The main theorem transports a *full* presentation of `ClassGroup R / 2` through
`ClassGroup.extendedHom` to a restricted presentation of the `S`-integral class
group. It does not assume that retained generators still generate the ordinary
class group. Instead, omitted generators must map to zero after localization.
Relations are transported and columns restricted without completeness of rows.

The last two elementary lemmas record the parity reductions used elsewhere:
`x + y = 0` makes `y` redundant, and `2 • r + u = 0` puts `u` in `2C`.
They are not additional hypotheses of the localization theorem.
-/

open Elkies28 IsDedekindDomain

namespace Elkies28.LocalizedClassInterface

section TwoSpan

variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]

/-- A surjective homomorphism transports generation modulo squares. The
redundancy hypothesis allows arbitrary omitted generators, not only zeroes. -/
theorem twoSpan_restrict_range_comp_eq_top_of_surjective
    {ι κ : Type*} (e : C →+ D) (he : Function.Surjective e) (keep : κ → ι)
    (f : ι → C) (hgen : F2Duality.twoSpan C (Set.range f) = ⊤)
    (hred : ∀ j, e (f j) ∈ F2Duality.twoSpan D
      (Set.range (fun k => e (f (keep k))))) :
    F2Duality.twoSpan D (Set.range (fun k => e (f (keep k)))) = ⊤ := by
  rw [F2Duality.twoSpan_eq_top_iff_forall_char] at hgen ⊢
  intro χ hχ
  have hcomp : χ.comp e = 0 := by
    apply hgen
    intro s hs
    obtain ⟨j, rfl⟩ := hs
    exact F2Duality.twoSpan_le_ker D χ hχ (hred j)
  ext y
  obtain ⟨x, rfl⟩ := he y
  simpa using congrArg (fun ψ : C →+ ZMod 2 => ψ x) hcomp

/-- Payload version: generators outside retained columns die after localization.
No injectivity of `keep` is needed for this generation step. -/
theorem twoSpan_restrict_range_comp_eq_top_of_surjective_of_kill
    {ι κ : Type*} (e : C →+ D) (he : Function.Surjective e) (keep : κ → ι)
    (f : ι → C) (hgen : F2Duality.twoSpan C (Set.range f) = ⊤)
    (hkill : ∀ j, j ∉ Set.range keep → e (f j) = 0) :
    F2Duality.twoSpan D (Set.range (fun k => e (f (keep k)))) = ⊤ := by
  apply twoSpan_restrict_range_comp_eq_top_of_surjective e he keep f hgen
  intro j
  by_cases hj : j ∈ Set.range keep
  · obtain ⟨k, rfl⟩ := hj
    exact F2Duality.subset_twoSpan D ⟨k, rfl⟩
  · rw [hkill j hj]
    exact (F2Duality.twoSpan D
      (Set.range (fun k => e (f (keep k))))).zero_mem

/-- Restrict integral relations to retained columns and push them through an
additive homomorphism. Rows need not be complete. -/
theorem sum_restrict_columns_map
    {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (keep : κ → ι) (hkeep : Function.Injective keep)
    (A : Matrix (Fin r) ι ℤ) (f : ι → C) (e : C →+ D)
    (hempty : ∀ i j, j ∉ Set.range keep → A i j = 0)
    (hA : ∀ i, ∑ j, A i j • f j = 0) :
    ∀ i, ∑ k, A i (keep k) • e (f (keep k)) = 0 := by
  have hres := ClassRankMatrix.sum_restrict_columns_of_empty
    keep hkeep A f hempty hA
  intro i
  simpa only [map_sum, map_zsmul, map_zero] using congrArg e (hres i)

end TwoSpan

section Localization

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))

/-- Exact interface consumed by a restricted localized relation matrix.
`hgen` concerns the full *ordinary* factor base; `hkill`, not an ordinary
generation statement about retained factors, justifies deleting columns. -/
theorem classTorsionRank2_integer_le_card_sub_of_le_rank_of_restricted
    [Finite (ClassGroup (S.integer K))]
    {m n r k : ℕ} (keep : Fin n → Fin m) (hkeep : Function.Injective keep)
    (f : Fin m → Additive (ClassGroup R))
    (hgen : F2Duality.twoSpan (Additive (ClassGroup R)) (Set.range f) = ⊤)
    (hkill : ∀ j, j ∉ Set.range keep →
      (ClassGroup.extendedHom R (S.integer K)).toAdditive (f j) = 0)
    (A : Matrix (Fin r) (Fin m) ℤ)
    (hempty : ∀ i j, j ∉ Set.range keep → A i j = 0)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hr : k ≤ ((A.submatrix (fun i => i) keep).map
      (Int.castRingHom (ZMod 2))).rank) :
    SelmerUnitClass.classTorsionRank2 (S.integer K) ≤ n - k := by
  let φ := (ClassGroup.extendedHom R (S.integer K)).toAdditive
  let g : Fin n → Additive (ClassGroup (S.integer K)) := fun j => φ (f (keep j))
  let B : Matrix (Fin r) (Fin n) ℤ := A.submatrix (fun i => i) keep
  have hgen' : F2Duality.twoSpan (Additive (ClassGroup (S.integer K)))
      (Set.range g) = ⊤ := by
    exact twoSpan_restrict_range_comp_eq_top_of_surjective_of_kill
      φ (IsDedekindDomain.SInteger.extendedHom_surjective K S) keep f hgen hkill
  have hA' : ∀ i, ∑ j, B i j • g j = 0 := by
    exact sum_restrict_columns_map keep hkeep A f φ hempty hA
  letI : Fintype (Additive (ClassGroup (S.integer K))) := Fintype.ofFinite _
  change ClassCount.twoRank (Additive (ClassGroup (S.integer K))) ≤ n - k
  exact ClassRankMatrix.twoRank_le_card_sub_of_le_rank _ g hgen' B hA' hr

/-- Numeric shape of the existing 149155-by-92621 localized payload. This is an
interface theorem, not a new rank calculation and not a proof of generation. -/
theorem classTorsionRank2_integer_le_fifteen_of_restricted_payload
    [Finite (ClassGroup (S.integer K))]
    (keep : Fin 92621 → Fin 92638) (hkeep : Function.Injective keep)
    (f : Fin 92638 → Additive (ClassGroup R))
    (hgen : F2Duality.twoSpan (Additive (ClassGroup R)) (Set.range f) = ⊤)
    (hkill : ∀ j, j ∉ Set.range keep →
      (ClassGroup.extendedHom R (S.integer K)).toAdditive (f j) = 0)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hempty : ∀ i j, j ∉ Set.range keep → A i j = 0)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hr : 92606 ≤ ((A.submatrix (fun i => i) keep).map
      (Int.castRingHom (ZMod 2))).rank) :
    SelmerUnitClass.classTorsionRank2 (S.integer K) ≤ 15 := by
  have h := classTorsionRank2_integer_le_card_sub_of_le_rank_of_restricted
    S keep hkeep f hgen hkill A hempty hA hr
  norm_num at h ⊢
  exact h

/-- Variant accepting relations proved directly in the localized class group.
Unlike `hA` above, `hB` may include new relations which are false before
localization. This is the interface for adding large-ramified-prime vectors. -/
theorem classTorsionRank2_integer_le_card_sub_of_le_rank_of_local_relations
    [Finite (ClassGroup (S.integer K))]
    {m n r k : ℕ} (keep : Fin n → Fin m)
    (f : Fin m → Additive (ClassGroup R))
    (hgen : F2Duality.twoSpan (Additive (ClassGroup R)) (Set.range f) = ⊤)
    (hkill : ∀ j, j ∉ Set.range keep →
      (ClassGroup.extendedHom R (S.integer K)).toAdditive (f j) = 0)
    (B : Matrix (Fin r) (Fin n) ℤ)
    (hB : ∀ i, ∑ j, B i j •
      (ClassGroup.extendedHom R (S.integer K)).toAdditive (f (keep j)) = 0)
    (hr : k ≤ (B.map (Int.castRingHom (ZMod 2))).rank) :
    SelmerUnitClass.classTorsionRank2 (S.integer K) ≤ n - k := by
  let φ := (ClassGroup.extendedHom R (S.integer K)).toAdditive
  let g : Fin n → Additive (ClassGroup (S.integer K)) := fun j => φ (f (keep j))
  have hgen' : F2Duality.twoSpan (Additive (ClassGroup (S.integer K)))
      (Set.range g) = ⊤ := by
    exact twoSpan_restrict_range_comp_eq_top_of_surjective_of_kill
      φ (IsDedekindDomain.SInteger.extendedHom_surjective K S) keep f hgen hkill
  letI : Fintype (Additive (ClassGroup (S.integer K))) := Fintype.ofFinite _
  change ClassCount.twoRank (Additive (ClassGroup (S.integer K))) ≤ n - k
  exact ClassRankMatrix.twoRank_le_card_sub_of_le_rank _ g hgen' B hB hr

/-- Numerical interface for three extra *presentation-level* relation rows.
`hr` measures the rank of matrix rows, not independence of actual ramified
ideal classes. Neither the extra rows nor the rank increase is asserted to
exist; both must come with a certificate. -/
theorem classTorsionRank2_integer_le_twelve_of_three_extra_relations
    [Finite (ClassGroup (S.integer K))]
    (keep : Fin 92621 → Fin 92638)
    (f : Fin 92638 → Additive (ClassGroup R))
    (hgen : F2Duality.twoSpan (Additive (ClassGroup R)) (Set.range f) = ⊤)
    (hkill : ∀ j, j ∉ Set.range keep →
      (ClassGroup.extendedHom R (S.integer K)).toAdditive (f j) = 0)
    (B : Matrix (Fin 149158) (Fin 92621) ℤ)
    (hB : ∀ i, ∑ j, B i j •
      (ClassGroup.extendedHom R (S.integer K)).toAdditive (f (keep j)) = 0)
    (hr : 92609 ≤ (B.map (Int.castRingHom (ZMod 2))).rank) :
    SelmerUnitClass.classTorsionRank2 (S.integer K) ≤ 12 := by
  have h := classTorsionRank2_integer_le_card_sub_of_le_rank_of_local_relations
    S keep f hgen hkill B hB hr
  norm_num at h ⊢
  exact h

end Localization

section Parity

variable {C : Type*} [AddCommGroup C]

private theorem eq_neg_of_add_eq_zero_aux {x y : C} (h : x + y = 0) : y = -x := by
  calc
    y = 0 + y := (zero_add y).symm
    _ = (-x + x) + y := by rw [neg_add_cancel]
    _ = -x + (x + y) := add_assoc _ _ _
    _ = -x := by rw [h, add_zero]

/-- An already redundant generator may be removed from `twoSpan`. -/
theorem twoSpan_insert_eq_of_mem (T : Set C) (x : C)
    (hx : x ∈ F2Duality.twoSpan C T) :
    F2Duality.twoSpan C (Set.insert x T) = F2Duality.twoSpan C T := by
  apply le_antisymm
  · rw [F2Duality.twoSpan, AddSubgroup.closure_le]
    rintro y (hy | ⟨z, rfl⟩)
    · rcases Set.mem_insert_iff.mp hy with rfl | hyT
      · exact hx
      · exact F2Duality.subset_twoSpan C hyT
    · exact F2Duality.nsmul_mem_twoSpan C z
  · exact F2Duality.twoSpan_mono C (Set.subset_insert x T)

/-- Residue-degree-two parity: if two classes sum to zero, either one is
redundant with the other already in the presentation. -/
theorem mem_twoSpan_singleton_of_add_eq_zero {x y : C} (h : x + y = 0) :
    y ∈ F2Duality.twoSpan C {x} := by
  have hy : y = -x := eq_neg_of_add_eq_zero_aux h
  rw [hy]
  exact AddSubgroup.neg_mem _ (F2Duality.subset_twoSpan C (Set.mem_singleton x))

/-- Additive form of `(p) = r^2 u`: the class `u` already lies in `2C`, hence is
redundant modulo squares even before adjoining the class of `r`. -/
theorem mem_twoSpan_empty_of_two_nsmul_add_eq_zero {r u : C}
    (h : (2 : ℕ) • r + u = 0) : u ∈ F2Duality.twoSpan C ∅ := by
  have hu : u = (2 : ℕ) • (-r) :=
    (eq_neg_of_add_eq_zero_aux h).trans (by rw [smul_neg])
  rw [hu]
  exact F2Duality.nsmul_mem_twoSpan C (-r)

end Parity

#print axioms Elkies28.LocalizedClassInterface.twoSpan_restrict_range_comp_eq_top_of_surjective
#print axioms Elkies28.LocalizedClassInterface.twoSpan_restrict_range_comp_eq_top_of_surjective_of_kill
#print axioms Elkies28.LocalizedClassInterface.sum_restrict_columns_map
#print axioms Elkies28.LocalizedClassInterface.classTorsionRank2_integer_le_card_sub_of_le_rank_of_restricted
#print axioms Elkies28.LocalizedClassInterface.classTorsionRank2_integer_le_fifteen_of_restricted_payload
#print axioms Elkies28.LocalizedClassInterface.classTorsionRank2_integer_le_card_sub_of_le_rank_of_local_relations
#print axioms Elkies28.LocalizedClassInterface.classTorsionRank2_integer_le_twelve_of_three_extra_relations
#print axioms Elkies28.LocalizedClassInterface.twoSpan_insert_eq_of_mem
#print axioms Elkies28.LocalizedClassInterface.mem_twoSpan_singleton_of_add_eq_zero
#print axioms Elkies28.LocalizedClassInterface.mem_twoSpan_empty_of_two_nsmul_add_eq_zero

end Elkies28.LocalizedClassInterface
