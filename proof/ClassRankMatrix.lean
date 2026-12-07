/-
# Elkies28 — from the KSW relation matrix to `dim_F2 Cl/2Cl ≤ 20`

**Direction (F) of swarm `smx3h3iol`, member m5.**  No `sorry`, no `admit`, no new
axiom, no `native_decide`, no `opaque`.  The module imports only Mathlib and a
byte-identical copy of `research/elkies28-rank/formal/ClassCountIndexReduction.lean`
(sha256 `5c8fe2dd095b97bc6ecf81665999da595abb26ed62b25e8adce4d808567ea0b2`) which
supplies `Elkies28.ClassCount.twoRank` and
`Elkies28.TwoRankQuotient.finrank_quotient_range_eq_twoRank`.

## What is proved here (unconditional theorems)

1. `finrank_le_card_sub_rank` — the linear-algebra core.  If `f : Fin n → V` spans a
   `K`-vector space and the rows of `M : Matrix (Fin r) (Fin n) K` annihilate `f`, then
   `dim V ≤ n - rank M`.
2. `sum_eq_sum_of_notMem_range_eq_zero` / `sum_restrict_columns_of_empty` — deleting
   columns that are identically zero preserves a relation (the 307-empty-column step of
   the FullMatrix payload).
3. `span_range_modTwoQuot_eq_top_of_twoSpan` — generation of `C/2C` in the
   `F2Duality.twoSpan` sense implies that the images span `C ⧸ 2C` as a `ZMod 2`-vector
   space.
4. `twoRank_le_card_sub_rank` / `..._of_twoSpan` / `..._of_int` / `..._of_int_twoSpan`
   — `dim_F2 C[2] ≤ n - rank M` from a spanning family and a matrix of relations, in
   the integral form actually produced by the payload.
5. `twoRank_le_card_sub_of_le_rank`, `twoRank_le_twenty_of_payload`,
   `classRank_le_twenty_of_payload` — the concrete numbers 92,638 columns and rank
   ≥ 92,618 give `dim_F2 C[2] ≤ 20`, in particular for
   `C = Additive (ClassGroup (𝓞 K))`, i.e. `classTorsionRank2 K ≤ 20`.

## What is a hypothesis, not a theorem (honest gap list)

* **Generation** (`hgen : twoSpan C (Set.range f) = ⊤`): that the 92,638 retained
  degree-one ideals generate `C/2C`.  Mathematically this is the Belabas–Díaz y
  Diaz–Friedman explicit-formula step under quadratic Dedekind GRH; it is *not*
  proved in Lean (and is not implied by any nullity computation).
* **`hrel`** (`∀ i, ∑ j, A i j • f j = 0`): the principal-ideal identities for the
  149,155 rows, checked in PARI/GP against the maximal order
  (`FullMatrix/FullIdeals.log`, `ReconstructMatrix.py`, hash of the reduced matrix
  `d41a44d0126b8b49b4cd8affad9481678c4ce9086adb52f266b424bd523c94f2`).  Not replayed
  inside Lean.
* **`hrank` / `hk`** (`92618 ≤ rank` of the mod-2 matrix): the Sage/M4RI and
  `M4RIRank.c` computations.  A rank certificate is external data; only the
  linear-algebra consequence is formalised.
* The identification of the payload's cubic field with the KSW `K28` of
  Brumer–Kramer, and the Brumer–Kramer bound itself, are outside this module.
-/

import ClassCountIndexReduction

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace Elkies28.ClassRankMatrix

open Elkies28

/-! ## 1. Linear-algebra core: a relation matrix cuts the dimension by its rank -/

variable {K : Type*} [Field K]

/-- **Linear-algebra core.**  Let `f : Fin n → V` span a `K`-vector space `V`, and let
`M : Matrix (Fin r) (Fin n) K` have rows that annihilate the family `f`
(`∑ j, M i j • f j = 0` for every row `i`).  Then `dim V ≤ n - rank M`.

Proof: the linear combination map `(Fin n → K) → V` is onto with kernel containing the
row span of `M`, so `V` is a quotient of `(Fin n → K) ⧸ rowspan(M)`. -/
theorem finrank_le_card_sub_rank {V : Type*} [AddCommGroup V] [Module K V]
    {n r : ℕ} (f : Fin n → V) (hspan : Submodule.span K (Set.range f) = ⊤)
    (M : Matrix (Fin r) (Fin n) K) (hM : ∀ i, ∑ j, M i j • f j = 0) :
    Module.finrank K V ≤ n - M.rank := by
  classical
  set φ : (Fin n → K) →ₗ[K] V := Fintype.linearCombination K f with hφ
  have hφsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, hφ, Fintype.range_linearCombination, hspan]
  have hker : Submodule.span K (Set.range M.row) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show φ (M.row i) = 0
    rw [hφ, Fintype.linearCombination_apply]
    exact hM i
  set W : Submodule K (Fin n → K) := Submodule.span K (Set.range M.row) with hW
  let ψ : ((Fin n → K) ⧸ W) →ₗ[K] V := Submodule.liftQ W φ hker
  have hψsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨x, rfl⟩ := hφsurj v
    exact ⟨Submodule.mkQ W x, by simp [ψ]⟩
  have h1 : Module.finrank K V ≤ Module.finrank K ((Fin n → K) ⧸ W) :=
    LinearMap.finrank_le_finrank_of_surjective (f := ψ) hψsurj
  have h2 : Module.finrank K ((Fin n → K) ⧸ W) = n - Module.finrank K W := by
    rw [Submodule.finrank_quotient, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h3 : Module.finrank K W = M.rank := by
    rw [hW, ← Matrix.rank_eq_finrank_span_row M]
  omega

/-- **Exactness criterion.**  Under the same hypotheses, the bound `n - rank M` is
*attained* (`dim V = n - rank M`) if and only if the rows of `M` span the full kernel of
the linear-combination map `(Fin n → K) → V`.  Equivalently: the relation matrix is
complete exactly when its row space is the whole space of relations among the chosen
generators.  In the Elkies28 application this is the precise sense in which "nullity
alone never proves generation": `g = 20` needs the 149,155 rows to span the kernel. -/
theorem finrank_eq_card_sub_rank_iff {V : Type*} [AddCommGroup V] [Module K V]
    {n r : ℕ} (f : Fin n → V) (hspan : Submodule.span K (Set.range f) = ⊤)
    (M : Matrix (Fin r) (Fin n) K) (hM : ∀ i, ∑ j, M i j • f j = 0) :
    Module.finrank K V = n - M.rank ↔
      Submodule.span K (Set.range M.row) =
        LinearMap.ker (Fintype.linearCombination K f) := by
  classical
  set φ : (Fin n → K) →ₗ[K] V := Fintype.linearCombination K f with hφ
  have hφsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, hφ, Fintype.range_linearCombination, hspan]
  set W : Submodule K (Fin n → K) := Submodule.span K (Set.range M.row) with hW
  have hWker : W ≤ LinearMap.ker φ := by
    rw [hW, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show φ (M.row i) = 0
    rw [hφ, Fintype.linearCombination_apply]
    exact hM i
  have hWrank : Module.finrank K W = M.rank := by
    rw [hW, ← Matrix.rank_eq_finrank_span_row M]
  have hker : Module.finrank K V + Module.finrank K (LinearMap.ker φ) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rwa [LinearMap.range_eq_top.mpr hφsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  have hle : Module.finrank K (LinearMap.ker φ) ≤ n := by omega
  have hleW : Module.finrank K W ≤ n := le_trans (Submodule.finrank_mono hWker) hle
  constructor
  · intro heq
    have hfin : Module.finrank K W = Module.finrank K (LinearMap.ker φ) := by
      rw [hWrank]
      omega
    exact Submodule.eq_of_le_of_finrank_eq hWker hfin
  · intro hWk
    have hleM : M.rank ≤ n := by rw [← hWrank]; exact hleW
    have h1 : Module.finrank K (LinearMap.ker φ) = M.rank := by rw [← hWk]; exact hWrank
    omega

/-! ## 2. Deleting empty columns preserves relations -/

/-- If `g : ι → M` vanishes outside the range of an injection `e : κ → ι`, then
summing over `ι` is the same as summing over `κ` along `e`. -/
theorem sum_eq_sum_of_notMem_range_eq_zero
    {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (e : κ → ι) (he : Function.Injective e) (g : ι → M)
    (hzero : ∀ j, j ∉ Set.range e → g j = 0) :
    ∑ j, g j = ∑ k, g (e k) := by
  classical
  have himg : (Finset.univ.filter (fun j => j ∈ Set.range e)) = Finset.univ.image e := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Set.mem_range]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ∈ Set.range e), g j = ∑ j, g j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    exact hzero j (by simpa using hj)
  rw [← h1, himg]
  rw [Finset.sum_image (s := Finset.univ) (g := e) (f := g)
    (fun x _ y _ hxy => he hxy)]

/-- **Deleting empty columns preserves relations.**  If every entry of the deleted
columns (those not in the range of the injection `e`) is zero, and the full matrix
rows annihilate `f`, then the restricted rows annihilate `f ∘ e`. -/
theorem sum_restrict_columns_of_empty
    {ι κ C : Type*} [Fintype ι] [Fintype κ] [AddCommGroup C]
    {r : ℕ} (e : κ → ι) (he : Function.Injective e)
    (A : Matrix (Fin r) ι ℤ) (f : ι → C)
    (hempty : ∀ i j, j ∉ Set.range e → A i j = 0)
    (hA : ∀ i, ∑ j, A i j • f j = 0) :
    ∀ i, ∑ j : κ, A i (e j) • f (e j) = 0 := by
  intro i
  have h := sum_eq_sum_of_notMem_range_eq_zero (M := C) e he (fun j => A i j • f j)
    (by intro j hj; rw [hempty i j hj, zero_smul])
  rw [← h, hA i]

/-! ## 3. The class-group layer: from `C/2C` to `C[2]` -/

variable (C : Type*) [AddCommGroup C]

/-- The reduction map `C → C/2C`. -/
def modTwoQuot : C →+ C ⧸ (TwoRankQuotient.twoMap C).range :=
  QuotientAddGroup.mk' _

/-- The `ZMod 2`-module structure on `C/2C`. -/
instance modTwoQuotModule : Module (ZMod 2) (C ⧸ (TwoRankQuotient.twoMap C).range) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)

/-- `modTwoQuot` is the quotient map. -/
theorem modTwoQuot_apply (x : C) :
    modTwoQuot C x = QuotientAddGroup.mk' (TwoRankQuotient.twoMap C).range x := rfl

/-- Generation of `C/2C` in the `F2Duality.twoSpan` sense implies that the images
span `C ⧸ 2C` as a `ZMod 2`-vector space. -/
theorem span_range_modTwoQuot_eq_top_of_twoSpan
    {ι : Type*} (f : ι → C)
    (h : F2Duality.twoSpan C (Set.range f) = ⊤) :
    Submodule.span (ZMod 2) (Set.range fun j => modTwoQuot C (f j)) = ⊤ := by
  classical
  set q : C →+ C ⧸ (TwoRankQuotient.twoMap C).range := modTwoQuot C with hq
  set B : AddSubgroup (C ⧸ (TwoRankQuotient.twoMap C).range) :=
    AddSubgroup.closure (Set.range fun j => q (f j)) with hB
  have hq_apply : ∀ x : C, q x = QuotientAddGroup.mk' (TwoRankQuotient.twoMap C).range x :=
    fun x => rfl
  have hle1 : B ≤ AddSubgroup.map q (F2Duality.twoSpan C (Set.range f)) := by
    rw [hB, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨f j, F2Duality.subset_twoSpan C ⟨j, rfl⟩, rfl⟩
  have hle2 : AddSubgroup.map q (F2Duality.twoSpan C (Set.range f)) ≤ B := by
    rw [AddSubgroup.map_le_iff_le_comap]
    rw [F2Duality.twoSpan, AddSubgroup.closure_le]
    rintro y (⟨j, rfl⟩ | ⟨z, rfl⟩)
    · exact AddSubgroup.subset_closure ⟨j, rfl⟩
    · show q ((2 : ℕ) • z) ∈ B
      have hz : q ((2 : ℕ) • z) = 0 := by
        rw [hq_apply, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
        exact ⟨z, rfl⟩
      rw [hz]
      exact B.zero_mem
  have hqsurj : Function.Surjective q := by
    intro x
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective (TwoRankQuotient.twoMap C).range x
    exact ⟨y, by rw [hq_apply, hy]⟩
  have htop : AddSubgroup.map q (F2Duality.twoSpan C (Set.range f)) = ⊤ := by
    rw [h, AddSubgroup.map_top_of_surjective q hqsurj]
  have hcl : B = ⊤ := le_antisymm (le_trans hle1 (le_of_eq htop)) (htop ▸ hle2)
  rw [hB] at hcl
  exact TwoRankQuotient.span_eq_top_of_closure_eq_top hcl

/-- **Group-theoretic core.**  If the images of `f : Fin n → C` generate `C/2C` and
`M` is a matrix of relations among those images, then
`dim_F2 C[2] ≤ n - rank M`. -/
theorem twoRank_le_card_sub_rank [Fintype C]
    {n r : ℕ} (f : Fin n → C)
    (hspan : Submodule.span (ZMod 2) (Set.range fun j => modTwoQuot C (f j)) = ⊤)
    (M : Matrix (Fin r) (Fin n) (ZMod 2))
    (hM : ∀ i, ∑ j, M i j • modTwoQuot C (f j) = 0) :
    ClassCount.twoRank C ≤ n - M.rank := by
  have h := finrank_le_card_sub_rank (K := ZMod 2) (V := C ⧸ (TwoRankQuotient.twoMap C).range)
    (f := fun j => modTwoQuot C (f j)) hspan M hM
  rwa [TwoRankQuotient.finrank_quotient_range_eq_twoRank C] at h

/-- Variant with generation in the `twoSpan` form used by the factor-base criterion. -/
theorem twoRank_le_card_sub_rank_of_twoSpan [Fintype C]
    {n r : ℕ} (f : Fin n → C)
    (hgen : F2Duality.twoSpan C (Set.range f) = ⊤)
    (M : Matrix (Fin r) (Fin n) (ZMod 2))
    (hM : ∀ i, ∑ j, M i j • modTwoQuot C (f j) = 0) :
    ClassCount.twoRank C ≤ n - M.rank :=
  twoRank_le_card_sub_rank C f (span_range_modTwoQuot_eq_top_of_twoSpan C f hgen) M hM

/-- **Exactness criterion for `C/2C`.**  The row-space bound on `dim_F2 C[2]` is an
equality exactly when the relation rows span the kernel of the reduction map
`(ZMod 2)^n → C/2C`. -/
theorem twoRank_eq_card_sub_rank_iff [Fintype C]
    {n r : ℕ} (f : Fin n → C)
    (hspan : Submodule.span (ZMod 2) (Set.range fun j => modTwoQuot C (f j)) = ⊤)
    (M : Matrix (Fin r) (Fin n) (ZMod 2))
    (hM : ∀ i, ∑ j, M i j • modTwoQuot C (f j) = 0) :
    ClassCount.twoRank C = n - M.rank ↔
      Submodule.span (ZMod 2) (Set.range M.row) =
        LinearMap.ker (Fintype.linearCombination (ZMod 2)
          (fun j => modTwoQuot C (f j))) := by
  have h := finrank_eq_card_sub_rank_iff (K := ZMod 2)
    (V := C ⧸ (TwoRankQuotient.twoMap C).range)
    (f := fun j => modTwoQuot C (f j)) hspan M hM
  rwa [TwoRankQuotient.finrank_quotient_range_eq_twoRank C] at h

/-- **Integral relations.**  If the rows of an integer matrix `A` annihilate `f` in
`C`, the reduction of `A` modulo `2` is a relation matrix in the sense above. -/
theorem twoRank_le_card_sub_rank_of_int [Fintype C]
    {n r : ℕ} (f : Fin n → C)
    (hspan : Submodule.span (ZMod 2) (Set.range fun j => modTwoQuot C (f j)) = ⊤)
    (A : Matrix (Fin r) (Fin n) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0) :
    ClassCount.twoRank C ≤ n - (A.map (Int.castRingHom (ZMod 2))).rank := by
  refine twoRank_le_card_sub_rank C f hspan (A.map (Int.castRingHom (ZMod 2))) ?_
  intro i
  have h1 : ∑ j, modTwoQuot C (A i j • f j) = 0 := by
    rw [← map_sum, hA i, map_zero]
  simpa only [Matrix.map_apply, Int.coe_castRingHom, map_zsmul, Int.cast_smul_eq_zsmul]
    using h1

/-- Integral-relation variant with generation in the `twoSpan` form. -/
theorem twoRank_le_card_sub_rank_of_int_twoSpan [Fintype C]
    {n r : ℕ} (f : Fin n → C)
    (hgen : F2Duality.twoSpan C (Set.range f) = ⊤)
    (A : Matrix (Fin r) (Fin n) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0) :
    ClassCount.twoRank C ≤ n - (A.map (Int.castRingHom (ZMod 2))).rank :=
  twoRank_le_card_sub_rank_of_int C f
    (span_range_modTwoQuot_eq_top_of_twoSpan C f hgen) A hA

/-- **Rank-lower-bound form.**  Only `k ≤ rank M` is needed, not the exact rank: this
is the form in which a rank certificate (pivots, elimination transcript) would feed the
bound. -/
theorem twoRank_le_card_sub_of_le_rank [Fintype C]
    {n r k : ℕ} (f : Fin n → C)
    (hgen : F2Duality.twoSpan C (Set.range f) = ⊤)
    (A : Matrix (Fin r) (Fin n) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : k ≤ (A.map (Int.castRingHom (ZMod 2))).rank) :
    ClassCount.twoRank C ≤ n - k := by
  have h := twoRank_le_card_sub_rank_of_int_twoSpan C f hgen A hA
  omega

/-! ## 4. The concrete KSW payload: 92,638 columns, rank 92,618, bound 20 -/

/-- **The numeric instantiation.**  For a finite abelian group `C` whose 92,638 retained
degree-one prime classes generate `C/2C`, and an integer relation matrix with 149,155
rows whose reduction mod 2 has rank at least 92,618, the `F_2`-dimension of `C[2]` is
at most 20. -/
theorem twoRank_le_twenty_of_payload [Fintype C]
    (f : Fin 92638 → C)
    (hgen : F2Duality.twoSpan C (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank) :
    ClassCount.twoRank C ≤ 20 := by
  have h := twoRank_le_card_sub_of_le_rank C f hgen A hA hk
  omega

/-- **Class-group form for a number field `K`.**  The conclusion
`ClassCount.twoRank (Additive (ClassGroup (𝓞 K))) ≤ 20` is `classTorsionRank2 K ≤ 20`
(`OMA.Gap.classTorsionRank2` unfolds to the same `finrank`). -/
theorem classRank_le_twenty_of_payload
    (Kk : Type*) [Field Kk] [NumberField Kk]
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers Kk)))
    (hgen : F2Duality.twoSpan (Additive (ClassGroup (NumberField.RingOfIntegers Kk)))
      (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank) :
    ClassCount.twoRank (Additive (ClassGroup (NumberField.RingOfIntegers Kk))) ≤ 20 :=
  twoRank_le_twenty_of_payload (Additive (ClassGroup (NumberField.RingOfIntegers Kk)))
    f hgen A hA hk

/-- The shape consumed downstream: `ClassCount.twoRank` of
`Additive (ClassGroup (𝓞 K))` *is* the interface's `classTorsionRank2` (definitional
unfolding with the same `zmodModule` instance). -/
theorem classTorsionRank2_shape (Kk : Type*) [Field Kk] [NumberField Kk] :
    ClassCount.twoRank (Additive (ClassGroup (NumberField.RingOfIntegers Kk))) =
      (letI : Module (ZMod 2)
          (AddSubgroup.torsionBy
            (Additive (ClassGroup (NumberField.RingOfIntegers Kk))) 2) :=
        AddSubgroup.torsionBy.zmodModule
       Module.finrank (ZMod 2)
        (AddSubgroup.torsionBy
          (Additive (ClassGroup (NumberField.RingOfIntegers Kk))) 2)) := rfl

/-! ## 5. Controls -/

/-- The rank of a one-row matrix `![v]` is `1` when `v ≠ 0`. -/
theorem rank_of_row_fin_one {n : ℕ} (v : Fin n → K) (hv : v ≠ 0) :
    (Matrix.of (fun _ : Fin 1 => v)).rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have hrange : Set.range (Matrix.of (fun _ : Fin 1 => v)).row = {v} := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [hrange, finrank_span_singleton hv]

/-- **Positive control, sharp.**  `V = ZMod 2` with generators `1, 1` and the relation
`1 + 1 = 0`: `dim V = 1 ≤ 2 - rank = 2 - 1 = 1`. -/
example : Module.finrank (ZMod 2) (ZMod 2) ≤
    2 - (Matrix.of (fun _ : Fin 1 => (![1,1] : Fin 2 → ZMod 2))).rank := by
  refine finrank_le_card_sub_rank (K := ZMod 2) (V := ZMod 2) ![1,1] ?_ _ ?_
  · rw [show Set.range (![1,1] : Fin 2 → ZMod 2) = {1} by
      ext x
      fin_cases x <;> simp]
    rw [Submodule.eq_top_iff']
    intro x
    fin_cases x
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span (Set.mem_singleton (1 : ZMod 2))
  · intro i
    fin_cases i
    decide

/-- **Negative control: the relation hypothesis is not vacuous.**  With the same two
generators, the false relation `1 · f 0 = 0` is rejected. -/
example : ¬ (∀ i : Fin 1,
    ∑ j, (![1,0] : Fin 2 → ZMod 2) j • (![1,1] : Fin 2 → ZMod 2) j = 0) := by
  intro h
  have h0 := h 0
  simp [Fin.sum_univ_two] at h0

/-- **Negative control: nullity alone never bounds the dimension.**  Without a
generation hypothesis, `C = (ZMod 2)^2` with a single generator (dimension 2, no
relations) violates the conclusion `2 ≤ 1`. -/
example : ¬ (ClassCount.twoRank (Fin 2 → ZMod 2) ≤
    1 - (0 : Matrix (Fin 0) (Fin 1) (ZMod 2)).rank) := by
  rw [Matrix.rank_zero]
  have h2 : ClassCount.twoRank (Fin 2 → ZMod 2) = 2 := by
    show Module.finrank (ZMod 2) (ClassCount.twoTorsion (Fin 2 → ZMod 2)) = 2
    rw [ClassCount.twoRank_eq_finrank_of_zmod_two, Module.finrank_fintype_fun_eq_card]
    simp
  rw [h2]
  norm_num

end Elkies28.ClassRankMatrix

/-! ### Axiom audit (each must print only `propext`, `Classical.choice`, `Quot.sound`) -/

#print axioms Elkies28.ClassRankMatrix.finrank_le_card_sub_rank
#print axioms Elkies28.ClassRankMatrix.finrank_eq_card_sub_rank_iff
#print axioms Elkies28.ClassRankMatrix.sum_eq_sum_of_notMem_range_eq_zero
#print axioms Elkies28.ClassRankMatrix.sum_restrict_columns_of_empty
#print axioms Elkies28.ClassRankMatrix.span_range_modTwoQuot_eq_top_of_twoSpan
#print axioms Elkies28.ClassRankMatrix.twoRank_le_card_sub_rank
#print axioms Elkies28.ClassRankMatrix.twoRank_le_card_sub_rank_of_twoSpan
#print axioms Elkies28.ClassRankMatrix.twoRank_eq_card_sub_rank_iff
#print axioms Elkies28.ClassRankMatrix.twoRank_le_card_sub_rank_of_int
#print axioms Elkies28.ClassRankMatrix.twoRank_le_card_sub_rank_of_int_twoSpan
#print axioms Elkies28.ClassRankMatrix.twoRank_le_card_sub_of_le_rank
#print axioms Elkies28.ClassRankMatrix.twoRank_le_twenty_of_payload
#print axioms Elkies28.ClassRankMatrix.classRank_le_twenty_of_payload
#print axioms Elkies28.ClassRankMatrix.classTorsionRank2_shape
#print axioms Elkies28.ClassRankMatrix.rank_of_row_fin_one
