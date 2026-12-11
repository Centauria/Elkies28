import K28Audit.AxiomCheck
import K28LiteralRowKernelCriterion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Consequences of a free-coordinate certificate modulo four

This module concerns only the quotient presented by the literal integer rows.
It makes no assumption about a map to the ordinary class group.
-/

namespace Elkies28.K28ModFourConsequence

open Matrix

noncomputable section

section Algebra

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]

/-- The row for `t` selects the coordinate `free t`. -/
private def selector (free : k → n) : Matrix k n ℤ :=
  fun t j => if j = free t then 1 else 0

/-- The integral submodule spanned by the rows of `A`. -/
abbrev rowRelations (A : Matrix m n ℤ) : Submodule ℤ (n → ℤ) :=
  Submodule.span ℤ (Set.range A.row)

private def castVec (S : Type*) [Ring S] : (n → ℤ) →ₗ[ℤ] (n → S) :=
  LinearMap.pi fun j => (Int.castAddHom S).toIntLinearMap.comp (LinearMap.proj j)

omit [Fintype n] [DecidableEq n] in
private lemma castVec_apply (S : Type*) [Ring S] (x : n → ℤ) (j : n) :
    castVec S x j = (x j : S) := rfl

omit [Fintype n] [DecidableEq n] in
private lemma castVec_vecMul (S : Type*) [Ring S] (A : Matrix m n ℤ) (b : m → ℤ) :
    castVec S (b ᵥ* A) = castVec S b ᵥ* A.map (Int.castRingHom S) := by
  funext j
  exact RingHom.map_vecMul (Int.castRingHom S) A b j

omit [Fintype n] [DecidableEq n] in
private lemma castVec_surjective (p : ℕ) :
    Function.Surjective (castVec (ZMod p) : (n → ℤ) →ₗ[ℤ] (n → ZMod p)) := by
  intro x
  exact ⟨fun j => ZMod.cast (x j), funext fun j => ZMod.intCast_zmod_cast (x j)⟩

omit [Fintype n] [DecidableEq n] in
private lemma exists_eq_add_smul_of_castVec_eq (p : ℕ) {x y : n → ℤ}
    (h : castVec (ZMod p) x = castVec (ZMod p) y) :
    ∃ z : n → ℤ, x = y + (p : ℤ) • z := by
  have hd (j : n) : (p : ℤ) ∣ x j - y j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, sub_eq_zero]
    exact congrFun h j
  choose z hz using hd
  refine ⟨z, funext fun j => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  specialize hz j
  omega

/-- The specified free coordinates separate the right kernel modulo two. -/
abbrev Separates (A : Matrix m n ℤ) (free : k → n) : Prop :=
  ∀ v : n → ZMod 2, A.map (Int.castRingHom (ZMod 2)) *ᵥ v = 0 →
    (∀ t, v (free t) = 0) → v = 0

/-- The checked arithmetic input: a row combination giving the doubled
coordinate selectors modulo four. -/
abbrev Checked (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ) : Prop :=
  W.map (Int.castRingHom (ZMod 4)) * A.map (Int.castRingHom (ZMod 4)) =
    (2 : ℕ) • (fun t j => if j = free t then 1 else 0 : Matrix k n (ZMod 4))

omit [Fintype k] in
private lemma selector_mulVec (free : k → n) {S : Type*} [Ring S] (v : n → S) (t : k) :
    ((selector free).map (Int.castRingHom S) *ᵥ v) t = v (free t) := by
  simp [Matrix.mulVec, dotProduct, selector, apply_ite, ite_mul]

private lemma exists_row_add_selector_add_two (A : Matrix m n ℤ)
    (free : k → n) (hsep : Separates A free) (x : n → ℤ) :
    ∃ (b : m → ℤ) (c : k → ℤ) (y : n → ℤ),
      x = (b ᵥ* A) + (c ᵥ* selector free) + (2 : ℤ) • y := by
  classical
  let a := A.map (Int.castRingHom (ZMod 2))
  let e := (selector free).map (Int.castRingHom (ZMod 2))
  let B := Matrix.fromRows a e
  have hB : Function.Injective B.mulVecLin := by
    refine (injective_iff_map_eq_zero B.mulVecLin).mpr fun v hv => hsep v ?_ ?_
    · exact funext fun i => congrFun hv (Sum.inl i)
    · intro t
      have ht : (e *ᵥ v) t = 0 := congrFun hv (Sum.inr t)
      rwa [selector_mulVec] at ht
  have hRank : B.rank = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hB, Module.finrank_fintype_fun_eq_card]
  obtain ⟨bc, hbc⟩ := Matrix.vecMul_surjective_iff_rank_eq_card.mpr hRank (castVec (ZMod 2) x)
  obtain ⟨b, hb⟩ := castVec_surjective 2 (bc ∘ Sum.inl)
  obtain ⟨c, hc⟩ := castVec_surjective 2 (bc ∘ Sum.inr)
  have hh : castVec (ZMod 2) x = castVec (ZMod 2) ((b ᵥ* A) + (c ᵥ* selector free)) := by
    rw [map_add, castVec_vecMul, castVec_vecMul, hb, hc]
    exact hbc.symm.trans (Matrix.vecMul_fromRows a e bc)
  obtain ⟨y, hy⟩ := exists_eq_add_smul_of_castVec_eq 2 hh
  exact ⟨b, c, y, hy⟩

private lemma twice_mem_rows_add_four_of_certificate (A : Matrix m n ℤ)
    (free : k → n) (hsep : Separates A free) (W : Matrix k m ℤ) (hW : Checked A free W)
    (x : n → ℤ) : ∃ r ∈ rowRelations A, ∃ y : n → ℤ, (2 : ℤ) • x = r + (4 : ℤ) • y := by
  obtain ⟨b, c, y, hx⟩ := exists_row_add_selector_add_two A free hsep x
  have hSel : (selector free).map (Int.castRingHom (ZMod 4)) =
      (fun t j => if j = free t then 1 else 0 : Matrix k n (ZMod 4)) := by
    ext t j
    by_cases h : j = free t <;> simp [selector, h]
  have hh : castVec (ZMod 4) ((2 : ℤ) • (c ᵥ* selector free)) =
      castVec (ZMod 4) ((c ᵥ* W) ᵥ* A) := by
    classical
    let E := (selector free).map (Int.castRingHom (ZMod 4))
    have hW' : W.map (Int.castRingHom (ZMod 4)) * A.map (Int.castRingHom (ZMod 4)) = E + E := by
      calc
        _ = _ := hW
        _ = (2 : ℕ) • E := congrArg (fun M : Matrix k n (ZMod 4) => (2 : ℕ) • M) hSel.symm
        _ = E + E := two_nsmul E
    rw [map_smul, castVec_vecMul, castVec_vecMul, castVec_vecMul, Matrix.vecMul_vecMul, hW',
      Matrix.vecMul_add, two_zsmul]
  obtain ⟨z, hz⟩ := exists_eq_add_smul_of_castVec_eq 4 hh
  have hrow (v : m → ℤ) : v ᵥ* A ∈ rowRelations A :=
    (range_vecMulLinear A).le (LinearMap.mem_range_self A.vecMulLinear v)
  refine ⟨(2 : ℤ) • (b ᵥ* A) + ((c ᵥ* W) ᵥ* A),
    (rowRelations A).add_mem ((rowRelations A).smul_mem _ (hrow b)) (hrow (c ᵥ* W)), z + y, ?_⟩
  rw [hx, smul_add, smul_add, hz, smul_smul, show (2 : ℤ) * 2 = 4 by decide, smul_add]
  abel

private lemma twice_eq_four_of_certificate (A : Matrix m n ℤ)
    (free : k → n) (hsep : Separates A free) (W : Matrix k m ℤ) (hW : Checked A free W)
    (g : (n → ℤ) ⧸ rowRelations A) : ∃ y : (n → ℤ) ⧸ rowRelations A, (2 : ℤ) • g = (4 : ℤ) • y := by
  obtain ⟨x, rfl⟩ := (rowRelations A).mkQ_surjective g
  obtain ⟨r, hr, y, hy⟩ := twice_mem_rows_add_four_of_certificate A free hsep W hW x
  refine ⟨(rowRelations A).mkQ y, ?_⟩
  have hz : (rowRelations A).mkQ r = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hr
  calc
    (2 : ℤ) • (rowRelations A).mkQ x = (rowRelations A).mkQ ((2 : ℤ) • x) := (map_smul _ _ _).symm
    _ = (4 : ℤ) • (rowRelations A).mkQ y := by rw [hy, map_add, hz, zero_add, map_smul]

private lemma exists_nonzero_annihilator_of_twice_eq_four (G : Type*) [AddCommGroup G]
    [Module.Finite ℤ G] (h : ∀ x : G, ∃ y : G, (2 : ℤ) • x = (4 : ℤ) • y) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ x : G, d • x = 0 := by
  let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let f := LinearMap.lsmul ℤ G (2 : ℤ)
  let P := LinearMap.range f
  have hin : P ≤ I • P := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := h x
    change (2 : ℤ) • x ∈ I • P
    rw [hy, show (4 : ℤ) = 2 * 2 by decide, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _))
      (show (2 : ℤ) • y ∈ P from ⟨y, rfl⟩)
  obtain ⟨r, hr, hP⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I P (Submodule.fg_range f) hin
  have hr' : (2 : ℤ) ∣ r - 1 := Ideal.mem_span_singleton.mp hr
  have hr0 : r ≠ 0 := by omega
  refine ⟨r * 2, mul_ne_zero hr0 (by decide), fun x => ?_⟩
  rw [mul_smul]
  exact hP _ ⟨x, rfl⟩

private lemma finite_of_nonzero_annihilator (G : Type*) [AddCommGroup G]
    [Module.Finite ℤ G] {d : ℤ} (hd : d ≠ 0) (h : ∀ x : G, d • x = 0) : Finite G :=
  Module.finite_of_fg_torsion G (fun x => ⟨⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩, h x⟩)

omit [Fintype m] in
private lemma cast_right_kernel_eq_bot_of_annihilator {S : Type*}
    [CommRing S] [IsDomain S] [CharZero S] (A : Matrix m n ℤ)
    {d : ℤ} (hd : d ≠ 0) (h : ∀ x : n → ℤ, d • x ∈ rowRelations A) :
    LinearMap.ker (A.map (Int.castRingHom S)).mulVecLin = ⊥ := by
  refine LinearMap.ker_eq_bot.mpr ((injective_iff_map_eq_zero _).mpr fun x hx => ?_)
  let f : (n → ℤ) →ₗ[ℤ] S :=
    (((dotProductBilin S S).flip x).restrictScalars ℤ).comp (castVec S)
  have hf (v : n → ℤ) : f v = (castVec S v) ⬝ᵥ x := rfl
  have hrow : rowRelations A ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun hx i
  funext j
  classical
  have hs : castVec S (Pi.single j (1 : ℤ)) = Pi.single j (1 : S) := by
    funext i
    by_cases hi : i = j <;> simp [castVec_apply, hi]
  have hj : f (d • Pi.single j (1 : ℤ)) = 0 := hrow (h _)
  rw [map_smul, hf, hs, single_dotProduct, one_mul, ← Int.cast_smul_eq_zsmul S, smul_eq_mul] at hj
  exact (mul_eq_zero.mp hj).resolve_left (Int.cast_ne_zero.mpr hd)

/-- In the presented quotient, every double is already a quadruple. -/
theorem twice_eq_four (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ)
    (hsep : Separates A free) (hW : Checked A free W) (g : (n → ℤ) ⧸ rowRelations A) :
    ∃ y : (n → ℤ) ⧸ rowRelations A, (2 : ℤ) • g = (4 : ℤ) • y :=
  twice_eq_four_of_certificate A free hsep W hW g

/-- A checked certificate and separating free coordinates imply finite index
for the literal row span. -/
theorem finite_row_quotient (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ)
    (hsep : Separates A free) (hW : Checked A free W) : Finite ((n → ℤ) ⧸ rowRelations A) := by
  obtain ⟨d, hd, hann⟩ := exists_nonzero_annihilator_of_twice_eq_four ((n → ℤ) ⧸ rowRelations A)
    (twice_eq_four A free W hsep hW)
  exact finite_of_nonzero_annihilator _ hd hann

/-- The right kernel is zero after extension to any characteristic-zero domain. -/
theorem cast_right_kernel_eq_bot {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ)
    (hsep : Separates A free) (hW : Checked A free W) :
    LinearMap.ker (A.map (Int.castRingHom S)).mulVecLin = ⊥ := by
  obtain ⟨d, hd, hann⟩ := exists_nonzero_annihilator_of_twice_eq_four ((n → ℤ) ⧸ rowRelations A)
    (twice_eq_four A free W hsep hW)
  apply cast_right_kernel_eq_bot_of_annihilator A hd
  intro x
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (rowRelations A).mkQ (d • x) = 0
  rw [map_smul, hann]

/-- The literal integer matrix has zero right kernel. -/
theorem integral_right_kernel_eq_bot (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ)
    (hsep : Separates A free) (hW : Checked A free W) : LinearMap.ker A.mulVecLin = ⊥ := by
  have hm : A.map (Int.castRingHom ℤ) = A := by ext; simp
  simpa only [hm] using cast_right_kernel_eq_bot (S := ℤ) A free W hsep hW

/-- The rational matrix has full column rank. -/
theorem rational_rank_eq (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ)
    (hsep : Separates A free) (hW : Checked A free W) :
    (A.map (Int.castRingHom ℚ)).rank = Fintype.card n := by
  have hinj := LinearMap.ker_eq_bot.mp (cast_right_kernel_eq_bot (S := ℚ) A free W hsep hW)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

section RightKernelBasis

variable [DecidableEq k]

omit [Fintype n] [DecidableEq n] in
private lemma free_apply_of_minor (N : Matrix n k (ZMod 2)) (free : k → n)
    (hminor : N.submatrix free id = 1) (z : k → ZMod 2) (t : k) :
    N.mulVecLin z (free t) = z t := by
  change ((N.submatrix free id) *ᵥ z) t = z t
  rw [hminor, Matrix.one_mulVec]

omit [Fintype m] [DecidableEq n] in
/-- An exact mod-two right-kernel basis with an identity minor certifies separation. -/
theorem separates_of_ker_eq_range (A : Matrix m n ℤ) (N : Matrix n k (ZMod 2))
    (free : k → n) (hminor : N.submatrix free id = 1)
    (hker : LinearMap.ker (A.map (Int.castRingHom (ZMod 2))).mulVecLin =
      LinearMap.range N.mulVecLin) : Separates A free := by
  intro v hv hfree
  have hm : v ∈ LinearMap.range N.mulVecLin := hker.le hv
  obtain ⟨z, rfl⟩ := hm
  have hz : z = 0 := by
    funext t
    exact (free_apply_of_minor N free hminor z t).symm.trans (hfree t)
  rw [hz, map_zero]

omit [Fintype m] [DecidableEq n] in
/-- The same mod-two right-kernel certificate computes the rank defect. -/
theorem modTwo_rank_add_eq_of_ker_eq_range (A : Matrix m n ℤ) (N : Matrix n k (ZMod 2))
    (free : k → n) (hminor : N.submatrix free id = 1)
    (hker : LinearMap.ker (A.map (Int.castRingHom (ZMod 2))).mulVecLin =
      LinearMap.range N.mulVecLin) : (A.map (Int.castRingHom (ZMod 2))).rank + Fintype.card k =
      Fintype.card n := by
  have hN : Function.Injective N.mulVecLin := by
    intro z w hzw
    funext t
    calc
      z t = N.mulVecLin z (free t) := (free_apply_of_minor N free hminor z t).symm
      _ = N.mulVecLin w (free t) := congrFun hzw (free t)
      _ = w t := free_apply_of_minor N free hminor w t
  have hA := (A.map (Int.castRingHom (ZMod 2))).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, hker, LinearMap.finrank_range_of_inj hN,
    Module.finrank_fintype_fun_eq_card (ZMod 2) (η := k),
    Module.finrank_fintype_fun_eq_card (ZMod 2) (η := n)] at hA
  exact hA

end RightKernelBasis

section Primary

private lemma double_inj_on_doubles {G : Type*} [AddCommGroup G] [Finite G]
    (h : ∀ x : G, ∃ y : G, (2 : ℤ) • x = (4 : ℤ) • y)
    {x : G} (hx : ∃ y : G, (2 : ℤ) • y = x) (hz : (2 : ℤ) • x = 0) : x = 0 := by
  let P := LinearMap.range (LinearMap.lsmul ℤ G (2 : ℤ))
  have hP (x : G) : (2 : ℤ) • x ∈ P := ⟨x, rfl⟩
  let f : P → P := fun x => ⟨(2 : ℤ) • (x : G), hP x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨y, hy⟩ := h x
    refine ⟨⟨(2 : ℤ) • y, hP y⟩, Subtype.ext ?_⟩
    change (2 : ℤ) • (2 : ℤ) • y = (2 : ℤ) • x
    rw [← mul_smul, show (2 : ℤ) * 2 = 4 by decide, ← hy]
  have he : f ⟨x, hx⟩ = f 0 := by
    apply Subtype.ext
    change (2 : ℤ) • x = (2 : ℤ) • (0 : G)
    simpa only [smul_zero] using hz
  exact congrArg Subtype.val (Finite.injective_iff_surjective.mpr hf he)

private lemma double_eq_zero_of_primary {G : Type*} [AddCommGroup G] [Finite G]
    (h : ∀ x : G, ∃ y : G, (2 : ℤ) • x = (4 : ℤ) • y)
    {x : G} (hx : x ∈ AddCommGroup.primaryComponent G 2) : (2 : ℤ) • x = 0 := by
  obtain ⟨e, he⟩ := AddCommGroup.mem_primaryComponent.mp hx
  have hz : ∀ (e : ℕ) (x : G), (∃ y : G, (2 : ℤ) • y = x) →
      (2 ^ e : ℕ) • x = 0 → x = 0 := by
    intro e
    induction e with
    | zero => intro x _ hxe; simpa only [pow_zero, one_nsmul] using hxe
    | succ e ih =>
      intro x hx hxe
      apply double_inj_on_doubles h hx
      apply ih _ ⟨x, rfl⟩
      rwa [two_zsmul, ← two_nsmul, ← mul_nsmul, ← pow_succ']
  apply hz e _ ⟨x, rfl⟩
  rw [two_zsmul, ← two_nsmul, ← mul_nsmul, Nat.mul_comm 2 (2 ^ e), mul_nsmul, he, smul_zero]

/-- Doubling kills the two-primary component of the finite presented quotient. -/
theorem primary_exp_two (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ)
    (hsep : Separates A free) (hW : Checked A free W)
    (x : AddCommGroup.primaryComponent ((n → ℤ) ⧸ rowRelations A) 2) : (2 : ℕ) • x = 0 := by
  let _ := finite_row_quotient A free W hsep hW
  apply Subtype.ext
  change (2 : ℕ) • (x : (n → ℤ) ⧸ rowRelations A) = 0
  rw [two_nsmul, ← two_zsmul]
  exact double_eq_zero_of_primary (twice_eq_four A free W hsep hW) x.property

private def primaryEquivOfModTwoQuotient {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] (h : ∀ x : G, ∃ y : G, (2 : ℤ) • x = (4 : ℤ) • y)
    (f : G →+ H) (hf : Function.Surjective f)
    (hker : ∀ x : G, f x = 0 ↔ ∃ y : G, (2 : ℤ) • y = x) :
    AddCommGroup.primaryComponent G 2 ≃+ H := by
  let F := f.comp (AddCommGroup.primaryComponent G 2).subtype
  refine AddEquiv.ofBijective F ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    exact Subtype.ext (double_inj_on_doubles h ((hker _).mp hx)
      (double_eq_zero_of_primary h x.property))
  · intro z
    obtain ⟨x, rfl⟩ := hf z
    obtain ⟨y, hy⟩ := h x
    have hp : (2 : ℤ) • (x - (2 : ℤ) • y) = 0 := by
      rw [smul_sub, ← mul_smul, show (2 : ℤ) * 2 = 4 by decide, ← hy, sub_self]
    refine ⟨⟨x - (2 : ℤ) • y, AddCommGroup.mem_primaryComponent.mpr ⟨1, ?_⟩⟩, ?_⟩
    · simpa only [pow_one, two_nsmul, two_zsmul] using hp
    · change f (x - (2 : ℤ) • y) = f x
      rw [map_sub, (hker _).mpr ⟨y, rfl⟩, sub_zero]

abbrev modTwoRows (A : Matrix m n ℤ) : Submodule (ZMod 2) (n → ZMod 2) :=
  LinearMap.range (A.map (Int.castRingHom (ZMod 2))).vecMulLinear

abbrev ModTwoQuotient (A : Matrix m n ℤ) := (n → ZMod 2) ⧸ modTwoRows A

def reduceQuotient (A : Matrix m n ℤ) : ((n → ℤ) ⧸ rowRelations A) →ₗ[ℤ] ModTwoQuotient A :=
  (rowRelations A).liftQ (((modTwoRows A).mkQ.restrictScalars ℤ).comp (castVec (ZMod 2))) (by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (modTwoRows A).mkQ (castVec (ZMod 2) (A.row i)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (range_vecMulLinear (A.map (Int.castRingHom (ZMod 2)))).ge
      (Submodule.subset_span ⟨i, rfl⟩))

omit [Fintype n] [DecidableEq n] in
private lemma reduceQuotient_apply_mkQ (A : Matrix m n ℤ) (x : n → ℤ) :
    reduceQuotient A ((rowRelations A).mkQ x) = (modTwoRows A).mkQ (castVec (ZMod 2) x) := rfl

omit [Fintype n] [DecidableEq n] in
lemma reduceQuotient_surjective (A : Matrix m n ℤ) :
    Function.Surjective (reduceQuotient A) := by
  intro z
  obtain ⟨v, rfl⟩ := (modTwoRows A).mkQ_surjective z
  obtain ⟨x, hx⟩ := castVec_surjective 2 v
  exact ⟨(rowRelations A).mkQ x, by rw [reduceQuotient_apply_mkQ, hx]⟩

omit [Fintype n] [DecidableEq n] in
private lemma reduceQuotient_eq_zero_iff (A : Matrix m n ℤ) (x : (n → ℤ) ⧸ rowRelations A) :
    reduceQuotient A x = 0 ↔ ∃ y : (n → ℤ) ⧸ rowRelations A, (2 : ℤ) • y = x := by
  classical
  constructor
  · obtain ⟨v, rfl⟩ := (rowRelations A).mkQ_surjective x
    rw [reduceQuotient_apply_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rintro ⟨b₂, hb₂⟩
    obtain ⟨b, hb⟩ := castVec_surjective 2 b₂
    have he : castVec (ZMod 2) v = castVec (ZMod 2) (b ᵥ* A) := by
      rw [castVec_vecMul, hb]
      exact hb₂.symm
    obtain ⟨y, hy⟩ := exists_eq_add_smul_of_castVec_eq 2 he
    change v = (b ᵥ* A) + (2 : ℤ) • y at hy
    have hr : (rowRelations A).mkQ (b ᵥ* A) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      ((range_vecMulLinear A).le (LinearMap.mem_range_self A.vecMulLinear b))
    exact ⟨(rowRelations A).mkQ y, by rw [hy, map_add, hr, zero_add, map_smul]⟩
  · rintro ⟨y, rfl⟩
    rw [map_smul, ← Int.cast_smul_eq_zsmul (ZMod 2)]
    have hz : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [hz, zero_smul]

/-- Exact two-primary structure, given the mod-two rank as well as the two
certificate inputs. The dimension is its mod-two column-rank defect. -/
noncomputable def primaryEquivPi (A : Matrix m n ℤ) (free : k → n) (W : Matrix k m ℤ)
    (hsep : Separates A free) (hW : Checked A free W) (d : ℕ)
    (hrank : (A.map (Int.castRingHom (ZMod 2))).rank + d = Fintype.card n) :
    AddCommGroup.primaryComponent ((n → ℤ) ⧸ rowRelations A) 2 ≃+ (Fin d → ZMod 2) := by
  letI := finite_row_quotient A free W hsep hW
  let e := primaryEquivOfModTwoQuotient (twice_eq_four A free W hsep hW)
    (reduceQuotient A).toAddMonoidHom (reduceQuotient_surjective A) (reduceQuotient_eq_zero_iff A)
  have hp : Module.finrank (ZMod 2) (ModTwoQuotient A) +
      Module.finrank (ZMod 2) (modTwoRows A) = Module.finrank (ZMod 2) (n → ZMod 2) :=
    (modTwoRows A).finrank_quotient_add_finrank
  have hr : Module.finrank (ZMod 2) (modTwoRows A) = (A.map (Int.castRingHom (ZMod 2))).rank := by
    unfold modTwoRows
    rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
  rw [hr, Module.finrank_fintype_fun_eq_card] at hp
  have hdim : Module.finrank (ZMod 2) (ModTwoQuotient A) =
      Module.finrank (ZMod 2) (Fin d → ZMod 2) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  exact e.trans (LinearEquiv.ofFinrankEq _ _ hdim).toAddEquiv

end Primary

#print sig modTwoRows
#print sig ModTwoQuotient
#print sig reduceQuotient
#print sig reduceQuotient_surjective
#print axioms modTwoRows
#print axioms ModTwoQuotient
#print axioms reduceQuotient
#print axioms reduceQuotient_surjective
assert_axioms_only modTwoRows ModTwoQuotient reduceQuotient reduceQuotient_surjective

end Algebra

open K28IntegralKernelObstruction

/-- The quotient of the 92,638 coordinates by the literal retained rows. -/
abbrev Presented := OrdinaryCoordinates ⧸ fullMatrixRelations

/-- The literal 149,155-row lattice has finite index in its integral ambient space. -/
theorem fullMatrixRelations_finite (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free) (hW : Checked FullData.A free W) : Finite Presented :=
  finite_row_quotient FullData.A free W hsep hW

/-- The literal integer matrix has trivial integral right kernel. -/
theorem fullMatrix_right_kernel_eq_bot (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free) (hW : Checked FullData.A free W) :
    LinearMap.ker FullData.A.mulVecLin = ⊥ :=
  integral_right_kernel_eq_bot FullData.A free W hsep hW

/-- The literal retained matrix has full rational column rank. -/
theorem fullMatrix_rational_rank (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free) (hW : Checked FullData.A free W) :
    (FullData.A.map (Int.castRingHom ℚ)).rank = 92638 := by
  simpa only [Fintype.card_fin] using rational_rank_eq FullData.A free W hsep hW

/-- The two-primary component of the literal presentation has exponent dividing two. -/
theorem fullMatrix_twoPrimary_exp_two (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free) (hW : Checked FullData.A free W)
    (x : AddCommGroup.primaryComponent Presented 2) : (2 : ℕ) • x = 0 :=
  primary_exp_two FullData.A free W hsep hW x

/-- The literal presentation's two-primary component is elementary of rank
twenty when the mod-two rank is exactly 92,618. -/
noncomputable def fullMatrix_twoPrimary_equiv (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free) (hW : Checked FullData.A free W)
    (hrank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618) :
    AddCommGroup.primaryComponent Presented 2 ≃+ (Fin 20 → ZMod 2) :=
  primaryEquivPi FullData.A free W hsep hW 20 (by rw [hrank, Fintype.card_fin])

/-- Same exact structure using the existing mod-two right-kernel and free-minor
form of the rank certificate. This interface does not import the arithmetic
that supplies those proofs. -/
noncomputable def fullMatrix_twoPrimary_equiv_of_ker_eq_range
    (free : Fin 20 → Fin 92638) (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free) (hW : Checked FullData.A free W)
    (N : Matrix (Fin 92638) (Fin 20) (ZMod 2)) (free' : Fin 20 → Fin 92638)
    (hminor : N.submatrix free' id = 1)
    (hker : LinearMap.ker (FullData.A.map (Int.castRingHom (ZMod 2))).mulVecLin =
      LinearMap.range N.mulVecLin) : AddCommGroup.primaryComponent Presented 2 ≃+ (Fin 20 → ZMod 2) :=
  primaryEquivPi FullData.A free W hsep hW 20 (by
    have he := modTwo_rank_add_eq_of_ker_eq_range FullData.A N free' hminor hker
    simpa only [Fintype.card_fin] using he)

/-- In this case the two-primary part has order exactly `2^20`. -/
theorem fullMatrix_twoPrimary_card (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free) (hW : Checked FullData.A free W)
    (hrank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618) :
    Nat.card (AddCommGroup.primaryComponent Presented 2) = 2 ^ 20 := by
  rw [Nat.card_congr (fullMatrix_twoPrimary_equiv free W hsep hW hrank).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

assert_axioms_only fullMatrixRelations_finite fullMatrix_right_kernel_eq_bot fullMatrix_rational_rank
  fullMatrix_twoPrimary_exp_two fullMatrix_twoPrimary_equiv fullMatrix_twoPrimary_equiv_of_ker_eq_range
  fullMatrix_twoPrimary_card

end

end Elkies28.K28ModFourConsequence
