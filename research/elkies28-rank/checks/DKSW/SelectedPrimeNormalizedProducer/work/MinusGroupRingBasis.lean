import New.Congruences.FirstOrder.RitterWeissLayerFitting

/-! The explicit minus-group-ring basis and base-change map, extracted
byte-for-byte (apart from this header) from the pinned source
`PadicNormIndexH5.lean`, lines 175–352.  That full module has no cached olean;
this dependency contains only the declarations needed by the new integral
lift theorem. -/

noncomputable section
open Finset Module NumberField Polynomial Subgroup QuotientGroup IsDiscreteValuationRing
open New.OddPart.RitterWeiss.Tate ERH.DKRibet
open scoped Classical NumberField TensorProduct MonoidAlgebra
namespace New.BrumerStark
/-- **Explicit `O`-basis of `minusGroupRing O G c` over ANY commutative ring `O` (including `ℤ_[2]`!):**
for ANY finite abelian group `G` and `c : G` with `c * c = 1` and `c ≠ 1`, choosing a section
`s : (G ⧸ Subgroup.zpowers c) → G` gives an `O`-basis `{mk (single (s q) 1)}` of `minusGroupRing O G c`! -/
def minusGroupRingBasis (O G : Type*) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    Module.Basis (G ⧸ Subgroup.zpowers c) O (minusGroupRing O G c) := by
  classical
  let C : Subgroup G := Subgroup.zpowers c
  let s : G ⧸ C → G := Quotient.out
  have hs_mk (q : G ⧸ C) : QuotientGroup.mk (s := C) (s q) = q := Quotient.out_eq q
  have hC_elem : ∀ x ∈ C, x = 1 ∨ x = c := by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [show k + k = 2 * k by ring, zpow_mul, zpow_ofNat, sq, hc2, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, sq, hc2, one_zpow, one_mul, zpow_one]
  -- Explicit `O`-linear equivalence `minusGroupRing O G c ≃ₗ[O] (G ⧸ C →₀ O)`:
  -- send `single (s q) 1 ↦ single q 1`, `single (c * s q) 1 ↦ single q (-1)`.
  let toFun0 : MonoidAlgebra O G →ₗ[O] (G ⧸ C →₀ O) :=
    { toFun := fun x ↦ x.coeff.sum fun g r ↦
        Finsupp.single (QuotientGroup.mk (s := C) g)
          ((if g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) * r)
      map_add' := fun x y ↦ by
        have h : (x + y).coeff = x.coeff + y.coeff := rfl
        rw [h]
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply]
        have h : (a • x).coeff = a • x.coeff := rfl
        rw [h, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
        refine Finsupp.sum_congr fun g _ ↦ ?_
        rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have hsingle (g : G) (r : O) :
      toFun0 (MonoidAlgebra.single g r) =
        Finsupp.single (QuotientGroup.mk (s := C) g) ((if g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) * r) := by
    dsimp only [toFun0, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hmul_c (g : G) :
      QuotientGroup.mk (s := C) (c * g) = QuotientGroup.mk (s := C) g ∧
      (if c * g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) =
        -(if g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) := by
    have hq : QuotientGroup.mk (s := C) (c * g) = QuotientGroup.mk (s := C) g := by
      rw [QuotientGroup.eq]
      have h1 : (c * g)⁻¹ * g = c := by
        rw [mul_inv_rev, mul_comm g⁻¹ c⁻¹, mul_assoc, inv_mul_cancel, mul_one]
        exact inv_eq_of_mul_eq_one_right hc2
      rw [h1]; exact Subgroup.mem_zpowers c
    refine ⟨hq, ?_⟩
    have hmem : (s (QuotientGroup.mk (s := C) g))⁻¹ * g ∈ C := by
      rw [← QuotientGroup.eq, hs_mk]
    rcases hC_elem _ hmem with h1 | h2
    · have hg : g = s (QuotientGroup.mk (s := C) g) := (inv_mul_eq_one.1 h1).symm
      have hcg : c * g ≠ s (QuotientGroup.mk (s := C) g) := fun h ↦ hc1 (by
        have h' : c * g = 1 * g := by rw [one_mul]; exact h.trans hg.symm
        exact mul_right_cancel h')
      rw [ite_eq_right hcg, ite_eq_left hg]
    · have hg_eq : g = s (QuotientGroup.mk (s := C) g) * c := by
        calc g = s (QuotientGroup.mk (s := C) g) * ((s (QuotientGroup.mk (s := C) g))⁻¹ * g) := by
              rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = s (QuotientGroup.mk (s := C) g) * c := by rw [h2]
      have hcg : c * g = s (QuotientGroup.mk (s := C) g) := by
        calc c * g = c * (s (QuotientGroup.mk (s := C) g) * c) := congrArg (c * ·) hg_eq
          _ = (c * c) * s (QuotientGroup.mk (s := C) g) := by
              rw [mul_comm (s _) c, ← mul_assoc]
          _ = s (QuotientGroup.mk (s := C) g) := by rw [hc2, one_mul]
      have hg_ne : g ≠ s (QuotientGroup.mk (s := C) g) := fun h ↦ hc1 (by
        have h' : s (QuotientGroup.mk (s := C) g) * c = s (QuotientGroup.mk (s := C) g) * 1 :=
          hg_eq.symm.trans (h.trans (mul_one _).symm)
        exact mul_left_cancel h')
      rw [ite_eq_left hcg, ite_eq_right hg_ne, neg_neg]
  let I : Submodule O (MonoidAlgebra O G) := (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}).restrictScalars O
  have hker_le : I ≤ LinearMap.ker toFun0 := by
    intro y hy
    rw [LinearMap.mem_ker]
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.1 hy
    clear hy
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | single g r =>
      have hmul : (MonoidAlgebra.single c (1 : O) + 1) * MonoidAlgebra.single g r =
          MonoidAlgebra.single (c * g) r + MonoidAlgebra.single g r := by
        rw [add_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul]
      rw [hmul, map_add, hsingle, hsingle, (hmul_c g).1, (hmul_c g).2, neg_mul,
        ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero]
  let fwd : minusGroupRing O G c →ₗ[O] (G ⧸ C →₀ O) := Submodule.liftQ I toFun0 hker_le
  let inv : (G ⧸ C →₀ O) →ₗ[O] minusGroupRing O G c :=
    Finsupp.lsum O fun q : G ⧸ C ↦
      (Submodule.mkQ I ∘ₗ MonoidAlgebra.lsingle (s q))
  have hinv_single (q : G ⧸ C) (r : O) :
      inv (Finsupp.single q r) = Ideal.Quotient.mk _ (MonoidAlgebra.single (s q) r) := by
    change Finsupp.lsum O _ (Finsupp.single q r) = _
    rw [Finsupp.lsum_single]
    rfl
  have hleft : ∀ x : minusGroupRing O G c, inv (fwd x) = x := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change inv (fwd (Submodule.Quotient.mk (a + b))) = Submodule.Quotient.mk (a + b)
        rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
      | single g r =>
        change inv (toFun0 (MonoidAlgebra.single g r)) = Ideal.Quotient.mk _ (MonoidAlgebra.single g r)
        rw [hsingle, hinv_single]
        have hmem : (s (QuotientGroup.mk (s := C) g))⁻¹ * g ∈ C := by
          rw [← QuotientGroup.eq, hs_mk]
        rcases hC_elem _ hmem with h1 | h2
        · have hg : g = s (QuotientGroup.mk (s := C) g) := (inv_mul_eq_one.1 h1).symm
          rw [ite_eq_left hg, one_mul]
          exact congrArg (Ideal.Quotient.mk _ ∘ (MonoidAlgebra.single · r)) hg.symm
        · have hg_eq : g = s (QuotientGroup.mk (s := C) g) * c := by
            calc g = s (QuotientGroup.mk (s := C) g) * ((s (QuotientGroup.mk (s := C) g))⁻¹ * g) := by
                  rw [← mul_assoc, mul_inv_cancel, one_mul]
              _ = s (QuotientGroup.mk (s := C) g) * c := by rw [h2]
          have hg_ne : g ≠ s (QuotientGroup.mk (s := C) g) := fun h ↦ hc1 (by
            have h' : s (QuotientGroup.mk (s := C) g) * c = s (QuotientGroup.mk (s := C) g) * 1 :=
              hg_eq.symm.trans (h.trans (mul_one _).symm)
            exact mul_left_cancel h')
          rw [ite_eq_right hg_ne, neg_one_mul]
          rw [Ideal.Quotient.eq]
          have hcg_eq : c * s (QuotientGroup.mk (s := C) g) = g := by
            rw [mul_comm, ← hg_eq]
          have hdiff : MonoidAlgebra.single (s (QuotientGroup.mk (s := C) g)) (-r) -
              MonoidAlgebra.single g r =
              -(MonoidAlgebra.single c (1 : O) + 1) * MonoidAlgebra.single (s (QuotientGroup.mk (s := C) g)) r := by
            rw [neg_mul, add_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, hcg_eq,
              neg_add, MonoidAlgebra.single_neg, sub_eq_add_neg, add_comm]
          rw [hdiff]
          exact Ideal.mul_mem_right _ _ (Submodule.neg_mem _ (Ideal.subset_span (Set.mem_singleton _)))
  have hright : ∀ f : G ⧸ C →₀ O, fwd (inv f) = f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single q r =>
      rw [hinv_single]
      change toFun0 (MonoidAlgebra.single (s q) r) = Finsupp.single q r
      rw [hsingle, hs_mk, ite_eq_left rfl, one_mul]
  exact Module.Basis.ofRepr (LinearEquiv.ofLinearMap fwd inv (LinearMap.ext hright) (LinearMap.ext hleft))

lemma minusGroupRingBasis_apply (O G : Type*) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (q : G ⧸ Subgroup.zpowers c) :
    minusGroupRingBasis O G hc2 hc1 q =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
        (MonoidAlgebra.single (Quotient.out q) (1 : O)) := by
  change (minusGroupRingBasis O G hc2 hc1).repr.symm (Finsupp.single q 1) = _
  change (Finsupp.lsum O fun q' : G ⧸ Subgroup.zpowers c ↦
      (Submodule.restrictScalars O (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})).mkQ ∘ₗ
        MonoidAlgebra.lsingle (Quotient.out q')) (Finsupp.single q 1) = _
  rw [Finsupp.lsum_single]
  rfl

lemma minusGroupRing_moduleFree (O G : Type*) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    Module.Free O (minusGroupRing O G c) :=
  Module.Free.of_basis (minusGroupRingBasis O G hc2 hc1)

lemma minusGroupRing_moduleFinite (O G : Type*) [CommRing O] [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    Module.Finite O (minusGroupRing O G c) :=
  Module.Finite.of_basis (minusGroupRingBasis O G hc2 hc1)

/-- Canonical base-change map `minusGroupRing R₁ G c →+* minusGroupRing R₂ G c` along `f : R₁ →+* R₂`. -/
def minusGroupRingMap {R₁ R₂ G : Type*} [CommRing R₁] [CommRing R₂] [CommGroup G]
    (f : R₁ →+* R₂) (c : G) :
    minusGroupRing R₁ G c →+* minusGroupRing R₂ G c :=
  Ideal.Quotient.lift (Ideal.span {MonoidAlgebra.single c (1 : R₁) + 1})
    ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : R₂) + 1})).comp
      (MonoidAlgebra.mapRingHom G f)) <| by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    have h1 : MonoidAlgebra.mapRingHom G f (MonoidAlgebra.single c (1 : R₁)) =
        MonoidAlgebra.single c (1 : R₂) := by simp
    rw [RingHom.comp_apply, map_mul, map_add, map_one, h1, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), zero_mul]


end New.BrumerStark
