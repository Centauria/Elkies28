import New.Congruences.BrumerStark.SelmerRemovedPlaces
import New.Congruences.FirstOrder.RitterWeissMovePlaceEquality

/-!
# Euler-factor deletion on the Selmer removed-place sequence

This file computes the full Fitting ideal of the cyclic permutation module and
uses it in the short exact sequence for removal of one Galois orbit of places.
Unlike the covariant restriction comparison, no injectivity of a map between
Ritter--Weiss modules is needed: the short exact sequence is on the actual
Selmer modules.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open scoped MonoidAlgebra

/-- The zeroth Fitting ideal of the permutation module on cosets of a cyclic
subgroup. This packages the existing generator and exact-annihilator proofs
as an actual ideal identity, rather than only a one-way annihilation bound. -/
theorem fitt_permutationModule_eq_span_sub_one
    {G : Type} [CommGroup G] [Fintype G] (H : Subgroup G) (σ : G)
    (hH : H = Subgroup.zpowers σ)
    [Module.Finite ℤ[G] (Representation.ofMulAction ℤ G (G ⧸ H)).asModule] :
    New.Selmer.fitt ℤ[G] (Representation.ofMulAction ℤ G (G ⧸ H)).asModule =
      Ideal.span {MonoidAlgebra.of ℤ G σ - 1} := by
  classical
  let K₀ := (Representation.ofMulAction ℤ G (G ⧸ H)).asModule
  let x : K₀ := permBase H
  have hgen : Submodule.span ℤ[G] (Set.range fun _ : Unit ↦ x) = ⊤ := by
    rw [Set.range_const, eq_top_iff]
    intro y _
    obtain ⟨r, hr⟩ := permutation_generated H y
    rw [Submodule.mem_span_singleton]
    exact ⟨r, hr.symm⟩
  have hrel : New.Selmer.relations ℤ[G] (fun _ : Unit ↦ x) =
      Submodule.span ℤ[G] (Set.range fun _ : Unit ↦
        (fun _ : Unit ↦ MonoidAlgebra.of ℤ G σ - 1)) := by
    ext v
    rw [New.Selmer.mem_relations, Set.range_const, Submodule.mem_span_singleton,
      Fintype.sum_unique, permBase_smul_eq_zero_iff_of_zpowers H σ hH]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, funext fun _ ↦ ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, hr, mul_comm]
    · rintro ⟨r, rfl⟩
      exact ⟨r, by rw [Pi.smul_apply, smul_eq_mul, mul_comm]⟩
  have h := New.Selmer.fitt_eq_span_det (fun _ : Unit ↦ x) hgen
    (Matrix.of fun _ _ : Unit ↦ MonoidAlgebra.of ℤ G σ - 1) hrel
  rw [h]
  exact congrArg (fun z : ℤ[G] ↦ Ideal.span {z})
    (Matrix.det_eq_elem_of_subsingleton _ ())

end New.OddPart.RitterWeiss.Tate

namespace DKSW.SelmerDeletion

open scoped MonoidAlgebra

/-- Delete a cyclic permutation-orbit kernel from a short exact sequence. The
quotient presentation is a presentation of the module itself, not a new
Fitting-membership assumption. -/
theorem exists_mem_fitt_quotient_of_mem_fitt_of_exact
    {G : Type} [CommGroup G] [Fintype G]
    {K M N : Type*} [AddCommGroup K] [Module ℤ[G] K]
    [AddCommGroup M] [Module ℤ[G] M] [AddCommGroup N] [Module ℤ[G] N]
    [Module.Finite ℤ[G] K] [Module.Finite ℤ[G] M] [Module.Finite ℤ[G] N]
    (H : Subgroup G) (σ : G) (hH : H = Subgroup.zpowers σ)
    (e : (Representation.ofMulAction ℤ G (G ⧸ H)).asModule ≃ₗ[ℤ[G]] K)
    (f : K →ₗ[ℤ[G]] M) (g : M →ₗ[ℤ[G]] N)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g)
    {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → N)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j))
    {θ : ℤ[G]} (hθ : θ ∈ New.Selmer.fitt ℤ[G] M) :
    ∃ δ : ℤ[G], δ ∈ New.Selmer.fitt ℤ[G] N ∧ δ * (MonoidAlgebra.of ℤ G σ - 1) = θ := by
  let K₀ := (Representation.ofMulAction ℤ G (G ⧸ H)).asModule
  letI : Module.Finite ℤ[G] K₀ := Module.Finite.equiv e.symm
  let i : K₀ →ₗ[ℤ[G]] M := f.comp e.toLinearMap
  have hi : Function.Injective i := hf.comp e.injective
  have hig : Function.Exact i g := by
    intro x
    rw [hfg]
    exact e.surjective.exists
  have hmul := New.Selmer.fitt_eq_mul_of_exact_of_square i g hi hg hig φ hφ A hA
  have hk : New.Selmer.fitt ℤ[G] K = Ideal.span {MonoidAlgebra.of ℤ G σ - 1} := by
    rw [← New.Selmer.fitt_eq_of_linearEquiv e]
    exact New.OddPart.RitterWeiss.Tate.fitt_permutationModule_eq_span_sub_one H σ hH
  have hN : New.Selmer.fitt ℤ[G] N = Ideal.span {A.det} :=
    New.Selmer.fitt_eq_span_det φ hφ A hA
  have hmulN : New.Selmer.fitt ℤ[G] M =
      New.Selmer.fitt ℤ[G] N * Ideal.span {MonoidAlgebra.of ℤ G σ - 1} := by
    rw [hmul, New.Selmer.fitt_eq_of_linearEquiv e, hk, ← hN, mul_comm]
  rw [hmulN] at hθ
  exact Ideal.mem_mul_span_singleton.mp hθ

/-- The Fitting ideal itself is multiplied by the cyclic-place Euler factor.
The member-deletion theorem is the direct specialization of this identity. -/
theorem fitt_quotient_eq_mul_sub_one_of_exact
    {G : Type} [CommGroup G] [Fintype G]
    {K M N : Type*} [AddCommGroup K] [Module ℤ[G] K]
    [AddCommGroup M] [Module ℤ[G] M] [AddCommGroup N] [Module ℤ[G] N]
    [Module.Finite ℤ[G] K] [Module.Finite ℤ[G] M] [Module.Finite ℤ[G] N]
    (H : Subgroup G) (σ : G) (hH : H = Subgroup.zpowers σ)
    (e : (Representation.ofMulAction ℤ G (G ⧸ H)).asModule ≃ₗ[ℤ[G]] K)
    (f : K →ₗ[ℤ[G]] M) (g : M →ₗ[ℤ[G]] N)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g)
    {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → N)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j)) :
    New.Selmer.fitt ℤ[G] M =
      New.Selmer.fitt ℤ[G] N * Ideal.span {MonoidAlgebra.of ℤ G σ - 1} := by
  let K₀ := (Representation.ofMulAction ℤ G (G ⧸ H)).asModule
  letI : Module.Finite ℤ[G] K₀ := Module.Finite.equiv e.symm
  let i : K₀ →ₗ[ℤ[G]] M := f.comp e.toLinearMap
  have hi : Function.Injective i := hf.comp e.injective
  have hig : Function.Exact i g := by
    intro x
    rw [hfg]
    exact e.surjective.exists
  have hmul := New.Selmer.fitt_eq_mul_of_exact_of_square i g hi hg hig φ hφ A hA
  have hk : New.Selmer.fitt ℤ[G] K = Ideal.span {MonoidAlgebra.of ℤ G σ - 1} := by
    rw [← New.Selmer.fitt_eq_of_linearEquiv e]
    exact New.OddPart.RitterWeiss.Tate.fitt_permutationModule_eq_span_sub_one H σ hH
  have hN : New.Selmer.fitt ℤ[G] N = Ideal.span {A.det} :=
    New.Selmer.fitt_eq_span_det φ hφ A hA
  rw [hmul, New.Selmer.fitt_eq_of_linearEquiv e, hk, ← hN, mul_comm]

#print axioms New.OddPart.RitterWeiss.Tate.fitt_permutationModule_eq_span_sub_one
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_quotient_of_mem_fitt_of_exact

end DKSW.SelmerDeletion


namespace DKSW.SelmerDeletion

open scoped MonoidAlgebra
open CategoryTheory IsDedekindDomain NumberField New.BrumerStark

/-- The contragredient integral representation on functions on a `G`-set. -/
noncomputable def functionRep (G ι : Type*) [Group G] [MulAction G ι] :
    Representation ℤ G (ι → ℤ) where
  toFun g :=
    { toFun := fun a w ↦ a (g⁻¹ • w)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext a w; simp
  map_mul' := by intro g h; ext a w; simp [mul_smul]

@[simp] theorem functionRep_apply {G ι : Type*} [Group G] [MulAction G ι]
    (g : G) (a : ι → ℤ) (w : ι) : functionRep G ι g a w = a (g⁻¹ • w) := rfl

/-- The natural action on finite primes, packaged from the existing
`primeAct` lemmas. -/
noncomputable instance primePlaceMulAction
    {H G : Type} [Field H] [NumberField H] [Group G] [MulSemiringAction G H] :
    MulAction G (HeightOneSpectrum (𝓞 H)) where
  smul g w := primeAct g w
  one_smul := primeAct_one
  mul_smul := primeAct_mul

/-- The restriction of `primeAct` to the removed-place subtype. -/
noncomputable instance removedPlaceMulAction
    {H G : Type} [Field H] [NumberField H] [Group G] [MulSemiringAction G H]
    (S₀ S T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] : MulAction G ↥(S \ (S₀ ∪ T)) where
  smul g w := ⟨primeAct g w.1, by
    have hw := w.2
    refine ⟨StablePrimes.mem g w.1 hw.1, ?_⟩
    intro hu
    rcases hu with h₀ | hT
    · have hx := StablePrimes.mem g⁻¹ (primeAct g w.1) h₀
      rw [primeAct_inv_apply] at hx
      exact hw.2 (Or.inl hx)
    · have hx := StablePrimes.mem g⁻¹ (primeAct g w.1) hT
      rw [primeAct_inv_apply] at hx
      exact hw.2 (Or.inr hx)⟩
  one_smul w := Subtype.ext (primeAct_one w.1)
  mul_smul g h w := Subtype.ext (primeAct_mul g h w.1)

/-- The Selmer module with its existing contragredient action. -/
noncomputable abbrev selRep {H G : Type} [Field H] [NumberField H] [Group G]
    [MulSemiringAction G H] (S T : Set (HeightOneSpectrum (𝓞 H)))
    [StablePrimes G S] [StablePrimes G T] : Representation ℤ G (New.BrumerStark.Sel H S T) :=
  Representation.ofDistribMulAction ℤ G _

/-- The removed-place injection as a group-ring linear map. -/
noncomputable def removedPlaceLinear
    {H G : Type} [Field H] [NumberField H] [Group G] [MulSemiringAction G H]
    (S₀ S T : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] :
    (functionRep G ↥(S \ (S₀ ∪ T))).asModule →ₗ[ℤ[G]]
      (selRep (H := H) (G := G) S T).asModule := by
  let q : (functionRep G ↥(S \ (S₀ ∪ T))).IntertwiningMap
      (selRep (H := H) (G := G) S T) :=
    { toLinearMap := (New.BrumerStark.Sel.removedPlaceMap H S₀ S T).toIntLinearMap
      isIntertwining' := by
        intro g
        ext a
        exact (New.BrumerStark.Sel.smul_removedPlaceMap H g a).symm }
  exact (Representation.IntertwiningMap.equivLinearMapAsModule
    (functionRep G ↥(S \ (S₀ ∪ T))) (selRep (H := H) (G := G) S T)) q

/-- Shrinking the depletion set as a group-ring linear map. -/
noncomputable def shrinkLinear
    {H G : Type} [Field H] [NumberField H] [Group G] [MulSemiringAction G H]
    {S₀ S T : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] (h : S₀ ⊆ S) :
    (selRep (H := H) (G := G) S T).asModule →ₗ[ℤ[G]]
      (selRep (H := H) (G := G) S₀ T).asModule := by
  let q : (selRep (H := H) (G := G) S T).IntertwiningMap
      (selRep (H := H) (G := G) S₀ T) :=
    { toLinearMap := (New.BrumerStark.Sel.shrink h T).toIntLinearMap
      isIntertwining' := by
        intro g
        ext a
        exact New.BrumerStark.Sel.shrink_smul_of_subset H h g a }
  exact (Representation.IntertwiningMap.equivLinearMapAsModule
    (selRep (H := H) (G := G) S T) (selRep (H := H) (G := G) S₀ T)) q

end DKSW.SelmerDeletion


namespace DKSW.SelmerDeletion

open scoped MonoidAlgebra
open CategoryTheory IsDedekindDomain NumberField New.BrumerStark

open Classical in
@[simp] theorem functionRep_single {G ι : Type*} [Group G] [MulAction G ι]
    (g : G) (x : ι) (n : ℤ) :
    functionRep G ι g (Pi.single x n) = Pi.single (g • x) n := by
  funext w
  by_cases hw : w = g • x
  · subst w
    simp [functionRep_apply]
  · have hne : g⁻¹ • w ≠ x := by
      intro h
      apply hw
      rw [← h]
      simp
    simp [functionRep_apply, hw, hne]

/-- The permutation representation on cosets is equivalent to the
contragredient function representation on any transitive `G`-set. -/
noncomputable def cosetFunctionRepEquiv {G ι : Type} [Group G] [Fintype G]
    [MulAction G ι] [Fintype ι] (v : ι)
    (hv : ∀ w : ι, ∃ g : G, g • v = w) :
    (Representation.ofMulAction ℤ G (G ⧸ MulAction.stabilizer G v)).Equiv
      (functionRep G ι) := by
  classical
  have hsurj : Function.Surjective (MulAction.ofQuotientStabilizer G v) := by
    intro w
    obtain ⟨g, hg⟩ := hv w
    exact ⟨QuotientGroup.mk g, hg⟩
  let e : (G ⧸ MulAction.stabilizer G v) ≃ ι :=
    Equiv.ofBijective (MulAction.ofQuotientStabilizer G v)
      ⟨(MulAction.injective_ofQuotientStabilizer (G := G) v), hsurj⟩
  have he (g : G) (q : G ⧸ MulAction.stabilizer G v) : e (g • q) = g • e q :=
    MulAction.ofQuotientStabilizer_smul (G := G) v g q
  let le : ℤ[G ⧸ MulAction.stabilizer G v] ≃ₗ[ℤ] (ι → ℤ) :=
    ((MonoidAlgebra.mapDomainLinearEquiv ℤ ℤ e).trans
      (MonoidAlgebra.coeffLinearEquiv ℤ)).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ ι)
  have hle (q : G ⧸ MulAction.stabilizer G v) (n : ℤ) :
      le (MonoidAlgebra.single q n) = Pi.single (e q) n := by
    simp [le]
  refine Representation.Equiv.mk le (fun g ↦ ?_)
  apply LinearMap.ext
  intro z
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q n =>
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.ofMulAction_single]
      change le (MonoidAlgebra.single (g • q) n) =
        functionRep G ι g (le (MonoidAlgebra.single q n))
      rw [hle (g • q) n, hle q n, functionRep_single, he g q]

/-- The same representation equivalence as a group-ring linear equivalence. -/
noncomputable def cosetFunctionLinearEquiv {G ι : Type} [Group G] [Fintype G]
    [MulAction G ι] [Fintype ι] (v : ι)
    (hv : ∀ w : ι, ∃ g : G, g • v = w) :
    (Representation.ofMulAction ℤ G (G ⧸ MulAction.stabilizer G v)).asModule ≃ₗ[ℤ[G]]
      (functionRep G ι).asModule :=
  (Rep.toModuleMonoidAlgebra.mapIso (Rep.mkIso (cosetFunctionRepEquiv v hv))).toLinearEquiv

/-- Remove one Galois orbit from the actual Selmer depletion set. The quotient
presentation may be any square presentation; no covariant-cone injectivity or
pre-existing small-Selmer Fitting member is assumed. -/
theorem exists_mem_fitt_smallSel_of_mem_fitt_largeSel
    {H G : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H]
    {S₀ S T : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] (h : S₀ ⊆ S) (v : ↥(S \ (S₀ ∪ T))) (σ : G)
    (hv : ∀ w : ↥(S \ (S₀ ∪ T)), ∃ g : G, g • v = w)
    (hstab : MulAction.stabilizer G v = Subgroup.zpowers σ)
    (hTfin : T.Finite)
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S T).asModule]
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → (selRep (H := H) (G := G) S₀ T).asModule)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j))
    {θ : ℤ[G]} (hθ : θ ∈ New.Selmer.fitt ℤ[G] (selRep (H := H) (G := G) S T).asModule) :
    ∃ δ : ℤ[G], δ ∈ New.Selmer.fitt ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule ∧
      δ * (MonoidAlgebra.of ℤ G σ - 1) = θ := by
  let hsurj : Function.Surjective (MulAction.ofQuotientStabilizer G v) := by
    intro w
    obtain ⟨g, hg⟩ := hv w
    exact ⟨QuotientGroup.mk g, hg⟩
  letI : Finite ↥(S \ (S₀ ∪ T)) :=
    Finite.of_surjective (MulAction.ofQuotientStabilizer G v) hsurj
  letI : Fintype ↥(S \ (S₀ ∪ T)) := Fintype.ofFinite _
  let K₀ := (Representation.ofMulAction ℤ G
    (G ⧸ MulAction.stabilizer G v)).asModule
  letI : Module.Finite ℤ ℤ[G ⧸ MulAction.stabilizer G v] :=
    Module.Finite.of_basis (MonoidAlgebra.basis (G ⧸ MulAction.stabilizer G v) ℤ)
  letI : Module.Finite ℤ K₀ :=
    inferInstanceAs (Module.Finite ℤ ℤ[G ⧸ MulAction.stabilizer G v])
  letI : Module.Finite ℤ[G] K₀ := Module.Finite.of_restrictScalars_finite ℤ _ _
  letI : Module.Finite ℤ[G] (functionRep G ↥(S \ (S₀ ∪ T))).asModule :=
    Module.Finite.equiv (cosetFunctionLinearEquiv v hv)
  have hf : Function.Injective (removedPlaceLinear (H := H) (G := G)
      (S₀ := S₀) (S := S) (T := T)) := by
    exact Sel.removedPlaceMap_injective H S₀ S T hTfin
  have hg : Function.Surjective (shrinkLinear (H := H) (G := G) (S₀ := S₀) (S := S) (T := T) h) := by
    exact Sel.shrink_surjective (S₀ := S₀) (S := S) h T
  have hfg : Function.Exact (removedPlaceLinear (H := H) (G := G)
      (S₀ := S₀) (S := S) (T := T))
      (shrinkLinear (H := H) (G := G) (S₀ := S₀) (S := S) (T := T) h) := by
    intro x
    change (Sel.shrink h T) x = 0 ↔ ∃ y, Sel.removedPlaceMap H S₀ S T y = x
    constructor
    · intro hx
      have hx' : x ∈ (Sel.removedPlaceMap H S₀ S T).range := by
        rw [Sel.range_removedPlaceMap H h T]
        exact hx
      exact hx'
    · rintro ⟨y, rfl⟩
      have hm : Sel.removedPlaceMap H S₀ S T y ∈ (Sel.shrink h T).ker := by
        rw [← Sel.range_removedPlaceMap H h T]
        exact ⟨y, rfl⟩
      exact hm
  exact exists_mem_fitt_quotient_of_mem_fitt_of_exact
    (H := MulAction.stabilizer G v) σ hstab (cosetFunctionLinearEquiv v hv)
    (removedPlaceLinear (H := H) (G := G)
      (S₀ := S₀) (S := S) (T := T)) (shrinkLinear (H := H) (G := G) (S₀ := S₀) (S := S) (T := T) h)
    hf hg hfg φ hφ A hA hθ

/-- The actual Fitting equality for removal of one Galois orbit from the
Selmer depletion set. -/
theorem fitt_largeSel_eq_smallSel_mul_sub_one
    {H G : Type} [Field H] [NumberField H] [CommGroup G] [Fintype G]
    [MulSemiringAction G H]
    {S₀ S T : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S₀] [StablePrimes G S]
    [StablePrimes G T] (h : S₀ ⊆ S) (v : ↥(S \ (S₀ ∪ T))) (σ : G)
    (hv : ∀ w : ↥(S \ (S₀ ∪ T)), ∃ g : G, g • v = w)
    (hstab : MulAction.stabilizer G v = Subgroup.zpowers σ)
    (hTfin : T.Finite)
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S T).asModule]
    [Module.Finite ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → (selRep (H := H) (G := G) S₀ T).asModule)
    (hφ : Submodule.span ℤ[G] (Set.range φ) = ⊤) (A : Matrix ι ι ℤ[G])
    (hA : New.Selmer.relations ℤ[G] φ = Submodule.span ℤ[G] (Set.range fun j : ι ↦ A j)) :
    New.Selmer.fitt ℤ[G] (selRep (H := H) (G := G) S T).asModule =
      New.Selmer.fitt ℤ[G] (selRep (H := H) (G := G) S₀ T).asModule *
        Ideal.span {MonoidAlgebra.of ℤ G σ - 1} := by
  let hsurj : Function.Surjective (MulAction.ofQuotientStabilizer G v) := by
    intro w
    obtain ⟨g, hg⟩ := hv w
    exact ⟨QuotientGroup.mk g, hg⟩
  letI : Finite ↥(S \ (S₀ ∪ T)) :=
    Finite.of_surjective (MulAction.ofQuotientStabilizer G v) hsurj
  letI : Fintype ↥(S \ (S₀ ∪ T)) := Fintype.ofFinite _
  let K₀ := (Representation.ofMulAction ℤ G
    (G ⧸ MulAction.stabilizer G v)).asModule
  letI : Module.Finite ℤ ℤ[G ⧸ MulAction.stabilizer G v] :=
    Module.Finite.of_basis (MonoidAlgebra.basis (G ⧸ MulAction.stabilizer G v) ℤ)
  letI : Module.Finite ℤ K₀ :=
    inferInstanceAs (Module.Finite ℤ ℤ[G ⧸ MulAction.stabilizer G v])
  letI : Module.Finite ℤ[G] K₀ := Module.Finite.of_restrictScalars_finite ℤ _ _
  letI : Module.Finite ℤ[G] (functionRep G ↥(S \ (S₀ ∪ T))).asModule :=
    Module.Finite.equiv (cosetFunctionLinearEquiv v hv)
  have hf : Function.Injective (removedPlaceLinear (H := H) (G := G)
      (S₀ := S₀) (S := S) (T := T)) := by
    exact Sel.removedPlaceMap_injective H S₀ S T hTfin
  have hg : Function.Surjective (shrinkLinear (H := H) (G := G) (S₀ := S₀) (S := S) (T := T) h) := by
    exact Sel.shrink_surjective (S₀ := S₀) (S := S) h T
  have hfg : Function.Exact (removedPlaceLinear (H := H) (G := G)
      (S₀ := S₀) (S := S) (T := T))
      (shrinkLinear (H := H) (G := G) (S₀ := S₀) (S := S) (T := T) h) := by
    intro x
    change (Sel.shrink h T) x = 0 ↔ ∃ y, Sel.removedPlaceMap H S₀ S T y = x
    constructor
    · intro hx
      have hx' : x ∈ (Sel.removedPlaceMap H S₀ S T).range := by
        rw [Sel.range_removedPlaceMap H h T]
        exact hx
      exact hx'
    · rintro ⟨y, rfl⟩
      have hm : Sel.removedPlaceMap H S₀ S T y ∈ (Sel.shrink h T).ker := by
        rw [← Sel.range_removedPlaceMap H h T]
        exact ⟨y, rfl⟩
      exact hm
  exact fitt_quotient_eq_mul_sub_one_of_exact
    (H := MulAction.stabilizer G v) σ hstab (cosetFunctionLinearEquiv v hv)
    (removedPlaceLinear (H := H) (G := G)
      (S₀ := S₀) (S := S) (T := T)) (shrinkLinear (H := H) (G := G) (S₀ := S₀) (S := S) (T := T) h)
    hf hg hfg φ hφ A hA

#print axioms DKSW.SelmerDeletion.fitt_quotient_eq_mul_sub_one_of_exact
#print axioms DKSW.SelmerDeletion.functionRep_single
#print axioms DKSW.SelmerDeletion.cosetFunctionRepEquiv
#print axioms DKSW.SelmerDeletion.cosetFunctionLinearEquiv
#print axioms DKSW.SelmerDeletion.fitt_largeSel_eq_smallSel_mul_sub_one
#print axioms DKSW.SelmerDeletion.exists_mem_fitt_smallSel_of_mem_fitt_largeSel

end DKSW.SelmerDeletion
