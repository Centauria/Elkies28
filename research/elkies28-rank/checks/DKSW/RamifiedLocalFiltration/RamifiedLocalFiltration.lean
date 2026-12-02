import AuxiliaryLocalFiltration

/-!
# Ordinary local filtration with nontrivial inertia

This extends the unramified propagation in `AuxiliaryLocalFiltration`.  The
representation need not be trivial on inertia.  We ask only that, in one fixed
basis, inertia be lower triangular with trivial upper-left diagonal entry and
that one arithmetic Frobenius be lower triangular.  Frobenius powers times
inertia are dense in the decomposition group, so the same basis is lower
triangular everywhere.  The upper-left entry is consequently an unramified
continuous character even when the representation itself is ramified.

After swapping the basis vectors this is exactly the ordinary quotient shape
used in `AuxiliaryHilbertPoint.ordinary`.  The lower-right character is allowed
to be ramified; no Steinberg/local-Langlands producer for the input basis is
claimed here.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial

/-- Propagate a lower filtration from inertia and one Frobenius to the whole
decomposition group.  Unlike `exists_unramified_lowerTriangular_of_frobenius`,
inertia may act by nontrivial strictly lower-triangular matrices.  Only its
upper-left diagonal character is required to be trivial. -/
theorem exists_ramified_lowerTriangular_of_frobenius
    {F K : Type*} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (ρ : Gal(Ω/F) →* GL (Fin 2) K) (hρ : Continuous ρ)
    {s : Gal(Ω/F)} (hs : IsFrob A v.q s) (M : GL (Fin 2) K) (u w z : K)
    (hM : (M⁻¹ * ρ s * M).val = !![u, 0; w, z])
    (hinertia : ∀ g ∈ inertiaGroup Gal(Ω/F) A,
      (M⁻¹ * ρ g * M).val.IsLowerTriangular ∧
        (M⁻¹ * ρ g * M).val 0 0 = 1) :
    ∃ (η ξ : decompGroup Gal(Ω/F) A →* Kˣ),
      Continuous η ∧ Continuous ξ ∧
      (∀ g : decompGroup Gal(Ω/F) A, g.val ∈ inertiaGroup Gal(Ω/F) A → η g = 1) ∧
      (η ⟨s, hs.left⟩ : K) = u ∧ (ξ ⟨s, hs.left⟩ : K) = z ∧
      ∀ g : decompGroup Gal(Ω/F) A,
        let C := (M⁻¹ * ρ g.val * M).val
        C.IsLowerTriangular ∧ C 0 0 = (η g : K) ∧ C 1 1 = (ξ g : K) := by
  let D := decompGroup Gal(Ω/F) A
  let φ : D := ⟨s, hs.left⟩
  have hφ : IsFrob A (residueCard (fixedFieldOf D) A) φ := by
    rw [hA.residueCard_fixedFieldOf_decompGroup Gal(Ω/F)]
    exact hs
  have dense := (hA.isLocalGalois_decompGroup Gal(Ω/F)).denseRange_frob_pow_mul_inertia hφ
  let r : D →* GL (Fin 2) K :=
    (MulAut.conj M⁻¹).toMonoidHom.comp (ρ.comp D.subtype)
  let C : D → Matrix (Fin 2) (Fin 2) K := fun g => (r g).val
  have hr (g : D) : r g = M⁻¹ * ρ g.val * M := by simp [r]
  have hC (g : D) : C g = (M⁻¹ * ρ g.val * M).val := by rw [← hr]
  have hCr : Continuous C := by
    exact (continuous_const.mul (Units.continuous_val.comp (hρ.comp continuous_subtype_val))).mul
      continuous_const
  have htri (g : D) : (C g).IsLowerTriangular := by
    apply isClosed_property dense
      (isClosed_setOfPred_blockTriangular.preimage hCr)
    rintro ⟨n, t⟩
    have ht : (C (t : D)).IsLowerTriangular := by
      rw [hC]
      exact (hinertia t.val t.property).1
    have hφtri : (C φ).IsLowerTriangular := by
      rw [hC]
      change (M⁻¹ * ρ s * M).val.IsLowerTriangular
      rw [hM]
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all
    change ((r (φ ^ n * (t : D))).val).IsLowerTriangular
    rw [map_mul, map_pow]
    exact (lowerTriangularUnits.pow_mem hφtri n).mul ht
  let e₀ : D → K := fun g => C g 0 0
  let e₁ : D → K := fun g => C g 1 1
  have he₀ : Continuous e₀ := hCr.matrix_elem 0 0
  have he₁ : Continuous e₁ := hCr.matrix_elem 1 1
  have hzero (g : D) : C g 0 1 = 0 := htri g (by decide)
  have hone (i : Fin 2) : C 1 i i = 1 := by
    have h := htri 1
    have hz : C 1 = 1 := by simp [C, r]
    rw [hz]
    simp
  have hCmul (g h : D) : C (g * h) = C g * C h := congrArg Units.val (map_mul r g h)
  have hmul₀ (g h : D) : e₀ (g * h) = e₀ g * e₀ h := by
    change C (g * h) 0 0 = C g 0 0 * C h 0 0
    rw [hCmul, Matrix.mul_apply, Fin.sum_univ_two, hzero, zero_mul, add_zero]
  have hmul₁ (g h : D) : e₁ (g * h) = e₁ g * e₁ h := by
    change C (g * h) 1 1 = C g 1 1 * C h 1 1
    rw [hCmul, Matrix.mul_apply, Fin.sum_univ_two, hzero, mul_zero, zero_add]
  let f₀ : D →* K :=
    { toFun := e₀
      map_one' := hone 0
      map_mul' := hmul₀ }
  let f₁ : D →* K :=
    { toFun := e₁
      map_one' := hone 1
      map_mul' := hmul₁ }
  let η := f₀.toHomUnits
  let ξ := f₁.toHomUnits
  have hηinv (g : D) : ((η g)⁻¹ : Kˣ).val = e₀ g⁻¹ := by
    rw [← map_inv]
    rfl
  have hξinv (g : D) : ((ξ g)⁻¹ : Kˣ).val = e₁ g⁻¹ := by
    rw [← map_inv]
    rfl
  have hη : Continuous η := by
    apply Units.continuous_iff.mpr
    constructor
    · exact he₀
    · convert he₀.comp continuous_inv using 1
      ext g
      exact hηinv g
  have hξ : Continuous ξ := by
    apply Units.continuous_iff.mpr
    constructor
    · exact he₁
    · convert he₁.comp continuous_inv using 1
      ext g
      exact hξinv g
  have hηunr (g : D) (hg : g.val ∈ inertiaGroup Gal(Ω/F) A) : η g = 1 := by
    apply Units.ext
    change e₀ g = 1
    rw [show e₀ g = (M⁻¹ * ρ g.val * M).val 0 0 from rfl]
    exact (hinertia g.val hg).2
  have hφ0 : (η φ : K) = u := by
    change e₀ φ = u
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) K => N 0 0) hM
    exact (by simpa [e₀, hC, φ] using h)
  have hφ1 : (ξ φ : K) = z := by
    change e₁ φ = z
    have h := congrArg (fun N : Matrix (Fin 2) (Fin 2) K => N 1 1) hM
    exact (by simpa [e₁, hC, φ] using h)
  refine ⟨η, ξ, hη, hξ, hηunr, hφ0, hφ1, fun g => ?_⟩
  refine ⟨(hC g) ▸ htri g, ?_, ?_⟩
  · change (C g) 0 0 = (η g : K)
    rfl
  · change (C g) 1 1 = (ξ g : K)
    rfl

/-- The ordinary quotient character in the presence of nontrivial inertia.
The input permits a ramified lower-right character and a nonzero `(1,0)`
entry on inertia, as in the special/Steinberg local branch.  The quotient
character after swapping the basis is nevertheless continuous and unramified,
and its value is the prescribed root at every arithmetic Frobenius. -/
theorem exists_ordinary_ramified_of_frobenius
    {F K : Type*} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (ρ : Gal(Ω/F) →* GL (Fin 2) K) (hρ : Continuous ρ)
    {s : Gal(Ω/F)} (hs : IsFrob A v.q s) (M : GL (Fin 2) K) (u w z : K)
    (hM : (M⁻¹ * ρ s * M).val = !![u, 0; w, z])
    (hinertia : ∀ g ∈ inertiaGroup Gal(Ω/F) A,
      (M⁻¹ * ρ g * M).val.IsLowerTriangular ∧
        (M⁻¹ * ρ g * M).val 0 0 = 1) :
    ∃ (δ : decompGroup Gal(Ω/F) A →* Kˣ) (N : GL (Fin 2) K),
      Continuous δ ∧
      (∀ g : decompGroup Gal(Ω/F) A, g.val ∈ inertiaGroup Gal(Ω/F) A → δ g = 1) ∧
      (∀ g : decompGroup Gal(Ω/F) A, IsFrob A v.q g.val → (δ g : K) = u) ∧
      ∀ g : decompGroup Gal(Ω/F) A,
        let C := (N⁻¹ * ρ g.val * N).val
        C 1 0 = 0 ∧ C 1 1 = (δ g : K) := by
  obtain ⟨δ, ξ, hδ, hξ, hδu, hδs, hξs, ht⟩ :=
    exists_ramified_lowerTriangular_of_frobenius hA ρ hρ hs M u w z hM hinertia
  let J : GL (Fin 2) K := GeneralLinearGroup.swap K (0 : Fin 2) 1
  have hJ : J⁻¹ = J := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  let N := M * J
  refine ⟨δ, N, hδ, hδu, ?_, ?_⟩
  · intro g hg
    let φ : decompGroup Gal(Ω/F) A := ⟨s, hs.left⟩
    let i : decompGroup Gal(Ω/F) A := ⟨s⁻¹ * g.val,
      (decompGroup Gal(Ω/F) A).mul_mem ((decompGroup Gal(Ω/F) A).inv_mem hs.left) hg.left⟩
    have hi : i.val ∈ inertiaGroup Gal(Ω/F) A := hs.inv_mul_mem_inertiaGroup hg
    have hgi : g = φ * i := by
      apply Subtype.ext
      change g.val = s * (s⁻¹ * g.val)
      group
    calc
      (δ g : K) = (δ (φ * i) : K) := by rw [hgi]
      _ = (δ φ : K) * (δ i : K) := by rw [map_mul]; rfl
      _ = u := by rw [show δ i = 1 from hδu i hi, hδs, Units.val_one, mul_one]
  · intro g
    let C := (M⁻¹ * ρ g.val * M).val
    have htg := ht g
    have hswap : ((N⁻¹ * ρ g.val * N).val) = J.val * C * J.val := by
      rw [show N⁻¹ = J⁻¹ * M⁻¹ from by simp [N, _root_.mul_inv_rev], hJ]
      simp [N, C, Units.val_mul, mul_assoc]
    have h10 : ((N⁻¹ * ρ g.val * N).val) 1 0 = 0 := by
      rw [hswap]
      have hz : C 0 1 = 0 := htg.1 (by rw [OrderDual.toDual_lt_toDual]; decide)
      simpa [J] using hz
    have h11 : ((N⁻¹ * ρ g.val * N).val) 1 1 = (δ g : K) := by
      rw [hswap]
      have hz : C 0 0 = (δ g : K) := htg.2.1
      simpa [J] using hz
    exact ⟨h10, h11⟩

/-- The special/Steinberg-inertia refinement.  Both diagonal characters are
unramified, while the off-diagonal entry may be nontrivial on inertia.  Its
continuous matrix coefficient satisfies the lower-triangular cocycle law and
restricts to an additive map on inertia. -/
theorem exists_steinberg_inertia_cocycle_of_frobenius
    {F K : Type*} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (ρ : Gal(Ω/F) →* GL (Fin 2) K) (hρ : Continuous ρ)
    {s : Gal(Ω/F)} (hs : IsFrob A v.q s) (M : GL (Fin 2) K) (u w z : K)
    (hM : (M⁻¹ * ρ s * M).val = !![u, 0; w, z])
    (hinertia : ∀ g ∈ inertiaGroup Gal(Ω/F) A,
      (M⁻¹ * ρ g * M).val.IsLowerTriangular ∧
        (M⁻¹ * ρ g * M).val 0 0 = 1 ∧ (M⁻¹ * ρ g * M).val 1 1 = 1) :
    ∃ (η ξ : decompGroup Gal(Ω/F) A →* Kˣ) (β : decompGroup Gal(Ω/F) A → K),
      Continuous η ∧ Continuous ξ ∧ Continuous β ∧
      (∀ g : decompGroup Gal(Ω/F) A, g.val ∈ inertiaGroup Gal(Ω/F) A →
        η g = 1 ∧ ξ g = 1) ∧
      (η ⟨s, hs.left⟩ : K) = u ∧ (ξ ⟨s, hs.left⟩ : K) = z ∧
      (∀ g h : decompGroup Gal(Ω/F) A,
        β (g * h) = β g * (η h : K) + (ξ g : K) * β h) ∧
      (∀ g : decompGroup Gal(Ω/F) A, g.val ∈ inertiaGroup Gal(Ω/F) A →
        ∀ h : decompGroup Gal(Ω/F) A, h.val ∈ inertiaGroup Gal(Ω/F) A →
          β (g * h) = β g + β h) ∧
      ∀ g : decompGroup Gal(Ω/F) A,
        let C := (M⁻¹ * ρ g.val * M).val
        C.IsLowerTriangular ∧ C 0 0 = (η g : K) ∧
          C 1 0 = β g ∧ C 1 1 = (ξ g : K) := by
  let D := decompGroup Gal(Ω/F) A
  let r : D →* GL (Fin 2) K :=
    (MulAut.conj M⁻¹).toMonoidHom.comp (ρ.comp D.subtype)
  let C : D → Matrix (Fin 2) (Fin 2) K := fun g => (r g).val
  have hr (g : D) : r g = M⁻¹ * ρ g.val * M := by simp [r]
  have hC (g : D) : C g = (M⁻¹ * ρ g.val * M).val := by rw [← hr]
  have hCr : Continuous C := by
    exact (continuous_const.mul (Units.continuous_val.comp (hρ.comp continuous_subtype_val))).mul
      continuous_const
  have hI : ∀ g ∈ inertiaGroup Gal(Ω/F) A,
      (M⁻¹ * ρ g * M).val.IsLowerTriangular ∧ (M⁻¹ * ρ g * M).val 0 0 = 1 := by
    intro g hg
    exact ⟨(hinertia g hg).1, (hinertia g hg).2.1⟩
  obtain ⟨η, ξ, hη, hξ, hηI, hηs, hξs, ht⟩ :=
    exists_ramified_lowerTriangular_of_frobenius hA ρ hρ hs M u w z hM hI
  let β : D → K := fun g => C g 1 0
  have hβ : Continuous β := hCr.matrix_elem 1 0
  have hCmul (g h : D) : C (g * h) = C g * C h := congrArg Units.val (map_mul r g h)
  have hβmul (g h : D) : β (g * h) = β g * (η h : K) + (ξ g : K) * β h := by
    change C (g * h) 1 0 = C g 1 0 * (η h : K) + (ξ g : K) * C h 1 0
    rw [hCmul, Matrix.mul_apply, Fin.sum_univ_two]
    have heta : C h 0 0 = (η h : K) := (ht h).2.1
    have hxi : C g 1 1 = (ξ g : K) := (ht g).2.2
    rw [← heta, ← hxi]
  have hξI (g : D) (hg : g.val ∈ inertiaGroup Gal(Ω/F) A) : ξ g = 1 := by
    apply Units.ext
    have he : C g 1 1 = (ξ g : K) := (ht g).2.2
    rw [← he, hC]
    exact (hinertia g.val hg).2.2
  have hβI (g : D) (hg : g.val ∈ inertiaGroup Gal(Ω/F) A)
      (h : D) (hh : h.val ∈ inertiaGroup Gal(Ω/F) A) : β (g * h) = β g + β h := by
    rw [hβmul, hηI h hh, hξI g hg]
    simp
  refine ⟨η, ξ, β, hη, hξ, hβ, fun g hg => ⟨hηI g hg, hξI g hg⟩,
    hηs, hξs, hβmul, hβI, fun g => ?_⟩
  have htg := ht g
  refine ⟨(hC g) ▸ htg.1, ?_, ?_, ?_⟩
  · rw [← hC g]
    exact htg.2.1
  · rfl
  · rw [← hC g]
    exact htg.2.2

#print axioms exists_ramified_lowerTriangular_of_frobenius
#print axioms exists_ordinary_ramified_of_frobenius
#print axioms exists_steinberg_inertia_cocycle_of_frobenius

end ERH.DKRibet
end
