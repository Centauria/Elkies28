import DKSWLemma312
import New.Congruences.BrumerStark.AuxiliaryHilbertAttachment

/-!
# The local unramified filtration after DKSW Lemma 3.12

Lemma 3.12 triangularizes one Frobenius matrix.  Since the representation is
unramified, Frobenius powers and inertia are dense in the decomposition group,
so the same basis works at every local Galois element.  The two diagonal
entries are therefore genuine continuous characters, and the one containing
the chosen quadratic root is unramified.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial

/-- Invertible lower-triangular matrices.  We use `IsLowerTriangular`, whose
only nontrivial condition in dimension two is vanishing of entry `(0,1)`. -/
def lowerTriangularUnits {n K : Type*} [LinearOrder n] [Fintype n] [DecidableEq n]
    [CommRing K] : Subgroup (GL n K) where
  carrier := {M | M.val.IsLowerTriangular}
  one_mem' := blockTriangular_one
  mul_mem' := fun hM hN => hM.mul hN
  inv_mem' := by
    intro M hM
    letI : Invertible M.val := invertibleOfIsUnitDet M.val
      ((isUnit_iff_isUnit_det M.val).mp M.isUnit)
    change (M⁻¹).val.IsLowerTriangular
    rw [Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hM

/-- Propagate a lower-triangular Frobenius matrix to the whole decomposition
 group, and extract its two diagonal characters. -/
theorem exists_unramified_lowerTriangular_of_frobenius
    {F K : Type*} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (ρ : Gal(Ω/F) →* GL (Fin 2) K) (hρ : Continuous ρ)
    (hunr : ∀ g ∈ inertiaGroup Gal(Ω/F) A, ρ g = 1)
    {s : Gal(Ω/F)} (hs : IsFrob A v.q s) (M : GL (Fin 2) K) (u w z : K)
    (hM : (M⁻¹ * ρ s * M).val = !![u, 0; w, z]) :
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
    have ht : C (t : D) = 1 := by
      rw [hC, hunr t.val t.property]
      simp
    change ((r (φ ^ n * (t : D))).val).IsLowerTriangular
    rw [map_mul]
    change ((r (φ ^ n)).val * (r (t : D)).val).IsLowerTriangular
    have ht' : (r (t : D)).val = 1 := ht
    rw [ht', mul_one, map_pow]
    exact (lowerTriangularUnits.pow_mem (x := r φ) (by
      change (C φ).IsLowerTriangular
      rw [hC]
      change (M⁻¹ * ρ s * M).val.IsLowerTriangular
      rw [hM]
      intro i j hij
      rw [OrderDual.toDual_lt_toDual] at hij
      fin_cases i <;> fin_cases j <;> simp_all) n)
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
    simp [e₀, hC, hunr g.val hg]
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

/-- DKSW §3.3 after Lemma 3.12: extend an unramified representation to a
coefficient algebra containing a root of its quadratic Frobenius polynomial.
The same basis supplies a lower filtration on the entire decomposition group,
with a continuous unramified character at that root. -/
theorem exists_unramified_lowerTriangular_of_minpoly
    {F E K : Type*} [Field F] [NumberField F] [Algebra F Ω]
    [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [CommRing K] [Algebra E K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (ρ : Gal(Ω/F) →* GL (Fin 2) E) (hρ : Continuous ρ)
    (halg : Continuous (algebraMap E K))
    {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (hunr : ∀ g ∈ inertiaGroup Gal(Ω/F) A, ρ g = 1)
    {s : Gal(Ω/F)} (hs : IsFrob A v.q s) (c d : E)
    (hmin : minpoly E (ρ s).val = X ^ 2 - C c * X + C d)
    (u : K) (hu : u ^ 2 - algebraMap E K c * u + algebraMap E K d = 0) :
    ∃ (η ξ : decompGroup Gal(Ω/F) A →* Kˣ) (M : GL (Fin 2) K),
      Continuous η ∧ Continuous ξ ∧
      (∀ g : decompGroup Gal(Ω/F) A, g.val ∈ inertiaGroup Gal(Ω/F) A → η g = 1) ∧
      (η ⟨s, hs.left⟩ : K) = u ∧
      (ξ ⟨s, hs.left⟩ : K) = algebraMap E K c - u ∧
      ∀ g : decompGroup Gal(Ω/F) A,
        let ρK := (GeneralLinearGroup.map (algebraMap E K)) (ρ g.val)
        let C := (M⁻¹ * ρK * M).val
        C.IsLowerTriangular ∧ C 0 0 = (η g : K) ∧ C 1 1 = (ξ g : K) := by
  let ρK : Gal(Ω/F) →* GL (Fin 2) K := (GeneralLinearGroup.map (algebraMap E K)).comp ρ
  have hρK : Continuous ρK := by
    apply Continuous.of_coeHom_comp
    apply continuous_matrix
    intro i j
    exact halg.comp ((Units.continuous_val.comp hρ).matrix_elem i j)
  have hunrK : ∀ g ∈ inertiaGroup Gal(Ω/F) A, ρK g = 1 := by
    intro g hg
    simp [ρK, hunr g hg]
  obtain ⟨M, hM⟩ := exists_gl2_conj_of_minpoly_eq_quadratic (ρ s).val c d hmin u hu
  have hMK : (M⁻¹ * ρK s * M).val = !![u, 0; -1, algebraMap E K c - u] := by
    exact hM
  obtain ⟨η, ξ, hη, hξ, hηu, hηs, hξs, ht⟩ :=
    exists_unramified_lowerTriangular_of_frobenius hA ρK hρK hunrK hs M u (-1)
      (algebraMap E K c - u) hMK
  refine ⟨η, ξ, M, hη, hξ, hηu, hηs, hξs, fun g => ?_⟩
  exact ht g

/-- The ordinary-filtration shape used at an unramified place.  After swapping
the two basis vectors, the root character is the lower-right unramified
quotient character, with the prescribed value at every arithmetic Frobenius. -/
theorem exists_ordinary_unramified_of_minpoly
    {F E K : Type*} [Field F] [NumberField F] [Algebra F Ω]
    [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    [CommRing K] [Algebra E K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (ρ : Gal(Ω/F) →* GL (Fin 2) E) (hρ : Continuous ρ)
    (halg : Continuous (algebraMap E K))
    {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (hunr : ∀ g ∈ inertiaGroup Gal(Ω/F) A, ρ g = 1)
    {s : Gal(Ω/F)} (hs : IsFrob A v.q s) (c d : E)
    (hmin : minpoly E (ρ s).val = X ^ 2 - C c * X + C d)
    (u : K) (hu : u ^ 2 - algebraMap E K c * u + algebraMap E K d = 0) :
    ∃ (δ : decompGroup Gal(Ω/F) A →* Kˣ) (M : GL (Fin 2) K),
      Continuous δ ∧
      (∀ g : decompGroup Gal(Ω/F) A, g.val ∈ inertiaGroup Gal(Ω/F) A → δ g = 1) ∧
      (∀ g : decompGroup Gal(Ω/F) A, IsFrob A v.q g.val → (δ g : K) = u) ∧
      ∀ g : decompGroup Gal(Ω/F) A,
        let ρK := (GeneralLinearGroup.map (algebraMap E K)) (ρ g.val)
        let C := (M⁻¹ * ρK * M).val
        C 1 0 = 0 ∧ C 1 1 = (δ g : K) := by
  let ρK : Gal(Ω/F) →* GL (Fin 2) K := (GeneralLinearGroup.map (algebraMap E K)).comp ρ
  obtain ⟨δ, ξ, M, hδ, hξ, hδu, hδs, hξs, ht⟩ :=
    exists_unramified_lowerTriangular_of_minpoly ρ hρ halg hA hunr hs c d hmin u hu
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
    let C := (M⁻¹ * ρK g.val * M).val
    have htg := ht g
    have hswap : ((N⁻¹ * ρK g.val * N).val) = J.val * C * J.val := by
      rw [show N⁻¹ = J⁻¹ * M⁻¹ from by simp [N, _root_.mul_inv_rev], hJ]
      simp [N, C, Units.val_mul, mul_assoc]
    have h10 : ((N⁻¹ * ρK g.val * N).val) 1 0 = 0 := by
      rw [hswap]
      have hz : C 0 1 = 0 := htg.1 (by rw [OrderDual.toDual_lt_toDual]; decide)
      simpa [J] using hz
    have h11 : ((N⁻¹ * ρK g.val * N).val) 1 1 = (δ g : K) := by
      rw [hswap]
      have hz : C 0 0 = (δ g : K) := htg.2.1
      simpa [J] using hz
    exact ⟨h10, h11⟩

#print axioms exists_unramified_lowerTriangular_of_frobenius
#print axioms exists_unramified_lowerTriangular_of_minpoly
#print axioms exists_ordinary_unramified_of_minpoly

end ERH.DKRibet
end
