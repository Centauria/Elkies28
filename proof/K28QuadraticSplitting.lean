import K28QuadraticSupport
import K28Audit.AxiomCheck
import ClassFieldTheory.KummerTheory.Concrete.FinitePlaceDecomposition
import ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup IntermediateField Module
open HilbertRamification

noncomputable section

namespace K28Backward

set_option maxHeartbeats 1000000

/-- A quadratic ideal-class character kills a finite prime exactly when its
Kummer radicand is a square in that finite completion.  There is no parity
restriction on the place: the ordinary prime condition and unramifiedness
kill every local Artin symbol, hence the entire decomposition group. -/
theorem isSquare_loc_of_classCharacter_prime_trivial_unrestricted
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤)
    {v : New.FinPlace K} (hv : κ v.classGroupMk = 1) :
    IsSquare (algebraMap K (New.LocField v) a.val) := by
  classical
  let L : IntermediateField K New.Ω :=
    New.fixedFieldOf (classQuadraticU κ).toSubgroup
  letI : IsGalois K L := inferInstance
  letI : FiniteDimensional K L := inferInstance
  let χ := galoisQZOfClassCharacter κ
  have hχc : χ = New.quadQZChar a :=
    galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop
  obtain ⟨φ, hφ, hlocal⟩ :=
    v.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv
      (Γ := Gal(New.Ω/K)) (v_uniformizer v)
  have hsym : New.artinMap Gal(New.Ω/K) (New.locIdele v (New.uniformizer v)) =
      ((φ⁻¹ : Gal(New.Ω/K)) : TopologicalAbelianization Gal(New.Ω/K)) := by
    rw [New.artinMap_locIdele]
    exact v.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq hlocal
  have heval :=
    galoisHomOfClassCharacter_apply κ (New.locIdele v (New.uniformizer v)) φ⁻¹ hsym
  change galoisHomOfClassCharacter κ φ⁻¹ =
    κ (ideleClassHom K (New.locIdele v (New.uniformizer v))) at heval
  rw [ideleClassHom_uniformizer] at heval
  have hinv : (galoisHomOfClassCharacter κ φ)⁻¹ = κ v.classGroupMk := by
    simpa using heval
  have hsquare : κ v.classGroupMk * κ v.classGroupMk = 1 := by
    calc
      κ v.classGroupMk * κ v.classGroupMk = (κ v.classGroupMk) ^ (2 : ℕ) :=
        (pow_two _).symm
      _ = (κ ^ (2 : ℕ)) v.classGroupMk := by rw [MonoidHom.pow_apply]
      _ = (1 : ClassGroup (𝓞 K) →* Multiplicative New.QZ) v.classGroupMk := by
        rw [hκ2]
      _ = 1 := rfl
  have hval : galoisHomOfClassCharacter κ φ = κ v.classGroupMk := by
    apply mul_right_cancel (b := κ v.classGroupMk)
    calc
      galoisHomOfClassCharacter κ φ * κ v.classGroupMk = 1 := by
        rw [← hinv, mul_inv_cancel]
      _ = κ v.classGroupMk * κ v.classGroupMk := hsquare.symm
  have hpi_quad : New.QZChar.abelianLift (New.quadQZChar a)
      (New.artinAt Gal(New.Ω/K) v (New.uniformizer v)) = 1 := by
    rw [← New.artinMap_locIdele, hsym,
      ← galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop,
      New.QZChar.abelianLift_mk]
    change galoisHomOfClassCharacter κ φ⁻¹ = 1
    rw [map_inv, hval, hv, inv_one]
  have hpiχ : New.QZChar.abelianLift χ
      (New.artinAt Gal(New.Ω/K) v (New.uniformizer v)) = 1 := by
    dsimp only [χ]
    rw [galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop]
    exact hpi_quad
  -- A local idele is a unit times an integral power of a uniformizer.
  have hlocal (x : (New.LocField v)ˣ) :
      New.QZChar.abelianLift χ (New.artinAt Gal(New.Ω/K) v x) = 1 := by
    let E : Subgroup (New.LocField v)ˣ :=
      (New.QZChar.abelianLift χ).ker.comap (New.artinAt Gal(New.Ω/K) v)
    have hunit (u : (New.LocField v)ˣ) (hu : Valued.v u.val = 1) : u ∈ E := by
      change New.QZChar.abelianLift χ (New.artinAt Gal(New.Ω/K) v u) = 1
      exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le
        (A := New.placeOver v) (χ := χ) (Γ := Gal(New.Ω/K))).mpr
        (galoisQZOfClassCharacter_inertia κ v) u hu
    have hunif : New.uniformizer v ∈ E := hpiχ
    have cancel_log (x : (New.LocField v)ˣ) :
        Valued.v x.val * WithZero.exp (-(Valued.v x.val).log) = 1 := by
      rw [WithZero.exp_neg, WithZero.exp_log (by simp), mul_inv_cancel₀ (by simp)]
    have hx : x ∈ E := by
      exact (mul_mem_cancel_right (E.zpow_mem hunif (Valued.v x.val).log)).mp
        (hunit _ (by simpa using cancel_log x))
    exact hx
  have hD : New.decompGroup Gal(New.Ω/K) (New.placeOver v) ≤
      (classQuadraticU κ).toSubgroup := by
    change New.decompGroup Gal(New.Ω/K) (New.placeOver v) ≤ New.QZChar.ker χ
    exact (v.isPlaceOver_placeOver.artinAt_trivial_iff_decompGroup_le
      (A := New.placeOver v) (χ := χ) (Γ := Gal(New.Ω/K))).mp
      (fun x ↦ hlocal x)
  obtain ⟨w, -, hwb⟩ := v.isPlaceOver_placeOver.exists_above (L := L)
  have hno : ∀ σ : Gal(L/K), σ ≠ 1 → w.comap (σ : L →+* L) ≠ w :=
    ((v.isPlaceOver_placeOver.decompGroup_le_iff_q_eq_and_comap_ne_self
      (L := L) (A := New.placeOver v) w hwb).mp hD).2
  have hwb' : finitePlaceBelow (K := K) w = v := by
    apply HeightOneSpectrum.ext
    exact congrArg HeightOneSpectrum.asIdeal hwb
  have hsplit : FinitePlaceSplitsCompletely (K := K) (L := L) v := by
    letI := finitePlaceMulAction K L
    apply (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L) v w hwb').mpr
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro σ hσ
    by_contra hne
    apply hno σ⁻¹ (inv_ne_one.mpr hne)
    rw [MulAction.mem_stabilizer_iff] at hσ
    change finitePlaceEquiv K L σ w = w at hσ
    exact hσ
  have hα_ne : (α : classQuadraticH κ) ≠ 0 := by
    intro hzero
    apply a.ne_zero
    apply (algebraMap K (classQuadraticH κ)).injective
    rw [← hα, hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), map_zero]
  let β : Lˣ := Units.mk0 (α : L) hα_ne
  have hβ : β ^ (2 : ℕ) = Units.map (algebraMap K L).toMonoidHom a := by
    apply Units.ext
    apply Subtype.ext
    simpa [β, Units.mk0, map_pow] using congrArg Subtype.val hα
  have hroot : (β : L) ∈ IntermediateField.fixedField
      (HilbertRamification.absoluteValueDecompositionGroup K
        (chosenFinitePlaceExtension (L := L) v).1) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hs : σ = 1 := by
      have hle : HilbertRamification.absoluteValueDecompositionGroup K
          (chosenFinitePlaceExtension (L := L) v).1 = ⊥ := hsplit
      rw [hle, Subgroup.mem_bot] at hσ
      exact hσ
    subst σ
    rfl
  have ha := (KummerTheory.finitePlaceKummerRadicand_mem_nthPowerSubgroup_iff_root_mem_decompositionFixedField
    (K := K) (L := L) v ⟨2, by norm_num⟩
    (by exact ⟨-1, (mem_primitiveRoots (k := 2) (by norm_num)).2
      (IsPrimitiveRoot.neg_one 0 (by norm_num))⟩)
    a β hβ).mpr hroot
  obtain ⟨y, hy⟩ := ha
  refine ⟨y.val, ?_⟩
  have hy' := congrArg Units.val hy
  exact hy'.symm.trans (pow_two y.val)

#print sig isSquare_loc_of_classCharacter_prime_trivial_unrestricted
assert_axioms_only isSquare_loc_of_classCharacter_prime_trivial_unrestricted

end K28Backward
