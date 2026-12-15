import K28QuadraticDegree
import K28Audit.AxiomCheck

/-!
# Unramified quadratic class extensions have squared discriminant

The only new class-field input is the invariance of the existing inertia
argument under the choice of a closure place over a fixed finite place.  The
rest is the ordinary different criterion and the number-field tower formula.
-/

open scoped NumberField Classical Pointwise
open New NumberField IsDedekindDomain QuotientGroup

noncomputable section

namespace K28Backward

/-- The ordinary-class-character inertia argument at an arbitrary closure place
over `v`, rather than only at the canonical `placeOver v`. -/
lemma galoisQZOfClassCharacter_inertia_of_isPlaceOver
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    {A : New.ClosurePlace} {v : New.FinPlace K} (hA : New.IsPlaceOver A v) :
    New.inertiaGroup Gal(New.Ω/K) A ≤ New.QZChar.ker (galoisQZOfClassCharacter κ) := by
  apply (hA.artinAt_units_trivial_iff_inertiaGroup_le
    (galoisQZOfClassCharacter κ)).1
  intro u hu
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (New.artinMap Gal(New.Ω/K) (New.locIdele v u))
  rw [← New.artinMap_locIdele, ← hg, New.QZChar.abelianLift_mk]
  change Multiplicative.ofAdd ((galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) g) = 1
  rw [galoisQZOfClassCharacter_apply κ _ g hg.symm]
  have hmem : New.locIdele v u ∈ (ideleClassHom K).ker := by
    rw [ideleClassHom_ker]
    exact Subgroup.mem_sup_right (New.locIdele_mem_idelesUnitOff hu)
  change κ (ideleClassHom K (New.locIdele v u)) = 1
  rw [show ideleClassHom K (New.locIdele v u) = 1 from MonoidHom.mem_ker.1 hmem, map_one]

/-- Every finite place of a class-field quadratic extension is unramified over
the base. -/
theorem classQuadraticH_ramificationIdx_eq_one
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    (w : New.FinPlace (classQuadraticH κ)) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have hA : New.IsPlaceOver (New.placeOver w) (w.below K) :=
    w.isPlaceOver_placeOver.isPlaceOver_below
  exact IsPlaceOver.ramificationIdx_eq_one_of_inertiaGroup_le
    (A := New.placeOver w) (Γ := Gal(New.Ω/K)) (K := K)
    (L := classQuadraticH κ) (w := w)
    hA (classQuadraticU κ) w.isPlaceOver_placeOver
    (galoisQZOfClassCharacter_inertia_of_isPlaceOver κ hA)

/-- The relative different of an ordinary quadratic class extension is
trivial. -/
theorem differentIdeal_classQuadraticH
    {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ) :
    differentIdeal (𝓞 K) (𝓞 (classQuadraticH κ)) = ⊤ := by
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hPne : P ≠ ⊥ := by
    intro hzero
    apply differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 (classQuadraticH κ))
    exact le_bot_iff.1 (hzero ▸ hle)
  let w : New.FinPlace (classQuadraticH κ) := ⟨P, hPmax.isPrime, hPne⟩
  have hunram : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    (Ideal.ramificationIdx_eq_one_iff).1 (classQuadraticH_ramificationIdx_eq_one κ w)
  have hnot : ¬w.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 (classQuadraticH κ)) :=
    not_dvd_differentIdeal_iff.2 hunram
  exact hnot (Ideal.dvd_iff_le.2 hle)

/-- In absolute discriminant norm, an everywhere-unramified quadratic class
extension has exactly the square of the base discriminant. -/
theorem natAbs_discr_classQuadraticH
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ}
    (hκ2 : κ ^ (2 : ℕ) = 1) (hκ : κ ≠ 1) :
    (NumberField.discr (classQuadraticH κ)).natAbs =
      (NumberField.discr K).natAbs ^ 2 := by
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    K (𝓞 K) (classQuadraticH κ) (𝓞 (classQuadraticH κ)),
    differentIdeal_classQuadraticH, finrank_classQuadraticH hκ2 hκ]
  simp

assert_axioms_only galoisQZOfClassCharacter_inertia_of_isPlaceOver
assert_axioms_only classQuadraticH_ramificationIdx_eq_one
assert_axioms_only differentIdeal_classQuadraticH
assert_axioms_only natAbs_discr_classQuadraticH

end K28Backward
