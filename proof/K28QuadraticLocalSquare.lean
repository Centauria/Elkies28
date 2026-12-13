import K28QuadraticSupport
import K28Audit.AxiomCheck

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup IntermediateField Module

noncomputable section

namespace K28Backward

set_option maxHeartbeats 1000000

/-- An ordinary quadratic ideal-class character which kills the class of an
odd finite prime makes its Kummer radicand a square in that completion.

The global Artin map sends a local uniformizer to inverse Frobenius.  Since
the character is quadratic, the inverse may be removed, so the hypothesis on
the prime class makes the local Kummer character trivial.  At an odd place,
the already-proved even-valuation theorem and the Hilbert-symbol criterion
turn this into a square in the completion. -/
theorem isSquare_loc_of_classCharacter_prime_trivial
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤)
    {v : New.FinPlace K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (hv : κ v.classGroupMk = 1) :
    IsSquare (algebraMap K (New.LocField v) a.val) := by
  obtain ⟨φ, hφ, hlocal⟩ := v.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv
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
      κ v.classGroupMk * κ v.classGroupMk = (κ v.classGroupMk) ^ (2 : ℕ) := (pow_two _).symm
      _ = (κ ^ (2 : ℕ)) v.classGroupMk := by rw [MonoidHom.pow_apply]
      _ = (1 : ClassGroup (𝓞 K) →* Multiplicative New.QZ) v.classGroupMk := by rw [hκ2]
      _ = 1 := rfl
  have hval : galoisHomOfClassCharacter κ φ = κ v.classGroupMk := by
    apply mul_right_cancel (b := κ v.classGroupMk)
    calc
      galoisHomOfClassCharacter κ φ * κ v.classGroupMk = 1 := by
        rw [← hinv, mul_inv_cancel]
      _ = κ v.classGroupMk * κ v.classGroupMk := hsquare.symm
  have hlocalchar :
      New.QZChar.abelianLift (New.quadQZChar a)
        (New.artinAt Gal(New.Ω/K) v (New.uniformizer v)) = 1 := by
    rw [← New.artinMap_locIdele, hsym,
      ← galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop,
      New.QZChar.abelianLift_mk]
    change galoisHomOfClassCharacter κ φ⁻¹ = 1
    rw [map_inv, hval, hv, inv_one]
  apply (New.hilbertSymbol_uniformizer_eq_one_iff h2
    (even_valuation_of_classCharacter hκ2 hα hαtop h2)).1
  exact (New.hilbertSymbol_eq_one_iff v a (New.uniformizer v)).2 hlocalchar

#print sig isSquare_loc_of_classCharacter_prime_trivial
assert_axioms_only isSquare_loc_of_classCharacter_prime_trivial

end K28Backward
