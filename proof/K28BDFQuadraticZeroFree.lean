import K28BDFQuadraticSelector
import K28QuadraticZeroFree

/-!
# The selected quadratic BDF obstruction with its proved zero-free region

This is the literal K28/`200440` finite BDF selector, combined with the
independently compiled analytic continuation theorem. In the nongeneration
alternative, the selected ray character is not merely nonprincipal: its entire
Hecke continuation is also proved nonzero on `Re s > 31 / 32`. No full GRH or
`Re s > 1 / 2` assertion is made.
-/

open scoped NumberField
open IsDedekindDomain
open New

namespace Elkies28.BDFExact

noncomputable section

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- At the actual BDF cutoff, either the small prime classes generate the class
group modulo squares, or the selected nonprincipal quadratic ray character has
all the displayed finite and analytic properties. -/
theorem k28_twoSpan_or_zeroFreeRayClassObstructor (T : ℕ) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' smallPrimeClasses K28Cubic.K T) = ⊤ ∨
      ∃ (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
        (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
        (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
        κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧ m = ⊤ ∧ ¬ χ.IsPrincipal ∧
        Module.finrank K28Cubic.K (K28Backward.classQuadraticH κ) = 2 ∧
        NumberField.IsTotallyReal (K28Backward.classQuadraticH κ) ∧
        (∀ v : New.FinPlace K28Cubic.K,
          v.asIdeal.absNorm < T → χ v.asIdeal = 1) ∧
        New.entireRayHeckeL K28Cubic.K χ =
          New.QZChar.artinHeckeL (K28Backward.galoisQZOfClassCharacter κ) ∧
        (∀ s : ℂ,
          ElkiesAnalyticInterface.P (K28Backward.classQuadraticH κ) s =
            ElkiesAnalyticInterface.P K28Cubic.K s *
              New.entireRayHeckeL K28Cubic.K χ s) ∧
        ∀ {s : ℂ}, 31 / 32 < s.re → New.entireRayHeckeL K28Cubic.K χ s ≠ 0 := by
  rcases k28_twoSpan_or_quadraticClassCharacter T with h | h
  · exact Or.inl h
  · obtain ⟨κ, hκ2, hκ, hκsmall⟩ := h
    obtain ⟨m, hm, χ, hmtop, hχnon, hprime, hL, hzero⟩ :=
      K28Backward.k28_ray_class_nonvanishing_of_re_gt hκ2 hκ
    have hfactor := K28Backward.k28_classQuadraticH_poleRemovedZeta_factorization hκ2 hκ
    refine Or.inr ⟨κ, m, hm, χ, hκ2, hκ, hmtop, hχnon,
      K28Backward.finrank_classQuadraticH hκ2 hκ,
      K28Backward.k28_isTotallyReal_classQuadraticH κ, ?_, hL, ?_, hzero⟩
    · intro v hv
      rw [hprime v, hκsmall v hv]
      simp
    · intro s
      rw [hL]
      exact hfactor s

/-- The original `200440` statement as a specialization. -/
theorem k28_200440_twoSpan_or_zeroFreeRayClassObstructor :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' smallPrimeClasses K28Cubic.K 200440) = ⊤ ∨
      ∃ (κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ)
        (m : Ideal (𝓞 K28Cubic.K)) (_ : m ≠ ⊥)
        (χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m),
        κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧ m = ⊤ ∧ ¬ χ.IsPrincipal ∧
        Module.finrank K28Cubic.K (K28Backward.classQuadraticH κ) = 2 ∧
        NumberField.IsTotallyReal (K28Backward.classQuadraticH κ) ∧
        (∀ v : New.FinPlace K28Cubic.K,
          v.asIdeal.absNorm < 200440 → χ v.asIdeal = 1) ∧
        New.entireRayHeckeL K28Cubic.K χ =
          New.QZChar.artinHeckeL (K28Backward.galoisQZOfClassCharacter κ) ∧
        (∀ s : ℂ,
          ElkiesAnalyticInterface.P (K28Backward.classQuadraticH κ) s =
            ElkiesAnalyticInterface.P K28Cubic.K s *
              New.entireRayHeckeL K28Cubic.K χ s) ∧
        ∀ {s : ℂ}, 31 / 32 < s.re → New.entireRayHeckeL K28Cubic.K χ s ≠ 0 :=
  k28_twoSpan_or_zeroFreeRayClassObstructor 200440

#print sig k28_twoSpan_or_zeroFreeRayClassObstructor
#print sig k28_200440_twoSpan_or_zeroFreeRayClassObstructor
#print axioms k28_200440_twoSpan_or_zeroFreeRayClassObstructor
assert_axioms_only k28_twoSpan_or_zeroFreeRayClassObstructor

end
end Elkies28.BDFExact
