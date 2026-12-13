import K28LocalizedObstruction
import K28QuadraticPositivity
import K28QuadraticSplitting
import K28Audit.AxiomCheck

open scoped NumberField Classical
open New NumberField IsDedekindDomain IntermediateField K28Backward
open Elkies28.K28OrdinaryPresentation

noncomputable section

namespace Elkies28.K28LocalizedKummerObstruction

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- A nonzero localized evaluation-kernel character gives a genuine ordinary
Kummer obstruction, in the original K28 field.  It comes with a radical and its
quadratic fixed field, complete positivity, even odd-place valuations, and
local squares at both the actual small places and every retained ordinary
prime.  The small and retained prime conditions are genuinely transported;
this does not assume generation or zero of the evaluation kernel. -/
theorem exists_kummer_obstructor_of_mem_ker
    (χ : Elkies28.K28LocalizedMod2Characters.Character)
    (hχ : χ ≠ 0)
    (hχker : χ ∈ LinearMap.ker
      Elkies28.K28LocalizedMod2Characters.characterEvaluation) :
    ∃ κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ,
      ∃ a : K28Cubic.Kˣ, ∃ α : classQuadraticH κ,
      κ ^ (2 : ℕ) = 1 ∧ κ ≠ 1 ∧
      α ^ (2 : ℕ) = algebraMap K28Cubic.K (classQuadraticH κ) a.val ∧
      K28Cubic.K⟮α⟯ = ⊤ ∧
      galoisQZOfClassCharacter κ = New.quadQZChar a ∧
      New.IsTotallyPositive a.val ∧
      (∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
        (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal →
          Even (v.valuation K28Cubic.K a.val).log) ∧
      (∀ v : HeightOneSpectrum (𝓞 K28Cubic.K),
        v ∈ Elkies28.K28ActualKummerCharacter.smallKPlaces →
          IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)) ∧
      ∀ j : Fin 92638,
        IsSquare (algebraMap K28Cubic.K
          (New.LocField (ordinaryPrime j)) a.val) := by
  obtain ⟨κ, hκ2, hκne, hsmall, hretained⟩ :=
    Elkies28.K28LocalizedObstruction.exists_ordinary_quadratic_obstructor_of_mem_ker
      χ hχ hχker
  obtain ⟨α, a, hα, hαtop⟩ :=
    K28Backward.exists_kummer_radical_of_nontrivial κ hκ2 hκne
  refine ⟨κ, a, α, hκ2, hκne, hα, hαtop, ?_,
    K28Backward.isTotallyPositive_of_classCharacter hκ2 hα hαtop,
    (fun v hv => K28Backward.even_valuation_of_classCharacter hκ2 hα hαtop hv), ?_, ?_⟩
  · exact K28Backward.galoisQZOfClassCharacter_eq_quadQZChar
      hκ2 hα hαtop
  · intro v hv
    exact K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted
      hκ2 hα hαtop (hsmall v hv)
  · intro j
    exact K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted
      hκ2 hα hαtop (hretained j)

#print sig Elkies28.K28LocalizedKummerObstruction.exists_kummer_obstructor_of_mem_ker
assert_axioms_only Elkies28.K28LocalizedKummerObstruction.exists_kummer_obstructor_of_mem_ker

end Elkies28.K28LocalizedKummerObstruction
