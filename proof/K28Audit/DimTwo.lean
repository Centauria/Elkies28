import K28FinalDimTwo

/-!
# Audit pin: the two actual localized class characters and their evaluations

`chi110_actualFunctional` and `chi101_actualFunctional` are the genuine
`ZMod 2`-linear class characters obtained from the two actual Kummer units after
the small-place descent.  Their values on the three real large ramified classes
`(20650099, P1, P2)` are `(1,0,1)` and `(1,1,0)`; in particular the two
functionals are different (`110 ≠ 101`), which is the input of the independence
argument in `K28Audit.Independence`.
-/

open scoped NumberField BigOperators Pointwise
open NumberField IsDedekindDomain

namespace K28Audit
namespace DimTwo

open Elkies28.K28Final Elkies28.LargeRamifiedFactorCover

noncomputable section

/-- The first genuine localized class character. -/
theorem chi110_eval (i : Fin 3) :
    chi110_actualFunctional (largeRamifiedClass i) = ![1, 0, 1] i :=
  chi110_actual_eval i

/-- The second genuine localized class character. -/
theorem chi101_eval (i : Fin 3) :
    chi101_actualFunctional (largeRamifiedClass i) = ![1, 1, 0] i :=
  chi101_actual_eval i

/-- The two functionals are different: pattern `110` versus pattern `101`. -/
theorem chi110_ne_chi101 :
    (fun i : Fin 3 => chi110_actualFunctional (largeRamifiedClass i)) ≠
      (fun i : Fin 3 => chi101_actualFunctional (largeRamifiedClass i)) := by
  intro h
  have h1 := congrFun h 1
  simp only [chi110_eval, chi101_eval] at h1
  exact absurd h1 (by decide)

/-- Type pin: both functionals are `ZMod 2`-linear maps out of the real
mod-two class group. -/
example : Elkies28.LargeRamifiedDimTwo.ModTwoClassGroup →ₗ[ZMod 2] ZMod 2 :=
  chi110_actualFunctional

example : Elkies28.LargeRamifiedDimTwo.ModTwoClassGroup →ₗ[ZMod 2] ZMod 2 :=
  chi101_actualFunctional

/-- The strict dimension equality on the real span. -/
theorem dimW_eq_two : Module.finrank (ZMod 2) largeRamifiedW = 2 :=
  Elkies28.K28Final.dimW_eq_two

/-- The complete audited statement: strict dimension and both evaluation
patterns, on the actual K28 classes. -/
theorem dimW_eq_two_and_patterns :
    Module.finrank (ZMod 2) largeRamifiedW = 2 ∧
      (∀ i : Fin 3, chi110_actualFunctional (largeRamifiedClass i) = ![1, 0, 1] i) ∧
      (∀ i : Fin 3, chi101_actualFunctional (largeRamifiedClass i) = ![1, 1, 0] i) :=
  ⟨dimW_eq_two, chi110_eval, chi101_eval⟩

#print sig chi110_eval
#print sig chi101_eval
#print sig chi110_ne_chi101
#print sig dimW_eq_two
#print sig dimW_eq_two_and_patterns
#print sig chi110_actualFunctional
#print sig chi101_actualFunctional

end

end DimTwo
end K28Audit
