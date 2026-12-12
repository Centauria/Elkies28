import K28ConcreteUnitSquareCover
import K28Audit.AxiomCheck
import K28DatumRawResidue
import K28UnitCharacterCover

/-! # Finite quadratic evaluation and the two-primary input to unit saturation

Every local residue character below is defined on a genuine valuation-unit
subgroup at a height-one prime.  More than coprimality is not inferred from
odd-prime characters.  Instead the seven nonzero signed binary products are
required to have value `-1` at one of a finite family of quadratic characters;
this is the exact arithmetic input for square-class independence.

There are no concrete input units, numerical saturation assertions, regulator
or class-number hypotheses in this module. -/

open NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28UnitSaturationOfEval
noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters
open Elkies28.K28UnitSquareCover
open Elkies28.K28RealUnitSquareCover
open Elkies28.K28ConcreteUnitSquareCover
open Elkies28.K28LocalResidueCharacter
open Elkies28.K28UnitCharacterCover

local instance primeFact
    (L : PrimeLocalCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)) :
    Fact L.p.Prime := L.prime

/-- Finite prime-indexed local characters on the seven signed binary products.
The natural prime and its `Fact` instance are already part of the supplied
`PrimeLocalCharacter`, so this interface does not assume any impossible ring
homomorphism from `K`. -/
def finiteQuadraticCharacterSeparation
    {ι : Type*} [Fintype ι]
    (Q : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (L : ι → PrimeLocalCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K))
    (hcarrier : ∀ a, (L a).residue.carrier = primeUnitCarrier (K := K28Cubic.K) (Q a))
    (v : Fin 2 → (𝓞 K28Cubic.K)ˣ) : Prop :=
  ∀ c : Fin 3 → ZMod 2, c ≠ 0 → ∃ a, let _ : Fact (L a).p.Prime := (L a).prime
    (L a).residue.eval
      ⟨fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
        (unitRepresentativeProduct (signedUnitFamily v) (binaryExponent c)),
        (L a).residue.integral_unit_mem _⟩ = -1

/-- A binary product splitting globally is contraindicated by `-1` evaluation
at a valuation-unit character, since square-root closure also applies to the
claimed field root. -/
theorem not_square_of_primeUnitCarrier_eval_neg_one
    (p : ℕ) [Fact p.Prime]
    (L : LocalResidueCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) (ZMod p))
    (Q : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hQ : L.carrier = primeUnitCarrier (K := K28Cubic.K) Q)
    (b : (𝓞 K28Cubic.K)ˣ)
    (hb : L.eval ⟨fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) b,
      L.integral_unit_mem b⟩ = -1) :
    ¬ ∃ z : K28Cubic.Kˣ, fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) b = z ^ 2 := by
  rintro ⟨z, hz⟩
  have hsq : z ^ 2 ∈ L.carrier := by
    rw [← hz]
    exact L.integral_unit_mem b
  have hzr : z ∈ L.carrier := L.square_root_mem z hsq
  have he : L.eval ⟨fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) b,
      L.integral_unit_mem b⟩ = L.eval (1 : L.carrier) := by
    apply L.eval_eq_of_eq_mul_square _ _ z hzr
    simpa using hz
  have hone : L.eval (1 : L.carrier) = 1 := by
    simp [LocalResidueCharacter.eval]
  apply (by omega : (-1 : ℤ) ≠ 1)
  calc (-1 : ℤ) = L.eval ⟨fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) b, L.integral_unit_mem b⟩ := hb.symm
    _ = 1 := he.trans hone

/-- The finite -1 evaluation certificate literally proves all seven signed
nonsquare conditions needed by the rank-two field-square cover. -/
theorem binaryFieldSquareIndependent_of_finiteQuadraticCharacterSeparation
    {ι : Type*} [Fintype ι]
    (Q : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (L : ι → PrimeLocalCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K))
    (hcarrier : ∀ a, (L a).residue.carrier = primeUnitCarrier (K := K28Cubic.K) (Q a))
    (v : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hsep : finiteQuadraticCharacterSeparation Q L hcarrier v) :
    binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (signedUnitFamily v) := by
  intro c hc
  obtain ⟨a, ha⟩ := hsep c hc
  letI : Fact (L a).p.Prime := (L a).prime
  exact not_square_of_primeUnitCarrier_eval_neg_one (L a).p (L a).residue
    (Q a) (hcarrier a) (unitRepresentativeProduct (signedUnitFamily v)
      (binaryExponent c)) ha

/-- The finite certificate implies the exact free rank-two two-saturation
input, using the already proved Dirichlet square-class comparison. -/
theorem freeUnitSquareClassSpan_of_finiteQuadraticCharacterSeparation
    {ι : Type*} [Fintype ι]
    (Q : ι → HeightOneSpectrum (𝓞 K28Cubic.K))
    (L : ι → PrimeLocalCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K))
    (hcarrier : ∀ a, (L a).residue.carrier = primeUnitCarrier (K := K28Cubic.K) (Q a))
    (v : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hsep : finiteQuadraticCharacterSeparation Q L hcarrier v) :
    freeUnitSquareClassSpan v :=
  freeUnitSquareClassSpan_of_binaryFieldSquareIndependent v
    (binaryFieldSquareIndependent_of_finiteQuadraticCharacterSeparation
      Q L hcarrier v hsep)

#print sig Elkies28.K28UnitSaturationOfEval.not_square_of_primeUnitCarrier_eval_neg_one
#print sig Elkies28.K28UnitSaturationOfEval.binaryFieldSquareIndependent_of_finiteQuadraticCharacterSeparation
#print sig Elkies28.K28UnitSaturationOfEval.freeUnitSquareClassSpan_of_finiteQuadraticCharacterSeparation
assert_axioms_only Elkies28.K28UnitSaturationOfEval.not_square_of_primeUnitCarrier_eval_neg_one
  Elkies28.K28UnitSaturationOfEval.binaryFieldSquareIndependent_of_finiteQuadraticCharacterSeparation
  Elkies28.K28UnitSaturationOfEval.freeUnitSquareClassSpan_of_finiteQuadraticCharacterSeparation

end
end Elkies28.K28UnitSaturationOfEval

#print axioms Elkies28.K28UnitSaturationOfEval.not_square_of_primeUnitCarrier_eval_neg_one
#print axioms Elkies28.K28UnitSaturationOfEval.binaryFieldSquareIndependent_of_finiteQuadraticCharacterSeparation
#print axioms Elkies28.K28UnitSaturationOfEval.freeUnitSquareClassSpan_of_finiteQuadraticCharacterSeparation
#print axioms Elkies28.K28ConcreteUnitSquareCover.binaryUnitSquareCover_signedUnitFamily_of_binaryFieldSquareIndependent
