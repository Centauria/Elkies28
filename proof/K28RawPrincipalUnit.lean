import K28DatumRawResidue
import K28Audit.AxiomCheck

/-!
# Global units represented by signed raw-generator products

These results use an explicit ideal equality, not only local membership.
No full matrix left kernel, class-number, ordinary generation, or regulator
assumption occurs in the statements.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors BigOperators WithZero

namespace Elkies28.K28RawPrincipalRelations

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28RootDatum
open Elkies28.K28LocalResidueCharacter

/-- An exact ideal triviality certificate is equivalently an actual ring
unit participating in the signed raw family. -/
theorem rawFamily_global_unit_iff {ι : Type*} [Fintype ι]
    (a b : ι → ℤ) (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0) (e : ι → ℤ) :
    (∃ v : (𝓞 K28Cubic.K)ˣ, fieldUnitOfAlgebraUnit v =
      familyElement (fun i => rawUnit (a i) (b i) (hab i)) e) ↔
    FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (familyElement (fun i => rawUnit (a i) (b i) (hab i)) e : K28Cubic.K) = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    rw [← hv]
    exact (FractionalIdeal.spanSingleton_eq_one_iff
      (Units.ne_zero (fieldUnitOfAlgebraUnit v : K28Cubic.Kˣ))).mpr ⟨v, rfl⟩
  · intro hu
    obtain ⟨v, hv⟩ := (FractionalIdeal.spanSingleton_eq_one_iff
      (Units.ne_zero (familyElement (fun i => rawUnit (a i) (b i) (hab i)) e))).mp hu
    exact ⟨v, Units.ext hv⟩

/-- A trivial principal fractional ideal forces each signed raw family to
lie in the true local valuation-unit carrier. -/
theorem rawFamily_mem_primeUnitCarrier_of_spanSingleton_eq_one
    {ι : Type*} [Fintype ι] (P : HeightOneSpectrum (𝓞 K28Cubic.K))
    (a b : ι → ℤ) (hab : ∀ i, a i ≠ 0 ∨ b i ≠ 0) (e : ι → ℤ)
    (hu : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (familyElement (fun i => rawUnit (a i) (b i) (hab i)) e : K28Cubic.K) = 1) :
    familyElement (fun i => rawUnit (a i) (b i) (hab i)) e ∈
      primeUnitCarrier (K := K28Cubic.K) P := by
  obtain ⟨v, hv⟩ := (rawFamily_global_unit_iff a b hab e).mpr hu
  rw [← hv]
  exact fieldUnitOfAlgebraUnit_mem_primeUnitCarrier P v

#print sig Elkies28.K28RawPrincipalRelations.rawFamily_mem_primeUnitCarrier_of_spanSingleton_eq_one
#print sig Elkies28.K28RawPrincipalRelations.rawFamily_global_unit_iff
#print axioms Elkies28.K28RawPrincipalRelations.rawFamily_mem_primeUnitCarrier_of_spanSingleton_eq_one
#print axioms Elkies28.K28RawPrincipalRelations.rawFamily_global_unit_iff
assert_axioms_only Elkies28.K28RawPrincipalRelations.rawFamily_global_unit_iff
  Elkies28.K28RawPrincipalRelations.rawFamily_mem_primeUnitCarrier_of_spanSingleton_eq_one

end
end Elkies28.K28RawPrincipalRelations
