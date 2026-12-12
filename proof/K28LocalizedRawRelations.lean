import K28ValuationAtoms
import K28Audit.AxiomCheck
import K28RawPrimeLookupFinal
import K28OrdinaryPresentation

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedRawRelations

noncomputable section

open Elkies28.K28RawPrincipalRelations
open Elkies28.K28RawKummer
open Elkies28.K28RawPrimeLookup
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28RootDatum
open Elkies28.K28Column

/-- The raw principal exponent is the valuation of the fixed integral scaling
minus that of c1, at every prime (including small/bad and uncertified primes). -/
theorem rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    rawPrincipalExponents a b hab v = scaledRawExponents a b hab v -
      FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K)) := by
  have hc0 : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (c1Unit : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hr0 : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (rawUnit a b hab : K28Cubic.K) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Units.ne_zero _)
  have hprod : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (scaledRawUnit a b hab : K28Cubic.K) =
        FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K) *
          FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (rawUnit a b hab : K28Cubic.K) := by
    rw [← map_mul]
    rfl
  have hmul := congrArg (FractionalIdeal.count K28Cubic.K v) hprod
  rw [FractionalIdeal.count_mul K28Cubic.K _ hc0 hr0,
    spanSingleton_scaledRawUnit] at hmul
  rw [scaledRawExponents_apply, rawPrincipalExponents_apply]
  change FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (rawUnit a b hab : K28Cubic.K)) =
      FractionalIdeal.count K28Cubic.K v
        ((Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b} :
          Ideal (𝓞 K28Cubic.K)) : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) - _
  omega

/-- Direct raw-prime identification from an ordinary datum's membership. -/
theorem rawPrime_ofDatum_of_mem (d : Datum)
    (hc : K28Column.ofDatum d ∈ rawData) (i : Fin 92945)
    (hi : d.rawColumn = i.val) : rawPrime i = d.primeIdeal := by
  rw [K28RawPrimeLookup.rawPrime_of_mem hc i hi]
  rfl

open Elkies28.K28UniversalPrincipalRelations

/-- Actual principally-valued coordinates, together with zero off their given
finite support, give exactly an ordinaryPi relation.  No prime injectivity or
completeness of the integral kernel is required. -/
theorem ordinaryPi_eq_zero_of_principalExponents_eq_finsupp
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hprime : ∀ j, ordinaryPrime j = prime j)
    (row : Fin 92638 → ℤ) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (h : rawPrincipalExponents a b hab =
      Elkies28.K28UniversalPrincipalRelations.finiteExponents prime row) :
    ordinaryPi row = 0 := by
  have hzero := Elkies28.K28UniversalPrincipalRelations.finitePi_eq_zero_of_principalExponents_eq
    prime row (rawUnit a b hab) h
  rw [ordinaryPi_apply]
  simpa only [Elkies28.K28UniversalPrincipalRelations.finitePi_apply,
    ordinaryClass, hprime] using hzero

/-- With injectivity of the ordinary prime family, local valuation equalities
and zero off-support suffice; neither a list equality nor generated-kernel
completeness is hidden here. -/
theorem ordinaryPi_eq_zero_of_principalExponents_eq
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hprime : ∀ j, ordinaryPrime j = prime j)
    (row : Fin 92638 → ℤ) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hsupp : ∀ v ∉ Set.range prime, rawPrincipalExponents a b hab v = 0)
    (hinj : Function.Injective prime)
    (hrow : ∀ j, row j = rawPrincipalExponents a b hab (prime j)) :
    ordinaryPi row = 0 := by
  apply ordinaryPi_eq_zero_of_principalExponents_eq_finsupp prime hprime row a b hab
  ext v
  by_cases hv : v ∈ Set.range prime
  · obtain ⟨j, rfl⟩ := hv
    simp only [rawPrincipalExponents, finiteExponents_apply_of_injective hinj, hrow]
  · rw [hsupp v hv, finiteExponents_apply_of_notMem_range _ _ _ hv]

/-- This file deliberately supplies semantics for individual rows, not a
package claiming that all 149155 rows have been evaluated. -/
example : K28ValuationAtoms.rawPrincipalExponents_datum_eq_norm_factorization =
    K28ValuationAtoms.rawPrincipalExponents_datum_eq_norm_factorization := rfl

end
end Elkies28.K28LocalizedRawRelations

#print sig Elkies28.K28LocalizedRawRelations.rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit
#print sig Elkies28.K28LocalizedRawRelations.rawPrime_ofDatum_of_mem
#print axioms Elkies28.K28LocalizedRawRelations.rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit
#print axioms Elkies28.K28LocalizedRawRelations.rawPrime_ofDatum_of_mem
#print sig Elkies28.K28LocalizedRawRelations.ordinaryPi_eq_zero_of_principalExponents_eq_finsupp
#print sig Elkies28.K28LocalizedRawRelations.ordinaryPi_eq_zero_of_principalExponents_eq
#print axioms Elkies28.K28LocalizedRawRelations.ordinaryPi_eq_zero_of_principalExponents_eq_finsupp
#print axioms Elkies28.K28LocalizedRawRelations.ordinaryPi_eq_zero_of_principalExponents_eq

assert_axioms_only Elkies28.K28LocalizedRawRelations.rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit
assert_axioms_only Elkies28.K28LocalizedRawRelations.rawPrime_ofDatum_of_mem
assert_axioms_only Elkies28.K28LocalizedRawRelations.ordinaryPi_eq_zero_of_principalExponents_eq_finsupp
assert_axioms_only Elkies28.K28LocalizedRawRelations.ordinaryPi_eq_zero_of_principalExponents_eq
