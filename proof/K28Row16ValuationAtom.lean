import K28ValuationAtoms

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ValuationAtoms.Row16

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28CompactRoot
open Elkies28.K28RawPrincipalRelations
open Elkies28.K28RootDatum
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28ValuationAtoms

/-- Literal `a` coefficient of the genuinely non-scalar raw row 16; `b = 1`. -/
private def a0 : ℤ := -14788602452739
private theorem hab0 : a0 ≠ 0 ∨ (1 : ℤ) ≠ 0 := Or.inr one_ne_zero
private def d0 : Datum := Elkies28.K28R000.datum004
private theorem hcol0 : d0.rawColumn < 92945 := by
  norm_num [d0, Elkies28.K28R000.datum004]
private def c0 : RootCert := certOfDatum d0 hcol0

private theorem hb0 : ¬ (c0.p : ℤ) ∣ (1 : ℤ) := by
  norm_num [c0, d0, certOfDatum, Elkies28.K28R000.datum004]

private theorem hr0 : (a0 : ZMod c0.p) + (1 : ZMod c0.p) * c0.r = 0 := by
  change (a0 : ZMod 41) + (1 : ZMod 41) * (21 : ZMod 41) = 0
  norm_num [a0]
  decide +kernel

private theorem scaled_eq_row16 : Elkies28.K28RowSixteen.scaledRaw a0 1 =
    Elkies28.K28RowSixteen.row16 := by
  simpa [a0] using Elkies28.K28RowSixteen.row16_eq_scaledRaw.symm

/-- The norm is divisible by 41 exactly to the first power, not merely to an
unspecified positive power. -/
private theorem he0 : c0.p ^ 1 ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a0 1)).natAbs := by
  change (41 : ℕ) ^ 1 ∣ (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a0 1)).natAbs
  rw [scaled_eq_row16, Elkies28.K28RowSixteen.norm_row16]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    K28Cubic.cubA, K28Cubic.cubC]

private theorem he1 : ¬ c0.p ^ (1 + 1) ∣
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a0 1)).natAbs := by
  change ¬ (41 : ℕ) ^ 2 ∣ (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a0 1)).natAbs
  rw [scaled_eq_row16, Elkies28.K28RowSixteen.norm_row16]
  norm_num [Elkies28.K28RowSixteen.row16Norm, Elkies28.K28RowSixteen.row16Constant,
    K28Cubic.cubA, K28Cubic.cubC]

private theorem raw_at_c0 : rawPrincipalExponents a0 1 hab0 (primeOfCert c0) = 1 :=
  rawPrincipalExponents_primeOfCert_of_norm a0 1 hab0 c0 hb0 hr0 1 he0 he1

private theorem scaled_at_c0 : scaledRawExponents a0 1 hab0 (primeOfCert c0) = 1 :=
  scaledRawExponents_primeOfCert_of_norm a0 1 hab0 c0 hb0 hr0 1 he0 he1

/-- Retained column 19 is definitionally the actual ordinary prime labelled by
raw `41 r21`; this is not a substituted abstract prime interface. -/
theorem ordinaryPrime_19 : ordinaryPrime ⟨19, by decide⟩ = d0.primeIdeal := by
  rfl

/-- Literal signed entry at zero-based row 16 and retained column 19. -/
theorem fullData_16_19 : FullData.A ⟨16, by decide⟩ ⟨19, by decide⟩ = 1 := by
  decide +kernel

/-- Raw fractional-ideal valuation versus the actual `FullData.A` atom. -/
theorem raw_valuation_eq_fullData :
    rawPrincipalExponents a0 1 hab0 (ordinaryPrime ⟨19, by decide⟩) =
      FullData.A ⟨16, by decide⟩ ⟨19, by decide⟩ := by
  rw [ordinaryPrime_19, ← primeOfCert_certOfDatum d0 hcol0, fullData_16_19]
  exact raw_at_c0

/-- Integral scaled valuation versus the same actual `FullData.A` atom. -/
theorem scaled_valuation_eq_fullData :
    scaledRawExponents a0 1 hab0 (ordinaryPrime ⟨19, by decide⟩) =
      FullData.A ⟨16, by decide⟩ ⟨19, by decide⟩ := by
  rw [ordinaryPrime_19, ← primeOfCert_certOfDatum d0 hcol0, fullData_16_19]
  exact scaled_at_c0

end
end Elkies28.K28ValuationAtoms.Row16

#print sig Elkies28.K28ValuationAtoms.Row16.ordinaryPrime_19
#print sig Elkies28.K28ValuationAtoms.Row16.fullData_16_19
#print sig Elkies28.K28ValuationAtoms.Row16.raw_valuation_eq_fullData
#print sig Elkies28.K28ValuationAtoms.Row16.scaled_valuation_eq_fullData
#print axioms Elkies28.K28ValuationAtoms.Row16.ordinaryPrime_19
#print axioms Elkies28.K28ValuationAtoms.Row16.fullData_16_19
#print axioms Elkies28.K28ValuationAtoms.Row16.raw_valuation_eq_fullData
#print axioms Elkies28.K28ValuationAtoms.Row16.scaled_valuation_eq_fullData
