import NonScalar.ShardRowSupport
import NonScalar.QuadraticDivisibleLocal

/-!
# Extended-coordinate wrappers for divisible seven and thirteen rows

The retained degree-one places at columns eight and ten and the auxiliary
quadratic places are identified with the places used by
`QuadraticDivisibleLocal`.  The four public local wrappers accept arbitrary
integral `a,b` and the same explicit arithmetic and exact-norm hypotheses as
that module; generated rows supply only literal certificates.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.DivisibleShardSupport

open Elkies28 Elkies28.K28RowSixteen
open Elkies28.NonScalar Elkies28.NonScalar.ClassRowFinal
open Elkies28.K28SmallResidueTwo
open Elkies28.NonScalar.QuadraticScaledLocal

noncomputable section

set_option maxRecDepth 1000000

private theorem seven_vOne_eq_column008 :
    Seven.vOne = Elkies28.K28Special.column008.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact Seven.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28PrimeSeven.eta 7
      (Elkies28.K28Special.Qadd 4)
      Elkies28.K28PrimeSeven.not_seven_dvd_exponent_eta
      Elkies28.K28Special.Seven.mem4).symm

private theorem thirteen_vOne_eq_column010 :
    Thirteen.vOne = Elkies28.K28Special.column010.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact Thirteen.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28EtaGenerator.eta 13
      (Elkies28.K28Special.Qadd 9)
      Elkies28.K28PrimeElevenThirteen.Thirteen.not_dvd_exponent
      Elkies28.K28Special.Thirteen.mem9).symm

/-- Retained column eight is the degree-one place above seven. -/
theorem extendedPrime_sevenLinear_eq_vOne :
    extendedPrime ⟨8, by decide⟩ = Seven.vOne := by
  rw [ShardRowSupport.extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00008]
  exact seven_vOne_eq_column008

/-- Retained column ten is the degree-one place above thirteen. -/
theorem extendedPrime_thirteenLinear_eq_vOne :
    extendedPrime ⟨10, by decide⟩ = Thirteen.vOne := by
  rw [ShardRowSupport.extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00010]
  exact thirteen_vOne_eq_column010

/-- Auxiliary coordinate 92638 is the quadratic place above seven. -/
theorem extendedPrime_sevenQuadratic_eq_vTwo :
    extendedPrime ⟨92638, by decide⟩ = Seven.vTwo :=
  ClassRowFinal.extendedPrime_aux_92638

/-- Auxiliary coordinate 92640 is the quadratic place above thirteen. -/
theorem extendedPrime_thirteenQuadratic_eq_vTwo :
    extendedPrime ⟨92640, by decide⟩ = Thirteen.vTwo :=
  ClassRowFinal.extendedPrime_aux_92640

/-- Divisible arbitrary-row degree-one local certificate at column eight. -/
theorem sevenLinear_pow_dvd_span_of_divisible (a b : ℤ)
    (hb : (7 : ℤ) ∣ b) (hs : (7 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(7 : ℤ) ^ 2 ∣ midResidue a b 3)
    (hN : 7 ^ 5 ∣ (Ideal.span {scaledRaw a b}).absNorm)
    (hN' : ¬7 ^ 6 ∣ (Ideal.span {scaledRaw a b}).absNorm) :
    (extendedPrime ⟨8, by decide⟩).asIdeal ^ 1 ∣ Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_sevenLinear_eq_vOne]
  exact Ideal.dvd_span_singleton.mpr
    (QuadraticDivisibleLocal.seven_scaledRaw_exact_of_divisible
      a b hb hs hx hcert hN hN').1

/-- Divisible arbitrary-row quadratic local certificate at coordinate 92638. -/
theorem sevenQuadratic_sq_dvd_span_of_divisible (a b : ℤ)
    (hb : (7 : ℤ) ∣ b) (hs : (7 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(7 : ℤ) ^ 2 ∣ midResidue a b 3)
    (hN : 7 ^ 5 ∣ (Ideal.span {scaledRaw a b}).absNorm)
    (hN' : ¬7 ^ 6 ∣ (Ideal.span {scaledRaw a b}).absNorm) :
    (extendedPrime ⟨92638, by decide⟩).asIdeal ^ 2 ∣
      Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_sevenQuadratic_eq_vTwo]
  exact QuadraticDivisibleLocal.seven_quadratic_sq_dvd_span_of_divisible
    a b hb hs hx hcert hN hN'

/-- Divisible arbitrary-row degree-one local certificate at column ten. -/
theorem thirteenLinear_pow_dvd_span_of_divisible (a b : ℤ)
    (hb : (13 : ℤ) ∣ b) (hs : (13 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(13 : ℤ) ^ 2 ∣ midResidue a b 4)
    (hN : 13 ^ 5 ∣ (Ideal.span {scaledRaw a b}).absNorm)
    (hN' : ¬13 ^ 6 ∣ (Ideal.span {scaledRaw a b}).absNorm) :
    (extendedPrime ⟨10, by decide⟩).asIdeal ^ 1 ∣ Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_thirteenLinear_eq_vOne]
  exact Ideal.dvd_span_singleton.mpr
    (QuadraticDivisibleLocal.thirteen_scaledRaw_exact_of_divisible
      a b hb hs hx hcert hN hN').1

/-- Divisible arbitrary-row quadratic local certificate at coordinate 92640. -/
theorem thirteenQuadratic_sq_dvd_span_of_divisible (a b : ℤ)
    (hb : (13 : ℤ) ∣ b) (hs : (13 : ℤ) ∣ a * K28Cubic.c1 - b * K28Cubic.k)
    (hx : scaledRaw a b ≠ 0)
    (hcert : ¬(13 : ℤ) ^ 2 ∣ midResidue a b 4)
    (hN : 13 ^ 5 ∣ (Ideal.span {scaledRaw a b}).absNorm)
    (hN' : ¬13 ^ 6 ∣ (Ideal.span {scaledRaw a b}).absNorm) :
    (extendedPrime ⟨92640, by decide⟩).asIdeal ^ 2 ∣
      Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_thirteenQuadratic_eq_vTwo]
  exact QuadraticDivisibleLocal.thirteen_quadratic_sq_dvd_span_of_divisible
    a b hb hs hx hcert hN hN'

#print axioms extendedPrime_sevenLinear_eq_vOne
#print axioms extendedPrime_thirteenLinear_eq_vOne
#print axioms extendedPrime_sevenQuadratic_eq_vTwo
#print axioms extendedPrime_thirteenQuadratic_eq_vTwo
#print axioms sevenLinear_pow_dvd_span_of_divisible
#print axioms sevenQuadratic_sq_dvd_span_of_divisible
#print axioms thirteenLinear_pow_dvd_span_of_divisible
#print axioms thirteenQuadratic_sq_dvd_span_of_divisible

end
end Elkies28.NonScalar.DivisibleShardSupport
