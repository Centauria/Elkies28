import K28LocalizedRawRelations
import K28Audit.AxiomCheck
import K28Row16ValuationAtom
import K28LinearFactorNorm
import K28RowSixteenNorm
import RawRoot.C01792
import roots.K28R009

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Elkies28.K28LocalizedNonScalarPilot
noncomputable section
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors
open Elkies28.K28OrdinaryPresentation Elkies28.K28PrimeThree
open Elkies28.K28CompactRoot Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations Elkies28.K28LocalizedRawRelations
open Elkies28.K28ValuationAtoms Elkies28.K28RootDatum

private def a0 : ℤ := -14793034398038
private def b0 : ℤ := 3
private theorem hab0 : a0 ≠ 0 ∨ b0 ≠ 0 := Or.inr (by decide : b0 ≠ 0)

/-- The raw element carries its full principal-ideal denominator correction at
all primes, not merely unramified or good primes. -/
theorem row0_raw_sub_count_c1 (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    rawPrincipalExponents a0 b0 hab0 v = scaledRawExponents a0 b0 hab0 v -
      FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K)) :=
  rawPrincipalExponents_eq_scaledRawExponents_sub_count_c1Unit a0 b0 hab0 v

/-- The integral numerator and its exact norm used by the factor certificate. -/
private def u0 : ℤ := a0 * K28Cubic.c1 - b0 * K28Cubic.k
private def row0Integral : 𝓞 K28Cubic.K := (u0 : 𝓞 K28Cubic.K) - (b0 : 𝓞 K28Cubic.K) * theta
private theorem row0Integral_eq_scaledRaw : row0Integral = Elkies28.K28RowSixteen.scaledRaw a0 b0 := by
  rfl

private theorem norm_row0Integral : Algebra.norm ℤ row0Integral =
    Elkies28.K28LinearFactorNorm.linearNorm u0 b0 := by
  exact Elkies28.K28LinearFactorNorm.norm_sub_mul_theta u0 b0

/-- Exact generic prime certificate: not merely agreement with raw numerals. -/
def row0_p16607_cert : RootCert := cert01792 110

private theorem row0_p16607_hb : ¬(row0_p16607_cert.p : ℤ) ∣ b0 := by
  norm_num [row0_p16607_cert, b0, cert01792]

private theorem row0_p16607_hr :
    (a0 : ZMod row0_p16607_cert.p) + (b0 : ZMod row0_p16607_cert.p) * row0_p16607_cert.r = 0 := by
  change (a0 : ZMod 16607) + (b0 : ZMod 16607) * 6359 = 0
  norm_num [a0, b0]
  decide +kernel

theorem row0_raw_at_16607 :
    rawPrincipalExponents a0 b0 hab0 (primeOfCert row0_p16607_cert) = 1 := by
  apply rawPrincipalExponents_primeOfCert_of_norm a0 b0 hab0 row0_p16607_cert
    row0_p16607_hb row0_p16607_hr
  · rw [← row0Integral_eq_scaledRaw, norm_row0Integral]
    norm_num [a0, b0, u0, row0_p16607_cert, cert01792,
      K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC,
      Elkies28.K28LinearFactorNorm.linearNorm]
  · rw [← row0Integral_eq_scaledRaw, norm_row0Integral]
    norm_num [a0, b0, u0, row0_p16607_cert, cert01792,
      K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC,
      Elkies28.K28LinearFactorNorm.linearNorm]

theorem row0_p16607_cert_original : row0_p16607_cert.original = (1917 : Fin 92945) := by
  rfl

/-- At this good prime the raw exponent is exactly the norm-filtration
exponent.  The actual polar count of `c1Unit` at `primeOfCert` is zero;
consequently this avoids importing any `p ∤ c1` assumption into the proof. -/
theorem row0_scaled_at_16607_and_count_c1_zero :
    scaledRawExponents a0 b0 hab0 (primeOfCert row0_p16607_cert) = 1 ∧
    FractionalIdeal.count K28Cubic.K (primeOfCert row0_p16607_cert)
      (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (c1Unit : K28Cubic.K)) = 0 := by
  have hs : scaledRawExponents a0 b0 hab0 (primeOfCert row0_p16607_cert) = 1 := by
    apply scaledRawExponents_primeOfCert_of_norm a0 b0 hab0 row0_p16607_cert
      row0_p16607_hb row0_p16607_hr
    · rw [← row0Integral_eq_scaledRaw, norm_row0Integral]
      norm_num [a0, b0, u0, row0_p16607_cert, cert01792,
        K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC,
        Elkies28.K28LinearFactorNorm.linearNorm]
    · rw [← row0Integral_eq_scaledRaw, norm_row0Integral]
      norm_num [a0, b0, u0, row0_p16607_cert, cert01792,
        K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC,
        Elkies28.K28LinearFactorNorm.linearNorm]
  have hr := row0_raw_at_16607
  rw [row0_raw_sub_count_c1, hs] at hr
  exact ⟨hs, by omega⟩

/-- The selected root is a member of the one small raw leaf, using only its
local list definition instead of trying to unfold the full raw column table. -/
theorem row0_datum102_mem_c009 : Elkies28.K28Column.ofDatum
    Elkies28.K28R009.datum102 ∈ Elkies28.K28C009.rawData := by
  let xs := Elkies28.K28C009.rawData
  have hn : 117 < xs.length := by
    change 117 < Elkies28.K28C009.rawData.length
    rw [Elkies28.K28C009.rawData_length]
    norm_num
  have hmem := List.getElem_mem hn
  change xs[117] ∈ xs at hmem
  exact hmem

/-- The actual complete raw column list contains the selected root datum. -/
theorem row0_datum102_mem : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈
    Elkies28.K28OrdinaryPresentation.rawData := by
  have hc := row0_datum102_mem_c009
  have hn : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈
      Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
  have hm : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈
      Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
  change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈
    Elkies28.K28T02N000.rawData
  rw [Elkies28.K28T02N000.rawData]
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hm))))))))

/-- This connects the true raw column, not just its root/prime numerical labels,
to the certificate used by the valuation atom. -/
theorem row0_cert_rawPrime : rawPrime (1917 : Fin 92945) =
    primeOfCert row0_p16607_cert := by
  have hd := rawPrime_ofDatum_of_mem Elkies28.K28R009.datum102
    row0_datum102_mem (1917 : Fin 92945) (by decide)
  exact hd.trans (primeOfCert_certOfDatum Elkies28.K28R009.datum102 (by decide)).symm

/-- The norm-derived exponent is now at an actual original raw column. -/
theorem row0_raw_at_actual_rawPrime :
    rawPrincipalExponents a0 b0 hab0 (rawPrime (1917 : Fin 92945)) = 1 := by
  rw [row0_cert_rawPrime]
  exact row0_raw_at_16607

/-- The actual retained coordinate containing the raw 1917 certificate.
The preceding literal inequality rejects the unrelated coordinate 1600;
neither result asserts a global identity formula for `keep`. -/
theorem row0_keep_1917 :
    FullData.keep (1917 : Fin 92638) = (1917 : Fin 92945) := by
  decide +kernel

/-- The genuine retained prime is the certified maximal-order prime. -/
theorem row0_ordinaryPrime_cert :
    ordinaryPrime (1917 : Fin 92638) = primeOfCert row0_p16607_cert := by
  rw [ordinaryPrime, row0_keep_1917]
  exact row0_cert_rawPrime

/-- Only this single entry of the real signed matrix is certified here. -/
theorem row0_matrix_entry :
    FullData.A.row (0 : Fin 149155) (1917 : Fin 92638) = (1 : ℤ) := by
  decide +kernel

/-- The norm-derived exponent at the genuine retained coordinate. -/
theorem row0_raw_at_ordinaryPrime :
    rawPrincipalExponents a0 b0 hab0 (ordinaryPrime (1917 : Fin 92638)) = 1 := by
  rw [row0_ordinaryPrime_cert]
  exact row0_raw_at_16607

/-- An independent literal retained-table audit, not inferred from the
original column number or from an external numerical inverse. -/
theorem row0_keep_1600_ne_1917 :
    FullData.keep (1600 : Fin 92638) ≠ (1917 : Fin 92945) := by
  decide +kernel

#print sig row0_cert_rawPrime
#print sig row0_p16607_cert
#print axioms row0_p16607_cert
#print sig row0_raw_at_16607
#print sig row0_scaled_at_16607_and_count_c1_zero
#print axioms row0_raw_sub_count_c1
#print axioms row0_raw_at_16607
#print axioms row0_scaled_at_16607_and_count_c1_zero
#print axioms row0_p16607_cert_original
#print sig row0_raw_at_actual_rawPrime
#print axioms row0_cert_rawPrime
#print axioms row0_raw_at_actual_rawPrime
#print sig row0_keep_1600_ne_1917
#print axioms row0_keep_1600_ne_1917
#print sig row0_keep_1917
#print axioms row0_keep_1917
#print sig row0_ordinaryPrime_cert
#print axioms row0_ordinaryPrime_cert
#print sig row0_matrix_entry
#print axioms row0_matrix_entry
#print sig row0_raw_at_ordinaryPrime
#print axioms row0_raw_at_ordinaryPrime

end
end Elkies28.K28LocalizedNonScalarPilot

assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_raw_at_16607
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_scaled_at_16607_and_count_c1_zero
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_cert_rawPrime
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_raw_at_actual_rawPrime
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_keep_1600_ne_1917
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_keep_1917
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_ordinaryPrime_cert
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_matrix_entry
assert_axioms_only Elkies28.K28LocalizedNonScalarPilot.row0_raw_at_ordinaryPrime
