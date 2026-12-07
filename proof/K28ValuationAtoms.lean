import RawKummer
import roots.K28R000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ValuationAtoms

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28CompactRoot
open Elkies28.K28CompactRoot.RawRoot
open Elkies28.K28RawPrincipalRelations
open Elkies28.K28RawKummer
open Elkies28.K28RootDatum

/-- Exact exponent at a certified degree-one prime from the two rational-prime
power divisibility bounds for the norm of the integral scaling. -/
theorem rawPrincipalExponents_primeOfCert_of_norm
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0)
    (e : ℕ)
    (he : cert.p ^ e ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs)
    (he1 : ¬ cert.p ^ (e + 1) ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs) :
    rawPrincipalExponents a b hab (primeOfCert cert) = e := by
  apply rawPrincipalExponents_primeOfCert a b hab cert e
  exact multiplicity_scaledRaw_primeOfCert a b hab cert hb hr e he he1

/-- The same norm bounds compute the integral scaled valuation before the
fixed `c1` correction is removed. -/
theorem scaledRawExponents_primeOfCert_of_norm
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0)
    (e : ℕ)
    (he : cert.p ^ e ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs)
    (he1 : ¬ cert.p ^ (e + 1) ∣
      (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs) :
    scaledRawExponents a b hab (primeOfCert cert) = e := by
  apply scaledRawExponents_primeOfCert a b hab cert e
  exact multiplicity_scaledRaw_primeOfCert a b hab cert hb hr e he he1

/-- Uniform valuation atom: at every certified root prime for which `b` is a
unit modulo `p` and the linear raw element satisfies the corresponding root
congruence, its raw fractional-ideal valuation is the `p`-adic factorization
of the norm of its fixed integral scaling. Higher exponents are permitted. -/
theorem rawPrincipalExponents_primeOfCert_eq_norm_factorization
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0) :
    rawPrincipalExponents a b hab (primeOfCert cert) =
      ((Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs.factorization
        cert.p : ℕ) := by
  have hx : Elkies28.K28RowSixteen.scaledRaw a b ≠ 0 := scaledRaw_ne_zero hab
  have hnorm : (Algebra.norm ℤ
      (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx)
  apply rawPrincipalExponents_primeOfCert_of_norm a b hab cert hb hr
  · exact (Nat.Prime.pow_dvd_iff_le_factorization cert.hp hnorm).mpr le_rfl
  · intro hd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization cert.hp hnorm).mp hd
    omega

/-- Integral scaled form of the uniform norm-factorization atom. -/
theorem scaledRawExponents_primeOfCert_eq_norm_factorization
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (cert : RootCert)
    (hb : ¬ (cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0) :
    scaledRawExponents a b hab (primeOfCert cert) =
      ((Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs.factorization
        cert.p : ℕ) := by
  have hx : Elkies28.K28RowSixteen.scaledRaw a b ≠ 0 := scaledRaw_ne_zero hab
  have hnorm : (Algebra.norm ℤ
      (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx)
  apply scaledRawExponents_primeOfCert_of_norm a b hab cert hb hr
  · exact (Nat.Prime.pow_dvd_iff_le_factorization cert.hp hnorm).mpr le_rfl
  · intro hd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization cert.hp hnorm).mp hd
    omega

/-- Package an ordinary root datum as the compact root certificate used by
`RawKummer`; the bound concerns only the original column coordinate. -/
def certOfDatum (d : Datum) (hcol : d.rawColumn < 92945) : RootCert where
  original := ⟨d.rawColumn, hcol⟩
  p := d.rationalPrime
  hp := d.prime
  r := (d.rawRoot : ZMod d.rationalPrime)
  t := (d.translatedRoot : ZMod d.rationalPrime)
  hrt := d.modelChange
  hc1 := d.leading
  hpExp := d.exponent
  ht := by
    simpa [Elkies28.K28RawSegment.hEval, Elkies28.K28GlobalPrime.hEval] using d.root

/-- The two independently packaged root constructions denote the same actual
maximal-order prime, not merely the same numerical label. -/
theorem primeOfCert_certOfDatum (d : Datum) (hcol : d.rawColumn < 92945) :
    primeOfCert (certOfDatum d hcol) = d.primeIdeal := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  have ht' : Elkies28.K28RawSegment.hEval d.rationalPrime
      (d.translatedRoot : ZMod d.rationalPrime) = 0 := by
    simpa [Elkies28.K28RawSegment.hEval, Elkies28.K28GlobalPrime.hEval] using d.root
  let E := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod d.exponent
  let Qz : (ZMod d.rationalPrime)[X] := X - C (d.translatedRoot : ZMod d.rationalPrime)
  have hQz : Qz ∈ RingOfIntegers.monicFactorsMod theta d.rationalPrime := by
    exact linear_mem_monicFactorsMod d.rationalPrime
      (d.translatedRoot : ZMod d.rationalPrime) ht'
  have hQ : ((Elkies28.K28GlobalPrime.linearLift d.translatedRoot).map
      (Int.castRingHom (ZMod d.rationalPrime))) ∈
      RingOfIntegers.monicFactorsMod theta d.rationalPrime := by
    apply Elkies28.K28GlobalPrime.linearLift_mem
    simpa [Elkies28.K28RawSegment.hEval, Elkies28.K28GlobalPrime.hEval] using d.root
  have hsub : (⟨Qz, hQz⟩ : RingOfIntegers.monicFactorsMod theta d.rationalPrime) =
      ⟨(Elkies28.K28GlobalPrime.linearLift d.translatedRoot).map
        (Int.castRingHom (ZMod d.rationalPrime)), hQ⟩ := by
    apply Subtype.ext
    exact (Elkies28.K28GlobalPrime.linearLift_map d.rationalPrime d.translatedRoot).symm
  have hspan := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    d.exponent hQ
  apply HeightOneSpectrum.ext
  rw [d.primeIdeal_eq_span]
  change (E.symm ⟨Qz, hQz⟩).1 = Ideal.span {(d.rationalPrime : 𝓞 K28Cubic.K),
    aeval theta (Elkies28.K28GlobalPrime.linearLift d.translatedRoot)}
  rw [hsub]
  exact hspan

/-- The norm-factorization atom expressed directly on an ordinary `Datum`. -/
theorem rawPrincipalExponents_datum_eq_norm_factorization
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (d : Datum) (hcol : d.rawColumn < 92945)
    (hb : ¬ (d.rationalPrime : ℤ) ∣ b)
    (hr : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) = 0) :
    rawPrincipalExponents a b hab d.primeIdeal =
      ((Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs.factorization
        d.rationalPrime : ℕ) := by
  rw [← primeOfCert_certOfDatum d hcol]
  exact rawPrincipalExponents_primeOfCert_eq_norm_factorization a b hab
    (certOfDatum d hcol) hb hr

end
end Elkies28.K28ValuationAtoms

#print sig Elkies28.K28ValuationAtoms.rawPrincipalExponents_primeOfCert_of_norm
#print sig Elkies28.K28ValuationAtoms.rawPrincipalExponents_primeOfCert_eq_norm_factorization
#print sig Elkies28.K28ValuationAtoms.primeOfCert_certOfDatum
#print sig Elkies28.K28ValuationAtoms.rawPrincipalExponents_datum_eq_norm_factorization
#print axioms Elkies28.K28ValuationAtoms.rawPrincipalExponents_primeOfCert_of_norm
#print axioms Elkies28.K28ValuationAtoms.rawPrincipalExponents_primeOfCert_eq_norm_factorization
#print axioms Elkies28.K28ValuationAtoms.primeOfCert_certOfDatum
#print axioms Elkies28.K28ValuationAtoms.rawPrincipalExponents_datum_eq_norm_factorization
#print sig Elkies28.K28ValuationAtoms.scaledRawExponents_primeOfCert_of_norm
#print sig Elkies28.K28ValuationAtoms.scaledRawExponents_primeOfCert_eq_norm_factorization
#print axioms Elkies28.K28ValuationAtoms.scaledRawExponents_primeOfCert_of_norm
#print axioms Elkies28.K28ValuationAtoms.scaledRawExponents_primeOfCert_eq_norm_factorization
