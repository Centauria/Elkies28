import NonScalar.RowScaledCertificate
import NonScalar.GeneratedPilotAssembly
import NonScalar.ClassRowFinalCertificate

/-!
# Concrete pilot-row adapters through the generic scaled-row certificate

This file contains no new arithmetic certificates.  It packages the existing
literal-row, denominator, local-divisibility, and norm proofs into
`RowScaledCertificate`, then obtains both endpoints from its generic API.
-/

namespace Elkies28.NonScalar.GeneratedPilotOn

open NumberField IsDedekindDomain
open Elkies28 Elkies28.K28RowSixteen
open K28NonScalar
open Elkies28.NonScalar.ClassRowCertificate
open Elkies28.NonScalar.ClassRowFinal
open Elkies28.NonScalar.GeneratedPilotScaled

noncomputable section

set_option maxRecDepth 1000000

/-- Package arbitrary row data over the existing retained/extended prime
families.  This helper fixes only the two actual place families and their
coordinate embeddings; every row index, scalar, list, and certificate is an
argument. -/
def mkExtendedRowCertificate
    (index : Fin 149155)
    (entries : List (Fin 92638 × ℤ))
    (raw : List (Fin 92641 × ℤ))
    (denominator scaled : List (Fin 92641 × ℕ))
    (a b : ℤ)
    (hA : FullData.A.row index = sparseRow entries)
    (hraw : raw = entries.map fun p => (Fin.castAdd 3 p.1, p.2))
    (hmerge : addPows raw (denominator.map fun p => (p.1, (p.2 : ℤ))) =
      scaled.map fun p => (p.1, (p.2 : ℤ)))
    (hden : integralPrimePowerProduct extendedPrime denominator =
      Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)})
    (hscaled : scaled.Pairwise fun p q => extendedPrime p.1 ≠ extendedPrime q.1)
    (hlocal : ∀ p ∈ scaled, (extendedPrime p.1).asIdeal ^ p.2 ∣
      Ideal.span {scaledRaw a b})
    (hnorm : (integralPrimePowerProduct extendedPrime scaled).absNorm =
      (Algebra.norm ℤ (scaledRaw a b)).natAbs) :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id where
  index := index
  entries := entries
  raw := raw
  denominator := denominator
  scaled := scaled
  a := a
  b := b
  A_row := by simpa using hA
  raw_matches := hraw
  merge := hmerge
  prime_matches := by
    funext j
    simpa only [Function.comp_apply, id_eq] using (extendedPrime_castAdd j).symm
  denominator_factorization := hden
  scaled_pairwise := hscaled
  scaled_local := hlocal
  scaled_norm := hnorm

/-- The existing row 0 certificates, repackaged with no pilot-only row bound. -/
def row00000_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨0, by decide⟩)
    (entries := row00000_signed)
    (raw := row00000_raw)
    (denominator := row00000_den)
    (scaled := row00000_scaled)
    (a := row00000_a)
    (b := row00000_b)
    (hA := row00000_A_row)
    (hraw := ClassRowFinal.row00000_raw_matches)
    (hmerge := GeneratedPilotScaled.row00000_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00000_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00000_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00000_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00000_scaled_absNorm)

/-- Row 0's scaled factorization, obtained from the generic certificate. -/
theorem row00000_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00000_scaled =
      Ideal.span {scaledRaw row00000_a row00000_b} :=
  row00000_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 0. -/
theorem row00000_index_eq :
    row00000_certificate.index = ⟨0, by decide⟩ := rfl

/-- Row 0's ordinary relation, obtained from the generic certificate. -/
theorem row00000_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨0, by decide⟩) = 0 := by
  rw [← row00000_index_eq]
  exact row00000_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 1 certificates, repackaged with no pilot-only row bound. -/
def row00001_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨1, by decide⟩)
    (entries := row00001_signed)
    (raw := row00001_raw)
    (denominator := row00001_den)
    (scaled := row00001_scaled)
    (a := row00001_a)
    (b := row00001_b)
    (hA := row00001_A_row)
    (hraw := ClassRowFinal.row00001_raw_matches)
    (hmerge := GeneratedPilotScaled.row00001_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00001_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00001_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00001_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00001_scaled_absNorm)

/-- Row 1's scaled factorization, obtained from the generic certificate. -/
theorem row00001_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00001_scaled =
      Ideal.span {scaledRaw row00001_a row00001_b} :=
  row00001_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 1. -/
theorem row00001_index_eq :
    row00001_certificate.index = ⟨1, by decide⟩ := rfl

/-- Row 1's ordinary relation, obtained from the generic certificate. -/
theorem row00001_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨1, by decide⟩) = 0 := by
  rw [← row00001_index_eq]
  exact row00001_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 2 certificates, repackaged with no pilot-only row bound. -/
def row00002_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨2, by decide⟩)
    (entries := row00002_signed)
    (raw := row00002_raw)
    (denominator := row00002_den)
    (scaled := row00002_scaled)
    (a := row00002_a)
    (b := row00002_b)
    (hA := row00002_A_row)
    (hraw := ClassRowFinal.row00002_raw_matches)
    (hmerge := GeneratedPilotScaled.row00002_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00002_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00002_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00002_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00002_scaled_absNorm)

/-- Row 2's scaled factorization, obtained from the generic certificate. -/
theorem row00002_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00002_scaled =
      Ideal.span {scaledRaw row00002_a row00002_b} :=
  row00002_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 2. -/
theorem row00002_index_eq :
    row00002_certificate.index = ⟨2, by decide⟩ := rfl

/-- Row 2's ordinary relation, obtained from the generic certificate. -/
theorem row00002_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨2, by decide⟩) = 0 := by
  rw [← row00002_index_eq]
  exact row00002_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 3 certificates, repackaged with no pilot-only row bound. -/
def row00003_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨3, by decide⟩)
    (entries := row00003_signed)
    (raw := row00003_raw)
    (denominator := row00003_den)
    (scaled := row00003_scaled)
    (a := row00003_a)
    (b := row00003_b)
    (hA := row00003_A_row)
    (hraw := ClassRowFinal.row00003_raw_matches)
    (hmerge := GeneratedPilotScaled.row00003_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00003_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00003_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00003_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00003_scaled_absNorm)

/-- Row 3's scaled factorization, obtained from the generic certificate. -/
theorem row00003_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00003_scaled =
      Ideal.span {scaledRaw row00003_a row00003_b} :=
  row00003_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 3. -/
theorem row00003_index_eq :
    row00003_certificate.index = ⟨3, by decide⟩ := rfl

/-- Row 3's ordinary relation, obtained from the generic certificate. -/
theorem row00003_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨3, by decide⟩) = 0 := by
  rw [← row00003_index_eq]
  exact row00003_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 4 certificates, repackaged with no pilot-only row bound. -/
def row00004_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨4, by decide⟩)
    (entries := row00004_signed)
    (raw := row00004_raw)
    (denominator := row00004_den)
    (scaled := row00004_scaled)
    (a := row00004_a)
    (b := row00004_b)
    (hA := row00004_A_row)
    (hraw := ClassRowFinal.row00004_raw_matches)
    (hmerge := GeneratedPilotScaled.row00004_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00004_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00004_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00004_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00004_scaled_absNorm)

/-- Row 4's scaled factorization, obtained from the generic certificate. -/
theorem row00004_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00004_scaled =
      Ideal.span {scaledRaw row00004_a row00004_b} :=
  row00004_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 4. -/
theorem row00004_index_eq :
    row00004_certificate.index = ⟨4, by decide⟩ := rfl

/-- Row 4's ordinary relation, obtained from the generic certificate. -/
theorem row00004_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨4, by decide⟩) = 0 := by
  rw [← row00004_index_eq]
  exact row00004_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 5 certificates, repackaged with no pilot-only row bound. -/
def row00005_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨5, by decide⟩)
    (entries := row00005_signed)
    (raw := row00005_raw)
    (denominator := row00005_den)
    (scaled := row00005_scaled)
    (a := row00005_a)
    (b := row00005_b)
    (hA := row00005_A_row)
    (hraw := ClassRowFinal.row00005_raw_matches)
    (hmerge := GeneratedPilotScaled.row00005_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00005_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00005_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00005_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00005_scaled_absNorm)

/-- Row 5's scaled factorization, obtained from the generic certificate. -/
theorem row00005_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00005_scaled =
      Ideal.span {scaledRaw row00005_a row00005_b} :=
  row00005_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 5. -/
theorem row00005_index_eq :
    row00005_certificate.index = ⟨5, by decide⟩ := rfl

/-- Row 5's ordinary relation, obtained from the generic certificate. -/
theorem row00005_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨5, by decide⟩) = 0 := by
  rw [← row00005_index_eq]
  exact row00005_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 6 certificates, repackaged with no pilot-only row bound. -/
def row00006_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨6, by decide⟩)
    (entries := row00006_signed)
    (raw := row00006_raw)
    (denominator := row00006_den)
    (scaled := row00006_scaled)
    (a := row00006_a)
    (b := row00006_b)
    (hA := row00006_A_row)
    (hraw := ClassRowFinal.row00006_raw_matches)
    (hmerge := GeneratedPilotScaled.row00006_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00006_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00006_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00006_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00006_scaled_absNorm)

/-- Row 6's scaled factorization, obtained from the generic certificate. -/
theorem row00006_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00006_scaled =
      Ideal.span {scaledRaw row00006_a row00006_b} :=
  row00006_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 6. -/
theorem row00006_index_eq :
    row00006_certificate.index = ⟨6, by decide⟩ := rfl

/-- Row 6's ordinary relation, obtained from the generic certificate. -/
theorem row00006_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨6, by decide⟩) = 0 := by
  rw [← row00006_index_eq]
  exact row00006_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 7 certificates, repackaged with no pilot-only row bound. -/
def row00007_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨7, by decide⟩)
    (entries := row00007_signed)
    (raw := row00007_raw)
    (denominator := row00007_den)
    (scaled := row00007_scaled)
    (a := row00007_a)
    (b := row00007_b)
    (hA := row00007_A_row)
    (hraw := ClassRowFinal.row00007_raw_matches)
    (hmerge := GeneratedPilotScaled.row00007_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00007_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00007_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00007_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00007_scaled_absNorm)

/-- Row 7's scaled factorization, obtained from the generic certificate. -/
theorem row00007_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00007_scaled =
      Ideal.span {scaledRaw row00007_a row00007_b} :=
  row00007_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 7. -/
theorem row00007_index_eq :
    row00007_certificate.index = ⟨7, by decide⟩ := rfl

/-- Row 7's ordinary relation, obtained from the generic certificate. -/
theorem row00007_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨7, by decide⟩) = 0 := by
  rw [← row00007_index_eq]
  exact row00007_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 8 certificates, repackaged with no pilot-only row bound. -/
def row00008_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨8, by decide⟩)
    (entries := row00008_signed)
    (raw := row00008_raw)
    (denominator := row00008_den)
    (scaled := row00008_scaled)
    (a := row00008_a)
    (b := row00008_b)
    (hA := row00008_A_row)
    (hraw := ClassRowFinal.row00008_raw_matches)
    (hmerge := GeneratedPilotScaled.row00008_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00008_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00008_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00008_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00008_scaled_absNorm)

/-- Row 8's scaled factorization, obtained from the generic certificate. -/
theorem row00008_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00008_scaled =
      Ideal.span {scaledRaw row00008_a row00008_b} :=
  row00008_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 8. -/
theorem row00008_index_eq :
    row00008_certificate.index = ⟨8, by decide⟩ := rfl

/-- Row 8's ordinary relation, obtained from the generic certificate. -/
theorem row00008_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨8, by decide⟩) = 0 := by
  rw [← row00008_index_eq]
  exact row00008_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 9 certificates, repackaged with no pilot-only row bound. -/
def row00009_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨9, by decide⟩)
    (entries := row00009_signed)
    (raw := row00009_raw)
    (denominator := row00009_den)
    (scaled := row00009_scaled)
    (a := row00009_a)
    (b := row00009_b)
    (hA := row00009_A_row)
    (hraw := ClassRowFinal.row00009_raw_matches)
    (hmerge := GeneratedPilotScaled.row00009_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00009_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00009_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00009_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00009_scaled_absNorm)

/-- Row 9's scaled factorization, obtained from the generic certificate. -/
theorem row00009_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00009_scaled =
      Ideal.span {scaledRaw row00009_a row00009_b} :=
  row00009_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 9. -/
theorem row00009_index_eq :
    row00009_certificate.index = ⟨9, by decide⟩ := rfl

/-- Row 9's ordinary relation, obtained from the generic certificate. -/
theorem row00009_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨9, by decide⟩) = 0 := by
  rw [← row00009_index_eq]
  exact row00009_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 10 certificates, repackaged with no pilot-only row bound. -/
def row00010_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨10, by decide⟩)
    (entries := row00010_signed)
    (raw := row00010_raw)
    (denominator := row00010_den)
    (scaled := row00010_scaled)
    (a := row00010_a)
    (b := row00010_b)
    (hA := row00010_A_row)
    (hraw := ClassRowFinal.row00010_raw_matches)
    (hmerge := GeneratedPilotScaled.row00010_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00010_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00010_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00010_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00010_scaled_absNorm)

/-- Row 10's scaled factorization, obtained from the generic certificate. -/
theorem row00010_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00010_scaled =
      Ideal.span {scaledRaw row00010_a row00010_b} :=
  row00010_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 10. -/
theorem row00010_index_eq :
    row00010_certificate.index = ⟨10, by decide⟩ := rfl

/-- Row 10's ordinary relation, obtained from the generic certificate. -/
theorem row00010_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨10, by decide⟩) = 0 := by
  rw [← row00010_index_eq]
  exact row00010_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 11 certificates, repackaged with no pilot-only row bound. -/
def row00011_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨11, by decide⟩)
    (entries := row00011_signed)
    (raw := row00011_raw)
    (denominator := row00011_den)
    (scaled := row00011_scaled)
    (a := row00011_a)
    (b := row00011_b)
    (hA := row00011_A_row)
    (hraw := ClassRowFinal.row00011_raw_matches)
    (hmerge := GeneratedPilotScaled.row00011_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00011_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00011_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00011_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00011_scaled_absNorm)

/-- Row 11's scaled factorization, obtained from the generic certificate. -/
theorem row00011_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00011_scaled =
      Ideal.span {scaledRaw row00011_a row00011_b} :=
  row00011_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 11. -/
theorem row00011_index_eq :
    row00011_certificate.index = ⟨11, by decide⟩ := rfl

/-- Row 11's ordinary relation, obtained from the generic certificate. -/
theorem row00011_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨11, by decide⟩) = 0 := by
  rw [← row00011_index_eq]
  exact row00011_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 12 certificates, repackaged with no pilot-only row bound. -/
def row00012_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨12, by decide⟩)
    (entries := row00012_signed)
    (raw := row00012_raw)
    (denominator := row00012_den)
    (scaled := row00012_scaled)
    (a := row00012_a)
    (b := row00012_b)
    (hA := row00012_A_row)
    (hraw := ClassRowFinal.row00012_raw_matches)
    (hmerge := GeneratedPilotScaled.row00012_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00012_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00012_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00012_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00012_scaled_absNorm)

/-- Row 12's scaled factorization, obtained from the generic certificate. -/
theorem row00012_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00012_scaled =
      Ideal.span {scaledRaw row00012_a row00012_b} :=
  row00012_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 12. -/
theorem row00012_index_eq :
    row00012_certificate.index = ⟨12, by decide⟩ := rfl

/-- Row 12's ordinary relation, obtained from the generic certificate. -/
theorem row00012_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨12, by decide⟩) = 0 := by
  rw [← row00012_index_eq]
  exact row00012_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 13 certificates, repackaged with no pilot-only row bound. -/
def row00013_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨13, by decide⟩)
    (entries := row00013_signed)
    (raw := row00013_raw)
    (denominator := row00013_den)
    (scaled := row00013_scaled)
    (a := row00013_a)
    (b := row00013_b)
    (hA := row00013_A_row)
    (hraw := ClassRowFinal.row00013_raw_matches)
    (hmerge := GeneratedPilotScaled.row00013_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00013_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00013_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00013_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00013_scaled_absNorm)

/-- Row 13's scaled factorization, obtained from the generic certificate. -/
theorem row00013_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00013_scaled =
      Ideal.span {scaledRaw row00013_a row00013_b} :=
  row00013_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 13. -/
theorem row00013_index_eq :
    row00013_certificate.index = ⟨13, by decide⟩ := rfl

/-- Row 13's ordinary relation, obtained from the generic certificate. -/
theorem row00013_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨13, by decide⟩) = 0 := by
  rw [← row00013_index_eq]
  exact row00013_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 14 certificates, repackaged with no pilot-only row bound. -/
def row00014_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨14, by decide⟩)
    (entries := row00014_signed)
    (raw := row00014_raw)
    (denominator := row00014_den)
    (scaled := row00014_scaled)
    (a := row00014_a)
    (b := row00014_b)
    (hA := row00014_A_row)
    (hraw := ClassRowFinal.row00014_raw_matches)
    (hmerge := GeneratedPilotScaled.row00014_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00014_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00014_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00014_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00014_scaled_absNorm)

/-- Row 14's scaled factorization, obtained from the generic certificate. -/
theorem row00014_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00014_scaled =
      Ideal.span {scaledRaw row00014_a row00014_b} :=
  row00014_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 14. -/
theorem row00014_index_eq :
    row00014_certificate.index = ⟨14, by decide⟩ := rfl

/-- Row 14's ordinary relation, obtained from the generic certificate. -/
theorem row00014_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨14, by decide⟩) = 0 := by
  rw [← row00014_index_eq]
  exact row00014_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 15 certificates, repackaged with no pilot-only row bound. -/
def row00015_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨15, by decide⟩)
    (entries := row00015_signed)
    (raw := row00015_raw)
    (denominator := row00015_den)
    (scaled := row00015_scaled)
    (a := row00015_a)
    (b := row00015_b)
    (hA := row00015_A_row)
    (hraw := ClassRowFinal.row00015_raw_matches)
    (hmerge := GeneratedPilotScaled.row00015_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00015_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00015_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00015_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00015_scaled_absNorm)

/-- Row 15's scaled factorization, obtained from the generic certificate. -/
theorem row00015_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00015_scaled =
      Ideal.span {scaledRaw row00015_a row00015_b} :=
  row00015_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 15. -/
theorem row00015_index_eq :
    row00015_certificate.index = ⟨15, by decide⟩ := rfl

/-- Row 15's ordinary relation, obtained from the generic certificate. -/
theorem row00015_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨15, by decide⟩) = 0 := by
  rw [← row00015_index_eq]
  exact row00015_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 16 certificates, repackaged with no pilot-only row bound. -/
def row00016_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨16, by decide⟩)
    (entries := row00016_signed)
    (raw := row00016_raw)
    (denominator := row00016_den)
    (scaled := row00016_scaled)
    (a := row00016_a)
    (b := row00016_b)
    (hA := row00016_A_row)
    (hraw := ClassRowFinal.row00016_raw_matches)
    (hmerge := GeneratedPilotScaled.row00016_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00016_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00016_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00016_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00016_scaled_absNorm)

/-- Row 16's scaled factorization, obtained from the generic certificate. -/
theorem row00016_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00016_scaled =
      Ideal.span {scaledRaw row00016_a row00016_b} :=
  row00016_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 16. -/
theorem row00016_index_eq :
    row00016_certificate.index = ⟨16, by decide⟩ := rfl

/-- Row 16's ordinary relation, obtained from the generic certificate. -/
theorem row00016_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨16, by decide⟩) = 0 := by
  rw [← row00016_index_eq]
  exact row00016_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 17 certificates, repackaged with no pilot-only row bound. -/
def row00017_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨17, by decide⟩)
    (entries := row00017_signed)
    (raw := row00017_raw)
    (denominator := row00017_den)
    (scaled := row00017_scaled)
    (a := row00017_a)
    (b := row00017_b)
    (hA := row00017_A_row)
    (hraw := ClassRowFinal.row00017_raw_matches)
    (hmerge := GeneratedPilotScaled.row00017_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00017_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00017_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00017_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00017_scaled_absNorm)

/-- Row 17's scaled factorization, obtained from the generic certificate. -/
theorem row00017_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00017_scaled =
      Ideal.span {scaledRaw row00017_a row00017_b} :=
  row00017_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 17. -/
theorem row00017_index_eq :
    row00017_certificate.index = ⟨17, by decide⟩ := rfl

/-- Row 17's ordinary relation, obtained from the generic certificate. -/
theorem row00017_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨17, by decide⟩) = 0 := by
  rw [← row00017_index_eq]
  exact row00017_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 18 certificates, repackaged with no pilot-only row bound. -/
def row00018_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨18, by decide⟩)
    (entries := row00018_signed)
    (raw := row00018_raw)
    (denominator := row00018_den)
    (scaled := row00018_scaled)
    (a := row00018_a)
    (b := row00018_b)
    (hA := row00018_A_row)
    (hraw := ClassRowFinal.row00018_raw_matches)
    (hmerge := GeneratedPilotScaled.row00018_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00018_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00018_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00018_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00018_scaled_absNorm)

/-- Row 18's scaled factorization, obtained from the generic certificate. -/
theorem row00018_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00018_scaled =
      Ideal.span {scaledRaw row00018_a row00018_b} :=
  row00018_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 18. -/
theorem row00018_index_eq :
    row00018_certificate.index = ⟨18, by decide⟩ := rfl

/-- Row 18's ordinary relation, obtained from the generic certificate. -/
theorem row00018_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨18, by decide⟩) = 0 := by
  rw [← row00018_index_eq]
  exact row00018_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

/-- The existing row 19 certificates, repackaged with no pilot-only row bound. -/
def row00019_certificate :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id :=
  mkExtendedRowCertificate
    (index := ⟨19, by decide⟩)
    (entries := row00019_signed)
    (raw := row00019_raw)
    (denominator := row00019_den)
    (scaled := row00019_scaled)
    (a := row00019_a)
    (b := row00019_b)
    (hA := row00019_A_row)
    (hraw := ClassRowFinal.row00019_raw_matches)
    (hmerge := GeneratedPilotScaled.row00019_merge)
    (hden := by
      simpa only [GeneratedPilotScaled.row00019_den] using
        ClassRowFinal.pilotDenominator_factorization)
    (hscaled := GeneratedPilotAssembly.row00019_scaled_pairwise)
    (hlocal := GeneratedPilotAssembly.row00019_scaled_dvd)
    (hnorm := GeneratedPilotAssembly.row00019_scaled_absNorm)

/-- Row 19's scaled factorization, obtained from the generic certificate. -/
theorem row00019_scaledFactorization :
    integralPrimePowerProduct extendedPrime row00019_scaled =
      Ideal.span {scaledRaw row00019_a row00019_b} :=
  row00019_certificate.scaledFactorization

/-- The concrete certificate is indexed by row 19. -/
theorem row00019_index_eq :
    row00019_certificate.index = ⟨19, by decide⟩ := rfl

/-- Row 19's ordinary relation, obtained from the generic certificate. -/
theorem row00019_ordinaryPi :
    Elkies28.K28OrdinaryPresentation.ordinaryPi
      (FullData.A.row ⟨19, by decide⟩) = 0 := by
  rw [← row00019_index_eq]
  exact row00019_certificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

end
end Elkies28.NonScalar.GeneratedPilotOn
