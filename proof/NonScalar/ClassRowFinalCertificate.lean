import NonScalar.ClassRowFinal
import NonScalar.ClassRowCertificate
import NonScalar.GeneratedPilotScaled.Arithmetic
import NonScalar.GeneratedPilotScaled.Data

/-!
# Twenty literal rows awaiting their scaled numerator factorizations

Every statement below takes exactly one unproved-at-this-stage integral numerator
factorization as an explicit argument.  The signed FullData identity, raw-list
identity, denominator/merge arithmetic, and actual denominator factorization are
proved.  This file does not assume or assert a special-local valuation.
-/

open NumberField IsDedekindDomain

namespace Elkies28.NonScalar.ClassRowFinal

open K28NonScalar
open Elkies28 Elkies28.K28OrdinaryPresentation
open Elkies28.K28Special.Two Elkies28.K28DyadicRelation
open Elkies28.NonScalar.GeneratedPilotScaled

local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

local notation "K" => K28Cubic.K
local notation "O" => 𝓞 K

/-- The common generated denominator is exactly the certified product of the
actual prime-power factors of the leading coefficient. -/
theorem pilotDenominator_factorization :
    integralPrimePowerProduct extendedPrime pilotDenominatorList =
      Ideal.span {(K28Cubic.c1 : O)} := by
  rw [← c1PrimePowers_factorization, integralPrimePowerProduct_eq_primePowerProduct]
  simp only [pilotDenominatorList, c1PrimePowers, Factorization.primePowerProduct,
    Factorization.powerProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  norm_num [extendedPrime]
  have h0 : ordinaryPrime (0 : Fin 92638) = thetaAddOnePrime := by
    rw [show (0 : Fin 92638) = ⟨0, by decide⟩ by decide]
    simpa only [Elkies28.K28Special.column000, Elkies28.K28Column.ofPrime] using
      Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00000
  have h1 : ordinaryPrime (1 : Fin 92638) = dyadicThetaPrime := by
    rw [show (1 : Fin 92638) = ⟨1, by decide⟩ by decide]
    simpa only [Elkies28.K28Special.column001, Elkies28.K28Column.ofPrime] using
      Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00001
  have h5 : ordinaryPrime (5 : Fin 92638) = Elkies28.K28Special.column005.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00005
  have h6 : ordinaryPrime (6 : Fin 92638) = Elkies28.K28Special.column006.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00006
  have h7 : ordinaryPrime (7 : Fin 92638) = Elkies28.K28Special.column007.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00007
  have h8 : ordinaryPrime (8 : Fin 92638) = Elkies28.K28Special.column008.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00008
  have h9 : ordinaryPrime (9 : Fin 92638) = Elkies28.K28Special.column009.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00009
  have h10 : ordinaryPrime (10 : Fin 92638) = Elkies28.K28Special.column010.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00010
  have h11 : ordinaryPrime (11 : Fin 92638) = Elkies28.K28Special.column011.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00011
  have h12 : ordinaryPrime (12 : Fin 92638) = Elkies28.K28Special.column012.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00012
  have h13 : ordinaryPrime (13 : Fin 92638) = Elkies28.K28Special.column013.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00013
  have h14 : ordinaryPrime (14 : Fin 92638) = Elkies28.K28Special.column014.prime := by
    simpa using Elkies28.NonScalar.GeneratedLookup.SpecialRows.ordinaryPrime_00014
  have hv7 : Elkies28.K28SmallResidueTwo.Seven.vOne =
      Elkies28.K28Special.column008.prime := by
    apply HeightOneSpectrum.ext
    exact Elkies28.K28SmallResidueTwo.Seven.vOne_eq_span.trans
      (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28PrimeSeven.eta 7 (Elkies28.K28Special.Qadd 4)
        Elkies28.K28PrimeSeven.not_seven_dvd_exponent_eta Elkies28.K28Special.Seven.mem4).symm
  have hv11 : Elkies28.K28SmallResidueTwo.Eleven.vOne =
      Elkies28.K28Special.column009.prime := by
    apply HeightOneSpectrum.ext
    exact Elkies28.K28SmallResidueTwo.Eleven.vOne_eq_span.trans
      (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28EtaGenerator.eta 11 (Elkies28.K28Special.Qadd 3)
        Elkies28.K28PrimeElevenThirteen.Eleven.not_dvd_exponent Elkies28.K28Special.Eleven.mem3).symm
  have hv13 : Elkies28.K28SmallResidueTwo.Thirteen.vOne =
      Elkies28.K28Special.column010.prime := by
    apply HeightOneSpectrum.ext
    exact Elkies28.K28SmallResidueTwo.Thirteen.vOne_eq_span.trans
      (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28EtaGenerator.eta 13 (Elkies28.K28Special.Qadd 9)
        Elkies28.K28PrimeElevenThirteen.Thirteen.not_dvd_exponent Elkies28.K28Special.Thirteen.mem9).symm
  rw [h0, h1, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  rw [← hv7, ← hv11, ← hv13]
  simp only [dyadicThetaPrime_asIdeal]
  ring

/-- The extended scaled-data row really comes from the authenticated ordinary
source lookup, and is the same signed list as the independently decoded matrix
row after `Fin.castAdd 3`. -/
theorem row00000_raw_matches : row00000_raw =
    ClassRowCertificate.row00000_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00000_raw_source]
  decide +kernel

theorem row00000_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00000_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00000_a row00000_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨0, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨0, by decide⟩ ClassRowCertificate.row00000_signed row00000_raw row00000_den row00000_scaled
    row00000_a row00000_b ClassRowCertificate.row00000_A_row row00000_raw_matches
    (by simpa only [row00000_raw_matches] using row00000_merge) hscaled
    (by rw [row00000_den]; exact pilotDenominator_factorization)

theorem row00001_raw_matches : row00001_raw =
    ClassRowCertificate.row00001_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00001_raw_source]
  decide +kernel

theorem row00001_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00001_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00001_a row00001_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨1, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨1, by decide⟩ ClassRowCertificate.row00001_signed row00001_raw row00001_den row00001_scaled
    row00001_a row00001_b ClassRowCertificate.row00001_A_row row00001_raw_matches
    (by simpa only [row00001_raw_matches] using row00001_merge) hscaled
    (by rw [row00001_den]; exact pilotDenominator_factorization)

theorem row00002_raw_matches : row00002_raw =
    ClassRowCertificate.row00002_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00002_raw_source]
  decide +kernel

theorem row00002_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00002_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00002_a row00002_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨2, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨2, by decide⟩ ClassRowCertificate.row00002_signed row00002_raw row00002_den row00002_scaled
    row00002_a row00002_b ClassRowCertificate.row00002_A_row row00002_raw_matches
    (by simpa only [row00002_raw_matches] using row00002_merge) hscaled
    (by rw [row00002_den]; exact pilotDenominator_factorization)

theorem row00003_raw_matches : row00003_raw =
    ClassRowCertificate.row00003_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00003_raw_source]
  decide +kernel

theorem row00003_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00003_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00003_a row00003_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨3, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨3, by decide⟩ ClassRowCertificate.row00003_signed row00003_raw row00003_den row00003_scaled
    row00003_a row00003_b ClassRowCertificate.row00003_A_row row00003_raw_matches
    (by simpa only [row00003_raw_matches] using row00003_merge) hscaled
    (by rw [row00003_den]; exact pilotDenominator_factorization)

theorem row00004_raw_matches : row00004_raw =
    ClassRowCertificate.row00004_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00004_raw_source]
  decide +kernel

theorem row00004_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00004_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00004_a row00004_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨4, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨4, by decide⟩ ClassRowCertificate.row00004_signed row00004_raw row00004_den row00004_scaled
    row00004_a row00004_b ClassRowCertificate.row00004_A_row row00004_raw_matches
    (by simpa only [row00004_raw_matches] using row00004_merge) hscaled
    (by rw [row00004_den]; exact pilotDenominator_factorization)

theorem row00005_raw_matches : row00005_raw =
    ClassRowCertificate.row00005_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00005_raw_source]
  decide +kernel

theorem row00005_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00005_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00005_a row00005_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨5, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨5, by decide⟩ ClassRowCertificate.row00005_signed row00005_raw row00005_den row00005_scaled
    row00005_a row00005_b ClassRowCertificate.row00005_A_row row00005_raw_matches
    (by simpa only [row00005_raw_matches] using row00005_merge) hscaled
    (by rw [row00005_den]; exact pilotDenominator_factorization)

theorem row00006_raw_matches : row00006_raw =
    ClassRowCertificate.row00006_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00006_raw_source]
  decide +kernel

theorem row00006_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00006_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00006_a row00006_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨6, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨6, by decide⟩ ClassRowCertificate.row00006_signed row00006_raw row00006_den row00006_scaled
    row00006_a row00006_b ClassRowCertificate.row00006_A_row row00006_raw_matches
    (by simpa only [row00006_raw_matches] using row00006_merge) hscaled
    (by rw [row00006_den]; exact pilotDenominator_factorization)

theorem row00007_raw_matches : row00007_raw =
    ClassRowCertificate.row00007_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00007_raw_source]
  decide +kernel

theorem row00007_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00007_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00007_a row00007_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨7, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨7, by decide⟩ ClassRowCertificate.row00007_signed row00007_raw row00007_den row00007_scaled
    row00007_a row00007_b ClassRowCertificate.row00007_A_row row00007_raw_matches
    (by simpa only [row00007_raw_matches] using row00007_merge) hscaled
    (by rw [row00007_den]; exact pilotDenominator_factorization)

theorem row00008_raw_matches : row00008_raw =
    ClassRowCertificate.row00008_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00008_raw_source]
  decide +kernel

theorem row00008_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00008_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00008_a row00008_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨8, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨8, by decide⟩ ClassRowCertificate.row00008_signed row00008_raw row00008_den row00008_scaled
    row00008_a row00008_b ClassRowCertificate.row00008_A_row row00008_raw_matches
    (by simpa only [row00008_raw_matches] using row00008_merge) hscaled
    (by rw [row00008_den]; exact pilotDenominator_factorization)

theorem row00009_raw_matches : row00009_raw =
    ClassRowCertificate.row00009_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00009_raw_source]
  decide +kernel

theorem row00009_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00009_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00009_a row00009_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨9, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨9, by decide⟩ ClassRowCertificate.row00009_signed row00009_raw row00009_den row00009_scaled
    row00009_a row00009_b ClassRowCertificate.row00009_A_row row00009_raw_matches
    (by simpa only [row00009_raw_matches] using row00009_merge) hscaled
    (by rw [row00009_den]; exact pilotDenominator_factorization)

theorem row00010_raw_matches : row00010_raw =
    ClassRowCertificate.row00010_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00010_raw_source]
  decide +kernel

theorem row00010_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00010_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00010_a row00010_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨10, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨10, by decide⟩ ClassRowCertificate.row00010_signed row00010_raw row00010_den row00010_scaled
    row00010_a row00010_b ClassRowCertificate.row00010_A_row row00010_raw_matches
    (by simpa only [row00010_raw_matches] using row00010_merge) hscaled
    (by rw [row00010_den]; exact pilotDenominator_factorization)

theorem row00011_raw_matches : row00011_raw =
    ClassRowCertificate.row00011_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00011_raw_source]
  decide +kernel

theorem row00011_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00011_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00011_a row00011_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨11, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨11, by decide⟩ ClassRowCertificate.row00011_signed row00011_raw row00011_den row00011_scaled
    row00011_a row00011_b ClassRowCertificate.row00011_A_row row00011_raw_matches
    (by simpa only [row00011_raw_matches] using row00011_merge) hscaled
    (by rw [row00011_den]; exact pilotDenominator_factorization)

theorem row00012_raw_matches : row00012_raw =
    ClassRowCertificate.row00012_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00012_raw_source]
  decide +kernel

theorem row00012_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00012_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00012_a row00012_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨12, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨12, by decide⟩ ClassRowCertificate.row00012_signed row00012_raw row00012_den row00012_scaled
    row00012_a row00012_b ClassRowCertificate.row00012_A_row row00012_raw_matches
    (by simpa only [row00012_raw_matches] using row00012_merge) hscaled
    (by rw [row00012_den]; exact pilotDenominator_factorization)

theorem row00013_raw_matches : row00013_raw =
    ClassRowCertificate.row00013_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00013_raw_source]
  decide +kernel

theorem row00013_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00013_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00013_a row00013_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨13, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨13, by decide⟩ ClassRowCertificate.row00013_signed row00013_raw row00013_den row00013_scaled
    row00013_a row00013_b ClassRowCertificate.row00013_A_row row00013_raw_matches
    (by simpa only [row00013_raw_matches] using row00013_merge) hscaled
    (by rw [row00013_den]; exact pilotDenominator_factorization)

theorem row00014_raw_matches : row00014_raw =
    ClassRowCertificate.row00014_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00014_raw_source]
  decide +kernel

theorem row00014_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00014_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00014_a row00014_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨14, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨14, by decide⟩ ClassRowCertificate.row00014_signed row00014_raw row00014_den row00014_scaled
    row00014_a row00014_b ClassRowCertificate.row00014_A_row row00014_raw_matches
    (by simpa only [row00014_raw_matches] using row00014_merge) hscaled
    (by rw [row00014_den]; exact pilotDenominator_factorization)

theorem row00015_raw_matches : row00015_raw =
    ClassRowCertificate.row00015_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00015_raw_source]
  decide +kernel

theorem row00015_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00015_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00015_a row00015_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨15, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨15, by decide⟩ ClassRowCertificate.row00015_signed row00015_raw row00015_den row00015_scaled
    row00015_a row00015_b ClassRowCertificate.row00015_A_row row00015_raw_matches
    (by simpa only [row00015_raw_matches] using row00015_merge) hscaled
    (by rw [row00015_den]; exact pilotDenominator_factorization)

theorem row00016_raw_matches : row00016_raw =
    ClassRowCertificate.row00016_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00016_raw_source]
  decide +kernel

theorem row00016_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00016_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00016_a row00016_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨16, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨16, by decide⟩ ClassRowCertificate.row00016_signed row00016_raw row00016_den row00016_scaled
    row00016_a row00016_b ClassRowCertificate.row00016_A_row row00016_raw_matches
    (by simpa only [row00016_raw_matches] using row00016_merge) hscaled
    (by rw [row00016_den]; exact pilotDenominator_factorization)

theorem row00017_raw_matches : row00017_raw =
    ClassRowCertificate.row00017_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00017_raw_source]
  decide +kernel

theorem row00017_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00017_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00017_a row00017_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨17, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨17, by decide⟩ ClassRowCertificate.row00017_signed row00017_raw row00017_den row00017_scaled
    row00017_a row00017_b ClassRowCertificate.row00017_A_row row00017_raw_matches
    (by simpa only [row00017_raw_matches] using row00017_merge) hscaled
    (by rw [row00017_den]; exact pilotDenominator_factorization)

theorem row00018_raw_matches : row00018_raw =
    ClassRowCertificate.row00018_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00018_raw_source]
  decide +kernel

theorem row00018_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00018_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00018_a row00018_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨18, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨18, by decide⟩ ClassRowCertificate.row00018_signed row00018_raw row00018_den row00018_scaled
    row00018_a row00018_b ClassRowCertificate.row00018_A_row row00018_raw_matches
    (by simpa only [row00018_raw_matches] using row00018_merge) hscaled
    (by rw [row00018_den]; exact pilotDenominator_factorization)

theorem row00019_raw_matches : row00019_raw =
    ClassRowCertificate.row00019_signed.map (fun x => (Fin.castAdd 3 x.1, x.2)) := by
  rw [row00019_raw_source]
  decide +kernel

theorem row00019_relation_of_scaled_factorization
    (hscaled : integralPrimePowerProduct extendedPrime row00019_scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw row00019_a row00019_b}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨19, by decide⟩) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    ⟨19, by decide⟩ ClassRowCertificate.row00019_signed row00019_raw row00019_den row00019_scaled
    row00019_a row00019_b ClassRowCertificate.row00019_A_row row00019_raw_matches
    (by simpa only [row00019_raw_matches] using row00019_merge) hscaled
    (by rw [row00019_den]; exact pilotDenominator_factorization)

#print axioms Elkies28.NonScalar.ClassRowFinal.row00000_raw_matches
#print axioms Elkies28.NonScalar.ClassRowFinal.pilotDenominator_factorization
#print axioms Elkies28.NonScalar.ClassRowFinal.row00000_relation_of_scaled_factorization
#print axioms Elkies28.NonScalar.ClassRowFinal.row00019_relation_of_scaled_factorization

end Elkies28.NonScalar.ClassRowFinal
