-- Generated from the pinned raw relation sources; do not edit.
-- Only one-sided quadratic ideal divisibility is asserted here.
import NonScalar.QuadraticScaledLocal

namespace Elkies28.NonScalar.GeneratedQuadraticScaled

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain
open Elkies28 K28Cubic
open Elkies28.K28RowSixteen Elkies28.K28SmallResidueTwo
open Elkies28.NonScalar.QuadraticScaledLocal

/-- Genuine zero-based relation row 0; 21 signed CSR entries. -/
def row00000_a : ℤ := (-14793034398038)
def row00000_b : ℤ := 3
def row00000_scaledNorm : ℤ := (-18845240886659289236527952644600195671330851540558138237138146904772691066880000000)

theorem row00000_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00000_a row00000_b) = row00000_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00000_a, row00000_b, row00000_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00000_ne_zero : scaledRaw row00000_a row00000_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00000_norm_scaledRaw]
  norm_num [row00000_scaledNorm]

theorem row00000_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00000_a, row00000_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00000_ne_zero
  · rw [absNorm_span_scaledRaw, row00000_norm_scaledRaw]
    norm_num [row00000_scaledNorm]

theorem row00000_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00000_a, row00000_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00000_ne_zero
  · rw [absNorm_span_scaledRaw, row00000_norm_scaledRaw]
    norm_num [row00000_scaledNorm]

theorem row00000_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00000_a row00000_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00000_a, row00000_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00000_ne_zero
  · rw [absNorm_span_scaledRaw, row00000_norm_scaledRaw]
    norm_num [row00000_scaledNorm]

/-- Genuine zero-based relation row 1; 23 signed CSR entries. -/
def row00001_a : ℤ := (-14792492632496)
def row00001_b : ℤ := 5
def row00001_scaledNorm : ℤ := (-5858777849722217153498372585265173206354709253699123890529952675383704125440000000)

theorem row00001_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00001_a row00001_b) = row00001_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00001_a, row00001_b, row00001_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00001_ne_zero : scaledRaw row00001_a row00001_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00001_norm_scaledRaw]
  norm_num [row00001_scaledNorm]

theorem row00001_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00001_a, row00001_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00001_ne_zero
  · rw [absNorm_span_scaledRaw, row00001_norm_scaledRaw]
    norm_num [row00001_scaledNorm]

theorem row00001_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00001_a, row00001_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00001_ne_zero
  · rw [absNorm_span_scaledRaw, row00001_norm_scaledRaw]
    norm_num [row00001_scaledNorm]

theorem row00001_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00001_a row00001_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00001_a, row00001_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00001_ne_zero
  · rw [absNorm_span_scaledRaw, row00001_norm_scaledRaw]
    norm_num [row00001_scaledNorm]

/-- Genuine zero-based relation row 2; 23 signed CSR entries. -/
def row00002_a : ℤ := (-14792407431942)
def row00002_b : ℤ := 5
def row00002_scaledNorm : ℤ := (-5858264269540407257630395014530212294202961988825438405724053524985647759360000000)

theorem row00002_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00002_a row00002_b) = row00002_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00002_a, row00002_b, row00002_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00002_ne_zero : scaledRaw row00002_a row00002_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00002_norm_scaledRaw]
  norm_num [row00002_scaledNorm]

theorem row00002_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00002_a, row00002_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00002_ne_zero
  · rw [absNorm_span_scaledRaw, row00002_norm_scaledRaw]
    norm_num [row00002_scaledNorm]

theorem row00002_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00002_a, row00002_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00002_ne_zero
  · rw [absNorm_span_scaledRaw, row00002_norm_scaledRaw]
    norm_num [row00002_scaledNorm]

theorem row00002_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00002_a row00002_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00002_a, row00002_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00002_ne_zero
  · rw [absNorm_span_scaledRaw, row00002_norm_scaledRaw]
    norm_num [row00002_scaledNorm]

/-- Genuine zero-based relation row 3; 21 signed CSR entries. -/
def row00003_a : ℤ := (-14792316996681)
def row00003_b : ℤ := 2
def row00003_scaledNorm : ℤ := (-16142833002059500962070014253304161581483516161438125194183407938496222822400000000)

theorem row00003_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00003_a row00003_b) = row00003_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00003_a, row00003_b, row00003_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00003_ne_zero : scaledRaw row00003_a row00003_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00003_norm_scaledRaw]
  norm_num [row00003_scaledNorm]

theorem row00003_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00003_a, row00003_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00003_ne_zero
  · rw [absNorm_span_scaledRaw, row00003_norm_scaledRaw]
    norm_num [row00003_scaledNorm]

theorem row00003_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00003_a, row00003_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00003_ne_zero
  · rw [absNorm_span_scaledRaw, row00003_norm_scaledRaw]
    norm_num [row00003_scaledNorm]

theorem row00003_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00003_a row00003_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00003_a, row00003_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00003_ne_zero
  · rw [absNorm_span_scaledRaw, row00003_norm_scaledRaw]
    norm_num [row00003_scaledNorm]

/-- Genuine zero-based relation row 4; 21 signed CSR entries. -/
def row00004_a : ℤ := (-14792177722501)
def row00004_b : ℤ := 5
def row00004_scaledNorm : ℤ := (-5856879620768573279257080467407759956631324596485922054124836981401581731840000000)

theorem row00004_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00004_a row00004_b) = row00004_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00004_a, row00004_b, row00004_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00004_ne_zero : scaledRaw row00004_a row00004_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00004_norm_scaledRaw]
  norm_num [row00004_scaledNorm]

theorem row00004_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00004_a, row00004_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00004_ne_zero
  · rw [absNorm_span_scaledRaw, row00004_norm_scaledRaw]
    norm_num [row00004_scaledNorm]

theorem row00004_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00004_a, row00004_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00004_ne_zero
  · rw [absNorm_span_scaledRaw, row00004_norm_scaledRaw]
    norm_num [row00004_scaledNorm]

theorem row00004_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00004_a row00004_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00004_a, row00004_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00004_ne_zero
  · rw [absNorm_span_scaledRaw, row00004_norm_scaledRaw]
    norm_num [row00004_scaledNorm]

/-- Genuine zero-based relation row 5; 20 signed CSR entries. -/
def row00005_a : ℤ := (-14792122940638)
def row00005_b : ℤ := 5
def row00005_scaledNorm : ℤ := (-5856549408649861162663365665743766783370301861488838198011263030411852021760000000)

theorem row00005_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00005_a row00005_b) = row00005_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00005_a, row00005_b, row00005_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00005_ne_zero : scaledRaw row00005_a row00005_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00005_norm_scaledRaw]
  norm_num [row00005_scaledNorm]

theorem row00005_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00005_a, row00005_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00005_ne_zero
  · rw [absNorm_span_scaledRaw, row00005_norm_scaledRaw]
    norm_num [row00005_scaledNorm]

theorem row00005_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00005_a, row00005_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00005_ne_zero
  · rw [absNorm_span_scaledRaw, row00005_norm_scaledRaw]
    norm_num [row00005_scaledNorm]

theorem row00005_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00005_a row00005_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00005_a, row00005_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00005_ne_zero
  · rw [absNorm_span_scaledRaw, row00005_norm_scaledRaw]
    norm_num [row00005_scaledNorm]

/-- Genuine zero-based relation row 6; 21 signed CSR entries. -/
def row00006_a : ℤ := (-14791498826392)
def row00006_b : ℤ := 1
def row00006_scaledNorm : ℤ := (-9577965643189893443692040777483536198562235107891618821470378469492104855552000000)

theorem row00006_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00006_a row00006_b) = row00006_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00006_a, row00006_b, row00006_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00006_ne_zero : scaledRaw row00006_a row00006_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00006_norm_scaledRaw]
  norm_num [row00006_scaledNorm]

theorem row00006_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00006_a, row00006_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00006_ne_zero
  · rw [absNorm_span_scaledRaw, row00006_norm_scaledRaw]
    norm_num [row00006_scaledNorm]

theorem row00006_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00006_a, row00006_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00006_ne_zero
  · rw [absNorm_span_scaledRaw, row00006_norm_scaledRaw]
    norm_num [row00006_scaledNorm]

theorem row00006_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00006_a row00006_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00006_a, row00006_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00006_ne_zero
  · rw [absNorm_span_scaledRaw, row00006_norm_scaledRaw]
    norm_num [row00006_scaledNorm]

/-- Genuine zero-based relation row 7; 21 signed CSR entries. -/
def row00007_a : ℤ := (-14791362685713)
def row00007_b : ℤ := 2
def row00007_scaledNorm : ℤ := (-16140342910381045374819829569586261100790179098917710790735692332450892316672000000)

theorem row00007_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00007_a row00007_b) = row00007_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00007_a, row00007_b, row00007_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00007_ne_zero : scaledRaw row00007_a row00007_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00007_norm_scaledRaw]
  norm_num [row00007_scaledNorm]

theorem row00007_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00007_a, row00007_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00007_ne_zero
  · rw [absNorm_span_scaledRaw, row00007_norm_scaledRaw]
    norm_num [row00007_scaledNorm]

theorem row00007_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00007_a, row00007_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00007_ne_zero
  · rw [absNorm_span_scaledRaw, row00007_norm_scaledRaw]
    norm_num [row00007_scaledNorm]

theorem row00007_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00007_a row00007_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00007_a, row00007_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00007_ne_zero
  · rw [absNorm_span_scaledRaw, row00007_norm_scaledRaw]
    norm_num [row00007_scaledNorm]

/-- Genuine zero-based relation row 8; 22 signed CSR entries. -/
def row00008_a : ℤ := (-14791700787433)
def row00008_b : ℤ := 3
def row00008_scaledNorm : ℤ := (-18840199134113445222014664185099379061340138649989793212333414929393324441600000000)

theorem row00008_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00008_a row00008_b) = row00008_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00008_a, row00008_b, row00008_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00008_ne_zero : scaledRaw row00008_a row00008_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00008_norm_scaledRaw]
  norm_num [row00008_scaledNorm]

theorem row00008_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00008_a, row00008_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00008_ne_zero
  · rw [absNorm_span_scaledRaw, row00008_norm_scaledRaw]
    norm_num [row00008_scaledNorm]

theorem row00008_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00008_a, row00008_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00008_ne_zero
  · rw [absNorm_span_scaledRaw, row00008_norm_scaledRaw]
    norm_num [row00008_scaledNorm]

theorem row00008_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00008_a row00008_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00008_a, row00008_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00008_ne_zero
  · rw [absNorm_span_scaledRaw, row00008_norm_scaledRaw]
    norm_num [row00008_scaledNorm]

/-- Genuine zero-based relation row 9; 24 signed CSR entries. -/
def row00009_a : ℤ := (-14790567796487)
def row00009_b : ℤ := 2
def row00009_scaledNorm : ℤ := (-16138268932907623759881660045441761308979668851389519612703976874259125207040000000)

theorem row00009_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00009_a row00009_b) = row00009_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00009_a, row00009_b, row00009_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00009_ne_zero : scaledRaw row00009_a row00009_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00009_norm_scaledRaw]
  norm_num [row00009_scaledNorm]

theorem row00009_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00009_a, row00009_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00009_ne_zero
  · rw [absNorm_span_scaledRaw, row00009_norm_scaledRaw]
    norm_num [row00009_scaledNorm]

theorem row00009_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00009_a, row00009_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00009_ne_zero
  · rw [absNorm_span_scaledRaw, row00009_norm_scaledRaw]
    norm_num [row00009_scaledNorm]

theorem row00009_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00009_a row00009_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00009_a, row00009_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00009_ne_zero
  · rw [absNorm_span_scaledRaw, row00009_norm_scaledRaw]
    norm_num [row00009_scaledNorm]

/-- Genuine zero-based relation row 10; 21 signed CSR entries. -/
def row00010_a : ℤ := (-14790343424595)
def row00010_b : ℤ := 4
def row00010_scaledNorm : ℤ := (-15970459650557063679126909511909888196655986251810524016665343890013133930496000000)

theorem row00010_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00010_a row00010_b) = row00010_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00010_a, row00010_b, row00010_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00010_ne_zero : scaledRaw row00010_a row00010_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00010_norm_scaledRaw]
  norm_num [row00010_scaledNorm]

theorem row00010_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00010_a, row00010_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00010_ne_zero
  · rw [absNorm_span_scaledRaw, row00010_norm_scaledRaw]
    norm_num [row00010_scaledNorm]

theorem row00010_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00010_a, row00010_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00010_ne_zero
  · rw [absNorm_span_scaledRaw, row00010_norm_scaledRaw]
    norm_num [row00010_scaledNorm]

theorem row00010_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00010_a row00010_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00010_a, row00010_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00010_ne_zero
  · rw [absNorm_span_scaledRaw, row00010_norm_scaledRaw]
    norm_num [row00010_scaledNorm]

/-- Genuine zero-based relation row 11; 21 signed CSR entries. -/
def row00011_a : ℤ := (-14789935487563)
def row00011_b : ℤ := 2
def row00011_scaledNorm : ℤ := (-16136619237022814746166292905574307766761037098590594246748149337043375849472000000)

theorem row00011_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00011_a row00011_b) = row00011_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00011_a, row00011_b, row00011_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00011_ne_zero : scaledRaw row00011_a row00011_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00011_norm_scaledRaw]
  norm_num [row00011_scaledNorm]

theorem row00011_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00011_a, row00011_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00011_ne_zero
  · rw [absNorm_span_scaledRaw, row00011_norm_scaledRaw]
    norm_num [row00011_scaledNorm]

theorem row00011_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00011_a, row00011_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00011_ne_zero
  · rw [absNorm_span_scaledRaw, row00011_norm_scaledRaw]
    norm_num [row00011_scaledNorm]

theorem row00011_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00011_a row00011_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00011_a, row00011_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00011_ne_zero
  · rw [absNorm_span_scaledRaw, row00011_norm_scaledRaw]
    norm_num [row00011_scaledNorm]

/-- Genuine zero-based relation row 12; 22 signed CSR entries. -/
def row00012_a : ℤ := (-14789589492236)
def row00012_b : ℤ := 1
def row00012_scaledNorm : ℤ := (-9575280240463663352074741994342632397057609276481751422379415119659970560000000000)

theorem row00012_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00012_a row00012_b) = row00012_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00012_a, row00012_b, row00012_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00012_ne_zero : scaledRaw row00012_a row00012_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00012_norm_scaledRaw]
  norm_num [row00012_scaledNorm]

theorem row00012_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00012_a, row00012_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00012_ne_zero
  · rw [absNorm_span_scaledRaw, row00012_norm_scaledRaw]
    norm_num [row00012_scaledNorm]

theorem row00012_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00012_a, row00012_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00012_ne_zero
  · rw [absNorm_span_scaledRaw, row00012_norm_scaledRaw]
    norm_num [row00012_scaledNorm]

theorem row00012_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00012_a row00012_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00012_a, row00012_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00012_ne_zero
  · rw [absNorm_span_scaledRaw, row00012_norm_scaledRaw]
    norm_num [row00012_scaledNorm]

/-- Genuine zero-based relation row 13; 19 signed CSR entries. -/
def row00013_a : ℤ := (-14789325973497)
def row00013_b : ℤ := 4
def row00013_scaledNorm : ℤ := (-15965454710468953216835241950001375554769195832103048058822675009149916610560000000)

theorem row00013_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00013_a row00013_b) = row00013_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00013_a, row00013_b, row00013_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00013_ne_zero : scaledRaw row00013_a row00013_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00013_norm_scaledRaw]
  norm_num [row00013_scaledNorm]

theorem row00013_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00013_a, row00013_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00013_ne_zero
  · rw [absNorm_span_scaledRaw, row00013_norm_scaledRaw]
    norm_num [row00013_scaledNorm]

theorem row00013_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00013_a, row00013_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00013_ne_zero
  · rw [absNorm_span_scaledRaw, row00013_norm_scaledRaw]
    norm_num [row00013_scaledNorm]

theorem row00013_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00013_a row00013_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00013_a, row00013_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00013_ne_zero
  · rw [absNorm_span_scaledRaw, row00013_norm_scaledRaw]
    norm_num [row00013_scaledNorm]

/-- Genuine zero-based relation row 14; 22 signed CSR entries. -/
def row00014_a : ℤ := (-14788957049708)
def row00014_b : ℤ := 1
def row00014_scaledNorm : ℤ := (-9574390821793565864372509590277959521259506097705436671464550743781511495680000000)

theorem row00014_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00014_a row00014_b) = row00014_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00014_a, row00014_b, row00014_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00014_ne_zero : scaledRaw row00014_a row00014_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00014_norm_scaledRaw]
  norm_num [row00014_scaledNorm]

theorem row00014_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00014_a, row00014_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00014_ne_zero
  · rw [absNorm_span_scaledRaw, row00014_norm_scaledRaw]
    norm_num [row00014_scaledNorm]

theorem row00014_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00014_a, row00014_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00014_ne_zero
  · rw [absNorm_span_scaledRaw, row00014_norm_scaledRaw]
    norm_num [row00014_scaledNorm]

theorem row00014_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00014_a row00014_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00014_a, row00014_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00014_ne_zero
  · rw [absNorm_span_scaledRaw, row00014_norm_scaledRaw]
    norm_num [row00014_scaledNorm]

/-- Genuine zero-based relation row 15; 26 signed CSR entries. -/
def row00015_a : ℤ := (-14788945354626)
def row00015_b : ℤ := 1
def row00015_scaledNorm : ℤ := (-9574374375133178164797963298384116289384097559160510958728652964976697180160000000)

theorem row00015_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00015_a row00015_b) = row00015_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00015_a, row00015_b, row00015_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00015_ne_zero : scaledRaw row00015_a row00015_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00015_norm_scaledRaw]
  norm_num [row00015_scaledNorm]

theorem row00015_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00015_a, row00015_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00015_ne_zero
  · rw [absNorm_span_scaledRaw, row00015_norm_scaledRaw]
    norm_num [row00015_scaledNorm]

theorem row00015_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00015_a, row00015_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00015_ne_zero
  · rw [absNorm_span_scaledRaw, row00015_norm_scaledRaw]
    norm_num [row00015_scaledNorm]

theorem row00015_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00015_a row00015_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00015_a, row00015_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00015_ne_zero
  · rw [absNorm_span_scaledRaw, row00015_norm_scaledRaw]
    norm_num [row00015_scaledNorm]

/-- Genuine zero-based relation row 16; 23 signed CSR entries. -/
def row00016_a : ℤ := (-14788602452739)
def row00016_b : ℤ := 1
def row00016_scaledNorm : ℤ := (-9573892162675636542849780708703598082962368406887195964236369684784499277824000000)

theorem row00016_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00016_a row00016_b) = row00016_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00016_a, row00016_b, row00016_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00016_ne_zero : scaledRaw row00016_a row00016_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00016_norm_scaledRaw]
  norm_num [row00016_scaledNorm]

theorem row00016_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00016_a, row00016_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00016_ne_zero
  · rw [absNorm_span_scaledRaw, row00016_norm_scaledRaw]
    norm_num [row00016_scaledNorm]

theorem row00016_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00016_a, row00016_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00016_ne_zero
  · rw [absNorm_span_scaledRaw, row00016_norm_scaledRaw]
    norm_num [row00016_scaledNorm]

theorem row00016_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00016_a row00016_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00016_a, row00016_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00016_ne_zero
  · rw [absNorm_span_scaledRaw, row00016_norm_scaledRaw]
    norm_num [row00016_scaledNorm]

/-- Genuine zero-based relation row 17; 21 signed CSR entries. -/
def row00017_a : ℤ := (-14787967296737)
def row00017_b : ℤ := 4
def row00017_scaledNorm : ℤ := (-15958771831733183993054311240946073303973878130768748093760477304685400883200000000)

theorem row00017_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00017_a row00017_b) = row00017_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00017_a, row00017_b, row00017_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00017_ne_zero : scaledRaw row00017_a row00017_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00017_norm_scaledRaw]
  norm_num [row00017_scaledNorm]

theorem row00017_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00017_a, row00017_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00017_ne_zero
  · rw [absNorm_span_scaledRaw, row00017_norm_scaledRaw]
    norm_num [row00017_scaledNorm]

theorem row00017_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00017_a, row00017_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00017_ne_zero
  · rw [absNorm_span_scaledRaw, row00017_norm_scaledRaw]
    norm_num [row00017_scaledNorm]

theorem row00017_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00017_a row00017_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00017_a, row00017_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00017_ne_zero
  · rw [absNorm_span_scaledRaw, row00017_norm_scaledRaw]
    norm_num [row00017_scaledNorm]

/-- Genuine zero-based relation row 18; 21 signed CSR entries. -/
def row00018_a : ℤ := (-14787281972213)
def row00018_b : ℤ := 1
def row00018_scaledNorm : ℤ := (-9572035329607698957320941721298069825064963443037360040644647277240121180160000000)

theorem row00018_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00018_a row00018_b) = row00018_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00018_a, row00018_b, row00018_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00018_ne_zero : scaledRaw row00018_a row00018_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00018_norm_scaledRaw]
  norm_num [row00018_scaledNorm]

theorem row00018_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00018_a, row00018_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00018_ne_zero
  · rw [absNorm_span_scaledRaw, row00018_norm_scaledRaw]
    norm_num [row00018_scaledNorm]

theorem row00018_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00018_a, row00018_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00018_ne_zero
  · rw [absNorm_span_scaledRaw, row00018_norm_scaledRaw]
    norm_num [row00018_scaledNorm]

theorem row00018_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00018_a row00018_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00018_a, row00018_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00018_ne_zero
  · rw [absNorm_span_scaledRaw, row00018_norm_scaledRaw]
    norm_num [row00018_scaledNorm]

/-- Genuine zero-based relation row 19; 21 signed CSR entries. -/
def row00019_a : ℤ := (-14787143490456)
def row00019_b : ℤ := 5
def row00019_scaledNorm : ℤ := (-5826540048697014006916453441237691279327786704205305179831834475032102666240000000)

theorem row00019_norm_scaledRaw : Algebra.norm ℤ (scaledRaw row00019_a row00019_b) = row00019_scaledNorm := by
  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]
  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, row00019_a, row00019_b, row00019_scaledNorm,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row00019_ne_zero : scaledRaw row00019_a row00019_b ≠ 0 := by
  apply scaledRaw_ne_zero_of_norm_ne_zero
  rw [row00019_norm_scaledRaw]
  norm_num [row00019_scaledNorm]

theorem row00019_seven_quadratic_sq_dvd : Seven.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  apply seven_quadratic_sq_dvd_span
  · norm_num [SevenLinearCertificate, midResidue, midD, midC0, midC1, row00019_a, row00019_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00019_ne_zero
  · rw [absNorm_span_scaledRaw, row00019_norm_scaledRaw]
    norm_num [row00019_scaledNorm]

theorem row00019_eleven_quadratic_dvd : Eleven.vTwo.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  apply eleven_quadratic_dvd_span
  · norm_num [ElevenLinearCertificate, midResidue, midD, midC0, midC1, row00019_a, row00019_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00019_ne_zero
  · rw [absNorm_span_scaledRaw, row00019_norm_scaledRaw]
    norm_num [row00019_scaledNorm]

theorem row00019_thirteen_quadratic_sq_dvd : Thirteen.vTwo.asIdeal ^ 2 ∣
    Ideal.span {scaledRaw row00019_a row00019_b} := by
  apply thirteen_quadratic_sq_dvd_span
  · norm_num [ThirteenLinearCertificate, midResidue, midD, midC0, midC1, row00019_a, row00019_b,
      K28Cubic.c1, K28Cubic.k]
  · exact row00019_ne_zero
  · rw [absNorm_span_scaledRaw, row00019_norm_scaledRaw]
    norm_num [row00019_scaledNorm]

#print axioms row00000_seven_quadratic_sq_dvd
#print axioms row00000_eleven_quadratic_dvd
#print axioms row00000_thirteen_quadratic_sq_dvd
#print axioms row00001_seven_quadratic_sq_dvd
#print axioms row00001_eleven_quadratic_dvd
#print axioms row00001_thirteen_quadratic_sq_dvd
#print axioms row00002_seven_quadratic_sq_dvd
#print axioms row00002_eleven_quadratic_dvd
#print axioms row00002_thirteen_quadratic_sq_dvd
#print axioms row00003_seven_quadratic_sq_dvd
#print axioms row00003_eleven_quadratic_dvd
#print axioms row00003_thirteen_quadratic_sq_dvd
#print axioms row00004_seven_quadratic_sq_dvd
#print axioms row00004_eleven_quadratic_dvd
#print axioms row00004_thirteen_quadratic_sq_dvd
#print axioms row00005_seven_quadratic_sq_dvd
#print axioms row00005_eleven_quadratic_dvd
#print axioms row00005_thirteen_quadratic_sq_dvd
#print axioms row00006_seven_quadratic_sq_dvd
#print axioms row00006_eleven_quadratic_dvd
#print axioms row00006_thirteen_quadratic_sq_dvd
#print axioms row00007_seven_quadratic_sq_dvd
#print axioms row00007_eleven_quadratic_dvd
#print axioms row00007_thirteen_quadratic_sq_dvd
#print axioms row00008_seven_quadratic_sq_dvd
#print axioms row00008_eleven_quadratic_dvd
#print axioms row00008_thirteen_quadratic_sq_dvd
#print axioms row00009_seven_quadratic_sq_dvd
#print axioms row00009_eleven_quadratic_dvd
#print axioms row00009_thirteen_quadratic_sq_dvd
#print axioms row00010_seven_quadratic_sq_dvd
#print axioms row00010_eleven_quadratic_dvd
#print axioms row00010_thirteen_quadratic_sq_dvd
#print axioms row00011_seven_quadratic_sq_dvd
#print axioms row00011_eleven_quadratic_dvd
#print axioms row00011_thirteen_quadratic_sq_dvd
#print axioms row00012_seven_quadratic_sq_dvd
#print axioms row00012_eleven_quadratic_dvd
#print axioms row00012_thirteen_quadratic_sq_dvd
#print axioms row00013_seven_quadratic_sq_dvd
#print axioms row00013_eleven_quadratic_dvd
#print axioms row00013_thirteen_quadratic_sq_dvd
#print axioms row00014_seven_quadratic_sq_dvd
#print axioms row00014_eleven_quadratic_dvd
#print axioms row00014_thirteen_quadratic_sq_dvd
#print axioms row00015_seven_quadratic_sq_dvd
#print axioms row00015_eleven_quadratic_dvd
#print axioms row00015_thirteen_quadratic_sq_dvd
#print axioms row00016_seven_quadratic_sq_dvd
#print axioms row00016_eleven_quadratic_dvd
#print axioms row00016_thirteen_quadratic_sq_dvd
#print axioms row00017_seven_quadratic_sq_dvd
#print axioms row00017_eleven_quadratic_dvd
#print axioms row00017_thirteen_quadratic_sq_dvd
#print axioms row00018_seven_quadratic_sq_dvd
#print axioms row00018_eleven_quadratic_dvd
#print axioms row00018_thirteen_quadratic_sq_dvd
#print axioms row00019_seven_quadratic_sq_dvd
#print axioms row00019_eleven_quadratic_dvd
#print axioms row00019_thirteen_quadratic_sq_dvd

end Elkies28.NonScalar.GeneratedQuadraticScaled
