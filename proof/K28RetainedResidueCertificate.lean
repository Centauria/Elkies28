import NonScalar.GeneratedColumns.Blocks.R00000R01000
import NonScalar.GeneratedColumns.Blocks.R01000R02000
import NonScalar.GeneratedColumns.Blocks.R03000R04000
import NonScalar.GeneratedColumns.Blocks.R04000R05000
import NonScalar.GeneratedColumns.Blocks.R05000R06000
import NonScalar.GeneratedColumns.Blocks.R17000R18000
import NonScalar.GeneratedColumns.Blocks.R23000R24000
import NonScalar.GeneratedColumns.Blocks.R64000R65000
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import K28Audit.AxiomCheck

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
set_option maxRecDepth 200000

/-! Literal GF2 detection data and genuine retained-prime certificates.
The residue bits are not yet interpreted as ordinary-class generation.
A separate local-square/Hecke-character bridge is required for that.
-/
namespace Elkies28.K28RetainedResidueCertificate
noncomputable section
open Elkies28.K28OrdinaryPresentation Elkies28.K28RootDatum
open Elkies28.NonScalar.GeneratedColumns.Blocks

def retainedCoordinate : Fin 20 → Fin 92638 :=
  ![18, 19, 29, 40, 47, 52, 57, 94, 153, 156, 188, 225, 419, 1057, 3617, 4476, 5932, 17088, 23984, 64964]
def rootCertificate : Fin 20 → Elkies28.K28CompactRoot.RootCert :=
  ![R00000R01000.rootCert_00018, R00000R01000.rootCert_00019, R00000R01000.rootCert_00029, R00000R01000.rootCert_00040, R00000R01000.rootCert_00047, R00000R01000.rootCert_00052, R00000R01000.rootCert_00057, R00000R01000.rootCert_00094, R00000R01000.rootCert_00153, R00000R01000.rootCert_00156, R00000R01000.rootCert_00188, R00000R01000.rootCert_00225, R00000R01000.rootCert_00419, R01000R02000.rootCert_01057, R03000R04000.rootCert_03617, R04000R05000.rootCert_04476, R05000R06000.rootCert_05932, R17000R18000.rootCert_17088, R23000R24000.rootCert_23984, R64000R65000.rootCert_64964]
def selectedRationalPrime : Fin 20 → ℕ :=
  ![41, 41, 101, 137, 197, 229, 257, 457, 797, 809, 1009, 1213, 2917, 8389, 34313, 43801, 59341, 188189, 274277, 817669]

theorem ordinaryPrime_at_retainedCoordinate (j : Fin 20) :
    ordinaryPrime (retainedCoordinate j) =
      Elkies28.K28CompactRoot.primeOfCert (rootCertificate j) := by
  fin_cases j
  · exact R00000R01000.ordinaryPrime_00018
  · exact R00000R01000.ordinaryPrime_00019
  · exact R00000R01000.ordinaryPrime_00029
  · exact R00000R01000.ordinaryPrime_00040
  · exact R00000R01000.ordinaryPrime_00047
  · exact R00000R01000.ordinaryPrime_00052
  · exact R00000R01000.ordinaryPrime_00057
  · exact R00000R01000.ordinaryPrime_00094
  · exact R00000R01000.ordinaryPrime_00153
  · exact R00000R01000.ordinaryPrime_00156
  · exact R00000R01000.ordinaryPrime_00188
  · exact R00000R01000.ordinaryPrime_00225
  · exact R00000R01000.ordinaryPrime_00419
  · exact R01000R02000.ordinaryPrime_01057
  · exact R03000R04000.ordinaryPrime_03617
  · exact R04000R05000.ordinaryPrime_04476
  · exact R05000R06000.ordinaryPrime_05932
  · exact R17000R18000.ordinaryPrime_17088
  · exact R23000R24000.ordinaryPrime_23984
  · exact R64000R65000.ordinaryPrime_64964

theorem retainedCoordinate_injective : Function.Injective retainedCoordinate := by decide+kernel

def residueDetectionMatrix : Matrix (Fin 20) (Fin 22) (ZMod 2) :=
  ![![1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1], ![1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1], ![0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0], ![1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0], ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0], ![1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0], ![1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0], ![1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0], ![0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def selectedShortColumns : Fin 20 → Fin 22 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20]
def minorInverse : Matrix (Fin 20) (Fin 20) (ZMod 2) :=
  ![![1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0], ![1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0], ![1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], ![1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1], ![0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], ![0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0], ![0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1], ![1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1], ![0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1]]

theorem minor_mul_inverse :
    (residueDetectionMatrix.submatrix id selectedShortColumns) * minorInverse = 1 := by
  decide+kernel
theorem inverse_mul_minor :
    minorInverse * (residueDetectionMatrix.submatrix id selectedShortColumns) = 1 := by
  decide+kernel

theorem minor_isUnit : IsUnit (residueDetectionMatrix.submatrix id selectedShortColumns) := by
  exact ⟨⟨_, minorInverse, minor_mul_inverse, inverse_mul_minor⟩, rfl⟩
theorem minor_rank_eq_twenty :
    (residueDetectionMatrix.submatrix id selectedShortColumns).rank = 20 := by
  simpa using Matrix.rank_of_isUnit _ minor_isUnit

/-! The entire selected 20 by 22 residue-bit matrix has rank exactly 20. -/
theorem residueDetectionMatrix_rank_eq_twenty :
    residueDetectionMatrix.rank = 20 := by
  apply le_antisymm (Matrix.rank_le_height _)
  calc
    20 = (residueDetectionMatrix.submatrix id selectedShortColumns).rank := minor_rank_eq_twenty.symm
    _ ≤ residueDetectionMatrix.rank := Matrix.rank_submatrix_le _ _ _

end
end Elkies28.K28RetainedResidueCertificate
#print sig Elkies28.K28RetainedResidueCertificate.retainedCoordinate
#print sig Elkies28.K28RetainedResidueCertificate.rootCertificate
#print sig Elkies28.K28RetainedResidueCertificate.ordinaryPrime_at_retainedCoordinate
#print sig Elkies28.K28RetainedResidueCertificate.retainedCoordinate_injective
#print sig Elkies28.K28RetainedResidueCertificate.residueDetectionMatrix
#print sig Elkies28.K28RetainedResidueCertificate.selectedShortColumns
#print sig Elkies28.K28RetainedResidueCertificate.minorInverse
#print sig Elkies28.K28RetainedResidueCertificate.minor_mul_inverse
#print sig Elkies28.K28RetainedResidueCertificate.inverse_mul_minor
#print sig Elkies28.K28RetainedResidueCertificate.minor_isUnit
#print sig Elkies28.K28RetainedResidueCertificate.minor_rank_eq_twenty
#print sig Elkies28.K28RetainedResidueCertificate.residueDetectionMatrix_rank_eq_twenty
assert_axioms_only Elkies28.K28RetainedResidueCertificate.retainedCoordinate
assert_axioms_only Elkies28.K28RetainedResidueCertificate.rootCertificate
assert_axioms_only Elkies28.K28RetainedResidueCertificate.ordinaryPrime_at_retainedCoordinate
assert_axioms_only Elkies28.K28RetainedResidueCertificate.retainedCoordinate_injective
assert_axioms_only Elkies28.K28RetainedResidueCertificate.residueDetectionMatrix
assert_axioms_only Elkies28.K28RetainedResidueCertificate.selectedShortColumns
assert_axioms_only Elkies28.K28RetainedResidueCertificate.minorInverse
assert_axioms_only Elkies28.K28RetainedResidueCertificate.minor_mul_inverse
assert_axioms_only Elkies28.K28RetainedResidueCertificate.inverse_mul_minor
assert_axioms_only Elkies28.K28RetainedResidueCertificate.minor_isUnit
assert_axioms_only Elkies28.K28RetainedResidueCertificate.minor_rank_eq_twenty
assert_axioms_only Elkies28.K28RetainedResidueCertificate.residueDetectionMatrix_rank_eq_twenty
