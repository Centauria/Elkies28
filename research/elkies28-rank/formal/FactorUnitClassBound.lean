/-
The actual one-factor norm-restricted closed group, with its S-unit norm kernel
and ordinary class-rank bound on the integral closure.
-/
import NormUnitClassExact
import ClassLocalization

open Polynomial
open WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.NormalFactor

noncomputable section

variable {K R : Type*} [Field K] [CommRing R] [IsDedekindDomain R]
  [Algebra R K] [IsFractionRing R K]
  (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- Primes of the one-factor integral closure above the base bad-prime set. -/
abbrev FactorPrimesAbove (S : Set (HeightOneSpectrum R)) (p : W.f.Factors) :
    Set (HeightOneSpectrum (W.ringOfIntegersFactor R p)) :=
  HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S

/-- The norm from the factor field to the base field, on square classes. -/
noncomputable abbrev factorNormMap (p : W.f.Factors) :
    Units.modPow (AdjoinRoot (p : K[X])) 2 →* Units.modPow K 2 :=
  Units.modPow.map (Algebra.norm K) 2

/-- The S-unit square-class norm map associated to the actual factor model. -/
noncomputable abbrev FactorUnitNormClass (S : Set (HeightOneSpectrum R)) (p : W.f.Factors) :=
  Elkies28.NormUnitClass.unitNormClass
    (B := W.ringOfIntegersFactor R p) (F := AdjoinRoot (p : K[X])) (M := K)
    (factorNormMap W p) (FactorPrimesAbove W S p)

/-- Its kernel is the unit contribution to the norm-restricted group. -/
abbrev FactorUnitNormKernel (S : Set (HeightOneSpectrum R)) (p : W.f.Factors) :=
  (FactorUnitNormClass W S p).ker

/-- **Actual factor S-unit/class bound.**  The second factor can be weakened to
the ordinary class 2-rank of the integral closure.  The first factor remains
exactly the kernel of the norm on S-unit square classes. -/
theorem natCard_factorNormRestricted_le
    (S : Set (HeightOneSpectrum R)) (p : W.f.Factors)
    [IsMulFG (W.ringOfIntegersFactor R p)ˣ]
    [Finite (ClassGroup (W.ringOfIntegersFactor R p))] (hS : S.Finite) :
    Nat.card (FactorNormRestrictedSelmer W S p) ≤
      Nat.card (FactorUnitNormKernel W S p) *
        2 ^ classTorsionRank2 (W.ringOfIntegersFactor R p) := by
  let B := W.ringOfIntegersFactor R p
  let L := AdjoinRoot (p : K[X])
  let T := FactorPrimesAbove W S p
  have hT : T.Finite := HeightOneSpectrum.primesAbove_finite R B hS
  letI : Finite (ClassGroup (T.integer L)) :=
    Finite.of_surjective (ClassGroup.extendedHom B (T.integer L))
      (IsDedekindDomain.SInteger.extendedHom_surjective L T)
  have hmain := Elkies28.NormUnitClass.natCard_normRestricted_le
    (B := B) (F := L) (M := K) (factorNormMap W p) T hT
  have hg : classTorsionRank2 (T.integer L) ≤ classTorsionRank2 B :=
    Elkies28.ClassLocalization.classTorsionRank2_integer_le T
  have hpow : 2 ^ classTorsionRank2 (T.integer L) ≤ 2 ^ classTorsionRank2 B :=
    Nat.pow_le_pow_right (by norm_num) hg
  exact hmain.trans (Nat.mul_le_mul_left _ hpow)

#print axioms Elkies28.NormalFactor.natCard_factorNormRestricted_le

end

end Elkies28.NormalFactor
