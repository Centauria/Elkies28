/-
F2-dimension version of the actual factor S-unit/class bound, specialized to
Elkies28 at the end.
-/
import FactorUnitClassBound

open Polynomial
open WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.NormUnitClass

noncomputable section

variable {B F M : Type*} [CommRing B] [IsDedekindDomain B]
  [Field F] [Algebra B F] [IsFractionRing B F] [CommMonoid M]

lemma unitSquareClasses_sq (S : Set (HeightOneSpectrum B))
    (x : UnitSquareClasses (F := F) S) : x ^ 2 = 1 := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨u, by simp [pow_two]⟩

/-- The S-unit square classes are naturally an F2-vector space. -/
noncomputable def unitSquareClassesZMod2Module (S : Set (HeightOneSpectrum B)) :
    Module (ZMod 2) (Additive (UnitSquareClasses (F := F) S)) :=
  AddCommGroup.zmodModule (n := 2) (G := Additive (UnitSquareClasses (F := F) S))
    (fun x => by
      rw [two_nsmul]
      have hsq : (Additive.toMul x) ^ 2 = 1 := unitSquareClasses_sq S _
      simpa only [two_nsmul, ofMul_pow, ofMul_toMul, ofMul_one] using
        congrArg Additive.ofMul hsq)

/-- Hence so is the kernel of the S-unit norm map. -/
noncomputable def unitNormKernelZMod2Module
    (N : Units.modPow F 2 →* Units.modPow M 2) (S : Set (HeightOneSpectrum B)) :
    Module (ZMod 2) (Additive (unitNormClass (F := F) N S).ker) :=
  AddCommGroup.zmodModule (n := 2)
    (G := Additive (unitNormClass (F := F) N S).ker) (fun x => by
      rw [two_nsmul]
      have hsq : (Additive.toMul x) ^ 2 = 1 :=
        Subtype.ext (unitSquareClasses_sq S (Additive.toMul x).1)
      simpa only [two_nsmul, ofMul_pow, ofMul_toMul, ofMul_one] using
        congrArg Additive.ofMul hsq)

/-- Finiteness of S-unit square classes, using the already compiled ModN
finiteness argument. -/
noncomputable def finite_unitSquareClasses [IsMulFG Bˣ]
    (S : Set (HeightOneSpectrum B)) (hS : S.Finite) :
    Finite (UnitSquareClasses (F := F) S) := by
  letI : IsMulFG (S.unit F) := fg_sUnit F S hS
  letI : Module.Finite ℤ (Additive (S.unit F)) := inferInstance
  letI : Module.Finite (ZMod 2) (ModN (Additive (S.unit F)) 2) := modN_finite_fix _ _
  letI : Finite (ModN (Additive (S.unit F)) 2) := Module.finite_of_finite (ZMod 2)
  exact Finite.of_equiv _ (SelmerUnitClass.quotPowEquivModN (G := S.unit F) 2).symm

end

end Elkies28.NormUnitClass

namespace Elkies28.NormalFactor

noncomputable section

variable {K R : Type*} [Field K] [CommRing R] [IsDedekindDomain R]
  [Algebra R K] [IsFractionRing R K]
  (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- F2-dimension of the exact S-unit norm contribution. -/
noncomputable def dimFactorUnitNormKernel (S : Set (HeightOneSpectrum R)) (p : W.f.Factors) : ℕ :=
  letI : Module (ZMod 2) (Additive (FactorUnitNormKernel W S p)) :=
    Elkies28.NormUnitClass.unitNormKernelZMod2Module
      (factorNormMap W p) (FactorPrimesAbove W S p)
  Module.finrank (ZMod 2) (Additive (FactorUnitNormKernel W S p))

/-- Dimension form of `natCard_factorNormRestricted_le`. -/
theorem finrank_factorNormRestricted_le
    (S : Set (HeightOneSpectrum R)) (p : W.f.Factors)
    [IsMulFG (W.ringOfIntegersFactor R p)ˣ]
    [Finite (ClassGroup (W.ringOfIntegersFactor R p))] (hS : S.Finite) :
    letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) :=
      factorNormRestrictedZMod2Module W S p
    Module.finrank (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) ≤
      dimFactorUnitNormKernel W S p + classTorsionRank2 (W.ringOfIntegersFactor R p) := by
  let B := W.ringOfIntegersFactor R p
  let L := AdjoinRoot (p : K[X])
  let T := FactorPrimesAbove W S p
  have hT : T.Finite := HeightOneSpectrum.primesAbove_finite R B hS
  letI : Finite (ClassGroup (T.integer L)) :=
    Finite.of_surjective (ClassGroup.extendedHom B (T.integer L))
      (IsDedekindDomain.SInteger.extendedHom_surjective L T)
  letI : Finite (selmerGroup (R := B) (K := L) (S := T) (n := 2)) :=
    finite_selmerGroup B L T 2 hT
  letI : Finite (FactorNormRestrictedSelmer W S p) :=
    Finite.of_injective
      (fun x : FactorNormRestrictedSelmer W S p =>
        (⟨x.1, x.2.2⟩ : selmerGroup (R := B) (K := L) (S := T) (n := 2)))
      (fun _ _ h => Subtype.ext (congrArg
        (fun z : selmerGroup (R := B) (K := L) (S := T) (n := 2) =>
          (z : Units.modPow L 2)) h))
  letI : Finite (Elkies28.NormUnitClass.UnitSquareClasses (F := L) T) :=
    Elkies28.NormUnitClass.finite_unitSquareClasses T hT
  letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) :=
    factorNormRestrictedZMod2Module W S p
  letI : Module (ZMod 2) (Additive (FactorUnitNormKernel W S p)) :=
    Elkies28.NormUnitClass.unitNormKernelZMod2Module (factorNormMap W p) T
  have hcard := natCard_factorNormRestricted_le W S p hS
  have hH : Nat.card (FactorNormRestrictedSelmer W S p) =
      2 ^ Module.finrank (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) := by
    calc
      Nat.card (FactorNormRestrictedSelmer W S p) =
          Nat.card (Additive (FactorNormRestrictedSelmer W S p)) :=
        Nat.card_congr (Additive.ofMul : FactorNormRestrictedSelmer W S p ≃
          Additive (FactorNormRestrictedSelmer W S p))
      _ = 2 ^ Module.finrank (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
          (V := Additive (FactorNormRestrictedSelmer W S p))
  have hU : Nat.card (FactorUnitNormKernel W S p) = 2 ^ dimFactorUnitNormKernel W S p := by
    calc
      Nat.card (FactorUnitNormKernel W S p) = Nat.card (Additive (FactorUnitNormKernel W S p)) :=
        Nat.card_congr (Additive.ofMul : FactorUnitNormKernel W S p ≃
          Additive (FactorUnitNormKernel W S p))
      _ = 2 ^ Module.finrank (ZMod 2) (Additive (FactorUnitNormKernel W S p)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
          (V := Additive (FactorUnitNormKernel W S p))
      _ = 2 ^ dimFactorUnitNormKernel W S p := rfl
  rw [hH, hU, ← pow_add] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard


/-- Stronger dimension form retaining the localized class group.  This is the
form to which a subsequent `g_S ≤ 12` computation applies; it cannot be inferred
from the ordinary-class weakening below. -/
theorem finrank_factorNormRestricted_le_localized
    (S : Set (HeightOneSpectrum R)) (p : W.f.Factors)
    [IsMulFG (W.ringOfIntegersFactor R p)ˣ]
    [Finite (ClassGroup (W.ringOfIntegersFactor R p))] (hS : S.Finite) :
    letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) :=
      factorNormRestrictedZMod2Module W S p
    Module.finrank (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) ≤
      dimFactorUnitNormKernel W S p + classTorsionRank2
        ((FactorPrimesAbove W S p).integer (AdjoinRoot (p : K[X]))) := by
  let B := W.ringOfIntegersFactor R p
  let L := AdjoinRoot (p : K[X])
  let T := FactorPrimesAbove W S p
  have hT : T.Finite := HeightOneSpectrum.primesAbove_finite R B hS
  letI : Finite (ClassGroup (T.integer L)) :=
    Finite.of_surjective (ClassGroup.extendedHom B (T.integer L))
      (IsDedekindDomain.SInteger.extendedHom_surjective L T)
  letI : Finite (selmerGroup (R := B) (K := L) (S := T) (n := 2)) :=
    finite_selmerGroup B L T 2 hT
  letI : Finite (FactorNormRestrictedSelmer W S p) :=
    Finite.of_injective
      (fun x : FactorNormRestrictedSelmer W S p =>
        (⟨x.1, x.2.2⟩ : selmerGroup (R := B) (K := L) (S := T) (n := 2)))
      (fun _ _ h => Subtype.ext (congrArg
        (fun z : selmerGroup (R := B) (K := L) (S := T) (n := 2) =>
          (z : Units.modPow L 2)) h))
  letI : Finite (Elkies28.NormUnitClass.UnitSquareClasses (F := L) T) :=
    Elkies28.NormUnitClass.finite_unitSquareClasses T hT
  letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) :=
    factorNormRestrictedZMod2Module W S p
  letI : Module (ZMod 2) (Additive (FactorUnitNormKernel W S p)) :=
    Elkies28.NormUnitClass.unitNormKernelZMod2Module (factorNormMap W p) T
  have hcard := Elkies28.NormUnitClass.natCard_normRestricted_le
    (B := B) (F := L) (M := K) (factorNormMap W p) T hT
  change Nat.card (FactorNormRestrictedSelmer W S p) ≤
    Nat.card (FactorUnitNormKernel W S p) * 2 ^ classTorsionRank2 (T.integer L) at hcard
  have hH : Nat.card (FactorNormRestrictedSelmer W S p) =
      2 ^ Module.finrank (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) := by
    calc
      Nat.card (FactorNormRestrictedSelmer W S p) =
          Nat.card (Additive (FactorNormRestrictedSelmer W S p)) :=
        Nat.card_congr (Additive.ofMul : FactorNormRestrictedSelmer W S p ≃
          Additive (FactorNormRestrictedSelmer W S p))
      _ = 2 ^ Module.finrank (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
          (V := Additive (FactorNormRestrictedSelmer W S p))
  have hU : Nat.card (FactorUnitNormKernel W S p) = 2 ^ dimFactorUnitNormKernel W S p := by
    calc
      Nat.card (FactorUnitNormKernel W S p) = Nat.card (Additive (FactorUnitNormKernel W S p)) :=
        Nat.card_congr (Additive.ofMul : FactorUnitNormKernel W S p ≃
          Additive (FactorUnitNormKernel W S p))
      _ = 2 ^ Module.finrank (ZMod 2) (Additive (FactorUnitNormKernel W S p)) := by
        simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
          (V := Additive (FactorUnitNormKernel W S p))
      _ = 2 ^ dimFactorUnitNormKernel W S p := rfl
  rw [hH, hU, ← pow_add] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

end

end Elkies28.NormalFactor

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

/-- The existing numerical rank problem is reduced, without any new norm
assumption, to the S-unit norm-kernel dimension and the ordinary class rank of
the normalized cubic's integral closure. -/
local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

theorem dimFactorNormSel_le_unit_add_class :
    dimFactorNormSel ≤
      dimFactorUnitNormKernel ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor +
      classTorsionRank2 (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) := by
  letI : Fact (Irreducible (e28Factor : Polynomial ℚ)) := ⟨e28Factor.irreducible⟩
  letI : Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)) :=
    NumberField.finite_classGroup_integralClosure ℚ
      (AdjoinRoot (e28Factor : Polynomial ℚ))
  letI : IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (e28Factor : Polynomial ℚ))
  exact finrank_factorNormRestricted_le ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))


/-- Localized-class form appropriate for the candidate `g_S ≤ 12` input. -/
theorem dimFactorNormSel_le_unit_add_localized_class :
    dimFactorNormSel ≤
      dimFactorUnitNormKernel ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor +
      classTorsionRank2 ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) := by
  letI : Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)) :=
    NumberField.finite_classGroup_integralClosure ℚ
      (AdjoinRoot (e28Factor : Polynomial ℚ))
  letI : IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)ˣ :=
    NumberField.fg_units_integralClosure ℚ (AdjoinRoot (e28Factor : Polynomial ℚ))
  exact finrank_factorNormRestricted_le_localized ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))

/-- The rank bound in the actual S-unit/class form. -/
theorem rank_elkies28_le_unit_add_class :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤
      dimFactorUnitNormKernel ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor +
      classTorsionRank2 (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  rank_elkies28_le_dimFactorNormSel.trans dimFactorNormSel_le_unit_add_class

#print axioms Elkies28.NormUnitClass.finite_unitSquareClasses
#print axioms Elkies28.NormalFactor.finrank_factorNormRestricted_le
#print axioms Elkies28.NormalFactor.finrank_factorNormRestricted_le_localized
#print axioms Elkies28.E28Norm.dimFactorNormSel_le_unit_add_class
#print axioms Elkies28.E28Norm.dimFactorNormSel_le_unit_add_localized_class
#print axioms Elkies28.E28Norm.rank_elkies28_le_unit_add_class

end

end Elkies28.E28Norm
