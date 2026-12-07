/-
F2-dimension form of the actual norm/factor bridge, specialized to Elkies28.
No numerical upper bound is asserted here.
-/
import FactorNormBridge
import NormE28

open Polynomial
open WeierstrassCurve IsDedekindDomain

namespace Elkies28.NormalFactor

noncomputable section

variable {K : Type*} [Field K] (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]

/-- Every element of a subgroup of the square-class group is killed by two. -/
noncomputable def factorNormRestrictedZMod2Module {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (p : W.f.Factors) :
    Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S p)) :=
  AddCommGroup.zmodModule (n := 2)
    (G := Additive (FactorNormRestrictedSelmer W S p)) (fun x => by
      rw [two_nsmul]
      have hsq : (Additive.toMul x) ^ 2 = 1 :=
        Subtype.ext (Units.modPow.pow_eq_one (m := (Additive.toMul x).1))
      simpa only [two_nsmul, ofMul_pow, ofMul_toMul, ofMul_one] using
        congrArg Additive.ofMul hsq)

/-- The membership-preserving multiplicative equivalence is automatically
`ZMod 2`-linear on the associated additive groups. -/
noncomputable def normRestrictedFactorLinearEquiv {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) :
    letI : Module (ZMod 2)
      (Additive (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S)) :=
      Elkies28.KummerNorm.normRestrictedZMod2Module (W := W) (R := R) S
    letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S (factor W hf))) :=
      factorNormRestrictedZMod2Module W S (factor W hf)
    Additive (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S) ≃ₗ[ZMod 2]
      Additive (FactorNormRestrictedSelmer W S (factor W hf)) := by
  letI : Module (ZMod 2)
    (Additive (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S)) :=
    Elkies28.KummerNorm.normRestrictedZMod2Module (W := W) (R := R) S
  letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S (factor W hf))) :=
    factorNormRestrictedZMod2Module W S (factor W hf)
  exact LinearEquiv.ofBijective
    ((normRestrictedFactorEquiv W S hf).toAdditive.toAddMonoidHom.toZModLinearMap 2)
    (normRestrictedFactorEquiv W S hf).toAdditive.bijective

/-- The two actual F2-dimensions agree. -/
theorem finrank_normRestricted_eq_factor {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) (hf : Irreducible W.f) :
    letI : Module (ZMod 2)
      (Additive (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S)) :=
      Elkies28.KummerNorm.normRestrictedZMod2Module (W := W) (R := R) S
    letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S (factor W hf))) :=
      factorNormRestrictedZMod2Module W S (factor W hf)
    Module.finrank (ZMod 2)
      (Additive (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S)) =
    Module.finrank (ZMod 2) (Additive (FactorNormRestrictedSelmer W S (factor W hf))) := by
  letI : Module (ZMod 2)
    (Additive (Elkies28.KummerNorm.NormRestrictedSelmer (W := W) (R := R) S)) :=
    Elkies28.KummerNorm.normRestrictedZMod2Module (W := W) (R := R) S
  letI : Module (ZMod 2) (Additive (FactorNormRestrictedSelmer W S (factor W hf))) :=
    factorNormRestrictedZMod2Module W S (factor W hf)
  exact (normRestrictedFactorLinearEquiv W S hf).finrank_eq

end

end Elkies28.NormalFactor

namespace Elkies28.E28Norm

open Elkies28.NormalFactor NumberField

noncomputable section

/-- The normalized two-division polynomial is irreducible; this is the same
polynomial as `K28NormForm.cubicX` by definition. -/
theorem e28Normal_f_irreducible : Irreducible ElkiesDescent.e28Normal.f :=
  K28NormForm.cubicX_irreducible

/-- The unique factor of the normalized two-division cubic. -/
noncomputable abbrev e28Factor : ElkiesDescent.e28Normal.f.Factors :=
  Elkies28.NormalFactor.factor ElkiesDescent.e28Normal e28Normal_f_irreducible

/-- The ordinary factor-field version of `NormSel`. -/
noncomputable abbrev FactorNormSel : Type :=
  Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor)

/-- The F2-dimension of the ordinary factor-field model. -/
noncomputable def dimFactorNormSel : ℕ :=
  letI : Module (ZMod 2) FactorNormSel :=
    Elkies28.NormalFactor.factorNormRestrictedZMod2Module ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor
  Module.finrank (ZMod 2) FactorNormSel

/-- **Elkies28 bridge.**  Existing `dimNormSel` is exactly the dimension of the
norm-restricted ordinary closed Selmer group on the unique factor's integral
closure.  This is a transport theorem, not a numerical estimate. -/
theorem dimNormSel_eq_dimFactorNormSel : dimNormSel = dimFactorNormSel := by
  exact Elkies28.NormalFactor.finrank_normRestricted_eq_factor ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Normal_f_irreducible

/-- The rank bound can now be read entirely in the ordinary one-factor model. -/
theorem rank_elkies28_le_dimFactorNormSel :
    Module.finrank ℤ (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤
      dimFactorNormSel :=
  dimNormSel_eq_dimFactorNormSel ▸ rank_elkies28_le_normRestricted

#print axioms Elkies28.NormalFactor.normRestrictedFactorLinearEquiv
#print axioms Elkies28.NormalFactor.finrank_normRestricted_eq_factor
#print axioms Elkies28.E28Norm.dimNormSel_eq_dimFactorNormSel
#print axioms Elkies28.E28Norm.rank_elkies28_le_dimFactorNormSel

end

end Elkies28.E28Norm
