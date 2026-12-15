import K28ModularFieldEmbedding
import GenericLocalEvaluation
import K28Audit.AxiomCheck

/-!
# Comparing the completed residue field with a checked finite prime field

The local Kummer argument produces a square in the completion.  This file
transports its residue to the explicit `ZMod p` quotient used by the retained
character certificates.  It does not assert a global square or a class-number
formula.
-/

open NumberField IsDedekindDomain
open K28Cubic (K)

namespace Elkies28.K28ResidueLocalBridge

open K28RootDatum

noncomputable section

local instance : Algebra K New.Ω := (New.Ω.fieldEmb K).toAlgebra

/-- The residue field of a checked prime is canonically the explicit `ZMod p`.
The middle quotient is the kernel quotient of the genuine residue map. -/
noncomputable def residueFieldZModEquiv (d : Datum) :
    New.ResField d.primeIdeal ≃+* ZMod d.rationalPrime := by
  let f : 𝓞 K →+* New.ResField d.primeIdeal := algebraMap _ _
  have hker : RingHom.ker f = d.primeIdeal.asIdeal := by
    apply Ideal.ext
    intro x
    simp [f]
  let e : New.ResField d.primeIdeal ≃+* (𝓞 K ⧸ RingHom.ker f) :=
    (RingHom.quotientKerEquivOfSurjective
      (New.algebraMap_ResField_surjective d.primeIdeal)).symm
  exact e.trans ((Ideal.quotEquivOfEq hker).trans d.quotientZModEquiv)

/-- On global integers, the equivalence is the original checked residue map. -/
theorem residueFieldZModEquiv_algebraMap (d : Datum) (x : 𝓞 K) :
    residueFieldZModEquiv d (algebraMap (𝓞 K) (New.ResField d.primeIdeal) x) =
      d.residueMap x := by
  simp [residueFieldZModEquiv, RingHom.quotientKerEquivOfSurjective_symm_apply,
    Datum.residueMap]

/-- A completed square of an integral element gives a square in `ZMod p`. -/
theorem isSquare_residueMap_of_isSquare_algebraMap (d : Datum) (x : 𝓞 K)
    (hx : IsSquare (algebraMap K (New.LocField d.primeIdeal) (x : K))) :
    IsSquare (d.residueMap x) := by
  rw [← residueFieldZModEquiv_algebraMap d x]
  exact (BigFrobenius.isSquare_residue_of_isSquare_algebraMap d.primeIdeal x hx).map
    (residueFieldZModEquiv d).toRingHom

end

#print sig residueFieldZModEquiv
#print sig residueFieldZModEquiv_algebraMap
#print sig isSquare_residueMap_of_isSquare_algebraMap
#print axioms residueFieldZModEquiv
#print axioms residueFieldZModEquiv_algebraMap
#print axioms isSquare_residueMap_of_isSquare_algebraMap
assert_axioms_only residueFieldZModEquiv residueFieldZModEquiv_algebraMap
  isSquare_residueMap_of_isSquare_algebraMap

end Elkies28.K28ResidueLocalBridge
