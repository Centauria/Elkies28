import GenericLocalEvaluation
import K28ModularFieldEmbedding
import K28Audit.AxiomCheck

/-!
# Degree-one residue squares and the genuine local completion

For a checked degree-one datum prime and an algebraic integer with nonzero
residue, squareness modulo the rational prime is equivalent to squareness in
the genuine completion at the datum prime. The odd-place hypothesis is kept
explicit. No class-group generation or original rank bound is asserted here.
-/

open NumberField IsDedekindDomain

namespace Elkies28.K28RetainedResidueLocalSquare

noncomputable section

open K28Cubic (K)
open K28RootDatum
open New WithZero

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- The real completion residue field of a degree-one datum prime, transported
through the actual quotient by its maximal ideal. -/
noncomputable def Datum.completionResidueEquiv (d : Datum) :
    New.ResField d.primeIdeal ≃+* ZMod d.rationalPrime := by
  let f := algebraMap (𝓞 K) (New.ResField d.primeIdeal)
  have hf : RingHom.ker f = d.primeIdeal.asIdeal := by
    ext x
    rw [RingHom.mem_ker, New.algebraMap_ResField_eq_zero]
  exact ((Ideal.quotEquivOfEq hf.symm).trans
    (f.quotientKerEquivOfSurjective
      (New.algebraMap_ResField_surjective d.primeIdeal))).symm.trans d.quotientZModEquiv

@[simp] theorem Datum.completionResidueEquiv_algebraMap (d : Datum) (x : 𝓞 K) :
    Datum.completionResidueEquiv d (algebraMap (𝓞 K) (New.ResField d.primeIdeal) x) =
      d.residueMap x := by
  simp [Datum.completionResidueEquiv, Datum.residueMap]

@[simp] theorem Datum.completionResidueEquiv_intCast (d : Datum) (t : ℤ) :
    Datum.completionResidueEquiv d (algebraMap ℤ (New.ResField d.primeIdeal) t) =
      (t : ZMod d.rationalPrime) := by
  simp [map_intCast]

/-- A nonzero residue is a square exactly when an integer square normalizes it
to one. The integer representative comes from the finite field square root. -/
theorem Datum.isSquare_residue_iff_exists_int_mul_sq_eq_one (d : Datum) (x : 𝓞 K)
    (hz : d.residueMap x ≠ 0) :
    IsSquare (d.residueMap x) ↔
      ∃ t : ℤ, d.residueMap x * (t : ZMod d.rationalPrime) ^ 2 = 1 := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  letI : NeZero d.rationalPrime := ⟨d.prime.ne_zero⟩
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro hr0
      apply hz
      rw [hr, hr0, mul_zero]
    refine ⟨((r⁻¹).val : ℤ), ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    calc
      d.residueMap x * (r⁻¹) ^ 2 = (r * r⁻¹) ^ 2 := by rw [hr]; ring
      _ = 1 := by field_simp [hr0]
  · rintro ⟨t, hst⟩
    have ht : (t : ZMod d.rationalPrime) ≠ 0 := by
      intro ht
      rw [ht] at hst
      norm_num at hst
    refine ⟨(t : ZMod d.rationalPrime)⁻¹, ?_⟩
    calc
      d.residueMap x = d.residueMap x * (t : ZMod d.rationalPrime) ^ 2 *
          ((t : ZMod d.rationalPrime)⁻¹) ^ 2 := by
        field_simp [ht]
      _ = ((t : ZMod d.rationalPrime)⁻¹) * (t : ZMod d.rationalPrime)⁻¹ := by
        rw [hst]
        ring

/-- At an odd degree-one place, a nonzero residue is a square exactly when its
integer representative is a square in the actual local completion. -/
theorem Datum.isSquare_residue_iff_isSquare_algebraMap (d : Datum)
    (h2 : (2 : 𝓞 K) ∉ d.primeIdeal.asIdeal) (x : 𝓞 K)
    (hz : d.residueMap x ≠ 0) :
    IsSquare (d.residueMap x) ↔
      IsSquare (algebraMap K (New.LocField d.primeIdeal) (x : K)) := by
  constructor
  · intro hs
    obtain ⟨t, hst⟩ := (Datum.isSquare_residue_iff_exists_int_mul_sq_eq_one d x hz).1 hs
    apply BigFrobenius.isSquare_algebraMap_of_residue_mul_int_sq_eq_one
      d.primeIdeal h2 x t
    apply (Datum.completionResidueEquiv d).injective
    simpa only [map_mul, map_pow, map_one, Datum.completionResidueEquiv_algebraMap,
      Datum.completionResidueEquiv_intCast] using hst
  · intro hs
    have hc := BigFrobenius.isSquare_residue_of_isSquare_algebraMap d.primeIdeal x hs
    rw [← Datum.completionResidueEquiv_algebraMap d x]
    exact hc.map (Datum.completionResidueEquiv d).toRingHom

end
end Elkies28.K28RetainedResidueLocalSquare

#print sig Elkies28.K28RetainedResidueLocalSquare.Datum.completionResidueEquiv
#print sig Elkies28.K28RetainedResidueLocalSquare.Datum.isSquare_residue_iff_exists_int_mul_sq_eq_one
#print sig Elkies28.K28RetainedResidueLocalSquare.Datum.isSquare_residue_iff_isSquare_algebraMap
assert_axioms_only Elkies28.K28RetainedResidueLocalSquare.Datum.completionResidueEquiv
assert_axioms_only Elkies28.K28RetainedResidueLocalSquare.Datum.isSquare_residue_iff_exists_int_mul_sq_eq_one
assert_axioms_only Elkies28.K28RetainedResidueLocalSquare.Datum.isSquare_residue_iff_isSquare_algebraMap
