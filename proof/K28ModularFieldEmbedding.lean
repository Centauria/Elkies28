import K28RootDatum

/-! The genuine integer-ring residue maps attached to checked K28 root data.
There is no ring hom from the characteristic-zero field `K` to `ZMod p`;
the source here is correctly its ring of integers.  This does not assert
square-class separation, ideal relations, a unit basis, a class number, or
ordinary generation. -/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28RootDatum

noncomputable section

/-- The quotient by a checked height-one prime is a finite field of order `p`,
using the already checked absolute norm. -/
noncomputable def Datum.quotientZModEquiv (d : Datum) :
    (𝓞 K28Cubic.K ⧸ d.primeIdeal.asIdeal) ≃+* ZMod d.rationalPrime := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  letI : NeZero d.primeIdeal.asIdeal := ⟨d.primeIdeal.ne_bot⟩
  letI : Fintype (𝓞 K28Cubic.K ⧸ d.primeIdeal.asIdeal) := Fintype.ofFinite _
  refine (ZMod.ringEquivOfPrime (𝓞 K28Cubic.K ⧸ d.primeIdeal.asIdeal)
    d.prime ?_).symm
  rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]
  exact d.primeIdeal_absNorm

/-- The resulting genuine integer-ring map to the finite prime field. -/
noncomputable def Datum.residueMap (d : Datum) : 𝓞 K28Cubic.K →+* ZMod d.rationalPrime :=
  d.quotientZModEquiv.toRingHom.comp (Ideal.Quotient.mk d.primeIdeal.asIdeal)

/-- The labelled generator belongs to the defining prime ideal. -/
theorem Datum.generator_sub_translatedRoot_mem (d : Datum) :
    Elkies28.K28PrimeThree.theta - (d.translatedRoot : 𝓞 K28Cubic.K) ∈
      d.primeIdeal.asIdeal := by
  rw [d.primeIdeal_eq_span]
  suffices h : Elkies28.K28PrimeThree.theta - (d.translatedRoot : 𝓞 K28Cubic.K) =
      aeval Elkies28.K28PrimeThree.theta (X - C d.translatedRoot) by
    rw [h]
    exact Ideal.subset_span (by simp)
  simp only [aeval_def, eval₂_sub, eval₂_X]
  rw [show (d.translatedRoot : 𝓞 K28Cubic.K) =
    algebraMap ℤ (𝓞 K28Cubic.K) d.translatedRoot from
      (map_intCast (algebraMap ℤ (𝓞 K28Cubic.K)) d.translatedRoot).symm]
  rw [eval₂_C]

/-- The residue map sends theta to the supplied root, not merely to an
unspecified root of the cubic. -/
theorem Datum.residueMap_theta (d : Datum) :
    d.residueMap Elkies28.K28PrimeThree.theta =
      (d.translatedRoot : ZMod d.rationalPrime) := by
  change d.quotientZModEquiv (Ideal.Quotient.mk d.primeIdeal.asIdeal
      Elkies28.K28PrimeThree.theta) = (d.translatedRoot : ZMod d.rationalPrime)
  calc
    _ = d.quotientZModEquiv (Ideal.Quotient.mk d.primeIdeal.asIdeal
        (d.translatedRoot : 𝓞 K28Cubic.K)) := by
      congr 1
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact d.generator_sub_translatedRoot_mem
    _ = d.quotientZModEquiv (d.quotientZModEquiv.symm
        (d.translatedRoot : ZMod d.rationalPrime)) := by
      congr 1
      exact (map_intCast (Ideal.Quotient.mk d.primeIdeal.asIdeal)
        d.translatedRoot).trans (map_intCast d.quotientZModEquiv.symm
          d.translatedRoot).symm
    _ = (d.translatedRoot : ZMod d.rationalPrime) :=
      d.quotientZModEquiv.apply_symm_apply _

end
end Elkies28.K28RootDatum
