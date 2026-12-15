import K28LocalResidueCharacter
import K28RawPrincipalRelations

/-!
# Raw-relation residues at checked datum primes

This file evaluates local residue characters on integral images which need
not be global units, and then on raw elements by clearing their `c1`
denominator.  All reduction takes place in the valuation ring followed by
the quotient equivalence; there is no ring homomorphism from `K` to `ZMod p`.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors WithZero BigOperators

namespace Elkies28.K28RootDatum

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters
open Elkies28.K28LocalResidueCharacter
open Elkies28.K28RawPrincipalRelations

/-- A nonzero residue in the prime field forces the algebraic integer and its
field image to be nonzero. -/
theorem Datum.algebraMap_ne_zero_of_residueMap_ne_zero (d : Datum)
    {z : 𝓞 K28Cubic.K} (hz : d.residueMap z ≠ 0) :
    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K) z ≠ 0 := by
  intro hzK
  apply hz
  have hz0 : z = 0 := by
    apply IsFractionRing.injective (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
    simpa using hzK
  rw [hz0, map_zero]

/-- The field unit represented by an algebraic integer with nonzero residue. -/
noncomputable def Datum.integerResidueUnit (d : Datum) (z : 𝓞 K28Cubic.K)
    (hz : d.residueMap z ≠ 0) : K28Cubic.Kˣ :=
  Units.mk0 (algebraMap (𝓞 K28Cubic.K) K28Cubic.K z)
    (d.algebraMap_ne_zero_of_residueMap_ne_zero hz)

@[simp] theorem Datum.coe_integerResidueUnit (d : Datum) (z : 𝓞 K28Cubic.K)
    (hz : d.residueMap z ≠ 0) :
    (d.integerResidueUnit z hz : K28Cubic.K) =
      algebraMap (𝓞 K28Cubic.K) K28Cubic.K z := rfl

/-- Integral elements outside the datum prime have zero local valuation. -/
theorem Datum.integerResidueUnit_mem (d : Datum) (z : 𝓞 K28Cubic.K)
    (hz : d.residueMap z ≠ 0) :
    d.integerResidueUnit z hz ∈ d.localResidueCharacter.carrier := by
  rw [d.mem_localResidueCharacter_iff]
  apply WithZero.coe_inj.mp
  rw [d.primeIdeal.valuationOfNeZero_eq, WithZero.coe_one]
  change d.primeIdeal.valuation K28Cubic.K
    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K z) = 1
  rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hzmem
  apply hz
  change d.quotientZModEquiv (Ideal.Quotient.mk d.primeIdeal.asIdeal z) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hzmem, map_zero]

/-- Canonical local reduction of an arbitrary integral representative with
nonzero residue agrees with `Datum.residueMap`. -/
@[simp] theorem Datum.coe_localResidueCharacter_character_integerResidueUnit
    (d : Datum) (z : 𝓞 K28Cubic.K) (hz : d.residueMap z ≠ 0) :
    (d.localResidueCharacter.character
      ⟨d.integerResidueUnit z hz, d.integerResidueUnit_mem z hz⟩ :
        ZMod d.rationalPrime) = d.residueMap z := by
  change d.quotientZModEquiv
    (primeResidueFieldEquivQuotient (K := K28Cubic.K) d.primeIdeal
      (((d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroupToResidueFieldUnits
        ⟨d.integerResidueUnit z hz, d.integerResidueUnit_mem z hz⟩ :
          IsLocalRing.ResidueField
            ((d.primeIdeal.valuation K28Cubic.K).valuationSubring)))) =
    d.quotientZModEquiv (Ideal.Quotient.mk d.primeIdeal.asIdeal z)
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  change d.quotientZModEquiv
    (primeResidueFieldEquivQuotient (K := K28Cubic.K) d.primeIdeal
      (IsLocalRing.residue ((d.primeIdeal.valuation K28Cubic.K).valuationSubring)
        ((d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroupMulEquiv
          ⟨d.integerResidueUnit z hz, d.integerResidueUnit_mem z hz⟩ :
            (d.primeIdeal.valuation K28Cubic.K).valuationSubring))) =
    d.quotientZModEquiv (Ideal.Quotient.mk d.primeIdeal.asIdeal z)
  have ha : (d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroupMulEquiv
      ⟨d.integerResidueUnit z hz, d.integerResidueUnit_mem z hz⟩ =
      (⟨algebraMap (𝓞 K28Cubic.K) K28Cubic.K z,
        d.primeIdeal.valuation_le_one z⟩ :
          (d.primeIdeal.valuation K28Cubic.K).valuationSubring) := by
    apply Subtype.ext
    rfl
  rw [ha, primeResidueFieldEquivQuotient_residue_algebraMap]

/-- The same integral-representative formula as an equality of finite-field
units. -/
@[simp] theorem Datum.localResidueCharacter_character_integerResidueUnit
    (d : Datum) (z : 𝓞 K28Cubic.K) (hz : d.residueMap z ≠ 0) :
    d.localResidueCharacter.character
      ⟨d.integerResidueUnit z hz, d.integerResidueUnit_mem z hz⟩ =
        Units.mk0 (d.residueMap z) hz := by
  apply Units.ext
  exact d.coe_localResidueCharacter_character_integerResidueUnit z hz

/-- The literal integral scaling has the expected residue in terms of the raw
root and the checked model conversion. -/
@[simp] theorem Datum.residueMap_scaledRaw (d : Datum) (a b : ℤ) :
    d.residueMap (Elkies28.K28RowSixteen.scaledRaw a b) =
      (K28Cubic.c1 : ZMod d.rationalPrime) *
        ((a : ZMod d.rationalPrime) +
          (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) := by
  simp only [Elkies28.K28RowSixteen.scaledRaw, map_sub, map_mul, map_intCast,
    d.residueMap_theta, ← d.modelChange]
  push_cast
  ring

/-- Nonvanishing of the raw linear expression and the leading coefficient
implies nonvanishing of the integral scaling. -/
theorem Datum.residueMap_scaledRaw_ne_zero (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    d.residueMap (Elkies28.K28RowSixteen.scaledRaw a b) ≠ 0 := by
  rw [d.residueMap_scaledRaw]
  exact mul_ne_zero d.leading h

/-- The leading coefficient is also nonzero at every checked datum prime. -/
theorem Datum.residueMap_c1_ne_zero (d : Datum) :
    d.residueMap (K28Cubic.c1 : 𝓞 K28Cubic.K) ≠ 0 := by
  simpa only [map_intCast] using d.leading

/-- The nonzero-residue condition implies that the coefficient pair is not
zero, hence the original raw field element is nonzero. -/
theorem Datum.raw_coefficients_ne_zero (d : Datum) {a b : ℤ}
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_contra hab
  simp only [not_or, not_not] at hab
  rcases hab with ⟨rfl, rfl⟩
  simp at h

/-- The leading coefficient as a field unit at its checked prime. -/
noncomputable def Datum.c1ResidueUnit (d : Datum) : K28Cubic.Kˣ :=
  d.integerResidueUnit (K28Cubic.c1 : 𝓞 K28Cubic.K) d.residueMap_c1_ne_zero

/-- The integral scaling as a field unit under the explicit raw-residue
nonvanishing hypothesis. -/
noncomputable def Datum.scaledRawResidueUnit (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    K28Cubic.Kˣ :=
  d.integerResidueUnit (Elkies28.K28RowSixteen.scaledRaw a b)
    (d.residueMap_scaledRaw_ne_zero a b h)

/-- The original raw field element as a field unit.  Its nonzero proof is
reconstructed from the explicit residue hypothesis. -/
noncomputable def Datum.rawResidueUnit (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    K28Cubic.Kˣ :=
  rawUnit a b (d.raw_coefficients_ne_zero h)

@[simp] theorem Datum.coe_rawResidueUnit (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    (d.rawResidueUnit a b h : K28Cubic.K) = rawElement a b := rfl

/-- Clearing the raw denominator is exactly multiplication of field units. -/
@[simp] theorem Datum.c1ResidueUnit_mul_rawResidueUnit (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    d.c1ResidueUnit * d.rawResidueUnit a b h = d.scaledRawResidueUnit a b h := by
  apply Units.ext
  change (K28Cubic.c1 : K28Cubic.K) * rawElement a b =
    algebraMap (𝓞 K28Cubic.K) K28Cubic.K (Elkies28.K28RowSixteen.scaledRaw a b)
  simpa using (coe_scaledRaw a b).symm

/-- Although `rawElement` need not be integral or a global unit, it is a local
unit whenever its displayed residue is nonzero. -/
theorem Datum.rawResidueUnit_mem (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    d.rawResidueUnit a b h ∈ d.localResidueCharacter.carrier := by
  have hc : d.c1ResidueUnit ∈ d.localResidueCharacter.carrier :=
    d.integerResidueUnit_mem _ _
  have hs : d.scaledRawResidueUnit a b h ∈ d.localResidueCharacter.carrier :=
    d.integerResidueUnit_mem _ _
  have hraw : d.rawResidueUnit a b h =
      (d.c1ResidueUnit)⁻¹ * d.scaledRawResidueUnit a b h := by
    rw [← d.c1ResidueUnit_mul_rawResidueUnit a b h]
    group
  rw [hraw]
  exact d.localResidueCharacter.carrier.mul_mem
    (d.localResidueCharacter.carrier.inv_mem hc) hs

/-- The local character cancels the auxiliary leading coefficient and returns
exactly the literal raw linear residue. -/
@[simp] theorem Datum.coe_localResidueCharacter_character_rawResidueUnit
    (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    (d.localResidueCharacter.character
      ⟨d.rawResidueUnit a b h, d.rawResidueUnit_mem a b h⟩ :
        ZMod d.rationalPrime) =
      (a : ZMod d.rationalPrime) +
        (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) := by
  have hc : (d.localResidueCharacter.character
      ⟨d.c1ResidueUnit, d.integerResidueUnit_mem _ _⟩ : ZMod d.rationalPrime) =
      (K28Cubic.c1 : ZMod d.rationalPrime) := by
    simpa only [Datum.c1ResidueUnit, map_intCast] using
      d.coe_localResidueCharacter_character_integerResidueUnit
        (K28Cubic.c1 : 𝓞 K28Cubic.K) d.residueMap_c1_ne_zero
  have hs : (d.localResidueCharacter.character
      ⟨d.scaledRawResidueUnit a b h, d.integerResidueUnit_mem _ _⟩ :
        ZMod d.rationalPrime) =
      (K28Cubic.c1 : ZMod d.rationalPrime) *
        ((a : ZMod d.rationalPrime) +
          (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) := by
    simpa only [Datum.scaledRawResidueUnit, d.residueMap_scaledRaw] using
      d.coe_localResidueCharacter_character_integerResidueUnit
        (Elkies28.K28RowSixteen.scaledRaw a b) (d.residueMap_scaledRaw_ne_zero a b h)
  have heq : (⟨d.c1ResidueUnit, d.integerResidueUnit_mem _ _⟩ :
      d.localResidueCharacter.carrier) *
      ⟨d.rawResidueUnit a b h, d.rawResidueUnit_mem a b h⟩ =
      ⟨d.scaledRawResidueUnit a b h, d.integerResidueUnit_mem _ _⟩ := by
    apply Subtype.ext
    exact d.c1ResidueUnit_mul_rawResidueUnit a b h
  have hval := congrArg
    (fun x : d.localResidueCharacter.carrier =>
      (d.localResidueCharacter.character x : ZMod d.rationalPrime)) heq
  simp only [map_mul, Units.val_mul] at hval
  rw [hc, hs] at hval
  exact mul_left_cancel₀ d.leading hval

/-- The raw local character value as a finite-field unit. -/
@[simp] theorem Datum.localResidueCharacter_character_rawResidueUnit
    (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    d.localResidueCharacter.character
      ⟨d.rawResidueUnit a b h, d.rawResidueUnit_mem a b h⟩ =
      Units.mk0 ((a : ZMod d.rationalPrime) +
        (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) h := by
  apply Units.ext
  exact d.coe_localResidueCharacter_character_rawResidueUnit a b h

/-- The local quadratic residue of the raw element is therefore computed by
its literal linear residue modulo `d.rationalPrime`. -/
@[simp] theorem Datum.localResidueCharacter_eval_rawResidueUnit
    (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0) :
    d.localResidueCharacter.eval
      ⟨d.rawResidueUnit a b h, d.rawResidueUnit_mem a b h⟩ =
      quadraticChar (ZMod d.rationalPrime)
        ((a : ZMod d.rationalPrime) +
          (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) := by
  exact congrArg (quadraticChar (ZMod d.rationalPrime))
    (d.coe_localResidueCharacter_character_rawResidueUnit a b h)

/-- Signed powers of the raw local unit, evaluated without introducing any
integer-valued `zpow` on the quadratic character. -/
@[simp] theorem Datum.coe_localResidueCharacter_character_rawResidueUnit_zpow
    (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0)
    (e : ℤ) :
    (d.localResidueCharacter.character
      ((⟨d.rawResidueUnit a b h, d.rawResidueUnit_mem a b h⟩ :
        d.localResidueCharacter.carrier) ^ e) : ZMod d.rationalPrime) =
      ((a : ZMod d.rationalPrime) +
        (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) ^ e := by
  rw [map_zpow, Units.val_zpow_eq_zpow_val,
    d.coe_localResidueCharacter_character_rawResidueUnit]

/-- The quadratic residue of a signed raw power is computed in the prime
field, where negative integer powers are genuinely available. -/
@[simp] theorem Datum.localResidueCharacter_eval_rawResidueUnit_zpow
    (d : Datum) (a b : ℤ)
    (h : (a : ZMod d.rationalPrime) +
      (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0)
    (e : ℤ) :
    d.localResidueCharacter.eval
      ((⟨d.rawResidueUnit a b h, d.rawResidueUnit_mem a b h⟩ :
        d.localResidueCharacter.carrier) ^ e) =
      quadraticChar (ZMod d.rationalPrime)
        (((a : ZMod d.rationalPrime) +
          (b : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) ^ e) := by
  exact congrArg (quadraticChar (ZMod d.rationalPrime))
    (d.coe_localResidueCharacter_character_rawResidueUnit_zpow a b h e)

/-- A genuine finite product of signed raw powers inside the local-unit
carrier.  No separate proof that the product is a local unit is required. -/
noncomputable def Datum.rawResidueFamily {ι : Type*} [Fintype ι]
    (d : Datum) (a b : ι → ℤ)
    (h : ∀ i, (a i : ZMod d.rationalPrime) +
      (b i : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0)
    (e : ι → ℤ) : d.localResidueCharacter.carrier :=
  ∏ i, (⟨d.rawResidueUnit (a i) (b i) (h i),
    d.rawResidueUnit_mem (a i) (b i) (h i)⟩ :
      d.localResidueCharacter.carrier) ^ e i

/-- The underlying field unit of a raw residue family is the existing generic
`familyElement` of signed powers. -/
@[simp] theorem Datum.coe_rawResidueFamily {ι : Type*} [Fintype ι]
    (d : Datum) (a b : ι → ℤ)
    (h : ∀ i, (a i : ZMod d.rationalPrime) +
      (b i : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0)
    (e : ι → ℤ) :
    (d.rawResidueFamily a b h e : K28Cubic.Kˣ) =
      familyElement (fun i => d.rawResidueUnit (a i) (b i) (h i)) e := by
  classical
  change d.localResidueCharacter.carrier.subtype
    (∏ i, (⟨d.rawResidueUnit (a i) (b i) (h i),
      d.rawResidueUnit_mem (a i) (b i) (h i)⟩ :
        d.localResidueCharacter.carrier) ^ e i) = _
  rw [map_prod]
  simp only [familyElement, map_zpow]
  rfl

/-- Exact multiplicativity of the local reduction on finite signed raw
products, with every factor evaluated to its literal linear residue. -/
@[simp] theorem Datum.coe_localResidueCharacter_character_rawResidueFamily
    {ι : Type*} [Fintype ι] (d : Datum) (a b : ι → ℤ)
    (h : ∀ i, (a i : ZMod d.rationalPrime) +
      (b i : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0)
    (e : ι → ℤ) :
    (d.localResidueCharacter.character (d.rawResidueFamily a b h e) :
      ZMod d.rationalPrime) =
      ∏ i, ((a i : ZMod d.rationalPrime) +
        (b i : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) ^ e i := by
  classical
  simp only [rawResidueFamily, map_prod, map_zpow, Units.coe_prod,
    Units.val_zpow_eq_zpow_val,
    d.coe_localResidueCharacter_character_rawResidueUnit]

/-- The local quadratic residue of a finite raw family is the quadratic
character of its explicit signed product in the finite field. -/
@[simp] theorem Datum.localResidueCharacter_eval_rawResidueFamily
    {ι : Type*} [Fintype ι] (d : Datum) (a b : ι → ℤ)
    (h : ∀ i, (a i : ZMod d.rationalPrime) +
      (b i : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime) ≠ 0)
    (e : ι → ℤ) :
    d.localResidueCharacter.eval (d.rawResidueFamily a b h e) =
      quadraticChar (ZMod d.rationalPrime)
        (∏ i, ((a i : ZMod d.rationalPrime) +
          (b i : ZMod d.rationalPrime) * (d.rawRoot : ZMod d.rationalPrime)) ^ e i) := by
  exact congrArg (quadraticChar (ZMod d.rationalPrime))
    (d.coe_localResidueCharacter_character_rawResidueFamily a b h e)

end
end Elkies28.K28RootDatum
