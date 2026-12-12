import K28ClassTwoTorsionCharacters
import K28ModularFieldEmbedding
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Canonical local residue characters at height-one primes

The carrier is the valuation-one subgroup of `Kˣ`, and its reduction map is
mathlib's canonical map to the units of the residue field of the valuation
ring.  The comparison with the quotient of the Dedekind domain uses the
localization at the same prime; no homomorphism from `K` to a residue field
is used.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors WithZero

namespace Elkies28.K28LocalResidueCharacter

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]

/-- The local valuation-zero carrier, as a subgroup of field units. -/
def primeUnitCarrier (P : HeightOneSpectrum R) : Subgroup Kˣ :=
  (P.valuation K).valuationSubring.unitGroup

@[simp] theorem mem_primeUnitCarrier_iff_valuationOfNeZero
    (P : HeightOneSpectrum R) (x : Kˣ) :
    x ∈ primeUnitCarrier (K := K) P ↔ P.valuationOfNeZero x = 1 := by
  rw [primeUnitCarrier, (P.valuation K).mem_unitGroup_iff]
  constructor
  · intro h
    apply WithZero.coe_inj.mp
    simpa only [P.valuationOfNeZero_eq, WithZero.coe_one] using h
  · intro h
    have h' := congrArg (fun y : Multiplicative ℤ => (y : ℤᵐ⁰)) h
    simpa only [P.valuationOfNeZero_eq, WithZero.coe_one] using h'

/-- Every global ring unit has zero valuation at every height-one prime. -/
theorem fieldUnitOfAlgebraUnit_mem_primeUnitCarrier
    (P : HeightOneSpectrum R) (v : Rˣ) :
    fieldUnitOfAlgebraUnit (R := R) (K := K) v ∈ primeUnitCarrier (K := K) P := by
  rw [mem_primeUnitCarrier_iff_valuationOfNeZero]
  exact P.valuation_of_unit_eq v

/-- The integer-valued valuation group is torsion-free, so the carrier is
closed under taking square roots in `Kˣ`. -/
theorem square_root_mem_primeUnitCarrier (P : HeightOneSpectrum R) (z : Kˣ)
    (hz : z ^ 2 ∈ primeUnitCarrier (K := K) P) :
    z ∈ primeUnitCarrier (K := K) P := by
  rw [mem_primeUnitCarrier_iff_valuationOfNeZero] at hz ⊢
  have hsq : P.valuationOfNeZero z ^ 2 = 1 := by
    rw [← map_pow]
    exact hz
  exact (pow_eq_one_iff.mp hsq).resolve_right (by norm_num)

/-- The genuine canonical residue character.  A finiteness hypothesis is
needed only because `LocalResidueCharacter` asks for a finite target field. -/
noncomputable def canonicalLocalResidueCharacter (P : HeightOneSpectrum R)
    [Fintype (IsLocalRing.ResidueField ((P.valuation K).valuationSubring))]
    [DecidableEq (IsLocalRing.ResidueField ((P.valuation K).valuationSubring))] :
    LocalResidueCharacter (R := R) (K := K)
      (IsLocalRing.ResidueField ((P.valuation K).valuationSubring)) where
  carrier := primeUnitCarrier (K := K) P
  integral_unit_mem := fieldUnitOfAlgebraUnit_mem_primeUnitCarrier P
  square_root_mem := square_root_mem_primeUnitCarrier P
  character := (P.valuation K).valuationSubring.unitGroupToResidueFieldUnits

@[simp] theorem canonicalLocalResidueCharacter_carrier (P : HeightOneSpectrum R)
    [Fintype (IsLocalRing.ResidueField ((P.valuation K).valuationSubring))]
    [DecidableEq (IsLocalRing.ResidueField ((P.valuation K).valuationSubring))] :
    (canonicalLocalResidueCharacter (K := K) P).carrier = primeUnitCarrier (K := K) P := rfl

@[simp] theorem canonicalLocalResidueCharacter_character (P : HeightOneSpectrum R)
    [Fintype (IsLocalRing.ResidueField ((P.valuation K).valuationSubring))]
    [DecidableEq (IsLocalRing.ResidueField ((P.valuation K).valuationSubring))] :
    (canonicalLocalResidueCharacter (K := K) P).character =
      (P.valuation K).valuationSubring.unitGroupToResidueFieldUnits := rfl

/-- The equality of the localization at `P` and the valuation ring, packaged
as a ring equivalence between their subtypes. -/
noncomputable def atPrimeRingEquiv (P : HeightOneSpectrum R) :
    P.valuationSubringAtPrime K ≃+* (P.valuation K).valuationSubring where
  toFun a := ⟨a, by
    rw [← P.valuationSubringAtPrime_eq_valuationSubring (K := K)]
    exact a.property⟩
  invFun a := ⟨a, by
    rw [P.valuationSubringAtPrime_eq_valuationSubring (K := K)]
    exact a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Canonical identification of the residue field of the valuation ring with
the quotient of the original Dedekind domain. -/
noncomputable def primeResidueFieldEquivQuotient (P : HeightOneSpectrum R) :
    IsLocalRing.ResidueField ((P.valuation K).valuationSubring) ≃+* (R ⧸ P.asIdeal) :=
  (IsLocalRing.ResidueField.mapEquiv (atPrimeRingEquiv (K := K) P).symm).trans
    (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
      (P.valuationSubringAtPrime K)).symm.toRingEquiv

@[simp] theorem coe_atPrimeRingEquiv_symm_apply (P : HeightOneSpectrum R)
    (a : (P.valuation K).valuationSubring) :
    (((atPrimeRingEquiv (K := K) P).symm a : P.valuationSubringAtPrime K) : K) = (a : K) := rfl

@[simp] theorem primeResidueFieldEquivQuotient_residue_algebraMap
    (P : HeightOneSpectrum R) (r : R) :
    primeResidueFieldEquivQuotient (K := K) P
      (IsLocalRing.residue ((P.valuation K).valuationSubring)
        (⟨algebraMap R K r, P.valuation_le_one r⟩ : (P.valuation K).valuationSubring)) =
      Ideal.Quotient.mk P.asIdeal r := by
  have ha : (atPrimeRingEquiv (K := K) P).symm
      (⟨algebraMap R K r, P.valuation_le_one r⟩ : (P.valuation K).valuationSubring) =
        algebraMap R (P.valuationSubringAtPrime K) r := by
    apply Subtype.ext
    exact coe_atPrimeRingEquiv_symm_apply P _
  change
    (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
      (P.valuationSubringAtPrime K)).symm
        ((IsLocalRing.ResidueField.mapEquiv (atPrimeRingEquiv (K := K) P).symm)
          (IsLocalRing.residue ((P.valuation K).valuationSubring)
            (⟨algebraMap R K r, P.valuation_le_one r⟩ :
              (P.valuation K).valuationSubring))) = Ideal.Quotient.mk P.asIdeal r
  rw [show (IsLocalRing.ResidueField.mapEquiv (atPrimeRingEquiv (K := K) P).symm)
      (IsLocalRing.residue ((P.valuation K).valuationSubring)
        (⟨algebraMap R K r, P.valuation_le_one r⟩ : (P.valuation K).valuationSubring)) =
      IsLocalRing.residue (P.valuationSubringAtPrime K)
        ((atPrimeRingEquiv (K := K) P).symm
          (⟨algebraMap R K r, P.valuation_le_one r⟩ : (P.valuation K).valuationSubring)) from
    IsLocalRing.ResidueField.map_residue _ _]
  rw [ha]
  exact (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
    (P.valuationSubringAtPrime K)).symm_apply_eq.mpr
      (IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk P.asIdeal
        (P.valuationSubringAtPrime K) r).symm

/-- Canonical local reduction of a global ring unit is its class modulo `P`. -/
@[simp] theorem primeResidueFieldEquivQuotient_unitGroup_global (P : HeightOneSpectrum R)
    (v : Rˣ) :
    primeResidueFieldEquivQuotient (K := K) P
      (((P.valuation K).valuationSubring.unitGroupToResidueFieldUnits
        ⟨fieldUnitOfAlgebraUnit (R := R) (K := K) v,
          fieldUnitOfAlgebraUnit_mem_primeUnitCarrier P v⟩ :
            IsLocalRing.ResidueField ((P.valuation K).valuationSubring))) =
      Ideal.Quotient.mk P.asIdeal (v : R) := by
  have ha : (P.valuation K).valuationSubring.unitGroupMulEquiv
      ⟨fieldUnitOfAlgebraUnit (R := R) (K := K) v,
        fieldUnitOfAlgebraUnit_mem_primeUnitCarrier P v⟩ =
      (⟨algebraMap R K (v : R), P.valuation_le_one (v : R)⟩ :
        (P.valuation K).valuationSubring) := by
    apply Subtype.ext
    rfl
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  change primeResidueFieldEquivQuotient (K := K) P
    (IsLocalRing.residue ((P.valuation K).valuationSubring)
      ((P.valuation K).valuationSubring.unitGroupMulEquiv
        ⟨fieldUnitOfAlgebraUnit (R := R) (K := K) v,
          fieldUnitOfAlgebraUnit_mem_primeUnitCarrier P v⟩ :
            (P.valuation K).valuationSubring)) = Ideal.Quotient.mk P.asIdeal (v : R)
  rw [ha]
  exact primeResidueFieldEquivQuotient_residue_algebraMap P (v : R)

end
end Elkies28.K28LocalResidueCharacter

namespace Elkies28.K28RootDatum

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters
open Elkies28.K28LocalResidueCharacter

/-- A checked datum supplies the primality fact needed by its prime field. -/
instance Datum.factPrime (d : Datum) : Fact d.rationalPrime.Prime := ⟨d.prime⟩

/-- Transport the local residue field of a checked datum prime to its checked
prime field. -/
noncomputable def Datum.localResidueFieldEquiv (d : Datum) :
    IsLocalRing.ResidueField
      ((d.primeIdeal.valuation K28Cubic.K).valuationSubring) ≃+* ZMod d.rationalPrime :=
  (primeResidueFieldEquivQuotient (K := K28Cubic.K) d.primeIdeal).trans
    d.quotientZModEquiv

/-- The local character at the actual datum prime, obtained by transporting
its canonical valuation-ring residue reduction along `quotientZModEquiv`. -/
noncomputable def Datum.localResidueCharacter (d : Datum) :
    LocalResidueCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
      (ZMod d.rationalPrime) := by
  classical
  letI : Fintype (IsLocalRing.ResidueField
      ((d.primeIdeal.valuation K28Cubic.K).valuationSubring)) :=
    Fintype.ofEquiv (ZMod d.rationalPrime) d.localResidueFieldEquiv.symm.toEquiv
  exact
    { carrier := primeUnitCarrier (K := K28Cubic.K) d.primeIdeal
      integral_unit_mem := fieldUnitOfAlgebraUnit_mem_primeUnitCarrier d.primeIdeal
      square_root_mem := square_root_mem_primeUnitCarrier d.primeIdeal
      character :=
        (Units.mapEquiv d.localResidueFieldEquiv.toMulEquiv).toMonoidHom.comp
          (d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroupToResidueFieldUnits }

@[simp] theorem Datum.localResidueCharacter_carrier (d : Datum) :
    d.localResidueCharacter.carrier =
      (d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroup := rfl

@[simp] theorem Datum.mem_localResidueCharacter_iff (d : Datum) (x : K28Cubic.Kˣ) :
    x ∈ d.localResidueCharacter.carrier ↔ d.primeIdeal.valuationOfNeZero x = 1 :=
  mem_primeUnitCarrier_iff_valuationOfNeZero d.primeIdeal x

/-- The datum character is precisely canonical residue reduction followed by
its checked quotient equivalence. -/
@[simp] theorem Datum.coe_localResidueCharacter_character (d : Datum)
    (x : d.localResidueCharacter.carrier) :
    (d.localResidueCharacter.character x : ZMod d.rationalPrime) =
      d.localResidueFieldEquiv
        (((d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroupToResidueFieldUnits
          (x : (d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroup) :
            IsLocalRing.ResidueField
              ((d.primeIdeal.valuation K28Cubic.K).valuationSubring))) := rfl

/-- On a global integer-ring unit, the datum local character agrees with the
existing genuine `Datum.residueMap`. -/
@[simp] theorem Datum.coe_localResidueCharacter_character_algebraUnit (d : Datum)
    (v : (𝓞 K28Cubic.K)ˣ) :
    (d.localResidueCharacter.character
      ⟨fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) v,
        fieldUnitOfAlgebraUnit_mem_primeUnitCarrier d.primeIdeal v⟩ :
          ZMod d.rationalPrime) = d.residueMap (v : 𝓞 K28Cubic.K) := by
  change d.quotientZModEquiv
    (primeResidueFieldEquivQuotient (K := K28Cubic.K) d.primeIdeal
      (((d.primeIdeal.valuation K28Cubic.K).valuationSubring.unitGroupToResidueFieldUnits
        ⟨fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) v,
          fieldUnitOfAlgebraUnit_mem_primeUnitCarrier d.primeIdeal v⟩ :
            IsLocalRing.ResidueField
              ((d.primeIdeal.valuation K28Cubic.K).valuationSubring)))) =
    d.quotientZModEquiv (Ideal.Quotient.mk d.primeIdeal.asIdeal (v : 𝓞 K28Cubic.K))
  rw [primeResidueFieldEquivQuotient_unitGroup_global]

/-- The same compatibility as an equality of finite-field units. -/
@[simp] theorem Datum.localResidueCharacter_character_algebraUnit (d : Datum)
    (v : (𝓞 K28Cubic.K)ˣ) :
    d.localResidueCharacter.character
      ⟨fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) v,
        fieldUnitOfAlgebraUnit_mem_primeUnitCarrier d.primeIdeal v⟩ =
      Units.map d.residueMap.toMonoidHom v := by
  apply Units.ext
  rw [Units.coe_map]
  exact d.coe_localResidueCharacter_character_algebraUnit v

end
end Elkies28.K28RootDatum
