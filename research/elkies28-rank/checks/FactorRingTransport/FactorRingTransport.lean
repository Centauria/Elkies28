/-
Transport the ordinary K28 integral closure to the actual normalized-factor
integral closure.  The final numerical interface is conditional on exactly the
old ordinary payload (`hgen`, `hA`, and `hk`).  No generation, relation, rank,
or localized-class computation is asserted as a new unconditional result.
-/
import FactorNormDimension
import FieldTransport
import SelmerUnitClass

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.FactorRingTransport

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

/-- The field of the preferred (and unique) normalized two-division factor. -/
abbrev FactorField : Type :=
  AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ)

/-- The literal integral closure used by the closed factor model. -/
abbrev FactorIntegers : Type :=
  ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsIntegralClosure FactorIntegers (𝓞 ℚ) FactorField :=
  integralClosure.isIntegralClosure _ _

local instance hFactorTower : IsScalarTower (𝓞 ℚ) FactorIntegers FactorField :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance hIntegersTower : IsScalarTower (𝓞 ℚ) (𝓞 FactorField) FactorField :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The integral closure of `𝓞 ℚ` in a number field is its ordinary ring of
integers.  This is the actual factor ring, not a new assumed identification. -/
noncomputable def factorIntegersEquiv := by
  exact @IsIntegralClosure.equiv (𝓞 ℚ) FactorIntegers FactorField
    _ _ _ _ _ _ (𝓞 FactorField) _ _ _ _ _ hFactorTower hIntegersTower

/-- Compose with the normalized-cubic/K28 field isomorphism. -/
noncomputable def factorIntegersRingEquiv_K28 :
    FactorIntegers ≃+* 𝓞 K28Cubic.K :=
  factorIntegersEquiv.toRingEquiv.trans
    (NumberField.RingOfIntegers.mapRingEquiv K28NormForm.cubicX_algEquiv_K.toRingEquiv)

/-- The first stage is the identity on the ambient factor field. -/
theorem coe_factorIntegersEquiv (x : FactorIntegers) :
    ((factorIntegersEquiv x : 𝓞 FactorField) : FactorField) = (x : FactorField) := by
  exact @IsIntegralClosure.algebraMap_equiv (𝓞 ℚ) FactorIntegers FactorField
    _ _ _ _ _ _ (𝓞 FactorField) _ _ _ _ _ hFactorTower hIntegersTower x

/-- The composite ring equivalence is induced by `cubicX_algEquiv_K` on ambient
field elements. -/
theorem coe_factorIntegersRingEquiv_K28 (x : FactorIntegers) :
    ((factorIntegersRingEquiv_K28 x : 𝓞 K28Cubic.K) : K28Cubic.K) =
      K28NormForm.cubicX_algEquiv_K (x : FactorField) := by
  rw [factorIntegersRingEquiv_K28, RingEquiv.trans_apply]
  change K28NormForm.cubicX_algEquiv_K
    ((factorIntegersEquiv x : 𝓞 FactorField) : FactorField) = _
  exact congrArg K28NormForm.cubicX_algEquiv_K (coe_factorIntegersEquiv x)

/-- Ordinary ideal classes of the actual factor integral closure identify with
those of the ordinary K28 maximal order. -/
noncomputable def factorClassGroupEquiv_K28 :
    ClassGroup FactorIntegers ≃* ClassGroup (𝓞 K28Cubic.K) :=
  ClassGroup.mulEquiv factorIntegersRingEquiv_K28

/-- Finite places of the two rings also identify.  This is only a place
transport; no assertion is yet made about a particular bad-prime payload. -/
noncomputable def factorHeightOneSpectrumEquiv_K28 :
    HeightOneSpectrum FactorIntegers ≃ HeightOneSpectrum (𝓞 K28Cubic.K) :=
  HeightOneSpectrum.equivOfRingEquiv factorIntegersRingEquiv_K28

/-- The two definitions of the class-group 2-torsion dimension used in the
ordinary and Selmer interfaces are definitionally equal. -/
theorem classTorsionRank2_eq_twoRank (R : Type*) [CommRing R] [IsDedekindDomain R] :
    SelmerUnitClass.classTorsionRank2 R =
      Elkies28.ClassCount.twoRank (Additive (ClassGroup R)) := rfl

/-- Two-rank is functorial under ring isomorphism, including at infinite class
groups after supplying the finiteness instances used by the cardinality proof. -/
theorem twoRank_eq_of_ringEquiv {R S : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Finite (ClassGroup R)] [Finite (ClassGroup S)] (e : R ≃+* S) :
    Elkies28.ClassCount.twoRank (Additive (ClassGroup R)) =
      Elkies28.ClassCount.twoRank (Additive (ClassGroup S)) := by
  letI : Fintype (ClassGroup R) := Fintype.ofFinite _
  letI : Fintype (ClassGroup S) := Fintype.ofFinite _
  let f : Additive (ClassGroup R) ≃+ Additive (ClassGroup S) :=
    (ClassGroup.mulEquiv e).toAdditive
  have hmem : ∀ x : Additive (ClassGroup R),
      x ∈ Elkies28.ClassCount.twoTorsion (Additive (ClassGroup R)) ↔
        f x ∈ Elkies28.ClassCount.twoTorsion (Additive (ClassGroup S)) := by
    intro x
    rw [Elkies28.ClassCount.twoTorsion, Elkies28.ClassCount.twoTorsion,
      AddSubgroup.torsionBy.nsmul_iff, AddSubgroup.torsionBy.nsmul_iff]
    have h2x : f (2 • x) = 2 • f x := AddMonoidHom.map_nsmul f.toAddMonoidHom 2 x
    rw [← h2x, ← AddMonoidHom.map_zero f.toAddMonoidHom]
    exact (show Function.Injective f.toAddMonoidHom from
      fun a b h => f.injective (by simpa using h)).eq_iff.symm
  have hcard : Nat.card (Elkies28.ClassCount.twoTorsion (Additive (ClassGroup R))) =
      Nat.card (Elkies28.ClassCount.twoTorsion (Additive (ClassGroup S))) :=
    Nat.card_congr (Equiv.subtypeEquiv f.toEquiv hmem)
  have h1 := Elkies28.ClassCount.card_twoTorsion_eq_pow (C := Additive (ClassGroup R))
  have h2 := Elkies28.ClassCount.card_twoTorsion_eq_pow (C := Additive (ClassGroup S))
  rw [h1, h2] at hcard
  exact Nat.pow_right_injective (a := 2) (by norm_num) hcard

/-- The Selmer interface's ordinary class-group rank is invariant under ring
isomorphism. -/
theorem classTorsionRank2_eq_of_ringEquiv {R S : Type*}
    [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Finite (ClassGroup R)] [Finite (ClassGroup S)] (e : R ≃+* S) :
    SelmerUnitClass.classTorsionRank2 R = SelmerUnitClass.classTorsionRank2 S := by
  rw [classTorsionRank2_eq_twoRank, classTorsionRank2_eq_twoRank]
  exact twoRank_eq_of_ringEquiv e

/-- The old K28 ordinary payload gives an ordinary class bound at the *actual*
factor integral closure.  Generation, principal relations and matrix rank remain
explicit hypotheses; this proves neither the generation step nor a localized
`S`-integer class bound. -/
theorem factor_classTorsionRank2_le_twenty_of_payload
    (f : Fin 92638 → Additive (ClassGroup (𝓞 K28Cubic.K)))
    (hgen : Elkies28.F2Duality.twoSpan
      (Additive (ClassGroup (𝓞 K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank) :
    SelmerUnitClass.classTorsionRank2 FactorIntegers ≤ 20 := by
  letI : Finite (ClassGroup FactorIntegers) :=
    NumberField.finite_classGroup_integralClosure ℚ FactorField
  rw [classTorsionRank2_eq_of_ringEquiv factorIntegersRingEquiv_K28]
  exact Elkies28.K28Adapter.classTorsionRank2_le_twenty_K28 f hgen A hA hk

#print axioms Elkies28.FactorRingTransport.factorIntegersEquiv
#print axioms Elkies28.FactorRingTransport.factorIntegersRingEquiv_K28
#print axioms Elkies28.FactorRingTransport.coe_factorIntegersEquiv
#print axioms Elkies28.FactorRingTransport.coe_factorIntegersRingEquiv_K28
#print axioms Elkies28.FactorRingTransport.factorClassGroupEquiv_K28
#print axioms Elkies28.FactorRingTransport.factorHeightOneSpectrumEquiv_K28
#print axioms Elkies28.FactorRingTransport.classTorsionRank2_eq_twoRank
#print axioms Elkies28.FactorRingTransport.twoRank_eq_of_ringEquiv
#print axioms Elkies28.FactorRingTransport.classTorsionRank2_eq_of_ringEquiv
#print axioms Elkies28.FactorRingTransport.factor_classTorsionRank2_le_twenty_of_payload

end
end Elkies28.FactorRingTransport
