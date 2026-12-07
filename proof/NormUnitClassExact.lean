/-
Restriction of the closed S-unit/class exact sequence to an arbitrary norm
square-class condition.  Applied to the actual Elkies factor model elsewhere.
-/
import FactorNormDimension
import BKClosedSelmer

open WeierstrassCurve IsDedekindDomain
open SelmerUnitClass

namespace Elkies28.NormUnitClass

noncomputable section

variable {B F M : Type*} [CommRing B] [IsDedekindDomain B]
  [Field F] [Algebra B F] [IsFractionRing B F] [CommMonoid M]

/-- The square classes of S-units. -/
abbrev UnitSquareClasses (S : Set (HeightOneSpectrum B)) : Type _ :=
  (↥(S.unit F)) ⧸ (powMonoidHom 2 : S.unit F →* S.unit F).range

/-- A norm condition on square classes. -/
abbrev NormRestricted (N : Units.modPow F 2 →* Units.modPow M 2)
    (S : Set (HeightOneSpectrum B)) : Subgroup (Units.modPow F 2) :=
  N.ker ⊓ selmerGroup (R := B) (K := F) (S := S) (n := 2)

/-- The norm map restricted to S-unit square classes. -/
noncomputable def unitNormClass (N : Units.modPow F 2 →* Units.modPow M 2)
    (S : Set (HeightOneSpectrum B)) :
    UnitSquareClasses (F := F) S →* Units.modPow M 2 :=
  N.comp ((selmerGroup (R := B) (K := F) (S := S) (n := 2)).subtype.comp
    (sUnitModPowToSelmer F S 2))

/-- Forget the norm condition, retaining closed Selmer membership. -/
noncomputable def normRestrictedToSelmer (N : Units.modPow F 2 →* Units.modPow M 2)
    (S : Set (HeightOneSpectrum B)) :
    NormRestricted (F := F) N S →* selmerGroup (R := B) (K := F) (S := S) (n := 2) where
  toFun x := ⟨x.1, x.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The class-group map on the norm-restricted subgroup. -/
noncomputable def restrictedClassMap (N : Units.modPow F 2 →* Units.modPow M 2)
    (S : Set (HeightOneSpectrum B)) :
    NormRestricted (F := F) N S →* ClassGroup (S.integer F) :=
  (toSClassGroup F S 2).comp (normRestrictedToSelmer N S)

/-- The kernel of the restricted class map is exactly the kernel of the norm on
S-unit square classes.  This is the key exact-sequence restriction. -/
noncomputable def unitNormToRestrictedKernel
    (N : Units.modPow F 2 →* Units.modPow M 2) (S : Set (HeightOneSpectrum B)) :
    (unitNormClass (F := F) N S).ker →* (restrictedClassMap N S).ker where
  toFun u := by
    let x : NormRestricted (F := F) N S :=
      ⟨(sUnitModPowToSelmer F S 2 u.1 : selmerGroup (R := B) (K := F) (S := S) (n := 2)).1,
        ⟨u.2, (sUnitModPowToSelmer F S 2 u.1).2⟩⟩
    refine ⟨x, ?_⟩
    change toSClassGroup F S 2 (sUnitModPowToSelmer F S 2 u.1) = 1
    have hx : sUnitModPowToSelmer F S 2 u.1 ∈ (toSClassGroup F S 2).ker := by
      rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
      exact ⟨u.1, rfl⟩
    exact hx
  map_one' := by apply Subtype.ext; apply Subtype.ext; rfl
  map_mul' u v := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : selmerGroup (R := B) (K := F) (S := S) (n := 2) =>
      (z : Units.modPow F 2)) ((sUnitModPowToSelmer F S 2).map_mul u.1 v.1)

theorem unitNormToRestrictedKernel_injective
    (N : Units.modPow F 2 →* Units.modPow M 2) (S : Set (HeightOneSpectrum B)) :
    Function.Injective (unitNormToRestrictedKernel N S) := by
  intro u v h
  apply Subtype.ext
  apply BKClosed.injective_sUnitModPowToSelmer_two S
  apply Subtype.ext
  exact congrArg (fun z : (restrictedClassMap N S).ker => (z.1.1 : Units.modPow F 2)) h

theorem unitNormToRestrictedKernel_surjective
    (N : Units.modPow F 2 →* Units.modPow M 2) (S : Set (HeightOneSpectrum B)) :
    Function.Surjective (unitNormToRestrictedKernel N S) := by
  intro x
  let xG : selmerGroup (R := B) (K := F) (S := S) (n := 2) :=
    normRestrictedToSelmer N S x.1
  have hxG : xG ∈ (toSClassGroup F S 2).ker := x.2
  rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer] at hxG
  obtain ⟨u, hu⟩ := hxG
  have hnu : unitNormClass N S u = 1 := by
    change N ((sUnitModPowToSelmer F S 2 u : selmerGroup (R := B) (K := F)
      (S := S) (n := 2)).1) = 1
    rw [hu]
    exact x.1.2.1
  refine ⟨⟨u, hnu⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : selmerGroup (R := B) (K := F) (S := S) (n := 2) =>
    (z : Units.modPow F 2)) hu

/-- Cardinal form of the restricted exact sequence.  The class group remains
the localized S-integer class group; no comparison with the ordinary class
group is hidden in this theorem. -/
theorem natCard_normRestricted_le
    (N : Units.modPow F 2 →* Units.modPow M 2) (S : Set (HeightOneSpectrum B))
    [IsMulFG Bˣ] [Finite (ClassGroup B)] [Finite (ClassGroup (S.integer F))]
    (hS : S.Finite) :
    Nat.card (NormRestricted (F := F) N S) ≤
      Nat.card (unitNormClass (F := F) N S).ker *
        2 ^ classTorsionRank2 (S.integer F) := by
  letI : Finite (selmerGroup (R := B) (K := F) (S := S) (n := 2)) :=
    finite_selmerGroup B F S 2 hS
  letI : Finite (NormRestricted (F := F) N S) :=
    Finite.of_injective (normRestrictedToSelmer N S) (fun _ _ h =>
      Subtype.ext (congrArg (fun z : selmerGroup (R := B) (K := F) (S := S) (n := 2) =>
        (z : Units.modPow F 2)) h))
  let φ := restrictedClassMap N S
  have hsplit : Nat.card (NormRestricted (F := F) N S) =
      Nat.card φ.range * Nat.card φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker]
    congr 1
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hker : Nat.card φ.ker = Nat.card (unitNormClass (F := F) N S).ker := by
    exact (Nat.card_congr (MulEquiv.ofBijective (unitNormToRestrictedKernel N S)
      ⟨unitNormToRestrictedKernel_injective N S,
        unitNormToRestrictedKernel_surjective N S⟩).toEquiv).symm
  have hrange_le : φ.range ≤ (powMonoidHom 2 : ClassGroup (S.integer F) →* ClassGroup (S.integer F)).ker := by
    rintro c ⟨x, rfl⟩
    have hx : toSClassGroup F S 2 (normRestrictedToSelmer N S x) ∈
        (toSClassGroup F S 2).range := ⟨normRestrictedToSelmer N S x, rfl⟩
    rw [range_toSClassGroup] at hx
    exact hx
  have hrange : Nat.card φ.range ≤ 2 ^ classTorsionRank2 (S.integer F) := by
    calc
      Nat.card φ.range ≤ Nat.card ((powMonoidHom 2 : ClassGroup (S.integer F) →*
          ClassGroup (S.integer F)).ker) := by
        apply Nat.card_le_card_of_injective
          (fun x : φ.range => (⟨x.1, hrange_le x.2⟩ :
            (powMonoidHom 2 : ClassGroup (S.integer F) →* ClassGroup (S.integer F)).ker))
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : (powMonoidHom 2 : ClassGroup (S.integer F) →*
          ClassGroup (S.integer F)).ker => (z : ClassGroup (S.integer F))) h
      _ = 2 ^ classTorsionRank2 (S.integer F) := natCard_classPowKer_eq_pow _
  calc
    Nat.card (NormRestricted (F := F) N S) =
        Nat.card φ.range * Nat.card (unitNormClass (F := F) N S).ker := by
      rw [hsplit, hker]
    _ = Nat.card (unitNormClass (F := F) N S).ker * Nat.card φ.range :=
      Nat.mul_comm _ _
    _ ≤ Nat.card (unitNormClass (F := F) N S).ker *
        2 ^ classTorsionRank2 (S.integer F) := Nat.mul_le_mul_left _ hrange

#print axioms Elkies28.NormUnitClass.unitNormToRestrictedKernel_injective
#print axioms Elkies28.NormUnitClass.unitNormToRestrictedKernel_surjective
#print axioms Elkies28.NormUnitClass.natCard_normRestricted_le

end

end Elkies28.NormUnitClass
