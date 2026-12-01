import ClassLocalization
import ERHGenerationApplication

open Elkies28 IsDedekindDomain

namespace Elkies28.ERHAudit
namespace TwoRankQuotient

noncomputable section
variable {C D : Type*} [AddCommGroup C] [AddCommGroup D]

/-- The map induced between square-class quotients by an additive group
homomorphism. -/
def inducedMap (e : C →+ D) :
    (C ⧸ (Elkies28.TwoRankQuotient.twoMap C).range) →+ (D ⧸ (Elkies28.TwoRankQuotient.twoMap D).range) :=
  QuotientAddGroup.map _ _ e (by
    rintro _ ⟨x, rfl⟩
    change e ((2 : ℕ) • x) ∈ (Elkies28.TwoRankQuotient.twoMap D).range
    rw [map_nsmul]
    exact ⟨e x, rfl⟩)

theorem inducedMap_surjective (e : C →+ D) (he : Function.Surjective e) :
    Function.Surjective (inducedMap e) := by
  intro y
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (Elkies28.TwoRankQuotient.twoMap D).range y
  obtain ⟨x, rfl⟩ := he y
  exact ⟨QuotientAddGroup.mk' (Elkies28.TwoRankQuotient.twoMap C).range x, rfl⟩

end
end TwoRankQuotient

/-- Exact class-group consumer for the BDF/KSW `15 -> 13` application.

The inputs are a surjective additive class-group map `e`, its induced
square-class map having kernel exactly `W`, `dim W = 2`, and the independently
obtained small-localized rank bound at most 15.  Here `A` and `B` can be the
small- and full-localized Dedekind domains respectively.  This statement does
not manufacture any of those four mathematical inputs. -/
theorem classTorsionRank2_le_thirteen_of_localization_certificate
    {A B : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing B] [IsDedekindDomain B]
    [Finite (ClassGroup A)] [Finite (ClassGroup B)]
    (e : Additive (ClassGroup A) →+ Additive (ClassGroup B))
    (he : Function.Surjective e) :
    letI : Module (ZMod 2)
        (Additive (ClassGroup A) ⧸ (TwoRankQuotient.twoMap _).range) :=
      ClassRankMatrix.modTwoQuotModule _
    letI : Module (ZMod 2)
        (Additive (ClassGroup B) ⧸ (TwoRankQuotient.twoMap _).range) :=
      ClassRankMatrix.modTwoQuotModule _
    ∀ (W : Submodule (ZMod 2)
        (Additive (ClassGroup A) ⧸ (TwoRankQuotient.twoMap _).range)),
      LinearMap.ker ((TwoRankQuotient.inducedMap e).toZModLinearMap 2) = W →
      Module.finrank (ZMod 2) W = 2 →
      SelmerUnitClass.classTorsionRank2 A ≤ 15 →
      SelmerUnitClass.classTorsionRank2 B ≤ 13 := by
  letI : Fintype (ClassGroup A) := Fintype.ofFinite _
  letI : Fintype (ClassGroup B) := Fintype.ofFinite _
  letI : Module (ZMod 2)
      (Additive (ClassGroup A) ⧸ (TwoRankQuotient.twoMap _).range) :=
    ClassRankMatrix.modTwoQuotModule _
  letI : Module (ZMod 2)
      (Additive (ClassGroup B) ⧸ (TwoRankQuotient.twoMap _).range) :=
    ClassRankMatrix.modTwoQuotModule _
  intro W hker hW h15
  have hV : Module.finrank (ZMod 2)
      (Additive (ClassGroup A) ⧸ (TwoRankQuotient.twoMap _).range) ≤ 15 := by
    rw [TwoRankQuotient.finrank_quotient_range_eq_twoRank]
    exact h15
  have hbound := finrank_le_thirteen_of_surjective_of_ker_eq
    ((TwoRankQuotient.inducedMap e).toZModLinearMap 2)
    (TwoRankQuotient.inducedMap_surjective e he) W hker hV hW
  change ClassCount.twoRank (Additive (ClassGroup B)) ≤ 13
  rw [← TwoRankQuotient.finrank_quotient_range_eq_twoRank]
  exact hbound

#print axioms Elkies28.ERHAudit.TwoRankQuotient.inducedMap
#print axioms Elkies28.ERHAudit.TwoRankQuotient.inducedMap_surjective
#print axioms Elkies28.ERHAudit.classTorsionRank2_le_thirteen_of_localization_certificate

end Elkies28.ERHAudit
