import ClassRankMatrix
import SelmerUnitClass

open Elkies28 IsDedekindDomain

namespace Elkies28.ClassLocalization

/-- A surjective group homomorphism induces a surjection on square-class quotients. -/
theorem twoRank_le_of_surjective {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    [Finite C] (e : C →+ D) (he : Function.Surjective e) :
    ClassCount.twoRank D ≤ ClassCount.twoRank C := by
  letI : Finite D := Finite.of_surjective e he
  letI : Fintype C := Fintype.ofFinite C
  letI : Fintype D := Fintype.ofFinite D
  letI : Module (ZMod 2) (C ⧸ (TwoRankQuotient.twoMap C).range) :=
    ClassRankMatrix.modTwoQuotModule C
  letI : Module (ZMod 2) (D ⧸ (TwoRankQuotient.twoMap D).range) :=
    ClassRankMatrix.modTwoQuotModule D
  let q : C ⧸ (TwoRankQuotient.twoMap C).range →+ D ⧸ (TwoRankQuotient.twoMap D).range :=
    QuotientAddGroup.map _ _ e (by
      rintro _ ⟨x, rfl⟩
      change e ((2 : ℕ) • x) ∈ (TwoRankQuotient.twoMap D).range
      rw [map_nsmul]
      exact ⟨e x, rfl⟩)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (TwoRankQuotient.twoMap D).range y
    obtain ⟨x, rfl⟩ := he y
    exact ⟨QuotientAddGroup.mk' (TwoRankQuotient.twoMap C).range x, rfl⟩
  have h := LinearMap.finrank_le_finrank_of_surjective
    (f := q.toZModLinearMap 2) hq
  rw [TwoRankQuotient.finrank_quotient_range_eq_twoRank C,
    TwoRankQuotient.finrank_quotient_range_eq_twoRank D] at h
  exact h

/-- The canonical extension of ideals gives `dim Cl(S-integers)[2] ≤ dim Cl(R)[2]`.
This is the missing ordinary-versus-S integral class rank comparison; it is not GRH. -/
theorem classTorsionRank2_integer_le
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (HeightOneSpectrum R)) [Finite (ClassGroup R)] :
    SelmerUnitClass.classTorsionRank2 (S.integer K) ≤
      SelmerUnitClass.classTorsionRank2 R := by
  exact twoRank_le_of_surjective (ClassGroup.extendedHom R (S.integer K)).toAdditive
    (IsDedekindDomain.SInteger.extendedHom_surjective K S)

#print axioms Elkies28.ClassLocalization.twoRank_le_of_surjective
#print axioms Elkies28.ClassLocalization.classTorsionRank2_integer_le

end Elkies28.ClassLocalization
