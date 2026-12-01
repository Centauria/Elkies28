import KummerNorm
import DescentToSelmer

open WeierstrassCurve IsDedekindDomain

namespace Elkies28.KummerNorm

noncomputable section

variable {F R : Type*} [Field F] [NumberField F] [DecidableEq F]
  {W : Affine F} [W.IsElliptic] [W.IsCharNeTwoNF]
  [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

/-- Norm-square restriction on the actual closed Selmer approximation.  It is not
yet the full bad-place local Selmer group. -/
noncomputable def NormRestrictedSelmer (S : Set (HeightOneSpectrum R)) : Subgroup W.M :=
  NormSquaredSelmer W ⊓ W.selmerGroupA R S

/-- Every square class in this smaller subgroup is its own inverse, so it is an
`F2`-module. -/
noncomputable def normRestrictedZMod2Module (S : Set (HeightOneSpectrum R)) :
    Module (ZMod 2) (Additive (NormRestrictedSelmer (W := W) (R := R) S)) :=
  AddCommGroup.zmodModule (n := 2) (G := Additive (NormRestrictedSelmer (W := W) (R := R) S))
    (fun x => by
      rw [two_nsmul]
      have hsquare : (Additive.toMul x) ^ 2 = 1 := by
        apply Subtype.ext
        simpa [pow_two] using (WeierstrassCurve.Affine.M.mul_self (W := W)
          (Additive.toMul x).1)
      simpa only [two_nsmul, ofMul_pow, ofMul_toMul, ofMul_one] using
        congrArg Additive.ofMul hsquare)

/-- Norm-squares map all nontorsion Kummer images into the smaller subgroup. -/
theorem range_μ_le_normRestricted (S : Set (HeightOneSpectrum R))
    (hW : ∀ v ∉ S, W.IsIntegralAt (v.valuation F))
    (hd : ∀ v ∉ S, v.valuation F W.f.discr = 1)
    (hno : ∀ x : F, W.f.eval x ≠ 0) :
    W.μ.range ≤ NormRestrictedSelmer (W := W) (R := R) S := by
  intro m hm
  refine ⟨?_, ?_⟩
  · obtain ⟨P, rfl⟩ := hm
    obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
    rw [W.μ_apply]
    match P with
    | 0 => exact Subgroup.one_mem _
    | .some x y hxy => exact μX_mem_normSquaredSelmer W (hno x) hxy.1
  · exact W.range_μ_le_selmerGroupA R S hW hd hm

/-- The bounded additive Kummer map into the norm-restricted group. -/
noncomputable def normRestrictedMu (S : Set (HeightOneSpectrum R))
    (hW : ∀ v ∉ S, W.IsIntegralAt (v.valuation F))
    (hd : ∀ v ∉ S, v.valuation F W.f.discr = 1)
    (hno : ∀ x : F, W.f.eval x ≠ 0) :
    W.Point →+ Additive (NormRestrictedSelmer (W := W) (R := R) S) where
  toFun P := ⟨Additive.ofMul (W.μ (.ofAdd P)),
    range_μ_le_normRestricted (W := W) (R := R) S hW hd hno ⟨.ofAdd P, rfl⟩⟩
  map_zero' := by apply Subtype.ext; exact map_one W.μ
  map_add' P Q := by apply Subtype.ext; exact W.μ.map_mul _ _

/-- Finite cardinality follows from Stoll's closed finite approximation. -/
noncomputable def finite_normRestricted (S : Set (HeightOneSpectrum R))
    (hS : S.Finite) [∀ (p : W.f.Factors), Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [∀ (p : W.f.Factors), IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    Finite (NormRestrictedSelmer (W := W) (R := R) S) := by
  letI : Finite (W.selmerGroupA R S) := W.finite_selmerGroupA R S hS
  exact Finite.of_injective
    (fun x : Additive (NormRestrictedSelmer (W := W) (R := R) S) =>
      (⟨Additive.toMul x.1, x.2.2⟩ : W.selmerGroupA R S))
    (fun _ _ h => Subtype.ext (congrArg (fun z : W.selmerGroupA R S => (z : W.M)) h))

/-- The rank bound survives the norm-square condition.  It does not identify this
subgroup with canonical Sel2(E) or prove its numerical upper bound. -/
theorem rank_le_normRestrictedDim (S : Set (HeightOneSpectrum R))
    (hW : ∀ v ∉ S, W.IsIntegralAt (v.valuation F))
    (hd : ∀ v ∉ S, v.valuation F W.f.discr = 1)
    (hS : S.Finite) (hno : ∀ x : F, W.f.eval x ≠ 0)
    [∀ (p : W.f.Factors), Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [∀ (p : W.f.Factors), IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    letI : Module (ZMod 2) (Additive (NormRestrictedSelmer (W := W) (R := R) S)) :=
      normRestrictedZMod2Module (W := W) (R := R) S
    letI : Finite (NormRestrictedSelmer (W := W) (R := R) S) := finite_normRestricted (W := W) (R := R) S hS
    Module.finrank ℤ W.Point ≤ Module.finrank (ZMod 2)
      (Additive (NormRestrictedSelmer (W := W) (R := R) S)) := by
  letI : Module (ZMod 2) (Additive (NormRestrictedSelmer (W := W) (R := R) S)) :=
    normRestrictedZMod2Module (W := W) (R := R) S
  letI : Finite (NormRestrictedSelmer (W := W) (R := R) S) := finite_normRestricted (W := W) (R := R) S hS
  letI : Fintype (Additive (NormRestrictedSelmer (W := W) (R := R) S)) := Fintype.ofFinite _
  letI : Module.Finite ℤ W.Point := Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := W))
  let φ := normRestrictedMu (W := W) (R := R) S hW hd hno
  apply ElkiesDescent.finrank_le_finrank_zmod_two_of_ker_eq_two φ
  intro P
  constructor
  · intro hP
    have hμ : W.μ (.ofAdd P) = 1 := congrArg Subtype.val hP
    have hmem : Multiplicative.ofAdd P ∈
        (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup := by
      rw [← Affine.ker_μ_eq (W := W)]
      exact hμ
    rw [Multiplicative.mem_toSubgroup, toAdd_ofAdd, AddMonoidHom.mem_range] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
  · rintro ⟨Q, hQ⟩
    have hμ : W.μ (.ofAdd P) = 1 := by
      rw [← MonoidHom.mem_ker, Affine.ker_μ_eq (W := W), Multiplicative.mem_toSubgroup,
        toAdd_ofAdd, AddMonoidHom.mem_range]
      exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
    apply Subtype.ext
    exact hμ

#print axioms Elkies28.KummerNorm.range_μ_le_normRestricted
#print axioms Elkies28.KummerNorm.rank_le_normRestrictedDim

end

end Elkies28.KummerNorm
