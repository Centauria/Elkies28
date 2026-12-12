import K28ShortSquareRank
import K28ConcreteUnitSquareCover

/-! # A checked unit square cover bounds the lost dimensions at two

The actual nonsquareness and unit-cover facts remain explicit assumptions.
No concrete unit is asserted here, and no class-group generation is used.
-/
open NumberField
open K28Cubic (K)
open scoped nonZeroDivisors
namespace Elkies28.K28UnitSquareRank
open K28ClassTwoTorsionBridge K28UnitSquareCover K28RealUnitSquareCover
open K28ConcreteUnitSquareCover K28IntegralKernelObstruction
open K28ClassTwoTorsionCharacters
noncomputable section

private def SignedSquare (a : Kˣ) : Prop := IsSquare a ∨ IsSquare (-a)

private lemma SignedSquare.mul {a b : Kˣ} (ha : SignedSquare a) (hb : SignedSquare b) :
    SignedSquare (a * b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (ha.mul hb)
  · exact Or.inr (by simpa only [mul_neg] using ha.mul hb)
  · exact Or.inr (by simpa only [neg_mul] using ha.mul hb)
  · exact Or.inl (by simpa only [neg_mul_neg] using ha.mul hb)

private lemma SignedSquare.of_mul_sq {a b : Kˣ} (h : SignedSquare (a * b ^ 2)) :
    SignedSquare a := by
  rcases h with h | h
  · exact Or.inl (by simpa only [mul_div_cancel_right] using h.div (IsSquare.sq b))
  · exact Or.inr (by simpa only [neg_div, mul_div_cancel_right] using h.div (IsSquare.sq b))

private def pairProduct (u : Fin 2 → (𝓞 K)ˣ) (e : Fin 2 → ZMod 2) : Kˣ :=
  fieldUnitOfAlgebraUnit (unitRepresentativeProduct u (binaryExponent e))

private lemma exists_signedSquare_pairProduct (u : Fin 2 → (𝓞 K)ˣ)
    (hcover : binaryUnitSquareCover (R := 𝓞 K) (K := K) (signedUnitFamily u))
    {a : Kˣ} (ha : unitTimesFieldSquare (R := 𝓞 K) a) :
    ∃ e, SignedSquare (a * pairProduct u e) := by
  obtain ⟨v, y, hy⟩ := ha
  obtain ⟨c, z, hz⟩ := hcover v
  let e : Fin 2 → ZMod 2 := ![c 1, c 2]
  refine ⟨e, ?_⟩
  have hs : IsSquare (a * fieldUnitOfAlgebraUnit
      (unitRepresentativeProduct (signedUnitFamily u) (binaryExponent c))) := by
    rw [hy, mul_right_comm, hz]
    exact (IsSquare.sq z).mul (IsSquare.sq y)
  have hc : c = rankTwoCoefficients (c 0) (e 0) (e 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hc, unitRepresentativeProduct_signedUnitFamily, map_mul] at hs
  have hneg : fieldUnitOfAlgebraUnit (R := 𝓞 K) (K := K) (-1) = -1 := by
    apply Units.ext
    simp
  by_cases h : c 0 = 0
  · left
    simpa only [pairProduct, binaryExponent, h, ite_true, zpow_zero, map_one, one_mul] using hs
  · right
    simpa only [pairProduct, binaryExponent, h, ite_false, zpow_one, hneg, neg_one_mul,
      mul_neg] using hs

variable {ι : Type*} [Fintype ι]

private lemma signedSquare_add {x : ι → Kˣ} {c d : ι → ZMod 2} {a : Kˣ}
    (hc : SignedSquare (binaryElement x c * a))
    (hd : SignedSquare (binaryElement x d * a)) :
    SignedSquare (binaryElement x (c + d)) := by
  have hprod : binaryElement x c * binaryElement x d = binaryElement x (c + d) *
      (familyElement x (fun i => if c i = 0 then 0 else binaryExponent d i)) ^ 2 :=
    unitRepresentativeProduct_binaryExponent_add x c d
  have h := hc.mul hd
  rw [mul_mul_mul_comm, ← pow_two, hprod] at h
  exact h.of_mul_sq.of_mul_sq

/-- Any certified two-unit square cover loses at most two binary relations among
signed-independent square ideal classes. -/
theorem card_le_twoRank_add_two_of_unit_cover {n : ℕ}
    (u : Fin 2 → (𝓞 K)ˣ)
    (hcover : binaryUnitSquareCover (R := 𝓞 K) (K := K) (signedUnitFamily u))
    (J : Fin n → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : Fin n → Kˣ)
    (hJ : ∀ i, FractionalIdeal.spanSingleton (𝓞 K)⁰ (x i : K) =
      (J i : FractionalIdeal (𝓞 K)⁰ K) ^ 2)
    (hns : ∀ c : Fin n → ZMod 2, c ≠ 0 →
      ¬ IsSquare (binaryElement x c : K) ∧ ¬ IsSquare (-(binaryElement x c : K))) :
    n ≤ ClassCount.twoRank OrdinaryClassGroup28 + 2 := by
  let f := binaryClassHom J x hJ
  choose tag htag using fun c : LinearMap.ker f =>
    exists_signedSquare_pairProduct u hcover ((binaryClassHom_eq_zero_iff J x hJ c).mp c.property)
  have hinj : Function.Injective tag := by
    intro c d heq
    have hc := htag c
    rw [heq] at hc
    have hs := signedSquare_add hc (htag d)
    have hz : c.val + d.val = 0 := by
      by_contra hne
      obtain ⟨hp, hn⟩ := hns _ hne
      rcases hs with hs | hs
      · exact hp (Units.isSquare_coe_iff.mpr hs)
      · exact hn (Units.isSquare_coe_iff.mpr hs)
    apply Subtype.ext
    funext i
    exact CharTwo.add_eq_zero.mp (congrFun hz i)
  have hcard := Nat.card_le_card_of_injective tag hinj
  have hcard4 : Nat.card (LinearMap.ker f) ≤ 4 := by simpa using hcard
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hcard4
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  exact hdim.symm.le.trans (Nat.add_le_add (Submodule.finrank_le (LinearMap.range f)) hcard4)

end
#print sig Elkies28.K28UnitSquareRank.card_le_twoRank_add_two_of_unit_cover
#print axioms Elkies28.K28UnitSquareRank.card_le_twoRank_add_two_of_unit_cover
assert_axioms_only Elkies28.K28UnitSquareRank.card_le_twoRank_add_two_of_unit_cover
end Elkies28.K28UnitSquareRank
