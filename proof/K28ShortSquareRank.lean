import K28ConcreteUnitSquareCover

/-!
# A short square-ideal criterion for the K28 ordinary two-rank

A relation among the ideal classes gives an integral unit times a field square.
The actual Dirichlet cover has just two coordinates besides the sign. If two
relations have the same two coordinates, their sum is a square up to sign.
The signed nonsquareness hypothesis therefore bounds the kernel by four.
The ideal identities and signed nonsquareness are inputs, not asserted here.
-/

open NumberField
open K28Cubic (K)
open scoped nonZeroDivisors

namespace Elkies28.K28ShortSquareRank

open K28ClassTwoTorsionBridge K28UnitSquareCover K28RealUnitSquareCover
open K28ConcreteUnitSquareCover K28IntegralKernelObstruction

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

private def freeProduct (e : Fin 2 → ZMod 2) : Kˣ :=
  fieldUnitOfAlgebraUnit (unitRepresentativeProduct
    (rankTwoFundSystem K K28_units_rank_eq_two) (binaryExponent e))

/-- Forget the sign coordinate of the actual K28 unit cover, retaining its effect
as the alternative between a square and the negative of a square. -/
private lemma exists_signedSquare_freeProduct {a : Kˣ}
    (ha : unitTimesFieldSquare (R := 𝓞 K) a) :
    ∃ e, SignedSquare (a * freeProduct e) := by
  obtain ⟨v, y, hy⟩ := ha
  obtain ⟨c, z, hz⟩ := binaryUnitSquareCover_K28_rankTwoFundSystem v
  let u := rankTwoFundSystem K K28_units_rank_eq_two
  let e : Fin 2 → ZMod 2 := ![c 1, c 2]
  refine ⟨e, ?_⟩
  have hs : IsSquare (a * fieldUnitOfAlgebraUnit
      (unitRepresentativeProduct (signedUnitFamily u) (binaryExponent c))) := by
    rw [hy, mul_right_comm]
    change IsSquare (fieldUnitOfAlgebraUnit v * fieldUnitOfAlgebraUnit
      (unitRepresentativeProduct (rankTwoSignedFundSystem K K28_units_rank_eq_two)
        (binaryExponent c)) * y ^ 2)
    rw [hz]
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
    simpa only [freeProduct, u, binaryExponent, h, ite_true, zpow_zero, map_one, one_mul] using hs
  · right
    simpa only [freeProduct, u, binaryExponent, h, ite_false, zpow_one, hneg, neg_one_mul,
      mul_neg] using hs

variable {ι : Type*} [Fintype ι]

/-- A common unit correction disappears upon adding the two binary vectors.
The carry from binary addition also contributes only a square. -/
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

section Family

variable (J : ι → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : ι → Kˣ)
    (hJ : ∀ i, FractionalIdeal.spanSingleton (𝓞 K)⁰ (x i : K) =
      (J i : FractionalIdeal (𝓞 K)⁰ K) ^ 2)
    (hns : ∀ c : ι → ZMod 2, c ≠ 0 →
      ¬ IsSquare (binaryElement x c : K) ∧ ¬ IsSquare (-(binaryElement x c : K)))
include J x hJ hns

/-- The kernel injects into the two free unit coordinates. The choice of a
covering vector need not be linear or unique. -/
theorem card_ker_binaryClassHom_le_four :
    Nat.card (LinearMap.ker (binaryClassHom J x hJ)) ≤ 4 := by
  choose tag htag using fun c : LinearMap.ker (binaryClassHom J x hJ) =>
    exists_signedSquare_freeProduct ((binaryClassHom_eq_zero_iff J x hJ c).mp c.property)
  have hinj : Function.Injective tag := by
    intro c d heq
    have hc := htag c
    rw [heq] at hc
    have hs := signedSquare_add hc (htag d)
    have hzero : c.val + d.val = 0 := by
      by_contra hne
      obtain ⟨hp, hn⟩ := hns _ hne
      rcases hs with hs | hs
      · exact hp (Units.isSquare_coe_iff.mpr hs)
      · exact hn (Units.isSquare_coe_iff.mpr hs)
    apply Subtype.ext
    funext i
    exact CharTwo.add_eq_zero.mp (congrFun hzero i)
  have hcard := Nat.card_le_card_of_injective tag hinj
  rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hcard

/-- At most two dimensions of such a finite family are lost in the ordinary
class group. -/
theorem card_le_twoRank_add_two :
    Fintype.card ι ≤ ClassCount.twoRank OrdinaryClassGroup28 + 2 := by
  let f := binaryClassHom J x hJ
  have hcard : Nat.card (LinearMap.ker f) ≤ 2 ^ 2 := card_ker_binaryClassHom_le_four J x hJ hns
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hcard
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  exact hdim.symm.le.trans (Nat.add_le_add (Submodule.finrank_le (LinearMap.range f)) hcard)

end Family

/-- Twenty-two square ideals with signed-independent generators suffice for
both lower bounds. No presentation or generation of the class group is needed. -/
theorem twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber
    (J : Fin 22 → (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : Fin 22 → Kˣ)
    (hJ : ∀ i, FractionalIdeal.spanSingleton (𝓞 K)⁰ (x i : K) =
      (J i : FractionalIdeal (𝓞 K)⁰ K) ^ 2)
    (hns : ∀ c : Fin 22 → ZMod 2, c ≠ 0 →
      ¬ IsSquare (binaryElement x c : K) ∧ ¬ IsSquare (-(binaryElement x c : K))) :
    20 ≤ ClassCount.twoRank OrdinaryClassGroup28 ∧ 2 ^ 20 ∣ NumberField.classNumber K := by
  have hr := card_le_twoRank_add_two J x hJ hns
  rw [Fintype.card_fin] at hr
  have h20 : 20 ≤ ClassCount.twoRank OrdinaryClassGroup28 := by omega
  refine ⟨h20, ?_⟩
  rw [← K28AnalyticClassNumber.natCard_ordinaryClassGroup]
  exact (Nat.pow_dvd_pow 2 h20).trans (ClassCount.two_pow_twoRank_dvd_card (C := OrdinaryClassGroup28))

end

#print sig card_ker_binaryClassHom_le_four
#print sig card_le_twoRank_add_two
#print sig twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber
#print axioms card_ker_binaryClassHom_le_four
#print axioms card_le_twoRank_add_two
#print axioms twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber
assert_axioms_only card_ker_binaryClassHom_le_four card_le_twoRank_add_two
  twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber

end Elkies28.K28ShortSquareRank
