import K28ModFourConsequence
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Closure of odd-primary components

If every element of an additive group is killed by `2 ^ n`, then the whole
group is its two-primary component.  In particular, all odd-primary components
are trivial.  These lemmas do not use the classification of finite abelian
groups.
-/

namespace Elkies28.K28OddPrimaryClosure

open K28ModFourConsequence

/-- Membership in the two-primary component follows from a uniform power-of-two
annihilator. -/
theorem mem_twoPrimary {G : Type*} [AddCommGroup G] {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) (x : G) :
    x ∈ AddCommGroup.primaryComponent G 2 :=
  AddCommGroup.mem_primaryComponent.mpr ⟨n, h x⟩

/-- A group with a uniform power-of-two annihilator is identical to its
two-primary component. -/
theorem twoPrimary_eq_top {G : Type*} [AddCommGroup G] {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) :
    AddCommGroup.primaryComponent G 2 = ⊤ := by
  apply top_unique
  intro x _
  exact mem_twoPrimary h x

/-- The inclusion from the two-primary component is surjective under the same
uniform annihilator hypothesis. -/
noncomputable def twoPrimaryAddEquiv {G : Type*} [AddCommGroup G] {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) :
    AddCommGroup.primaryComponent G 2 ≃+ G :=
  AddEquiv.ofBijective (AddCommGroup.primaryComponent G 2).subtype
    ⟨Subtype.coe_injective, fun x => ⟨⟨x, mem_twoPrimary h x⟩, rfl⟩⟩

theorem card_two_smul {G : Type*} [AddCommGroup G] [Finite G]
    {n : ℕ} (h : Nat.card G = 2 ^ n) (x : G) : (2 ^ n : ℕ) • x = 0 := by
  rw [← h]
  exact card_nsmul_eq_zero'
/-- Every odd-prime primary component is trivial when a power of two
annihilates the group. -/
theorem oddPrimary_subsingleton {G : Type*} [AddCommGroup G] {n p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (h : ∀ x : G, (2 ^ n : ℕ) • x = 0) :
    Subsingleton (AddCommGroup.primaryComponent G p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  intro x y
  have hx : x = 0 := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    have hcop : (p ^ k).Coprime (2 ^ n) :=
      (Nat.coprime_two_left.mpr hodd).symm.pow_left k |>.pow_right n
    exact (nsmul_eq_zero_iff_of_coprime hcop).mp ⟨hk, h _⟩
  have hy : y = 0 := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp y.property
    have hcop : (p ^ k).Coprime (2 ^ n) :=
      (Nat.coprime_two_left.mpr hodd).symm.pow_left k |>.pow_right n
    exact (nsmul_eq_zero_iff_of_coprime hcop).mp ⟨hk, h _⟩
  exact hx.trans hy.symm

/-- Under the power-of-two annihilator and prescribed two-primary cardinality,
the group itself has that cardinality. -/
theorem card_of_twoPrimary_card {G : Type*} [AddCommGroup G] {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0)
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n) :
    Nat.card G = 2 ^ n :=
  (Nat.card_congr (twoPrimaryAddEquiv h).toEquiv).symm.trans hc

/-- Transport an elementary two-primary equivalence to the entire group. -/
noncomputable def addEquiv_of_twoPrimary {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {n : ℕ} (h : ∀ x : G, (2 ^ n : ℕ) • x = 0)
    (e : AddCommGroup.primaryComponent G 2 ≃+ H) : G ≃+ H :=
  (twoPrimaryAddEquiv h).symm.trans e

/-- A finite abelian group of exponent dividing two and cardinality `2 ^ n`
is an `n`-dimensional elementary abelian group.  This uses only vector-space
dimension after installing the standard `ZMod 2`-module structure. -/
noncomputable def elementaryAddEquivOfCard {G : Type*} [AddCommGroup G] [Finite G]
    (h₂ : ∀ x : G, (2 : ℕ) • x = 0) {n : ℕ} (hc : Nat.card G = 2 ^ n) :
    G ≃+ (Fin n → ZMod 2) := by
  letI : Module (ZMod 2) G := AddCommGroup.zmodModule h₂
  have hc' := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := G)
  rw [Nat.card_zmod, hc] at hc'
  have hd : Module.finrank (ZMod 2) G = n :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hc'.symm
  exact (LinearEquiv.ofFinrankEq G (Fin n → ZMod 2) (by
    rw [hd, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).toAddEquiv

/-- A cardinal bound by the two-primary subgroup leaves no room for other
primary components. -/
theorem nsmul_eq_zero_of_card_twoPrimary_dvd {G : Type*} [AddCommGroup G]
    [Finite G] (n : ℕ)
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n)
    (hd : Nat.card G ∣ 2 ^ n) : ∀ x : G, (2 ^ n : ℕ) • x = 0 := by
  have heq : Nat.card G = 2 ^ n := Nat.dvd_antisymm hd <|
    hc ▸ AddSubgroup.card_addSubgroup_dvd_card (AddCommGroup.primaryComponent G 2)
  have htop : AddCommGroup.primaryComponent G 2 = ⊤ :=
    AddSubgroup.eq_top_of_card_eq (H := AddCommGroup.primaryComponent G 2)
      (by rw [hc, heq])
  intro x
  have hx : (Nat.card (AddCommGroup.primaryComponent G 2) : ℕ) •
      (⟨x, htop ▸ AddSubgroup.mem_top x⟩ : AddCommGroup.primaryComponent G 2) = 0 :=
    card_nsmul_eq_zero'
  have hx' := congrArg Subtype.val hx
  change (Nat.card (AddCommGroup.primaryComponent G 2) : ℕ) • x = 0 at hx'
  simpa only [hc] using hx'

/-- The desired equivalence is induced by the inclusion of the two-primary
component, without assuming mod-four saturation. -/
noncomputable def equivTwoPrimaryOfCardTwoPow {G : Type*} [AddCommGroup G]
    [Finite G] (n : ℕ)
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n)
    (hd : Nat.card G ∣ 2 ^ n) : G ≃+ AddCommGroup.primaryComponent G 2 := by
  have htop : AddCommGroup.primaryComponent G 2 = ⊤ :=
    AddSubgroup.eq_top_of_card_eq (H := AddCommGroup.primaryComponent G 2)
      (by rw [hc, Nat.dvd_antisymm hd
        (hc ▸ AddSubgroup.card_addSubgroup_dvd_card (AddCommGroup.primaryComponent G 2))])
  have hmem (x : G) : x ∈ AddCommGroup.primaryComponent G 2 := by
    rw [htop]
    trivial
  exact (AddEquiv.ofBijective (AddCommGroup.primaryComponent G 2).subtype
    ⟨Subtype.coe_injective, fun x => ⟨⟨x, hmem x⟩, rfl⟩⟩).symm

/-- If the two-primary component already has the greatest possible two-power
size, this finite group is an elementary abelian two-group of rank `n`.
The argument needs no global exponent hypothesis: Lagrange identifies the
whole group with its two-primary component. -/
noncomputable def commGroup_equiv_of_card_twoPrimary {G : Type*} [AddCommGroup G]
    [Finite G] (n : ℕ)
    (h₂ : ∀ x : AddCommGroup.primaryComponent G 2, (2 : ℕ) • x = 0)
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n)
    (hd : Nat.card G ∣ 2 ^ n) :
    G ≃+ (Fin n → ZMod 2) :=
  (equivTwoPrimaryOfCardTwoPow n hc hd).trans (elementaryAddEquivOfCard h₂ hc)

/-- Direct global-annihilator route to the elementary abelian equivalence. -/
noncomputable def commGroup_equiv_of_two_pow_annihilator {G : Type*} [AddCommGroup G]
    [Finite G] (n : ℕ) (h : ∀ x : G, (2 ^ n : ℕ) • x = 0)
    (h₂ : ∀ x : AddCommGroup.primaryComponent G 2, (2 : ℕ) • x = 0)
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n) :
    G ≃+ (Fin n → ZMod 2) :=
  addEquiv_of_twoPrimary h (elementaryAddEquivOfCard h₂ hc)

/-- The full finite-group conclusion from its global annihilator and the
cardinality of its two-primary component. -/
theorem oddPrimaryClosure {G : Type*} [AddCommGroup G] [Finite G] {n : ℕ}
    (h : ∀ x : G, (2 ^ n : ℕ) • x = 0)
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n) :
    Nat.card G = 2 ^ n ∧
      ∀ p : ℕ, p.Prime → Odd p → Subsingleton (AddCommGroup.primaryComponent G p) :=
  ⟨card_of_twoPrimary_card h hc, fun _ hp hodd ↦ oddPrimary_subsingleton hp hodd h⟩

/-- The exact finite two-primary data also packages the cardinality and all
odd-primary conclusions. -/
theorem closure_of_card_twoPrimary {G : Type*} [AddCommGroup G] [Finite G] (n : ℕ)
    (h₂ : ∀ x : AddCommGroup.primaryComponent G 2, (2 : ℕ) • x = 0)
    (hc : Nat.card (AddCommGroup.primaryComponent G 2) = 2 ^ n)
    (hd : Nat.card G ∣ 2 ^ n) :
    Nat.card G = 2 ^ n ∧ Nonempty (G ≃+ (Fin n → ZMod 2)) ∧
      ∀ p : ℕ, p.Prime → Odd p → Subsingleton (AddCommGroup.primaryComponent G p) :=
  let h := nsmul_eq_zero_of_card_twoPrimary_dvd n hc hd
  let e := commGroup_equiv_of_card_twoPrimary n h₂ hc hd
  ⟨card_of_twoPrimary_card h hc, ⟨e⟩, fun _ hp hodd ↦ oddPrimary_subsingleton hp hodd h⟩

#print sig nsmul_eq_zero_of_card_twoPrimary_dvd
#print sig equivTwoPrimaryOfCardTwoPow
#print axioms nsmul_eq_zero_of_card_twoPrimary_dvd
#print axioms equivTwoPrimaryOfCardTwoPow
assert_axioms_only mem_twoPrimary twoPrimary_eq_top twoPrimaryAddEquiv
  nsmul_eq_zero_of_card_twoPrimary_dvd equivTwoPrimaryOfCardTwoPow
  oddPrimary_subsingleton card_of_twoPrimary_card addEquiv_of_twoPrimary
  elementaryAddEquivOfCard commGroup_equiv_of_card_twoPrimary
  commGroup_equiv_of_two_pow_annihilator oddPrimaryClosure
  closure_of_card_twoPrimary

end Elkies28.K28OddPrimaryClosure
