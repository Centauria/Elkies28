import K28OddPrimaryClosure
import K28PackedParityKernel
import K28ProjectedRank
import K28SignedSparse
import K28Audit.AxiomCheck
import Mathlib.GroupTheory.Torsion

/-!
# Exact global index of the literal signed presentation

The two mod-four inputs and the literal mod-two rank determine the two-primary
component of `Presented`.  An externally supplied global index divisibility
then determines the whole finite quotient.  The index divisibility is a plain
hypothesis: this module does not assert or compute it, and makes no assumption
about an ordinary class group, class-group rows, or a map `ordinaryPi`.

In a downstream arithmetic wrapper, `hIndex` is the intended target of the
independent CRT index-divisibility certificate.  There is no numerical CRT
certificate in this module.
-/

namespace Elkies28.K28ExactGlobalIndex

open K28IntegralKernelObstruction K28ModFourConsequence

noncomputable section

/-- The selected mod-four certificate makes the literal row quotient finite. -/
theorem presentedFinite
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W) : Finite Presented :=
  fullMatrixRelations_finite free W hsep hliteralmod4

/-- The literal rank identifies the two-primary component with twenty copies
of `ZMod 2`. -/
noncomputable def twoPrimary
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618) :
    AddCommGroup.primaryComponent Presented 2 ≃+ (Fin 20 → ZMod 2) :=
  fullMatrix_twoPrimary_equiv free W hsep hliteralmod4 hRank

/-- Consequently, the two-primary component has cardinality exactly `2 ^ 20`. -/
theorem twoPrimary_card
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618) :
    Nat.card (AddCommGroup.primaryComponent Presented 2) = 2 ^ 20 :=
  fullMatrix_twoPrimary_card free W hsep hliteralmod4 hRank

/-- **Exact global index.**  The external upper divisibility and the subgroup
lower divisibility give equality.  Finiteness is proved from the same mod-four
inputs, not taken as an extra hypothesis; this is essential since `Nat.card`
of an infinite type is zero, and zero divides every natural number. -/
theorem presented_card_of_index_dvd
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hIndex : Nat.card Presented ∣ 2 ^ 20) :
    Nat.card Presented = 2 ^ 20 := by
  letI : Finite Presented := presentedFinite free W hsep hliteralmod4
  apply Nat.dvd_antisymm hIndex
  have hlower := AddSubgroup.card_addSubgroup_dvd_card
    (AddCommGroup.primaryComponent Presented 2)
  simpa only [twoPrimary_card free W hsep hliteralmod4 hRank] using hlower

/-- Once the external divisibility is supplied, the group is exactly its
two-primary component. -/
noncomputable def presentedEquivTwoPrimary
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hIndex : Nat.card Presented ∣ 2 ^ 20) :
    Presented ≃+ AddCommGroup.primaryComponent Presented 2 := by
  letI : Finite Presented := presentedFinite free W hsep hliteralmod4
  exact Elkies28.K28OddPrimaryClosure.equivTwoPrimaryOfCardTwoPow 20
    (twoPrimary_card free W hsep hliteralmod4 hRank) hIndex

/-- The full signed presentation is elementary abelian of rank twenty. -/
noncomputable def presentedEquiv
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hIndex : Nat.card Presented ∣ 2 ^ 20) :
    Presented ≃+ (Fin 20 → ZMod 2) := by
  letI : Finite Presented := presentedFinite free W hsep hliteralmod4
  exact (presentedEquivTwoPrimary free W hsep hliteralmod4 hRank hIndex).trans
    (twoPrimary free W hsep hliteralmod4 hRank)

/-- The equality on subgroups underlying the full/two-primary equivalence. -/
theorem presented_twoPrimary_eq_top
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hIndex : Nat.card Presented ∣ 2 ^ 20) :
    AddCommGroup.primaryComponent Presented 2 = ⊤ := by
  letI : Finite Presented := presentedFinite free W hsep hliteralmod4
  apply AddSubgroup.eq_top_of_card_eq
  exact (twoPrimary_card free W hsep hliteralmod4 hRank).trans
    (presented_card_of_index_dvd free W hsep hliteralmod4 hRank hIndex).symm

/-- If the two-primary component is the whole group, every primary component
at a distinct prime is trivial. -/
theorem primary_eq_bot_of_ne_two {G : Type*} [AddCommGroup G]
    (h₂ : AddCommGroup.primaryComponent G 2 = ⊤)
    (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    AddCommGroup.primaryComponent G p = ⊥ := by
  rw [eq_bot_iff]
  intro x hxp
  have hx₂ : x ∈ AddCommGroup.primaryComponent G 2 := by rw [h₂]; trivial
  obtain ⟨k, hkp⟩ := AddCommGroup.mem_primaryComponent.mp hxp
  obtain ⟨n, hn₂⟩ := AddCommGroup.mem_primaryComponent.mp hx₂
  have hcoprime : (p ^ k).Coprime (2 ^ n) :=
    (Nat.coprime_primes hp (by decide)).mpr hp₂ |>.pow_left k |>.pow_right n
  have hxzero : x = 0 := (nsmul_eq_zero_iff_of_coprime hcoprime).mp ⟨hkp, hn₂⟩
  exact hxzero ▸ AddSubgroup.zero_mem _

/-- Every odd-prime primary component of the full presentation is trivial. -/
theorem odd_primary_eq_bot
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hIndex : Nat.card Presented ∣ 2 ^ 20)
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    AddCommGroup.primaryComponent Presented p = ⊥ := by
  have hp₂ : p ≠ 2 := by
    intro heq
    subst p
    norm_num at hodd
  exact primary_eq_bot_of_ne_two
    (presented_twoPrimary_eq_top free W hsep hliteralmod4 hRank hIndex) p hp hp₂

/-- A trivial primary component is additively equivalent to `PUnit`. -/
noncomputable def primaryEquivPUnitOfEqBot {G : Type*} [AddCommGroup G]
    {p : ℕ} (h : AddCommGroup.primaryComponent G p = ⊥) :
    AddCommGroup.primaryComponent G p ≃+ PUnit := by
  have hs : Subsingleton (AddCommGroup.primaryComponent G p) := ⟨fun x y => by
    apply Subtype.ext
    have hx : (x : G) = 0 := by
      have hm : (x : G) ∈ (⊥ : AddSubgroup G) := h ▸ x.property
      exact hm
    have hy : (y : G) = 0 := by
      have hm : (y : G) ∈ (⊥ : AddSubgroup G) := h ▸ y.property
      exact hm
    exact hx.trans hy.symm⟩
  letI : Subsingleton (AddCommGroup.primaryComponent G p) := hs
  letI : Unique (AddCommGroup.primaryComponent G p) :=
    { default := 0, uniq := fun _ => Subsingleton.elim _ _ }
  exact AddEquiv.ofUnique

/-- In particular each odd-prime primary component is a one-element group. -/
noncomputable def oddPrimaryEquivPUnit
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hIndex : Nat.card Presented ∣ 2 ^ 20)
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    AddCommGroup.primaryComponent Presented p ≃+ PUnit :=
  primaryEquivPUnitOfEqBot (odd_primary_eq_bot free W hsep hliteralmod4 hRank hIndex p hp hodd)

/-- The cardinality form of the odd-primary conclusion. -/
theorem odd_primary_card
    (free : Fin 20 → Fin 92638)
    (W : Matrix (Fin 20) (Fin 149155) ℤ)
    (hsep : Separates FullData.A free)
    (hliteralmod4 : Checked FullData.A free W)
    (hRank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618)
    (hIndex : Nat.card Presented ∣ 2 ^ 20)
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    Nat.card (AddCommGroup.primaryComponent Presented p) = 1 := by
  rw [odd_primary_eq_bot free W hsep hliteralmod4 hRank hIndex p hp hodd]
  exact AddSubgroup.card_eq_one.mpr rfl

end

#print sig twoPrimary
#print sig twoPrimary_card
#print sig presented_card_of_index_dvd
#print sig presentedEquivTwoPrimary
#print sig presentedEquiv
#print sig presented_twoPrimary_eq_top
#print sig primary_eq_bot_of_ne_two
#print sig odd_primary_eq_bot
#print sig oddPrimaryEquivPUnit
#print sig odd_primary_card
#print axioms presented_card_of_index_dvd
#print axioms presentedEquiv
#print axioms oddPrimaryEquivPUnit
assert_axioms_only presentedFinite twoPrimary twoPrimary_card presented_card_of_index_dvd
  presentedEquivTwoPrimary presentedEquiv presented_twoPrimary_eq_top primary_eq_bot_of_ne_two
  odd_primary_eq_bot primaryEquivPUnitOfEqBot oddPrimaryEquivPUnit odd_primary_card

end Elkies28.K28ExactGlobalIndex
