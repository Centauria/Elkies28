import K28ClassTwoTorsionCharacters

/-!
# Joint residue-character cover instead of a full unit square cover

For the two-primary class argument, one need not cover all global units by
square classes. A finite joint family of local characters suffices if a single
binary combination of the supplied units covers every unknown ring unit at
**all** characters of that family.  The joint condition matters: choosing a
different combination at each character would introduce circular choices.
This file remains conditional and does not supply K28 ideals, units, character
data or the actual class number.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors BigOperators

namespace Elkies28.K28UnitCharacterCover

noncomputable section

variable {R : Type*} [CommRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] [IsDedekindDomain R]

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters

/-- A genuine prime-indexed local residue character, not a map `K →+* F`. -/
structure PrimeLocalCharacter where
  p : ℕ
  prime : Fact p.Prime
  residue : LocalResidueCharacter (R := R) (K := K) (ZMod p)

local instance primeFact (L : PrimeLocalCharacter (R := R) (K := K)) :
    Fact L.p.Prime := L.prime

/-- Evaluation of a global algebraic unit at a prime-indexed local character. -/
noncomputable def integralUnitEval (L : PrimeLocalCharacter (R := R) (K := K))
    (v : Rˣ) : ℤ :=
  L.residue.eval ⟨fieldUnitOfAlgebraUnit (R := R) (K := K) v,
    L.residue.integral_unit_mem v⟩

/-- Evaluation of a product of supplied algebraic units. -/
noncomputable def unitRepresentativeEval
    {ι : Type*} [Fintype ι] (L : PrimeLocalCharacter (R := R) (K := K))
    (u : ι → Rˣ) (e : ι → ZMod 2) : ℤ :=
  integralUnitEval L (unitRepresentativeProduct u (binaryExponent e))

/-- One fixed binary combination covers every unknown algebraic unit at every
character in the joint family.  This is a residue-image cover, not a claim that
these units are fundamental or that they span all units modulo field squares. -/
def jointUnitCharacterCover
    {α ι : Type*} [Fintype α] [Fintype ι]
    (L : α → PrimeLocalCharacter (R := R) (K := K)) (u : ι → Rˣ) : Prop :=
  ∀ v : Rˣ, ∃ e : ι → ZMod 2, ∀ a,
    integralUnitEval (L a) v = unitRepresentativeEval (L a) u e

/-- Joint character data separates every nonzero field-unit binary family class
from each supplied algebraic-unit binary class. -/
def jointModularSquareCharacterSeparation
    {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (L : α → PrimeLocalCharacter (R := R) (K := K))
    (x : ι → Kˣ) (u : κ → Rˣ)
    (hx : ∀ a c, binaryElement x c ∈ (L a).residue.carrier) : Prop :=
  ∀ c : ι → ZMod 2, c ≠ 0 → ∀ e : κ → ZMod 2,
    ∃ a, (L a).residue.eval ⟨binaryElement x c, hx a c⟩ ≠
      unitRepresentativeEval (L a) u e

/-- Direct separation from an arbitrary algebraic unit, without a square-cover
assumption or a regulator/fundamental-unit argument. -/
def binaryModularUnitSeparation {ι : Type*} [Fintype ι]
    (x : ι → Kˣ) : Prop :=
  ∀ c : ι → ZMod 2, c ≠ 0 → ∀ v : Rˣ,
    ∃ p : ℕ, ∃ _ : Fact p.Prime,
      ∃ L : LocalResidueCharacter (R := R) (K := K) (ZMod p),
      ∃ hx : binaryElement x c ∈ L.carrier,
        L.eval ⟨binaryElement x c, hx⟩ ≠
          L.eval ⟨fieldUnitOfAlgebraUnit (R := R) (K := K) v,
            L.integral_unit_mem v⟩

omit [IsFractionRing R K] [IsDedekindDomain R] in
/-- Project a jointly covering character family to arbitrary-unit separation. -/
theorem binaryModularUnitSeparation_of_joint_cover
    {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (L : α → PrimeLocalCharacter (R := R) (K := K))
    (x : ι → Kˣ) (u : κ → Rˣ)
    (hx : ∀ a c, binaryElement x c ∈ (L a).residue.carrier)
    (hcover : jointUnitCharacterCover L u)
    (hsep : jointModularSquareCharacterSeparation L x u hx) :
    binaryModularUnitSeparation (R := R) (K := K) x := by
  intro c hc0 v
  obtain ⟨e, he⟩ := hcover v
  obtain ⟨a, hne⟩ := hsep c hc0 e
  refine ⟨(L a).p, (L a).prime, (L a).residue, hx a c, ?_⟩
  intro hcontra
  exact hne (hcontra.trans (he a))

/-- Square ideals plus arbitrary-unit residue separation imply independent
two-torsion classes.  No unit-square-cover hypothesis is used here. -/
theorem injective_binaryClassHom_of_unit_separation
    {ι : Type*} [Fintype ι]
    (J : ι → (FractionalIdeal R⁰ K)ˣ) (x : ι → Kˣ)
    (h : ∀ i, FractionalIdeal.spanSingleton R⁰ (x i : K) =
      (J i : FractionalIdeal R⁰ K) ^ 2)
    (hsep : binaryModularUnitSeparation (R := R) (K := K) x) :
    Function.Injective (binaryClassHom J x h) := by
  classical
  rw [injective_binaryClassHom_iff]
  intro c hc
  by_contra hc0
  obtain ⟨v, y, hy⟩ := hc
  obtain ⟨p, hp, L, hx, hne⟩ := hsep c hc0 v
  have hv := L.integral_unit_mem v
  have hy2 : y ^ 2 = binaryElement x c *
      (fieldUnitOfAlgebraUnit (R := R) (K := K) v)⁻¹ := by
    calc
      y ^ 2 = (fieldUnitOfAlgebraUnit (R := R) (K := K) v * y ^ 2) *
        (fieldUnitOfAlgebraUnit (R := R) (K := K) v)⁻¹ := by
        simp [mul_assoc, mul_comm]
      _ = binaryElement x c *
        (fieldUnitOfAlgebraUnit (R := R) (K := K) v)⁻¹ := by rw [← hy]
  have hy' : y ∈ L.carrier := by
    apply L.square_root_mem
    rw [hy2]
    exact L.carrier.mul_mem hx (L.carrier.inv_mem hv)
  exact hne (L.eval_eq_of_eq_mul_square _ _ y hy' hy)

end
end Elkies28.K28UnitCharacterCover
