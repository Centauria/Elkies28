import K28SelectedRowLattice
import K28ModFourConsequence
import K28PackedParityKernel
import Mathlib.FieldTheory.Finiteness

/-! # Lower bound from exact parity rank alone

A selected nonzero minor must separately prove finiteness. No mod-four or W
input is needed for this lower bound. This file does not claim the upper bound
which would determine the full global index. -/
namespace Elkies28.K28FiniteTwoIndex

open scoped Matrix BigOperators
open K28IntegralKernelObstruction
open Elkies28.K28ModFourConsequence

/-- The cardinal of the mod-two row quotient is determined by rank over ZMod 2.
In particular no finite-index assumption about the integral presentation occurs. -/
theorem modTwoQuotient_card_of_rank {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℤ) :
    Nat.card (ModTwoQuotient A) =
      2 ^ (Fintype.card n - (A.map (Int.castRingHom (ZMod 2))).rank) := by
  have hp : Module.finrank (ZMod 2) (ModTwoQuotient A) +
      Module.finrank (ZMod 2) (modTwoRows A) = Module.finrank (ZMod 2) (n → ZMod 2) :=
    (modTwoRows A).finrank_quotient_add_finrank
  have hr : Module.finrank (ZMod 2) (modTwoRows A) =
      (A.map (Int.castRingHom (ZMod 2))).rank := by
    unfold modTwoRows
    rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
  rw [hr, Module.finrank_fintype_fun_eq_card] at hp
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  congr 1
  omega

/-- With an independent finite-index certificate, any matching actual parity
rank certificate forces the integral quotient to have at least `2^20` elements.
The rank is an explicit theorem parameter here because the all-row row-scan data
belongs to a separate replay, not this logical reduction. The upper divisibility
is deliberately absent. -/
theorem two_pow_twenty_le_full_presented_card
    [Finite (OrdinaryCoordinates ⧸ fullMatrixRelations)]
    (hr : (FullData.A.map (Int.castRingHom (ZMod 2))).rank = 92618) :
    2 ^ 20 ≤ Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations) := by
  let A : Matrix (Fin 149155) (Fin 92638) ℤ := FullData.A
  have hcard := modTwoQuotient_card_of_rank A
  rw [show (A.map (Int.castRingHom (ZMod 2))).rank = 92618 from hr, Fintype.card_fin] at hcard
  letI : Finite (OrdinaryCoordinates ⧸ K28ModFourConsequence.rowRelations A) := by
    change Finite (OrdinaryCoordinates ⧸ fullMatrixRelations)
    infer_instance
  have hs := Nat.card_le_card_of_surjective (reduceQuotient A) (reduceQuotient_surjective A)
  change 2 ^ 20 ≤ Nat.card (OrdinaryCoordinates ⧸ K28ModFourConsequence.rowRelations A)
  simpa only [hcard, show 92638 - 92618 = 20 by decide] using hs

#print sig modTwoQuotient_card_of_rank
#print sig two_pow_twenty_le_full_presented_card
#print axioms modTwoQuotient_card_of_rank
#print axioms two_pow_twenty_le_full_presented_card

end Elkies28.K28FiniteTwoIndex
