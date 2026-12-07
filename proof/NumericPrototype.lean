import K28KummerWitnessData
import BigPrimeKummer
import GenericLocalEvaluation

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

local instance : Fact (Nat.Prime 20650099) := ⟨by norm_num⟩

theorem big_nonsquare_15669830 : ¬ IsSquare (15669830 : ZMod 20650099) := by
  intro h
  have hp := (FiniteField.isSquare_iff (F := ZMod 20650099)
    (by simp [ZMod.ringChar_zmod_n] : ringChar (ZMod 20650099) ≠ 2)
    (by decide : (15669830 : ZMod 20650099) ≠ 0)).1 h
  norm_num at hp
  have heuler : (15669830 : ZMod 20650099) ^ 10325049 = -1 := by
    change (((15669830 : ℕ) : ZMod 20650099) ^ 10325049 = -1)
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Mathlib.Tactic.Primality.powMod_def,
      show Mathlib.Tactic.Primality.powMod 15669830 10325049 20650099 = 20650098 by norm_num [Mathlib.Tactic.Primality.powMod]]
    rw [show 20650098 = 20650099 - 1 by norm_num, Nat.cast_pred (by norm_num),
      ZMod.natCast_self, zero_sub]
  rw [heuler] at hp
  have hc := ZMod.neg_one_eq_one_iff.mp hp
  norm_num at hc

#print axioms Elkies28.BigFrobenius.big_nonsquare_15669830

end

end Elkies28.BigFrobenius
