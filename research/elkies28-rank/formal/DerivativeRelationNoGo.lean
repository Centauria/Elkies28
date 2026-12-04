import Mathlib

/-- Three vectors in an `F_2`-module satisfying `x + y + z = 0` cannot be
linearly independent.  This is the abstract linear-algebra consequence of the
principal derivative-ideal relation; the number-field identity is certified by
`DerivativeRelation.gp`, not asserted as a Lean theorem here. -/
theorem not_linearIndependent_three_of_sum_eq_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (x y z : V) (h : x + y + z = 0) :
    ¬ LinearIndependent (ZMod 2) ![x, y, z] := by
  intro hli
  have hcoeff := (Fintype.linearIndependent_iff.mp hli)
    ![1, 1, 1] (by simpa [Fin.sum_univ_succ, add_assoc] using h) 0
  have hone : (1 : ZMod 2) = 0 := by simpa using hcoeff
  exact one_ne_zero hone

#print axioms not_linearIndependent_three_of_sum_eq_zero
