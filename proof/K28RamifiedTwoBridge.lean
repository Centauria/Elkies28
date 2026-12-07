import K28RamifiedTwoCore
import K28TwoFibreExhaustion

/-- Identify the genuinely ramified second dyadic place with the second prime
used by the genuine two-prime fibre decomposition. -/
theorem ramifiedTwo_eq_secondTwo :
    Elkies28.RamifiedTwoRepair.ramifiedTwo =
      Elkies28.K28KummerTwo.secondTwo := by
  have hl : Elkies28.RamifiedTwoRepair.ramifiedTwo.asIdeal.LiesOver
      (Ideal.span {(2 : ℤ)}) := by
    change (Elkies28.RamifiedTwoRepair.ramifiedTwoOver :
      Ideal (NumberField.RingOfIntegers K28Cubic.K)).LiesOver (Ideal.span {(2 : ℤ)})
    exact Elkies28.RamifiedTwoRepair.ramifiedTwoOver.2.2
  have hne : Elkies28.RamifiedTwoRepair.ramifiedTwo ≠
      Elkies28.K28SimpleTwoPlace.simpleTwo := by
    intro hs
    have hval := Elkies28.RamifiedTwoRepair.intValuation_two_ramified
    have hsval := Elkies28.K28SimpleTwoPlace.intValuation_two
      Elkies28.K28SimpleTwoPlace.simpleTwo Elkies28.K28SimpleTwoPlace.simpleTwo_liesOver
      Elkies28.K28SimpleTwoPlace.theta_mem_simpleTwo
    rw [hs] at hval
    have hn : (-1 : ℤ) ≠ (-2 : ℤ) := by norm_num
    exact hn (WithZero.exp_inj.mp (hsval.symm.trans hval))
  exact Elkies28.K28KummerTwo.eq_secondTwo_of_ne_simpleTwo
    Elkies28.RamifiedTwoRepair.ramifiedTwo hl hne

#print sig ramifiedTwo_eq_secondTwo
#print axioms ramifiedTwo_eq_secondTwo
