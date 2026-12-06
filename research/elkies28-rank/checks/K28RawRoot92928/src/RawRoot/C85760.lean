import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block85760
theorem hp1101229 : Nat.Prime 1101229 := by norm_num
theorem hc11101229 : (K28Cubic.c1 : ZMod 1101229) ≠ 0 := by decide
theorem hpExp1101229 : ¬ 1101229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101253 : Nat.Prime 1101253 := by norm_num
theorem hc11101253 : (K28Cubic.c1 : ZMod 1101253) ≠ 0 := by decide
theorem hpExp1101253 : ¬ 1101253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101283 : Nat.Prime 1101283 := by norm_num
theorem hc11101283 : (K28Cubic.c1 : ZMod 1101283) ≠ 0 := by decide
theorem hpExp1101283 : ¬ 1101283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101299 : Nat.Prime 1101299 := by norm_num
theorem hc11101299 : (K28Cubic.c1 : ZMod 1101299) ≠ 0 := by decide
theorem hpExp1101299 : ¬ 1101299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101319 : Nat.Prime 1101319 := by norm_num
theorem hc11101319 : (K28Cubic.c1 : ZMod 1101319) ≠ 0 := by decide
theorem hpExp1101319 : ¬ 1101319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101341 : Nat.Prime 1101341 := by norm_num
theorem hc11101341 : (K28Cubic.c1 : ZMod 1101341) ≠ 0 := by decide
theorem hpExp1101341 : ¬ 1101341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101371 : Nat.Prime 1101371 := by norm_num
theorem hc11101371 : (K28Cubic.c1 : ZMod 1101371) ≠ 0 := by decide
theorem hpExp1101371 : ¬ 1101371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101377 : Nat.Prime 1101377 := by norm_num
theorem hc11101377 : (K28Cubic.c1 : ZMod 1101377) ≠ 0 := by decide
theorem hpExp1101377 : ¬ 1101377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101389 : Nat.Prime 1101389 := by norm_num
theorem hc11101389 : (K28Cubic.c1 : ZMod 1101389) ≠ 0 := by decide
theorem hpExp1101389 : ¬ 1101389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101403 : Nat.Prime 1101403 := by norm_num
theorem hc11101403 : (K28Cubic.c1 : ZMod 1101403) ≠ 0 := by decide
theorem hpExp1101403 : ¬ 1101403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101407 : Nat.Prime 1101407 := by norm_num
theorem hc11101407 : (K28Cubic.c1 : ZMod 1101407) ≠ 0 := by decide
theorem hpExp1101407 : ¬ 1101407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101421 : Nat.Prime 1101421 := by norm_num
theorem hc11101421 : (K28Cubic.c1 : ZMod 1101421) ≠ 0 := by decide
theorem hpExp1101421 : ¬ 1101421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101431 : Nat.Prime 1101431 := by norm_num
theorem hc11101431 : (K28Cubic.c1 : ZMod 1101431) ≠ 0 := by decide
theorem hpExp1101431 : ¬ 1101431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101439 : Nat.Prime 1101439 := by norm_num
theorem hc11101439 : (K28Cubic.c1 : ZMod 1101439) ≠ 0 := by decide
theorem hpExp1101439 : ¬ 1101439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101467 : Nat.Prime 1101467 := by norm_num
theorem hc11101467 : (K28Cubic.c1 : ZMod 1101467) ≠ 0 := by decide
theorem hpExp1101467 : ¬ 1101467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101473 : Nat.Prime 1101473 := by norm_num
theorem hc11101473 : (K28Cubic.c1 : ZMod 1101473) ≠ 0 := by decide
theorem hpExp1101473 : ¬ 1101473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101511 : Nat.Prime 1101511 := by norm_num
theorem hc11101511 : (K28Cubic.c1 : ZMod 1101511) ≠ 0 := by decide
theorem hpExp1101511 : ¬ 1101511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101517 : Nat.Prime 1101517 := by norm_num
theorem hc11101517 : (K28Cubic.c1 : ZMod 1101517) ≠ 0 := by decide
theorem hpExp1101517 : ¬ 1101517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101533 : Nat.Prime 1101533 := by norm_num
theorem hc11101533 : (K28Cubic.c1 : ZMod 1101533) ≠ 0 := by decide
theorem hpExp1101533 : ¬ 1101533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101559 : Nat.Prime 1101559 := by norm_num
theorem hc11101559 : (K28Cubic.c1 : ZMod 1101559) ≠ 0 := by decide
theorem hpExp1101559 : ¬ 1101559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101577 : Nat.Prime 1101577 := by norm_num
theorem hc11101577 : (K28Cubic.c1 : ZMod 1101577) ≠ 0 := by decide
theorem hpExp1101577 : ¬ 1101577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101593 : Nat.Prime 1101593 := by norm_num
theorem hc11101593 : (K28Cubic.c1 : ZMod 1101593) ≠ 0 := by decide
theorem hpExp1101593 : ¬ 1101593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101613 : Nat.Prime 1101613 := by norm_num
theorem hc11101613 : (K28Cubic.c1 : ZMod 1101613) ≠ 0 := by decide
theorem hpExp1101613 : ¬ 1101613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101641 : Nat.Prime 1101641 := by norm_num
theorem hc11101641 : (K28Cubic.c1 : ZMod 1101641) ≠ 0 := by decide
theorem hpExp1101641 : ¬ 1101641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101649 : Nat.Prime 1101649 := by norm_num
theorem hc11101649 : (K28Cubic.c1 : ZMod 1101649) ≠ 0 := by decide
theorem hpExp1101649 : ¬ 1101649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101671 : Nat.Prime 1101671 := by norm_num
theorem hc11101671 : (K28Cubic.c1 : ZMod 1101671) ≠ 0 := by decide
theorem hpExp1101671 : ¬ 1101671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101673 : Nat.Prime 1101673 := by norm_num
theorem hc11101673 : (K28Cubic.c1 : ZMod 1101673) ≠ 0 := by decide
theorem hpExp1101673 : ¬ 1101673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101691 : Nat.Prime 1101691 := by norm_num
theorem hc11101691 : (K28Cubic.c1 : ZMod 1101691) ≠ 0 := by decide
theorem hpExp1101691 : ¬ 1101691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101733 : Nat.Prime 1101733 := by norm_num
theorem hc11101733 : (K28Cubic.c1 : ZMod 1101733) ≠ 0 := by decide
theorem hpExp1101733 : ¬ 1101733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101743 : Nat.Prime 1101743 := by norm_num
theorem hc11101743 : (K28Cubic.c1 : ZMod 1101743) ≠ 0 := by decide
theorem hpExp1101743 : ¬ 1101743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101761 : Nat.Prime 1101761 := by norm_num
theorem hc11101761 : (K28Cubic.c1 : ZMod 1101761) ≠ 0 := by decide
theorem hpExp1101761 : ¬ 1101761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101767 : Nat.Prime 1101767 := by norm_num
theorem hc11101767 : (K28Cubic.c1 : ZMod 1101767) ≠ 0 := by decide
theorem hpExp1101767 : ¬ 1101767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101773 : Nat.Prime 1101773 := by norm_num
theorem hc11101773 : (K28Cubic.c1 : ZMod 1101773) ≠ 0 := by decide
theorem hpExp1101773 : ¬ 1101773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101781 : Nat.Prime 1101781 := by norm_num
theorem hc11101781 : (K28Cubic.c1 : ZMod 1101781) ≠ 0 := by decide
theorem hpExp1101781 : ¬ 1101781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101839 : Nat.Prime 1101839 := by norm_num
theorem hc11101839 : (K28Cubic.c1 : ZMod 1101839) ≠ 0 := by decide
theorem hpExp1101839 : ¬ 1101839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101851 : Nat.Prime 1101851 := by norm_num
theorem hc11101851 : (K28Cubic.c1 : ZMod 1101851) ≠ 0 := by decide
theorem hpExp1101851 : ¬ 1101851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101871 : Nat.Prime 1101871 := by norm_num
theorem hc11101871 : (K28Cubic.c1 : ZMod 1101871) ≠ 0 := by decide
theorem hpExp1101871 : ¬ 1101871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101901 : Nat.Prime 1101901 := by norm_num
theorem hc11101901 : (K28Cubic.c1 : ZMod 1101901) ≠ 0 := by decide
theorem hpExp1101901 : ¬ 1101901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101917 : Nat.Prime 1101917 := by norm_num
theorem hc11101917 : (K28Cubic.c1 : ZMod 1101917) ≠ 0 := by decide
theorem hpExp1101917 : ¬ 1101917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101929 : Nat.Prime 1101929 := by norm_num
theorem hc11101929 : (K28Cubic.c1 : ZMod 1101929) ≠ 0 := by decide
theorem hpExp1101929 : ¬ 1101929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101937 : Nat.Prime 1101937 := by norm_num
theorem hc11101937 : (K28Cubic.c1 : ZMod 1101937) ≠ 0 := by decide
theorem hpExp1101937 : ¬ 1101937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1101967 : Nat.Prime 1101967 := by norm_num
theorem hc11101967 : (K28Cubic.c1 : ZMod 1101967) ≠ 0 := by decide
theorem hpExp1101967 : ¬ 1101967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1101967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102007 : Nat.Prime 1102007 := by norm_num
theorem hc11102007 : (K28Cubic.c1 : ZMod 1102007) ≠ 0 := by decide
theorem hpExp1102007 : ¬ 1102007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102027 : Nat.Prime 1102027 := by norm_num
theorem hc11102027 : (K28Cubic.c1 : ZMod 1102027) ≠ 0 := by decide
theorem hpExp1102027 : ¬ 1102027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102069 : Nat.Prime 1102069 := by norm_num
theorem hc11102069 : (K28Cubic.c1 : ZMod 1102069) ≠ 0 := by decide
theorem hpExp1102069 : ¬ 1102069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102111 : Nat.Prime 1102111 := by norm_num
theorem hc11102111 : (K28Cubic.c1 : ZMod 1102111) ≠ 0 := by decide
theorem hpExp1102111 : ¬ 1102111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102117 : Nat.Prime 1102117 := by norm_num
theorem hc11102117 : (K28Cubic.c1 : ZMod 1102117) ≠ 0 := by decide
theorem hpExp1102117 : ¬ 1102117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102147 : Nat.Prime 1102147 := by norm_num
theorem hc11102147 : (K28Cubic.c1 : ZMod 1102147) ≠ 0 := by decide
theorem hpExp1102147 : ¬ 1102147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102163 : Nat.Prime 1102163 := by norm_num
theorem hc11102163 : (K28Cubic.c1 : ZMod 1102163) ≠ 0 := by decide
theorem hpExp1102163 : ¬ 1102163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102169 : Nat.Prime 1102169 := by norm_num
theorem hc11102169 : (K28Cubic.c1 : ZMod 1102169) ≠ 0 := by decide
theorem hpExp1102169 : ¬ 1102169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102181 : Nat.Prime 1102181 := by norm_num
theorem hc11102181 : (K28Cubic.c1 : ZMod 1102181) ≠ 0 := by decide
theorem hpExp1102181 : ¬ 1102181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102201 : Nat.Prime 1102201 := by norm_num
theorem hc11102201 : (K28Cubic.c1 : ZMod 1102201) ≠ 0 := by decide
theorem hpExp1102201 : ¬ 1102201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102249 : Nat.Prime 1102249 := by norm_num
theorem hc11102249 : (K28Cubic.c1 : ZMod 1102249) ≠ 0 := by decide
theorem hpExp1102249 : ¬ 1102249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102253 : Nat.Prime 1102253 := by norm_num
theorem hc11102253 : (K28Cubic.c1 : ZMod 1102253) ≠ 0 := by decide
theorem hpExp1102253 : ¬ 1102253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102259 : Nat.Prime 1102259 := by norm_num
theorem hc11102259 : (K28Cubic.c1 : ZMod 1102259) ≠ 0 := by decide
theorem hpExp1102259 : ¬ 1102259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102279 : Nat.Prime 1102279 := by norm_num
theorem hc11102279 : (K28Cubic.c1 : ZMod 1102279) ≠ 0 := by decide
theorem hpExp1102279 : ¬ 1102279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102301 : Nat.Prime 1102301 := by norm_num
theorem hc11102301 : (K28Cubic.c1 : ZMod 1102301) ≠ 0 := by decide
theorem hpExp1102301 : ¬ 1102301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102307 : Nat.Prime 1102307 := by norm_num
theorem hc11102307 : (K28Cubic.c1 : ZMod 1102307) ≠ 0 := by decide
theorem hpExp1102307 : ¬ 1102307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102313 : Nat.Prime 1102313 := by norm_num
theorem hc11102313 : (K28Cubic.c1 : ZMod 1102313) ≠ 0 := by decide
theorem hpExp1102313 : ¬ 1102313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102337 : Nat.Prime 1102337 := by norm_num
theorem hc11102337 : (K28Cubic.c1 : ZMod 1102337) ≠ 0 := by decide
theorem hpExp1102337 : ¬ 1102337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102397 : Nat.Prime 1102397 := by norm_num
theorem hc11102397 : (K28Cubic.c1 : ZMod 1102397) ≠ 0 := by decide
theorem hpExp1102397 : ¬ 1102397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102411 : Nat.Prime 1102411 := by norm_num
theorem hc11102411 : (K28Cubic.c1 : ZMod 1102411) ≠ 0 := by decide
theorem hpExp1102411 : ¬ 1102411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102427 : Nat.Prime 1102427 := by norm_num
theorem hc11102427 : (K28Cubic.c1 : ZMod 1102427) ≠ 0 := by decide
theorem hpExp1102427 : ¬ 1102427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102441 : Nat.Prime 1102441 := by norm_num
theorem hc11102441 : (K28Cubic.c1 : ZMod 1102441) ≠ 0 := by decide
theorem hpExp1102441 : ¬ 1102441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102463 : Nat.Prime 1102463 := by norm_num
theorem hc11102463 : (K28Cubic.c1 : ZMod 1102463) ≠ 0 := by decide
theorem hpExp1102463 : ¬ 1102463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102481 : Nat.Prime 1102481 := by norm_num
theorem hc11102481 : (K28Cubic.c1 : ZMod 1102481) ≠ 0 := by decide
theorem hpExp1102481 : ¬ 1102481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102483 : Nat.Prime 1102483 := by norm_num
theorem hc11102483 : (K28Cubic.c1 : ZMod 1102483) ≠ 0 := by decide
theorem hpExp1102483 : ¬ 1102483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102523 : Nat.Prime 1102523 := by norm_num
theorem hc11102523 : (K28Cubic.c1 : ZMod 1102523) ≠ 0 := by decide
theorem hpExp1102523 : ¬ 1102523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102547 : Nat.Prime 1102547 := by norm_num
theorem hc11102547 : (K28Cubic.c1 : ZMod 1102547) ≠ 0 := by decide
theorem hpExp1102547 : ¬ 1102547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102571 : Nat.Prime 1102571 := by norm_num
theorem hc11102571 : (K28Cubic.c1 : ZMod 1102571) ≠ 0 := by decide
theorem hpExp1102571 : ¬ 1102571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102583 : Nat.Prime 1102583 := by norm_num
theorem hc11102583 : (K28Cubic.c1 : ZMod 1102583) ≠ 0 := by decide
theorem hpExp1102583 : ¬ 1102583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102663 : Nat.Prime 1102663 := by norm_num
theorem hc11102663 : (K28Cubic.c1 : ZMod 1102663) ≠ 0 := by decide
theorem hpExp1102663 : ¬ 1102663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102679 : Nat.Prime 1102679 := by norm_num
theorem hc11102679 : (K28Cubic.c1 : ZMod 1102679) ≠ 0 := by decide
theorem hpExp1102679 : ¬ 1102679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102681 : Nat.Prime 1102681 := by norm_num
theorem hc11102681 : (K28Cubic.c1 : ZMod 1102681) ≠ 0 := by decide
theorem hpExp1102681 : ¬ 1102681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102691 : Nat.Prime 1102691 := by norm_num
theorem hc11102691 : (K28Cubic.c1 : ZMod 1102691) ≠ 0 := by decide
theorem hpExp1102691 : ¬ 1102691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102709 : Nat.Prime 1102709 := by norm_num
theorem hc11102709 : (K28Cubic.c1 : ZMod 1102709) ≠ 0 := by decide
theorem hpExp1102709 : ¬ 1102709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102733 : Nat.Prime 1102733 := by norm_num
theorem hc11102733 : (K28Cubic.c1 : ZMod 1102733) ≠ 0 := by decide
theorem hpExp1102733 : ¬ 1102733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102747 : Nat.Prime 1102747 := by norm_num
theorem hc11102747 : (K28Cubic.c1 : ZMod 1102747) ≠ 0 := by decide
theorem hpExp1102747 : ¬ 1102747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102757 : Nat.Prime 1102757 := by norm_num
theorem hc11102757 : (K28Cubic.c1 : ZMod 1102757) ≠ 0 := by decide
theorem hpExp1102757 : ¬ 1102757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102813 : Nat.Prime 1102813 := by norm_num
theorem hc11102813 : (K28Cubic.c1 : ZMod 1102813) ≠ 0 := by decide
theorem hpExp1102813 : ¬ 1102813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102823 : Nat.Prime 1102823 := by norm_num
theorem hc11102823 : (K28Cubic.c1 : ZMod 1102823) ≠ 0 := by decide
theorem hpExp1102823 : ¬ 1102823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102847 : Nat.Prime 1102847 := by norm_num
theorem hc11102847 : (K28Cubic.c1 : ZMod 1102847) ≠ 0 := by decide
theorem hpExp1102847 : ¬ 1102847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102861 : Nat.Prime 1102861 := by norm_num
theorem hc11102861 : (K28Cubic.c1 : ZMod 1102861) ≠ 0 := by decide
theorem hpExp1102861 : ¬ 1102861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102879 : Nat.Prime 1102879 := by norm_num
theorem hc11102879 : (K28Cubic.c1 : ZMod 1102879) ≠ 0 := by decide
theorem hpExp1102879 : ¬ 1102879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102883 : Nat.Prime 1102883 := by norm_num
theorem hc11102883 : (K28Cubic.c1 : ZMod 1102883) ≠ 0 := by decide
theorem hpExp1102883 : ¬ 1102883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102891 : Nat.Prime 1102891 := by norm_num
theorem hc11102891 : (K28Cubic.c1 : ZMod 1102891) ≠ 0 := by decide
theorem hpExp1102891 : ¬ 1102891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102903 : Nat.Prime 1102903 := by norm_num
theorem hc11102903 : (K28Cubic.c1 : ZMod 1102903) ≠ 0 := by decide
theorem hpExp1102903 : ¬ 1102903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102951 : Nat.Prime 1102951 := by norm_num
theorem hc11102951 : (K28Cubic.c1 : ZMod 1102951) ≠ 0 := by decide
theorem hpExp1102951 : ¬ 1102951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102963 : Nat.Prime 1102963 := by norm_num
theorem hc11102963 : (K28Cubic.c1 : ZMod 1102963) ≠ 0 := by decide
theorem hpExp1102963 : ¬ 1102963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102967 : Nat.Prime 1102967 := by norm_num
theorem hc11102967 : (K28Cubic.c1 : ZMod 1102967) ≠ 0 := by decide
theorem hpExp1102967 : ¬ 1102967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102979 : Nat.Prime 1102979 := by norm_num
theorem hc11102979 : (K28Cubic.c1 : ZMod 1102979) ≠ 0 := by decide
theorem hpExp1102979 : ¬ 1102979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102991 : Nat.Prime 1102991 := by norm_num
theorem hc11102991 : (K28Cubic.c1 : ZMod 1102991) ≠ 0 := by decide
theorem hpExp1102991 : ¬ 1102991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1102999 : Nat.Prime 1102999 := by norm_num
theorem hc11102999 : (K28Cubic.c1 : ZMod 1102999) ≠ 0 := by decide
theorem hpExp1102999 : ¬ 1102999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1102999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103009 : Nat.Prime 1103009 := by norm_num
theorem hc11103009 : (K28Cubic.c1 : ZMod 1103009) ≠ 0 := by decide
theorem hpExp1103009 : ¬ 1103009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103029 : Nat.Prime 1103029 := by norm_num
theorem hc11103029 : (K28Cubic.c1 : ZMod 1103029) ≠ 0 := by decide
theorem hpExp1103029 : ¬ 1103029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103059 : Nat.Prime 1103059 := by norm_num
theorem hc11103059 : (K28Cubic.c1 : ZMod 1103059) ≠ 0 := by decide
theorem hpExp1103059 : ¬ 1103059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103087 : Nat.Prime 1103087 := by norm_num
theorem hc11103087 : (K28Cubic.c1 : ZMod 1103087) ≠ 0 := by decide
theorem hpExp1103087 : ¬ 1103087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103101 : Nat.Prime 1103101 := by norm_num
theorem hc11103101 : (K28Cubic.c1 : ZMod 1103101) ≠ 0 := by decide
theorem hpExp1103101 : ¬ 1103101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103107 : Nat.Prime 1103107 := by norm_num
theorem hc11103107 : (K28Cubic.c1 : ZMod 1103107) ≠ 0 := by decide
theorem hpExp1103107 : ¬ 1103107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103119 : Nat.Prime 1103119 := by norm_num
theorem hc11103119 : (K28Cubic.c1 : ZMod 1103119) ≠ 0 := by decide
theorem hpExp1103119 : ¬ 1103119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103143 : Nat.Prime 1103143 := by norm_num
theorem hc11103143 : (K28Cubic.c1 : ZMod 1103143) ≠ 0 := by decide
theorem hpExp1103143 : ¬ 1103143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103183 : Nat.Prime 1103183 := by norm_num
theorem hc11103183 : (K28Cubic.c1 : ZMod 1103183) ≠ 0 := by decide
theorem hpExp1103183 : ¬ 1103183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103203 : Nat.Prime 1103203 := by norm_num
theorem hc11103203 : (K28Cubic.c1 : ZMod 1103203) ≠ 0 := by decide
theorem hpExp1103203 : ¬ 1103203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103213 : Nat.Prime 1103213 := by norm_num
theorem hc11103213 : (K28Cubic.c1 : ZMod 1103213) ≠ 0 := by decide
theorem hpExp1103213 : ¬ 1103213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103237 : Nat.Prime 1103237 := by norm_num
theorem hc11103237 : (K28Cubic.c1 : ZMod 1103237) ≠ 0 := by decide
theorem hpExp1103237 : ¬ 1103237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103257 : Nat.Prime 1103257 := by norm_num
theorem hc11103257 : (K28Cubic.c1 : ZMod 1103257) ≠ 0 := by decide
theorem hpExp1103257 : ¬ 1103257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103279 : Nat.Prime 1103279 := by norm_num
theorem hc11103279 : (K28Cubic.c1 : ZMod 1103279) ≠ 0 := by decide
theorem hpExp1103279 : ¬ 1103279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103309 : Nat.Prime 1103309 := by norm_num
theorem hc11103309 : (K28Cubic.c1 : ZMod 1103309) ≠ 0 := by decide
theorem hpExp1103309 : ¬ 1103309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103339 : Nat.Prime 1103339 := by norm_num
theorem hc11103339 : (K28Cubic.c1 : ZMod 1103339) ≠ 0 := by decide
theorem hpExp1103339 : ¬ 1103339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103341 : Nat.Prime 1103341 := by norm_num
theorem hc11103341 : (K28Cubic.c1 : ZMod 1103341) ≠ 0 := by decide
theorem hpExp1103341 : ¬ 1103341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103353 : Nat.Prime 1103353 := by norm_num
theorem hc11103353 : (K28Cubic.c1 : ZMod 1103353) ≠ 0 := by decide
theorem hpExp1103353 : ¬ 1103353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103371 : Nat.Prime 1103371 := by norm_num
theorem hc11103371 : (K28Cubic.c1 : ZMod 1103371) ≠ 0 := by decide
theorem hpExp1103371 : ¬ 1103371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103437 : Nat.Prime 1103437 := by norm_num
theorem hc11103437 : (K28Cubic.c1 : ZMod 1103437) ≠ 0 := by decide
theorem hpExp1103437 : ¬ 1103437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103449 : Nat.Prime 1103449 := by norm_num
theorem hc11103449 : (K28Cubic.c1 : ZMod 1103449) ≠ 0 := by decide
theorem hpExp1103449 : ¬ 1103449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103497 : Nat.Prime 1103497 := by norm_num
theorem hc11103497 : (K28Cubic.c1 : ZMod 1103497) ≠ 0 := by decide
theorem hpExp1103497 : ¬ 1103497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103519 : Nat.Prime 1103519 := by norm_num
theorem hc11103519 : (K28Cubic.c1 : ZMod 1103519) ≠ 0 := by decide
theorem hpExp1103519 : ¬ 1103519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103549 : Nat.Prime 1103549 := by norm_num
theorem hc11103549 : (K28Cubic.c1 : ZMod 1103549) ≠ 0 := by decide
theorem hpExp1103549 : ¬ 1103549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103579 : Nat.Prime 1103579 := by norm_num
theorem hc11103579 : (K28Cubic.c1 : ZMod 1103579) ≠ 0 := by decide
theorem hpExp1103579 : ¬ 1103579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103603 : Nat.Prime 1103603 := by norm_num
theorem hc11103603 : (K28Cubic.c1 : ZMod 1103603) ≠ 0 := by decide
theorem hpExp1103603 : ¬ 1103603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103621 : Nat.Prime 1103621 := by norm_num
theorem hc11103621 : (K28Cubic.c1 : ZMod 1103621) ≠ 0 := by decide
theorem hpExp1103621 : ¬ 1103621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103633 : Nat.Prime 1103633 := by norm_num
theorem hc11103633 : (K28Cubic.c1 : ZMod 1103633) ≠ 0 := by decide
theorem hpExp1103633 : ¬ 1103633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103639 : Nat.Prime 1103639 := by norm_num
theorem hc11103639 : (K28Cubic.c1 : ZMod 1103639) ≠ 0 := by decide
theorem hpExp1103639 : ¬ 1103639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103699 : Nat.Prime 1103699 := by norm_num
theorem hc11103699 : (K28Cubic.c1 : ZMod 1103699) ≠ 0 := by decide
theorem hpExp1103699 : ¬ 1103699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103737 : Nat.Prime 1103737 := by norm_num
theorem hc11103737 : (K28Cubic.c1 : ZMod 1103737) ≠ 0 := by decide
theorem hpExp1103737 : ¬ 1103737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103749 : Nat.Prime 1103749 := by norm_num
theorem hc11103749 : (K28Cubic.c1 : ZMod 1103749) ≠ 0 := by decide
theorem hpExp1103749 : ¬ 1103749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103779 : Nat.Prime 1103779 := by norm_num
theorem hc11103779 : (K28Cubic.c1 : ZMod 1103779) ≠ 0 := by decide
theorem hpExp1103779 : ¬ 1103779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103797 : Nat.Prime 1103797 := by norm_num
theorem hc11103797 : (K28Cubic.c1 : ZMod 1103797) ≠ 0 := by decide
theorem hpExp1103797 : ¬ 1103797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103803 : Nat.Prime 1103803 := by norm_num
theorem hc11103803 : (K28Cubic.c1 : ZMod 1103803) ≠ 0 := by decide
theorem hpExp1103803 : ¬ 1103803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103857 : Nat.Prime 1103857 := by norm_num
theorem hc11103857 : (K28Cubic.c1 : ZMod 1103857) ≠ 0 := by decide
theorem hpExp1103857 : ¬ 1103857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103863 : Nat.Prime 1103863 := by norm_num
theorem hc11103863 : (K28Cubic.c1 : ZMod 1103863) ≠ 0 := by decide
theorem hpExp1103863 : ¬ 1103863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103873 : Nat.Prime 1103873 := by norm_num
theorem hc11103873 : (K28Cubic.c1 : ZMod 1103873) ≠ 0 := by decide
theorem hpExp1103873 : ¬ 1103873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103903 : Nat.Prime 1103903 := by norm_num
theorem hc11103903 : (K28Cubic.c1 : ZMod 1103903) ≠ 0 := by decide
theorem hpExp1103903 : ¬ 1103903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103911 : Nat.Prime 1103911 := by norm_num
theorem hc11103911 : (K28Cubic.c1 : ZMod 1103911) ≠ 0 := by decide
theorem hpExp1103911 : ¬ 1103911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103923 : Nat.Prime 1103923 := by norm_num
theorem hc11103923 : (K28Cubic.c1 : ZMod 1103923) ≠ 0 := by decide
theorem hpExp1103923 : ¬ 1103923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103933 : Nat.Prime 1103933 := by norm_num
theorem hc11103933 : (K28Cubic.c1 : ZMod 1103933) ≠ 0 := by decide
theorem hpExp1103933 : ¬ 1103933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1103981 : Nat.Prime 1103981 := by norm_num
theorem hc11103981 : (K28Cubic.c1 : ZMod 1103981) ≠ 0 := by decide
theorem hpExp1103981 : ¬ 1103981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104079 : Nat.Prime 1104079 := by norm_num
theorem hc11104079 : (K28Cubic.c1 : ZMod 1104079) ≠ 0 := by decide
theorem hpExp1104079 : ¬ 1104079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104097 : Nat.Prime 1104097 := by norm_num
theorem hc11104097 : (K28Cubic.c1 : ZMod 1104097) ≠ 0 := by decide
theorem hpExp1104097 : ¬ 1104097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104107 : Nat.Prime 1104107 := by norm_num
theorem hc11104107 : (K28Cubic.c1 : ZMod 1104107) ≠ 0 := by decide
theorem hpExp1104107 : ¬ 1104107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104113 : Nat.Prime 1104113 := by norm_num
theorem hc11104113 : (K28Cubic.c1 : ZMod 1104113) ≠ 0 := by decide
theorem hpExp1104113 : ¬ 1104113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104119 : Nat.Prime 1104119 := by norm_num
theorem hc11104119 : (K28Cubic.c1 : ZMod 1104119) ≠ 0 := by decide
theorem hpExp1104119 : ¬ 1104119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104139 : Nat.Prime 1104139 := by norm_num
theorem hc11104139 : (K28Cubic.c1 : ZMod 1104139) ≠ 0 := by decide
theorem hpExp1104139 : ¬ 1104139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104157 : Nat.Prime 1104157 := by norm_num
theorem hc11104157 : (K28Cubic.c1 : ZMod 1104157) ≠ 0 := by decide
theorem hpExp1104157 : ¬ 1104157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104179 : Nat.Prime 1104179 := by norm_num
theorem hc11104179 : (K28Cubic.c1 : ZMod 1104179) ≠ 0 := by decide
theorem hpExp1104179 : ¬ 1104179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104217 : Nat.Prime 1104217 := by norm_num
theorem hc11104217 : (K28Cubic.c1 : ZMod 1104217) ≠ 0 := by decide
theorem hpExp1104217 : ¬ 1104217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104241 : Nat.Prime 1104241 := by norm_num
theorem hc11104241 : (K28Cubic.c1 : ZMod 1104241) ≠ 0 := by decide
theorem hpExp1104241 : ¬ 1104241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104293 : Nat.Prime 1104293 := by norm_num
theorem hc11104293 : (K28Cubic.c1 : ZMod 1104293) ≠ 0 := by decide
theorem hpExp1104293 : ¬ 1104293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104307 : Nat.Prime 1104307 := by norm_num
theorem hc11104307 : (K28Cubic.c1 : ZMod 1104307) ≠ 0 := by decide
theorem hpExp1104307 : ¬ 1104307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104319 : Nat.Prime 1104319 := by norm_num
theorem hc11104319 : (K28Cubic.c1 : ZMod 1104319) ≠ 0 := by decide
theorem hpExp1104319 : ¬ 1104319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104343 : Nat.Prime 1104343 := by norm_num
theorem hc11104343 : (K28Cubic.c1 : ZMod 1104343) ≠ 0 := by decide
theorem hpExp1104343 : ¬ 1104343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104353 : Nat.Prime 1104353 := by norm_num
theorem hc11104353 : (K28Cubic.c1 : ZMod 1104353) ≠ 0 := by decide
theorem hpExp1104353 : ¬ 1104353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104373 : Nat.Prime 1104373 := by norm_num
theorem hc11104373 : (K28Cubic.c1 : ZMod 1104373) ≠ 0 := by decide
theorem hpExp1104373 : ¬ 1104373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104377 : Nat.Prime 1104377 := by norm_num
theorem hc11104377 : (K28Cubic.c1 : ZMod 1104377) ≠ 0 := by decide
theorem hpExp1104377 : ¬ 1104377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104403 : Nat.Prime 1104403 := by norm_num
theorem hc11104403 : (K28Cubic.c1 : ZMod 1104403) ≠ 0 := by decide
theorem hpExp1104403 : ¬ 1104403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104427 : Nat.Prime 1104427 := by norm_num
theorem hc11104427 : (K28Cubic.c1 : ZMod 1104427) ≠ 0 := by decide
theorem hpExp1104427 : ¬ 1104427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104431 : Nat.Prime 1104431 := by norm_num
theorem hc11104431 : (K28Cubic.c1 : ZMod 1104431) ≠ 0 := by decide
theorem hpExp1104431 : ¬ 1104431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104479 : Nat.Prime 1104479 := by norm_num
theorem hc11104479 : (K28Cubic.c1 : ZMod 1104479) ≠ 0 := by decide
theorem hpExp1104479 : ¬ 1104479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104491 : Nat.Prime 1104491 := by norm_num
theorem hc11104491 : (K28Cubic.c1 : ZMod 1104491) ≠ 0 := by decide
theorem hpExp1104491 : ¬ 1104491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104511 : Nat.Prime 1104511 := by norm_num
theorem hc11104511 : (K28Cubic.c1 : ZMod 1104511) ≠ 0 := by decide
theorem hpExp1104511 : ¬ 1104511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104533 : Nat.Prime 1104533 := by norm_num
theorem hc11104533 : (K28Cubic.c1 : ZMod 1104533) ≠ 0 := by decide
theorem hpExp1104533 : ¬ 1104533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104559 : Nat.Prime 1104559 := by norm_num
theorem hc11104559 : (K28Cubic.c1 : ZMod 1104559) ≠ 0 := by decide
theorem hpExp1104559 : ¬ 1104559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104599 : Nat.Prime 1104599 := by norm_num
theorem hc11104599 : (K28Cubic.c1 : ZMod 1104599) ≠ 0 := by decide
theorem hpExp1104599 : ¬ 1104599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104613 : Nat.Prime 1104613 := by norm_num
theorem hc11104613 : (K28Cubic.c1 : ZMod 1104613) ≠ 0 := by decide
theorem hpExp1104613 : ¬ 1104613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104619 : Nat.Prime 1104619 := by norm_num
theorem hc11104619 : (K28Cubic.c1 : ZMod 1104619) ≠ 0 := by decide
theorem hpExp1104619 : ¬ 1104619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104659 : Nat.Prime 1104659 := by norm_num
theorem hc11104659 : (K28Cubic.c1 : ZMod 1104659) ≠ 0 := by decide
theorem hpExp1104659 : ¬ 1104659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104661 : Nat.Prime 1104661 := by norm_num
theorem hc11104661 : (K28Cubic.c1 : ZMod 1104661) ≠ 0 := by decide
theorem hpExp1104661 : ¬ 1104661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104703 : Nat.Prime 1104703 := by norm_num
theorem hc11104703 : (K28Cubic.c1 : ZMod 1104703) ≠ 0 := by decide
theorem hpExp1104703 : ¬ 1104703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104707 : Nat.Prime 1104707 := by norm_num
theorem hc11104707 : (K28Cubic.c1 : ZMod 1104707) ≠ 0 := by decide
theorem hpExp1104707 : ¬ 1104707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104739 : Nat.Prime 1104739 := by norm_num
theorem hc11104739 : (K28Cubic.c1 : ZMod 1104739) ≠ 0 := by decide
theorem hpExp1104739 : ¬ 1104739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104743 : Nat.Prime 1104743 := by norm_num
theorem hc11104743 : (K28Cubic.c1 : ZMod 1104743) ≠ 0 := by decide
theorem hpExp1104743 : ¬ 1104743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104751 : Nat.Prime 1104751 := by norm_num
theorem hc11104751 : (K28Cubic.c1 : ZMod 1104751) ≠ 0 := by decide
theorem hpExp1104751 : ¬ 1104751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104767 : Nat.Prime 1104767 := by norm_num
theorem hc11104767 : (K28Cubic.c1 : ZMod 1104767) ≠ 0 := by decide
theorem hpExp1104767 : ¬ 1104767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104769 : Nat.Prime 1104769 := by norm_num
theorem hc11104769 : (K28Cubic.c1 : ZMod 1104769) ≠ 0 := by decide
theorem hpExp1104769 : ¬ 1104769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104787 : Nat.Prime 1104787 := by norm_num
theorem hc11104787 : (K28Cubic.c1 : ZMod 1104787) ≠ 0 := by decide
theorem hpExp1104787 : ¬ 1104787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104797 : Nat.Prime 1104797 := by norm_num
theorem hc11104797 : (K28Cubic.c1 : ZMod 1104797) ≠ 0 := by decide
theorem hpExp1104797 : ¬ 1104797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104823 : Nat.Prime 1104823 := by norm_num
theorem hc11104823 : (K28Cubic.c1 : ZMod 1104823) ≠ 0 := by decide
theorem hpExp1104823 : ¬ 1104823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104833 : Nat.Prime 1104833 := by norm_num
theorem hc11104833 : (K28Cubic.c1 : ZMod 1104833) ≠ 0 := by decide
theorem hpExp1104833 : ¬ 1104833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104877 : Nat.Prime 1104877 := by norm_num
theorem hc11104877 : (K28Cubic.c1 : ZMod 1104877) ≠ 0 := by decide
theorem hpExp1104877 : ¬ 1104877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104889 : Nat.Prime 1104889 := by norm_num
theorem hc11104889 : (K28Cubic.c1 : ZMod 1104889) ≠ 0 := by decide
theorem hpExp1104889 : ¬ 1104889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104899 : Nat.Prime 1104899 := by norm_num
theorem hc11104899 : (K28Cubic.c1 : ZMod 1104899) ≠ 0 := by decide
theorem hpExp1104899 : ¬ 1104899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104919 : Nat.Prime 1104919 := by norm_num
theorem hc11104919 : (K28Cubic.c1 : ZMod 1104919) ≠ 0 := by decide
theorem hpExp1104919 : ¬ 1104919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104937 : Nat.Prime 1104937 := by norm_num
theorem hc11104937 : (K28Cubic.c1 : ZMod 1104937) ≠ 0 := by decide
theorem hpExp1104937 : ¬ 1104937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104941 : Nat.Prime 1104941 := by norm_num
theorem hc11104941 : (K28Cubic.c1 : ZMod 1104941) ≠ 0 := by decide
theorem hpExp1104941 : ¬ 1104941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104947 : Nat.Prime 1104947 := by norm_num
theorem hc11104947 : (K28Cubic.c1 : ZMod 1104947) ≠ 0 := by decide
theorem hpExp1104947 : ¬ 1104947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1104959 : Nat.Prime 1104959 := by norm_num
theorem hc11104959 : (K28Cubic.c1 : ZMod 1104959) ≠ 0 := by decide
theorem hpExp1104959 : ¬ 1104959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1104959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105019 : Nat.Prime 1105019 := by norm_num
theorem hc11105019 : (K28Cubic.c1 : ZMod 1105019) ≠ 0 := by decide
theorem hpExp1105019 : ¬ 1105019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105033 : Nat.Prime 1105033 := by norm_num
theorem hc11105033 : (K28Cubic.c1 : ZMod 1105033) ≠ 0 := by decide
theorem hpExp1105033 : ¬ 1105033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105061 : Nat.Prime 1105061 := by norm_num
theorem hc11105061 : (K28Cubic.c1 : ZMod 1105061) ≠ 0 := by decide
theorem hpExp1105061 : ¬ 1105061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105067 : Nat.Prime 1105067 := by norm_num
theorem hc11105067 : (K28Cubic.c1 : ZMod 1105067) ≠ 0 := by decide
theorem hpExp1105067 : ¬ 1105067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1105109 : Nat.Prime 1105109 := by norm_num
theorem hc11105109 : (K28Cubic.c1 : ZMod 1105109) ≠ 0 := by decide
theorem hpExp1105109 : ¬ 1105109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1105109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block85760

/-- Raw-root certificates 85760 through 86015; original columns are stored explicitly. -/
def cert85760 : Fin 256 → RootCert := ![
  { original := ⟨85777, by norm_num⟩, p := 1101229, hp := Block85760.hp1101229, r := 948198, t := 582715, hrt := by decide, hc1 := Block85760.hc11101229, hpExp := Block85760.hpExp1101229, ht := by decide },
  { original := ⟨85778, by norm_num⟩, p := 1101253, hp := Block85760.hp1101253, r := 205463, t := 294547, hrt := by decide, hc1 := Block85760.hc11101253, hpExp := Block85760.hpExp1101253, ht := by decide },
  { original := ⟨85779, by norm_num⟩, p := 1101253, hp := Block85760.hp1101253, r := 565311, t := 529050, hrt := by decide, hc1 := Block85760.hc11101253, hpExp := Block85760.hpExp1101253, ht := by decide },
  { original := ⟨85780, by norm_num⟩, p := 1101253, hp := Block85760.hp1101253, r := 660529, t := 277656, hrt := by decide, hc1 := Block85760.hc11101253, hpExp := Block85760.hpExp1101253, ht := by decide },
  { original := ⟨85781, by norm_num⟩, p := 1101283, hp := Block85760.hp1101283, r := 185889, t := 533904, hrt := by decide, hc1 := Block85760.hc11101283, hpExp := Block85760.hpExp1101283, ht := by decide },
  { original := ⟨85782, by norm_num⟩, p := 1101283, hp := Block85760.hp1101283, r := 542276, t := 793952, hrt := by decide, hc1 := Block85760.hc11101283, hpExp := Block85760.hpExp1101283, ht := by decide },
  { original := ⟨85783, by norm_num⟩, p := 1101283, hp := Block85760.hp1101283, r := 984267, t := 874710, hrt := by decide, hc1 := Block85760.hc11101283, hpExp := Block85760.hpExp1101283, ht := by decide },
  { original := ⟨85784, by norm_num⟩, p := 1101299, hp := Block85760.hp1101299, r := 150359, t := 507515, hrt := by decide, hc1 := Block85760.hc11101299, hpExp := Block85760.hpExp1101299, ht := by decide },
  { original := ⟨85785, by norm_num⟩, p := 1101319, hp := Block85760.hp1101319, r := 84623, t := 236209, hrt := by decide, hc1 := Block85760.hc11101319, hpExp := Block85760.hpExp1101319, ht := by decide },
  { original := ⟨85786, by norm_num⟩, p := 1101319, hp := Block85760.hp1101319, r := 233457, t := 538812, hrt := by decide, hc1 := Block85760.hc11101319, hpExp := Block85760.hpExp1101319, ht := by decide },
  { original := ⟨85787, by norm_num⟩, p := 1101319, hp := Block85760.hp1101319, r := 765002, t := 326298, hrt := by decide, hc1 := Block85760.hc11101319, hpExp := Block85760.hpExp1101319, ht := by decide },
  { original := ⟨85788, by norm_num⟩, p := 1101341, hp := Block85760.hp1101341, r := 1063914, t := 1087640, hrt := by decide, hc1 := Block85760.hc11101341, hpExp := Block85760.hpExp1101341, ht := by decide },
  { original := ⟨85789, by norm_num⟩, p := 1101371, hp := Block85760.hp1101371, r := 717948, t := 310573, hrt := by decide, hc1 := Block85760.hc11101371, hpExp := Block85760.hpExp1101371, ht := by decide },
  { original := ⟨85790, by norm_num⟩, p := 1101377, hp := Block85760.hp1101377, r := 222709, t := 577334, hrt := by decide, hc1 := Block85760.hc11101377, hpExp := Block85760.hpExp1101377, ht := by decide },
  { original := ⟨85791, by norm_num⟩, p := 1101389, hp := Block85760.hp1101389, r := 230889, t := 374453, hrt := by decide, hc1 := Block85760.hc11101389, hpExp := Block85760.hpExp1101389, ht := by decide },
  { original := ⟨85792, by norm_num⟩, p := 1101403, hp := Block85760.hp1101403, r := 526365, t := 939758, hrt := by decide, hc1 := Block85760.hc11101403, hpExp := Block85760.hpExp1101403, ht := by decide },
  { original := ⟨85793, by norm_num⟩, p := 1101407, hp := Block85760.hp1101407, r := 356153, t := 1033216, hrt := by decide, hc1 := Block85760.hc11101407, hpExp := Block85760.hpExp1101407, ht := by decide },
  { original := ⟨85794, by norm_num⟩, p := 1101421, hp := Block85760.hp1101421, r := 944000, t := 315037, hrt := by decide, hc1 := Block85760.hc11101421, hpExp := Block85760.hpExp1101421, ht := by decide },
  { original := ⟨85795, by norm_num⟩, p := 1101431, hp := Block85760.hp1101431, r := 238662, t := 95531, hrt := by decide, hc1 := Block85760.hc11101431, hpExp := Block85760.hpExp1101431, ht := by decide },
  { original := ⟨85796, by norm_num⟩, p := 1101439, hp := Block85760.hp1101439, r := 452406, t := 575700, hrt := by decide, hc1 := Block85760.hc11101439, hpExp := Block85760.hpExp1101439, ht := by decide },
  { original := ⟨85797, by norm_num⟩, p := 1101467, hp := Block85760.hp1101467, r := 219230, t := 1089221, hrt := by decide, hc1 := Block85760.hc11101467, hpExp := Block85760.hpExp1101467, ht := by decide },
  { original := ⟨85798, by norm_num⟩, p := 1101473, hp := Block85760.hp1101473, r := 607651, t := 361304, hrt := by decide, hc1 := Block85760.hc11101473, hpExp := Block85760.hpExp1101473, ht := by decide },
  { original := ⟨85799, by norm_num⟩, p := 1101473, hp := Block85760.hp1101473, r := 768259, t := 282698, hrt := by decide, hc1 := Block85760.hc11101473, hpExp := Block85760.hpExp1101473, ht := by decide },
  { original := ⟨85800, by norm_num⟩, p := 1101473, hp := Block85760.hp1101473, r := 858528, t := 457471, hrt := by decide, hc1 := Block85760.hc11101473, hpExp := Block85760.hpExp1101473, ht := by decide },
  { original := ⟨85801, by norm_num⟩, p := 1101511, hp := Block85760.hp1101511, r := 997057, t := 483213, hrt := by decide, hc1 := Block85760.hc11101511, hpExp := Block85760.hpExp1101511, ht := by decide },
  { original := ⟨85802, by norm_num⟩, p := 1101517, hp := Block85760.hp1101517, r := 309671, t := 846278, hrt := by decide, hc1 := Block85760.hc11101517, hpExp := Block85760.hpExp1101517, ht := by decide },
  { original := ⟨85803, by norm_num⟩, p := 1101533, hp := Block85760.hp1101533, r := 56093, t := 792380, hrt := by decide, hc1 := Block85760.hc11101533, hpExp := Block85760.hpExp1101533, ht := by decide },
  { original := ⟨85804, by norm_num⟩, p := 1101533, hp := Block85760.hp1101533, r := 211746, t := 234628, hrt := by decide, hc1 := Block85760.hc11101533, hpExp := Block85760.hpExp1101533, ht := by decide },
  { original := ⟨85805, by norm_num⟩, p := 1101533, hp := Block85760.hp1101533, r := 703889, t := 74525, hrt := by decide, hc1 := Block85760.hc11101533, hpExp := Block85760.hpExp1101533, ht := by decide },
  { original := ⟨85806, by norm_num⟩, p := 1101559, hp := Block85760.hp1101559, r := 1046047, t := 545997, hrt := by decide, hc1 := Block85760.hc11101559, hpExp := Block85760.hpExp1101559, ht := by decide },
  { original := ⟨85807, by norm_num⟩, p := 1101577, hp := Block85760.hp1101577, r := 732384, t := 495763, hrt := by decide, hc1 := Block85760.hc11101577, hpExp := Block85760.hpExp1101577, ht := by decide },
  { original := ⟨85808, by norm_num⟩, p := 1101593, hp := Block85760.hp1101593, r := 610817, t := 714798, hrt := by decide, hc1 := Block85760.hc11101593, hpExp := Block85760.hpExp1101593, ht := by decide },
  { original := ⟨85809, by norm_num⟩, p := 1101613, hp := Block85760.hp1101613, r := 561112, t := 230005, hrt := by decide, hc1 := Block85760.hc11101613, hpExp := Block85760.hpExp1101613, ht := by decide },
  { original := ⟨85810, by norm_num⟩, p := 1101641, hp := Block85760.hp1101641, r := 769718, t := 129793, hrt := by decide, hc1 := Block85760.hc11101641, hpExp := Block85760.hpExp1101641, ht := by decide },
  { original := ⟨85811, by norm_num⟩, p := 1101649, hp := Block85760.hp1101649, r := 381973, t := 59639, hrt := by decide, hc1 := Block85760.hc11101649, hpExp := Block85760.hpExp1101649, ht := by decide },
  { original := ⟨85812, by norm_num⟩, p := 1101671, hp := Block85760.hp1101671, r := 678666, t := 91803, hrt := by decide, hc1 := Block85760.hc11101671, hpExp := Block85760.hpExp1101671, ht := by decide },
  { original := ⟨85813, by norm_num⟩, p := 1101673, hp := Block85760.hp1101673, r := 267138, t := 370780, hrt := by decide, hc1 := Block85760.hc11101673, hpExp := Block85760.hpExp1101673, ht := by decide },
  { original := ⟨85814, by norm_num⟩, p := 1101691, hp := Block85760.hp1101691, r := 1071417, t := 633954, hrt := by decide, hc1 := Block85760.hc11101691, hpExp := Block85760.hpExp1101691, ht := by decide },
  { original := ⟨85815, by norm_num⟩, p := 1101733, hp := Block85760.hp1101733, r := 390211, t := 105646, hrt := by decide, hc1 := Block85760.hc11101733, hpExp := Block85760.hpExp1101733, ht := by decide },
  { original := ⟨85816, by norm_num⟩, p := 1101743, hp := Block85760.hp1101743, r := 237398, t := 376987, hrt := by decide, hc1 := Block85760.hc11101743, hpExp := Block85760.hpExp1101743, ht := by decide },
  { original := ⟨85817, by norm_num⟩, p := 1101761, hp := Block85760.hp1101761, r := 349536, t := 691285, hrt := by decide, hc1 := Block85760.hc11101761, hpExp := Block85760.hpExp1101761, ht := by decide },
  { original := ⟨85818, by norm_num⟩, p := 1101767, hp := Block85760.hp1101767, r := 460832, t := 900930, hrt := by decide, hc1 := Block85760.hc11101767, hpExp := Block85760.hpExp1101767, ht := by decide },
  { original := ⟨85819, by norm_num⟩, p := 1101767, hp := Block85760.hp1101767, r := 568265, t := 133371, hrt := by decide, hc1 := Block85760.hc11101767, hpExp := Block85760.hpExp1101767, ht := by decide },
  { original := ⟨85820, by norm_num⟩, p := 1101767, hp := Block85760.hp1101767, r := 586425, t := 67466, hrt := by decide, hc1 := Block85760.hc11101767, hpExp := Block85760.hpExp1101767, ht := by decide },
  { original := ⟨85821, by norm_num⟩, p := 1101773, hp := Block85760.hp1101773, r := 256937, t := 652401, hrt := by decide, hc1 := Block85760.hc11101773, hpExp := Block85760.hpExp1101773, ht := by decide },
  { original := ⟨85822, by norm_num⟩, p := 1101781, hp := Block85760.hp1101781, r := 61014, t := 87513, hrt := by decide, hc1 := Block85760.hc11101781, hpExp := Block85760.hpExp1101781, ht := by decide },
  { original := ⟨85823, by norm_num⟩, p := 1101839, hp := Block85760.hp1101839, r := 180614, t := 717189, hrt := by decide, hc1 := Block85760.hc11101839, hpExp := Block85760.hpExp1101839, ht := by decide },
  { original := ⟨85824, by norm_num⟩, p := 1101851, hp := Block85760.hp1101851, r := 209335, t := 140834, hrt := by decide, hc1 := Block85760.hc11101851, hpExp := Block85760.hpExp1101851, ht := by decide },
  { original := ⟨85825, by norm_num⟩, p := 1101871, hp := Block85760.hp1101871, r := 1029956, t := 791880, hrt := by decide, hc1 := Block85760.hc11101871, hpExp := Block85760.hpExp1101871, ht := by decide },
  { original := ⟨85826, by norm_num⟩, p := 1101901, hp := Block85760.hp1101901, r := 850761, t := 575072, hrt := by decide, hc1 := Block85760.hc11101901, hpExp := Block85760.hpExp1101901, ht := by decide },
  { original := ⟨85827, by norm_num⟩, p := 1101917, hp := Block85760.hp1101917, r := 895246, t := 979660, hrt := by decide, hc1 := Block85760.hc11101917, hpExp := Block85760.hpExp1101917, ht := by decide },
  { original := ⟨85828, by norm_num⟩, p := 1101929, hp := Block85760.hp1101929, r := 439938, t := 873974, hrt := by decide, hc1 := Block85760.hc11101929, hpExp := Block85760.hpExp1101929, ht := by decide },
  { original := ⟨85829, by norm_num⟩, p := 1101937, hp := Block85760.hp1101937, r := 495179, t := 1060868, hrt := by decide, hc1 := Block85760.hc11101937, hpExp := Block85760.hpExp1101937, ht := by decide },
  { original := ⟨85830, by norm_num⟩, p := 1101967, hp := Block85760.hp1101967, r := 629148, t := 729730, hrt := by decide, hc1 := Block85760.hc11101967, hpExp := Block85760.hpExp1101967, ht := by decide },
  { original := ⟨85831, by norm_num⟩, p := 1101967, hp := Block85760.hp1101967, r := 950597, t := 215175, hrt := by decide, hc1 := Block85760.hc11101967, hpExp := Block85760.hpExp1101967, ht := by decide },
  { original := ⟨85832, by norm_num⟩, p := 1101967, hp := Block85760.hp1101967, r := 971051, t := 157062, hrt := by decide, hc1 := Block85760.hc11101967, hpExp := Block85760.hpExp1101967, ht := by decide },
  { original := ⟨85833, by norm_num⟩, p := 1102007, hp := Block85760.hp1102007, r := 10974, t := 1054341, hrt := by decide, hc1 := Block85760.hc11102007, hpExp := Block85760.hpExp1102007, ht := by decide },
  { original := ⟨85834, by norm_num⟩, p := 1102007, hp := Block85760.hp1102007, r := 433729, t := 971923, hrt := by decide, hc1 := Block85760.hc11102007, hpExp := Block85760.hpExp1102007, ht := by decide },
  { original := ⟨85835, by norm_num⟩, p := 1102007, hp := Block85760.hp1102007, r := 879996, t := 177750, hrt := by decide, hc1 := Block85760.hc11102007, hpExp := Block85760.hpExp1102007, ht := by decide },
  { original := ⟨85836, by norm_num⟩, p := 1102027, hp := Block85760.hp1102027, r := 376243, t := 1022260, hrt := by decide, hc1 := Block85760.hc11102027, hpExp := Block85760.hpExp1102027, ht := by decide },
  { original := ⟨85837, by norm_num⟩, p := 1102069, hp := Block85760.hp1102069, r := 143209, t := 566739, hrt := by decide, hc1 := Block85760.hc11102069, hpExp := Block85760.hpExp1102069, ht := by decide },
  { original := ⟨85838, by norm_num⟩, p := 1102111, hp := Block85760.hp1102111, r := 280788, t := 577042, hrt := by decide, hc1 := Block85760.hc11102111, hpExp := Block85760.hpExp1102111, ht := by decide },
  { original := ⟨85839, by norm_num⟩, p := 1102111, hp := Block85760.hp1102111, r := 384082, t := 635529, hrt := by decide, hc1 := Block85760.hc11102111, hpExp := Block85760.hpExp1102111, ht := by decide },
  { original := ⟨85840, by norm_num⟩, p := 1102111, hp := Block85760.hp1102111, r := 521134, t := 991651, hrt := by decide, hc1 := Block85760.hc11102111, hpExp := Block85760.hpExp1102111, ht := by decide },
  { original := ⟨85841, by norm_num⟩, p := 1102117, hp := Block85760.hp1102117, r := 546736, t := 785637, hrt := by decide, hc1 := Block85760.hc11102117, hpExp := Block85760.hpExp1102117, ht := by decide },
  { original := ⟨85842, by norm_num⟩, p := 1102147, hp := Block85760.hp1102147, r := 911129, t := 739276, hrt := by decide, hc1 := Block85760.hc11102147, hpExp := Block85760.hpExp1102147, ht := by decide },
  { original := ⟨85843, by norm_num⟩, p := 1102163, hp := Block85760.hp1102163, r := 998003, t := 50350, hrt := by decide, hc1 := Block85760.hc11102163, hpExp := Block85760.hpExp1102163, ht := by decide },
  { original := ⟨85844, by norm_num⟩, p := 1102169, hp := Block85760.hp1102169, r := 352599, t := 143085, hrt := by decide, hc1 := Block85760.hc11102169, hpExp := Block85760.hpExp1102169, ht := by decide },
  { original := ⟨85845, by norm_num⟩, p := 1102181, hp := Block85760.hp1102181, r := 1012335, t := 734060, hrt := by decide, hc1 := Block85760.hc11102181, hpExp := Block85760.hpExp1102181, ht := by decide },
  { original := ⟨85846, by norm_num⟩, p := 1102201, hp := Block85760.hp1102201, r := 217834, t := 31155, hrt := by decide, hc1 := Block85760.hc11102201, hpExp := Block85760.hpExp1102201, ht := by decide },
  { original := ⟨85847, by norm_num⟩, p := 1102249, hp := Block85760.hp1102249, r := 737823, t := 598450, hrt := by decide, hc1 := Block85760.hc11102249, hpExp := Block85760.hpExp1102249, ht := by decide },
  { original := ⟨85848, by norm_num⟩, p := 1102253, hp := Block85760.hp1102253, r := 888735, t := 880903, hrt := by decide, hc1 := Block85760.hc11102253, hpExp := Block85760.hpExp1102253, ht := by decide },
  { original := ⟨85849, by norm_num⟩, p := 1102259, hp := Block85760.hp1102259, r := 141427, t := 603216, hrt := by decide, hc1 := Block85760.hc11102259, hpExp := Block85760.hpExp1102259, ht := by decide },
  { original := ⟨85850, by norm_num⟩, p := 1102279, hp := Block85760.hp1102279, r := 578792, t := 864442, hrt := by decide, hc1 := Block85760.hc11102279, hpExp := Block85760.hpExp1102279, ht := by decide },
  { original := ⟨85851, by norm_num⟩, p := 1102301, hp := Block85760.hp1102301, r := 559271, t := 493085, hrt := by decide, hc1 := Block85760.hc11102301, hpExp := Block85760.hpExp1102301, ht := by decide },
  { original := ⟨85852, by norm_num⟩, p := 1102307, hp := Block85760.hp1102307, r := 188313, t := 464918, hrt := by decide, hc1 := Block85760.hc11102307, hpExp := Block85760.hpExp1102307, ht := by decide },
  { original := ⟨85853, by norm_num⟩, p := 1102313, hp := Block85760.hp1102313, r := 393622, t := 670528, hrt := by decide, hc1 := Block85760.hc11102313, hpExp := Block85760.hpExp1102313, ht := by decide },
  { original := ⟨85854, by norm_num⟩, p := 1102337, hp := Block85760.hp1102337, r := 239133, t := 635346, hrt := by decide, hc1 := Block85760.hc11102337, hpExp := Block85760.hpExp1102337, ht := by decide },
  { original := ⟨85855, by norm_num⟩, p := 1102397, hp := Block85760.hp1102397, r := 202101, t := 401493, hrt := by decide, hc1 := Block85760.hc11102397, hpExp := Block85760.hpExp1102397, ht := by decide },
  { original := ⟨85856, by norm_num⟩, p := 1102411, hp := Block85760.hp1102411, r := 178031, t := 839513, hrt := by decide, hc1 := Block85760.hc11102411, hpExp := Block85760.hpExp1102411, ht := by decide },
  { original := ⟨85857, by norm_num⟩, p := 1102427, hp := Block85760.hp1102427, r := 1059663, t := 816739, hrt := by decide, hc1 := Block85760.hc11102427, hpExp := Block85760.hpExp1102427, ht := by decide },
  { original := ⟨85858, by norm_num⟩, p := 1102441, hp := Block85760.hp1102441, r := 634218, t := 324303, hrt := by decide, hc1 := Block85760.hc11102441, hpExp := Block85760.hpExp1102441, ht := by decide },
  { original := ⟨85859, by norm_num⟩, p := 1102463, hp := Block85760.hp1102463, r := 474582, t := 188712, hrt := by decide, hc1 := Block85760.hc11102463, hpExp := Block85760.hpExp1102463, ht := by decide },
  { original := ⟨85860, by norm_num⟩, p := 1102463, hp := Block85760.hp1102463, r := 581487, t := 379699, hrt := by decide, hc1 := Block85760.hc11102463, hpExp := Block85760.hpExp1102463, ht := by decide },
  { original := ⟨85861, by norm_num⟩, p := 1102463, hp := Block85760.hp1102463, r := 749878, t := 534052, hrt := by decide, hc1 := Block85760.hc11102463, hpExp := Block85760.hpExp1102463, ht := by decide },
  { original := ⟨85862, by norm_num⟩, p := 1102481, hp := Block85760.hp1102481, r := 986440, t := 410483, hrt := by decide, hc1 := Block85760.hc11102481, hpExp := Block85760.hpExp1102481, ht := by decide },
  { original := ⟨85863, by norm_num⟩, p := 1102483, hp := Block85760.hp1102483, r := 774103, t := 979641, hrt := by decide, hc1 := Block85760.hc11102483, hpExp := Block85760.hpExp1102483, ht := by decide },
  { original := ⟨85864, by norm_num⟩, p := 1102523, hp := Block85760.hp1102523, r := 160014, t := 39847, hrt := by decide, hc1 := Block85760.hc11102523, hpExp := Block85760.hpExp1102523, ht := by decide },
  { original := ⟨85865, by norm_num⟩, p := 1102523, hp := Block85760.hp1102523, r := 705184, t := 1070744, hrt := by decide, hc1 := Block85760.hc11102523, hpExp := Block85760.hpExp1102523, ht := by decide },
  { original := ⟨85866, by norm_num⟩, p := 1102523, hp := Block85760.hp1102523, r := 858119, t := 1094455, hrt := by decide, hc1 := Block85760.hc11102523, hpExp := Block85760.hpExp1102523, ht := by decide },
  { original := ⟨85867, by norm_num⟩, p := 1102547, hp := Block85760.hp1102547, r := 161951, t := 584314, hrt := by decide, hc1 := Block85760.hc11102547, hpExp := Block85760.hpExp1102547, ht := by decide },
  { original := ⟨85868, by norm_num⟩, p := 1102571, hp := Block85760.hp1102571, r := 230778, t := 436968, hrt := by decide, hc1 := Block85760.hc11102571, hpExp := Block85760.hpExp1102571, ht := by decide },
  { original := ⟨85869, by norm_num⟩, p := 1102583, hp := Block85760.hp1102583, r := 595048, t := 895408, hrt := by decide, hc1 := Block85760.hc11102583, hpExp := Block85760.hpExp1102583, ht := by decide },
  { original := ⟨85870, by norm_num⟩, p := 1102663, hp := Block85760.hp1102663, r := 55788, t := 858426, hrt := by decide, hc1 := Block85760.hc11102663, hpExp := Block85760.hpExp1102663, ht := by decide },
  { original := ⟨85871, by norm_num⟩, p := 1102679, hp := Block85760.hp1102679, r := 314025, t := 409460, hrt := by decide, hc1 := Block85760.hc11102679, hpExp := Block85760.hpExp1102679, ht := by decide },
  { original := ⟨85872, by norm_num⟩, p := 1102679, hp := Block85760.hp1102679, r := 425743, t := 822146, hrt := by decide, hc1 := Block85760.hc11102679, hpExp := Block85760.hpExp1102679, ht := by decide },
  { original := ⟨85873, by norm_num⟩, p := 1102679, hp := Block85760.hp1102679, r := 649717, t := 973752, hrt := by decide, hc1 := Block85760.hc11102679, hpExp := Block85760.hpExp1102679, ht := by decide },
  { original := ⟨85874, by norm_num⟩, p := 1102681, hp := Block85760.hp1102681, r := 833141, t := 949633, hrt := by decide, hc1 := Block85760.hc11102681, hpExp := Block85760.hpExp1102681, ht := by decide },
  { original := ⟨85875, by norm_num⟩, p := 1102681, hp := Block85760.hp1102681, r := 936462, t := 544213, hrt := by decide, hc1 := Block85760.hc11102681, hpExp := Block85760.hpExp1102681, ht := by decide },
  { original := ⟨85876, by norm_num⟩, p := 1102681, hp := Block85760.hp1102681, r := 1043044, t := 711516, hrt := by decide, hc1 := Block85760.hc11102681, hpExp := Block85760.hpExp1102681, ht := by decide },
  { original := ⟨85877, by norm_num⟩, p := 1102691, hp := Block85760.hp1102691, r := 48009, t := 735745, hrt := by decide, hc1 := Block85760.hc11102691, hpExp := Block85760.hpExp1102691, ht := by decide },
  { original := ⟨85878, by norm_num⟩, p := 1102709, hp := Block85760.hp1102709, r := 435699, t := 484973, hrt := by decide, hc1 := Block85760.hc11102709, hpExp := Block85760.hpExp1102709, ht := by decide },
  { original := ⟨85879, by norm_num⟩, p := 1102733, hp := Block85760.hp1102733, r := 213689, t := 440697, hrt := by decide, hc1 := Block85760.hc11102733, hpExp := Block85760.hpExp1102733, ht := by decide },
  { original := ⟨85880, by norm_num⟩, p := 1102747, hp := Block85760.hp1102747, r := 707896, t := 225512, hrt := by decide, hc1 := Block85760.hc11102747, hpExp := Block85760.hpExp1102747, ht := by decide },
  { original := ⟨85881, by norm_num⟩, p := 1102757, hp := Block85760.hp1102757, r := 607544, t := 290461, hrt := by decide, hc1 := Block85760.hc11102757, hpExp := Block85760.hpExp1102757, ht := by decide },
  { original := ⟨85882, by norm_num⟩, p := 1102813, hp := Block85760.hp1102813, r := 39852, t := 790351, hrt := by decide, hc1 := Block85760.hc11102813, hpExp := Block85760.hpExp1102813, ht := by decide },
  { original := ⟨85883, by norm_num⟩, p := 1102823, hp := Block85760.hp1102823, r := 809711, t := 128453, hrt := by decide, hc1 := Block85760.hc11102823, hpExp := Block85760.hpExp1102823, ht := by decide },
  { original := ⟨85884, by norm_num⟩, p := 1102847, hp := Block85760.hp1102847, r := 952493, t := 369605, hrt := by decide, hc1 := Block85760.hc11102847, hpExp := Block85760.hpExp1102847, ht := by decide },
  { original := ⟨85885, by norm_num⟩, p := 1102861, hp := Block85760.hp1102861, r := 576409, t := 282307, hrt := by decide, hc1 := Block85760.hc11102861, hpExp := Block85760.hpExp1102861, ht := by decide },
  { original := ⟨85886, by norm_num⟩, p := 1102879, hp := Block85760.hp1102879, r := 406441, t := 989404, hrt := by decide, hc1 := Block85760.hc11102879, hpExp := Block85760.hpExp1102879, ht := by decide },
  { original := ⟨85887, by norm_num⟩, p := 1102883, hp := Block85760.hp1102883, r := 129013, t := 607986, hrt := by decide, hc1 := Block85760.hc11102883, hpExp := Block85760.hpExp1102883, ht := by decide },
  { original := ⟨85888, by norm_num⟩, p := 1102891, hp := Block85760.hp1102891, r := 834340, t := 16398, hrt := by decide, hc1 := Block85760.hc11102891, hpExp := Block85760.hpExp1102891, ht := by decide },
  { original := ⟨85889, by norm_num⟩, p := 1102903, hp := Block85760.hp1102903, r := 927175, t := 836846, hrt := by decide, hc1 := Block85760.hc11102903, hpExp := Block85760.hpExp1102903, ht := by decide },
  { original := ⟨85890, by norm_num⟩, p := 1102951, hp := Block85760.hp1102951, r := 208416, t := 535766, hrt := by decide, hc1 := Block85760.hc11102951, hpExp := Block85760.hpExp1102951, ht := by decide },
  { original := ⟨85891, by norm_num⟩, p := 1102963, hp := Block85760.hp1102963, r := 589442, t := 832858, hrt := by decide, hc1 := Block85760.hc11102963, hpExp := Block85760.hpExp1102963, ht := by decide },
  { original := ⟨85892, by norm_num⟩, p := 1102967, hp := Block85760.hp1102967, r := 640139, t := 56897, hrt := by decide, hc1 := Block85760.hc11102967, hpExp := Block85760.hpExp1102967, ht := by decide },
  { original := ⟨85893, by norm_num⟩, p := 1102979, hp := Block85760.hp1102979, r := 393835, t := 409424, hrt := by decide, hc1 := Block85760.hc11102979, hpExp := Block85760.hpExp1102979, ht := by decide },
  { original := ⟨85894, by norm_num⟩, p := 1102979, hp := Block85760.hp1102979, r := 622236, t := 159233, hrt := by decide, hc1 := Block85760.hc11102979, hpExp := Block85760.hpExp1102979, ht := by decide },
  { original := ⟨85895, by norm_num⟩, p := 1102979, hp := Block85760.hp1102979, r := 906243, t := 534322, hrt := by decide, hc1 := Block85760.hc11102979, hpExp := Block85760.hpExp1102979, ht := by decide },
  { original := ⟨85896, by norm_num⟩, p := 1102991, hp := Block85760.hp1102991, r := 240726, t := 969743, hrt := by decide, hc1 := Block85760.hc11102991, hpExp := Block85760.hpExp1102991, ht := by decide },
  { original := ⟨85897, by norm_num⟩, p := 1102999, hp := Block85760.hp1102999, r := 444195, t := 657400, hrt := by decide, hc1 := Block85760.hc11102999, hpExp := Block85760.hpExp1102999, ht := by decide },
  { original := ⟨85898, by norm_num⟩, p := 1102999, hp := Block85760.hp1102999, r := 523837, t := 529253, hrt := by decide, hc1 := Block85760.hc11102999, hpExp := Block85760.hpExp1102999, ht := by decide },
  { original := ⟨85899, by norm_num⟩, p := 1102999, hp := Block85760.hp1102999, r := 733906, t := 1019345, hrt := by decide, hc1 := Block85760.hc11102999, hpExp := Block85760.hpExp1102999, ht := by decide },
  { original := ⟨85900, by norm_num⟩, p := 1103009, hp := Block85760.hp1103009, r := 256486, t := 965142, hrt := by decide, hc1 := Block85760.hc11103009, hpExp := Block85760.hpExp1103009, ht := by decide },
  { original := ⟨85901, by norm_num⟩, p := 1103029, hp := Block85760.hp1103029, r := 678453, t := 141077, hrt := by decide, hc1 := Block85760.hc11103029, hpExp := Block85760.hpExp1103029, ht := by decide },
  { original := ⟨85902, by norm_num⟩, p := 1103059, hp := Block85760.hp1103059, r := 176554, t := 7899, hrt := by decide, hc1 := Block85760.hc11103059, hpExp := Block85760.hpExp1103059, ht := by decide },
  { original := ⟨85903, by norm_num⟩, p := 1103059, hp := Block85760.hp1103059, r := 464789, t := 543173, hrt := by decide, hc1 := Block85760.hc11103059, hpExp := Block85760.hpExp1103059, ht := by decide },
  { original := ⟨85904, by norm_num⟩, p := 1103059, hp := Block85760.hp1103059, r := 698854, t := 551987, hrt := by decide, hc1 := Block85760.hc11103059, hpExp := Block85760.hpExp1103059, ht := by decide },
  { original := ⟨85905, by norm_num⟩, p := 1103087, hp := Block85760.hp1103087, r := 767706, t := 456756, hrt := by decide, hc1 := Block85760.hc11103087, hpExp := Block85760.hpExp1103087, ht := by decide },
  { original := ⟨85906, by norm_num⟩, p := 1103101, hp := Block85760.hp1103101, r := 154163, t := 703352, hrt := by decide, hc1 := Block85760.hc11103101, hpExp := Block85760.hpExp1103101, ht := by decide },
  { original := ⟨85907, by norm_num⟩, p := 1103107, hp := Block85760.hp1103107, r := 5309, t := 931590, hrt := by decide, hc1 := Block85760.hc11103107, hpExp := Block85760.hpExp1103107, ht := by decide },
  { original := ⟨85908, by norm_num⟩, p := 1103107, hp := Block85760.hp1103107, r := 302467, t := 12929, hrt := by decide, hc1 := Block85760.hc11103107, hpExp := Block85760.hpExp1103107, ht := by decide },
  { original := ⟨85909, by norm_num⟩, p := 1103107, hp := Block85760.hp1103107, r := 1014320, t := 158588, hrt := by decide, hc1 := Block85760.hc11103107, hpExp := Block85760.hpExp1103107, ht := by decide },
  { original := ⟨85910, by norm_num⟩, p := 1103119, hp := Block85760.hp1103119, r := 452391, t := 1041859, hrt := by decide, hc1 := Block85760.hc11103119, hpExp := Block85760.hpExp1103119, ht := by decide },
  { original := ⟨85911, by norm_num⟩, p := 1103143, hp := Block85760.hp1103143, r := 1008, t := 407800, hrt := by decide, hc1 := Block85760.hc11103143, hpExp := Block85760.hpExp1103143, ht := by decide },
  { original := ⟨85912, by norm_num⟩, p := 1103143, hp := Block85760.hp1103143, r := 486674, t := 578973, hrt := by decide, hc1 := Block85760.hc11103143, hpExp := Block85760.hpExp1103143, ht := by decide },
  { original := ⟨85913, by norm_num⟩, p := 1103143, hp := Block85760.hp1103143, r := 773214, t := 116370, hrt := by decide, hc1 := Block85760.hc11103143, hpExp := Block85760.hpExp1103143, ht := by decide },
  { original := ⟨85914, by norm_num⟩, p := 1103183, hp := Block85760.hp1103183, r := 553053, t := 397605, hrt := by decide, hc1 := Block85760.hc11103183, hpExp := Block85760.hpExp1103183, ht := by decide },
  { original := ⟨85915, by norm_num⟩, p := 1103183, hp := Block85760.hp1103183, r := 944914, t := 799041, hrt := by decide, hc1 := Block85760.hc11103183, hpExp := Block85760.hpExp1103183, ht := by decide },
  { original := ⟨85916, by norm_num⟩, p := 1103183, hp := Block85760.hp1103183, r := 946294, t := 1009720, hrt := by decide, hc1 := Block85760.hc11103183, hpExp := Block85760.hpExp1103183, ht := by decide },
  { original := ⟨85917, by norm_num⟩, p := 1103203, hp := Block85760.hp1103203, r := 125215, t := 408184, hrt := by decide, hc1 := Block85760.hc11103203, hpExp := Block85760.hpExp1103203, ht := by decide },
  { original := ⟨85918, by norm_num⟩, p := 1103213, hp := Block85760.hp1103213, r := 50215, t := 680237, hrt := by decide, hc1 := Block85760.hc11103213, hpExp := Block85760.hpExp1103213, ht := by decide },
  { original := ⟨85919, by norm_num⟩, p := 1103237, hp := Block85760.hp1103237, r := 1065944, t := 708881, hrt := by decide, hc1 := Block85760.hc11103237, hpExp := Block85760.hpExp1103237, ht := by decide },
  { original := ⟨85920, by norm_num⟩, p := 1103257, hp := Block85760.hp1103257, r := 234543, t := 965367, hrt := by decide, hc1 := Block85760.hc11103257, hpExp := Block85760.hpExp1103257, ht := by decide },
  { original := ⟨85921, by norm_num⟩, p := 1103257, hp := Block85760.hp1103257, r := 530886, t := 753833, hrt := by decide, hc1 := Block85760.hc11103257, hpExp := Block85760.hpExp1103257, ht := by decide },
  { original := ⟨85922, by norm_num⟩, p := 1103257, hp := Block85760.hp1103257, r := 625370, t := 487314, hrt := by decide, hc1 := Block85760.hc11103257, hpExp := Block85760.hpExp1103257, ht := by decide },
  { original := ⟨85923, by norm_num⟩, p := 1103279, hp := Block85760.hp1103279, r := 314854, t := 700104, hrt := by decide, hc1 := Block85760.hc11103279, hpExp := Block85760.hpExp1103279, ht := by decide },
  { original := ⟨85924, by norm_num⟩, p := 1103279, hp := Block85760.hp1103279, r := 420401, t := 1017545, hrt := by decide, hc1 := Block85760.hc11103279, hpExp := Block85760.hpExp1103279, ht := by decide },
  { original := ⟨85925, by norm_num⟩, p := 1103279, hp := Block85760.hp1103279, r := 514905, t := 488909, hrt := by decide, hc1 := Block85760.hc11103279, hpExp := Block85760.hpExp1103279, ht := by decide },
  { original := ⟨85926, by norm_num⟩, p := 1103309, hp := Block85760.hp1103309, r := 781927, t := 121810, hrt := by decide, hc1 := Block85760.hc11103309, hpExp := Block85760.hpExp1103309, ht := by decide },
  { original := ⟨85927, by norm_num⟩, p := 1103339, hp := Block85760.hp1103339, r := 146272, t := 1082818, hrt := by decide, hc1 := Block85760.hc11103339, hpExp := Block85760.hpExp1103339, ht := by decide },
  { original := ⟨85928, by norm_num⟩, p := 1103339, hp := Block85760.hp1103339, r := 657175, t := 900295, hrt := by decide, hc1 := Block85760.hc11103339, hpExp := Block85760.hpExp1103339, ht := by decide },
  { original := ⟨85929, by norm_num⟩, p := 1103339, hp := Block85760.hp1103339, r := 949139, t := 223565, hrt := by decide, hc1 := Block85760.hc11103339, hpExp := Block85760.hpExp1103339, ht := by decide },
  { original := ⟨85930, by norm_num⟩, p := 1103341, hp := Block85760.hp1103341, r := 327053, t := 230516, hrt := by decide, hc1 := Block85760.hc11103341, hpExp := Block85760.hpExp1103341, ht := by decide },
  { original := ⟨85931, by norm_num⟩, p := 1103353, hp := Block85760.hp1103353, r := 1073921, t := 782704, hrt := by decide, hc1 := Block85760.hc11103353, hpExp := Block85760.hpExp1103353, ht := by decide },
  { original := ⟨85932, by norm_num⟩, p := 1103371, hp := Block85760.hp1103371, r := 985296, t := 159628, hrt := by decide, hc1 := Block85760.hc11103371, hpExp := Block85760.hpExp1103371, ht := by decide },
  { original := ⟨85933, by norm_num⟩, p := 1103437, hp := Block85760.hp1103437, r := 713889, t := 325861, hrt := by decide, hc1 := Block85760.hc11103437, hpExp := Block85760.hpExp1103437, ht := by decide },
  { original := ⟨85934, by norm_num⟩, p := 1103449, hp := Block85760.hp1103449, r := 45262, t := 800430, hrt := by decide, hc1 := Block85760.hc11103449, hpExp := Block85760.hpExp1103449, ht := by decide },
  { original := ⟨85935, by norm_num⟩, p := 1103449, hp := Block85760.hp1103449, r := 1016325, t := 532065, hrt := by decide, hc1 := Block85760.hc11103449, hpExp := Block85760.hpExp1103449, ht := by decide },
  { original := ⟨85936, by norm_num⟩, p := 1103449, hp := Block85760.hp1103449, r := 1067557, t := 874403, hrt := by decide, hc1 := Block85760.hc11103449, hpExp := Block85760.hpExp1103449, ht := by decide },
  { original := ⟨85937, by norm_num⟩, p := 1103497, hp := Block85760.hp1103497, r := 305148, t := 725500, hrt := by decide, hc1 := Block85760.hc11103497, hpExp := Block85760.hpExp1103497, ht := by decide },
  { original := ⟨85938, by norm_num⟩, p := 1103497, hp := Block85760.hp1103497, r := 755239, t := 197532, hrt := by decide, hc1 := Block85760.hc11103497, hpExp := Block85760.hpExp1103497, ht := by decide },
  { original := ⟨85939, by norm_num⟩, p := 1103497, hp := Block85760.hp1103497, r := 981236, t := 180465, hrt := by decide, hc1 := Block85760.hc11103497, hpExp := Block85760.hpExp1103497, ht := by decide },
  { original := ⟨85940, by norm_num⟩, p := 1103519, hp := Block85760.hp1103519, r := 59283, t := 567346, hrt := by decide, hc1 := Block85760.hc11103519, hpExp := Block85760.hpExp1103519, ht := by decide },
  { original := ⟨85941, by norm_num⟩, p := 1103549, hp := Block85760.hp1103549, r := 42895, t := 75996, hrt := by decide, hc1 := Block85760.hc11103549, hpExp := Block85760.hpExp1103549, ht := by decide },
  { original := ⟨85942, by norm_num⟩, p := 1103579, hp := Block85760.hp1103579, r := 235426, t := 678569, hrt := by decide, hc1 := Block85760.hc11103579, hpExp := Block85760.hpExp1103579, ht := by decide },
  { original := ⟨85943, by norm_num⟩, p := 1103603, hp := Block85760.hp1103603, r := 643314, t := 707648, hrt := by decide, hc1 := Block85760.hc11103603, hpExp := Block85760.hpExp1103603, ht := by decide },
  { original := ⟨85944, by norm_num⟩, p := 1103621, hp := Block85760.hp1103621, r := 513560, t := 910470, hrt := by decide, hc1 := Block85760.hc11103621, hpExp := Block85760.hpExp1103621, ht := by decide },
  { original := ⟨85945, by norm_num⟩, p := 1103633, hp := Block85760.hp1103633, r := 163640, t := 362136, hrt := by decide, hc1 := Block85760.hc11103633, hpExp := Block85760.hpExp1103633, ht := by decide },
  { original := ⟨85946, by norm_num⟩, p := 1103639, hp := Block85760.hp1103639, r := 341705, t := 1015287, hrt := by decide, hc1 := Block85760.hc11103639, hpExp := Block85760.hpExp1103639, ht := by decide },
  { original := ⟨85947, by norm_num⟩, p := 1103639, hp := Block85760.hp1103639, r := 985508, t := 1057805, hrt := by decide, hc1 := Block85760.hc11103639, hpExp := Block85760.hpExp1103639, ht := by decide },
  { original := ⟨85948, by norm_num⟩, p := 1103639, hp := Block85760.hp1103639, r := 1069346, t := 134186, hrt := by decide, hc1 := Block85760.hc11103639, hpExp := Block85760.hpExp1103639, ht := by decide },
  { original := ⟨85949, by norm_num⟩, p := 1103699, hp := Block85760.hp1103699, r := 564156, t := 339124, hrt := by decide, hc1 := Block85760.hc11103699, hpExp := Block85760.hpExp1103699, ht := by decide },
  { original := ⟨85950, by norm_num⟩, p := 1103737, hp := Block85760.hp1103737, r := 343270, t := 1041841, hrt := by decide, hc1 := Block85760.hc11103737, hpExp := Block85760.hpExp1103737, ht := by decide },
  { original := ⟨85951, by norm_num⟩, p := 1103749, hp := Block85760.hp1103749, r := 451052, t := 2008, hrt := by decide, hc1 := Block85760.hc11103749, hpExp := Block85760.hpExp1103749, ht := by decide },
  { original := ⟨85952, by norm_num⟩, p := 1103749, hp := Block85760.hp1103749, r := 825483, t := 934894, hrt := by decide, hc1 := Block85760.hc11103749, hpExp := Block85760.hpExp1103749, ht := by decide },
  { original := ⟨85953, by norm_num⟩, p := 1103749, hp := Block85760.hp1103749, r := 1014194, t := 166847, hrt := by decide, hc1 := Block85760.hc11103749, hpExp := Block85760.hpExp1103749, ht := by decide },
  { original := ⟨85954, by norm_num⟩, p := 1103779, hp := Block85760.hp1103779, r := 7230, t := 979871, hrt := by decide, hc1 := Block85760.hc11103779, hpExp := Block85760.hpExp1103779, ht := by decide },
  { original := ⟨85955, by norm_num⟩, p := 1103779, hp := Block85760.hp1103779, r := 396369, t := 942108, hrt := by decide, hc1 := Block85760.hc11103779, hpExp := Block85760.hpExp1103779, ht := by decide },
  { original := ⟨85956, by norm_num⟩, p := 1103779, hp := Block85760.hp1103779, r := 1015334, t := 285579, hrt := by decide, hc1 := Block85760.hc11103779, hpExp := Block85760.hpExp1103779, ht := by decide },
  { original := ⟨85957, by norm_num⟩, p := 1103797, hp := Block85760.hp1103797, r := 347556, t := 567694, hrt := by decide, hc1 := Block85760.hc11103797, hpExp := Block85760.hpExp1103797, ht := by decide },
  { original := ⟨85958, by norm_num⟩, p := 1103803, hp := Block85760.hp1103803, r := 113724, t := 75714, hrt := by decide, hc1 := Block85760.hc11103803, hpExp := Block85760.hpExp1103803, ht := by decide },
  { original := ⟨85959, by norm_num⟩, p := 1103857, hp := Block85760.hp1103857, r := 329093, t := 732441, hrt := by decide, hc1 := Block85760.hc11103857, hpExp := Block85760.hpExp1103857, ht := by decide },
  { original := ⟨85960, by norm_num⟩, p := 1103863, hp := Block85760.hp1103863, r := 809628, t := 981484, hrt := by decide, hc1 := Block85760.hc11103863, hpExp := Block85760.hpExp1103863, ht := by decide },
  { original := ⟨85961, by norm_num⟩, p := 1103873, hp := Block85760.hp1103873, r := 347171, t := 309662, hrt := by decide, hc1 := Block85760.hc11103873, hpExp := Block85760.hpExp1103873, ht := by decide },
  { original := ⟨85962, by norm_num⟩, p := 1103903, hp := Block85760.hp1103903, r := 767428, t := 673334, hrt := by decide, hc1 := Block85760.hc11103903, hpExp := Block85760.hpExp1103903, ht := by decide },
  { original := ⟨85963, by norm_num⟩, p := 1103911, hp := Block85760.hp1103911, r := 7388, t := 926020, hrt := by decide, hc1 := Block85760.hc11103911, hpExp := Block85760.hpExp1103911, ht := by decide },
  { original := ⟨85964, by norm_num⟩, p := 1103911, hp := Block85760.hp1103911, r := 78135, t := 578275, hrt := by decide, hc1 := Block85760.hc11103911, hpExp := Block85760.hpExp1103911, ht := by decide },
  { original := ⟨85965, by norm_num⟩, p := 1103911, hp := Block85760.hp1103911, r := 272975, t := 703527, hrt := by decide, hc1 := Block85760.hc11103911, hpExp := Block85760.hpExp1103911, ht := by decide },
  { original := ⟨85966, by norm_num⟩, p := 1103923, hp := Block85760.hp1103923, r := 68036, t := 1008992, hrt := by decide, hc1 := Block85760.hc11103923, hpExp := Block85760.hpExp1103923, ht := by decide },
  { original := ⟨85967, by norm_num⟩, p := 1103933, hp := Block85760.hp1103933, r := 96139, t := 487261, hrt := by decide, hc1 := Block85760.hc11103933, hpExp := Block85760.hpExp1103933, ht := by decide },
  { original := ⟨85968, by norm_num⟩, p := 1103933, hp := Block85760.hp1103933, r := 999916, t := 541685, hrt := by decide, hc1 := Block85760.hc11103933, hpExp := Block85760.hpExp1103933, ht := by decide },
  { original := ⟨85969, by norm_num⟩, p := 1103933, hp := Block85760.hp1103933, r := 1051393, t := 74987, hrt := by decide, hc1 := Block85760.hc11103933, hpExp := Block85760.hpExp1103933, ht := by decide },
  { original := ⟨85970, by norm_num⟩, p := 1103981, hp := Block85760.hp1103981, r := 983165, t := 988935, hrt := by decide, hc1 := Block85760.hc11103981, hpExp := Block85760.hpExp1103981, ht := by decide },
  { original := ⟨85971, by norm_num⟩, p := 1104079, hp := Block85760.hp1104079, r := 268572, t := 121653, hrt := by decide, hc1 := Block85760.hc11104079, hpExp := Block85760.hpExp1104079, ht := by decide },
  { original := ⟨85972, by norm_num⟩, p := 1104097, hp := Block85760.hp1104097, r := 186216, t := 650570, hrt := by decide, hc1 := Block85760.hc11104097, hpExp := Block85760.hpExp1104097, ht := by decide },
  { original := ⟨85973, by norm_num⟩, p := 1104107, hp := Block85760.hp1104107, r := 2706, t := 555065, hrt := by decide, hc1 := Block85760.hc11104107, hpExp := Block85760.hpExp1104107, ht := by decide },
  { original := ⟨85974, by norm_num⟩, p := 1104113, hp := Block85760.hp1104113, r := 822375, t := 687119, hrt := by decide, hc1 := Block85760.hc11104113, hpExp := Block85760.hpExp1104113, ht := by decide },
  { original := ⟨85975, by norm_num⟩, p := 1104119, hp := Block85760.hp1104119, r := 326359, t := 138554, hrt := by decide, hc1 := Block85760.hc11104119, hpExp := Block85760.hpExp1104119, ht := by decide },
  { original := ⟨85976, by norm_num⟩, p := 1104139, hp := Block85760.hp1104139, r := 889915, t := 1046252, hrt := by decide, hc1 := Block85760.hc11104139, hpExp := Block85760.hpExp1104139, ht := by decide },
  { original := ⟨85977, by norm_num⟩, p := 1104157, hp := Block85760.hp1104157, r := 814370, t := 497472, hrt := by decide, hc1 := Block85760.hc11104157, hpExp := Block85760.hpExp1104157, ht := by decide },
  { original := ⟨85978, by norm_num⟩, p := 1104179, hp := Block85760.hp1104179, r := 237717, t := 333496, hrt := by decide, hc1 := Block85760.hc11104179, hpExp := Block85760.hpExp1104179, ht := by decide },
  { original := ⟨85979, by norm_num⟩, p := 1104217, hp := Block85760.hp1104217, r := 3981, t := 211626, hrt := by decide, hc1 := Block85760.hc11104217, hpExp := Block85760.hpExp1104217, ht := by decide },
  { original := ⟨85980, by norm_num⟩, p := 1104241, hp := Block85760.hp1104241, r := 60354, t := 133466, hrt := by decide, hc1 := Block85760.hc11104241, hpExp := Block85760.hpExp1104241, ht := by decide },
  { original := ⟨85981, by norm_num⟩, p := 1104241, hp := Block85760.hp1104241, r := 401160, t := 1069859, hrt := by decide, hc1 := Block85760.hc11104241, hpExp := Block85760.hpExp1104241, ht := by decide },
  { original := ⟨85982, by norm_num⟩, p := 1104241, hp := Block85760.hp1104241, r := 1073444, t := 1005157, hrt := by decide, hc1 := Block85760.hc11104241, hpExp := Block85760.hpExp1104241, ht := by decide },
  { original := ⟨85983, by norm_num⟩, p := 1104293, hp := Block85760.hp1104293, r := 51322, t := 994774, hrt := by decide, hc1 := Block85760.hc11104293, hpExp := Block85760.hpExp1104293, ht := by decide },
  { original := ⟨85984, by norm_num⟩, p := 1104307, hp := Block85760.hp1104307, r := 422242, t := 662658, hrt := by decide, hc1 := Block85760.hc11104307, hpExp := Block85760.hpExp1104307, ht := by decide },
  { original := ⟨85985, by norm_num⟩, p := 1104319, hp := Block85760.hp1104319, r := 763017, t := 1050355, hrt := by decide, hc1 := Block85760.hc11104319, hpExp := Block85760.hpExp1104319, ht := by decide },
  { original := ⟨85986, by norm_num⟩, p := 1104343, hp := Block85760.hp1104343, r := 517805, t := 532218, hrt := by decide, hc1 := Block85760.hc11104343, hpExp := Block85760.hpExp1104343, ht := by decide },
  { original := ⟨85987, by norm_num⟩, p := 1104353, hp := Block85760.hp1104353, r := 145261, t := 951381, hrt := by decide, hc1 := Block85760.hc11104353, hpExp := Block85760.hpExp1104353, ht := by decide },
  { original := ⟨85988, by norm_num⟩, p := 1104373, hp := Block85760.hp1104373, r := 547877, t := 90713, hrt := by decide, hc1 := Block85760.hc11104373, hpExp := Block85760.hpExp1104373, ht := by decide },
  { original := ⟨85989, by norm_num⟩, p := 1104377, hp := Block85760.hp1104377, r := 463308, t := 224787, hrt := by decide, hc1 := Block85760.hc11104377, hpExp := Block85760.hpExp1104377, ht := by decide },
  { original := ⟨85990, by norm_num⟩, p := 1104403, hp := Block85760.hp1104403, r := 918601, t := 878903, hrt := by decide, hc1 := Block85760.hc11104403, hpExp := Block85760.hpExp1104403, ht := by decide },
  { original := ⟨85991, by norm_num⟩, p := 1104427, hp := Block85760.hp1104427, r := 162136, t := 442053, hrt := by decide, hc1 := Block85760.hc11104427, hpExp := Block85760.hpExp1104427, ht := by decide },
  { original := ⟨85992, by norm_num⟩, p := 1104431, hp := Block85760.hp1104431, r := 900847, t := 542927, hrt := by decide, hc1 := Block85760.hc11104431, hpExp := Block85760.hpExp1104431, ht := by decide },
  { original := ⟨85993, by norm_num⟩, p := 1104479, hp := Block85760.hp1104479, r := 225399, t := 924002, hrt := by decide, hc1 := Block85760.hc11104479, hpExp := Block85760.hpExp1104479, ht := by decide },
  { original := ⟨85994, by norm_num⟩, p := 1104491, hp := Block85760.hp1104491, r := 101537, t := 807806, hrt := by decide, hc1 := Block85760.hc11104491, hpExp := Block85760.hpExp1104491, ht := by decide },
  { original := ⟨85995, by norm_num⟩, p := 1104511, hp := Block85760.hp1104511, r := 736482, t := 134873, hrt := by decide, hc1 := Block85760.hc11104511, hpExp := Block85760.hpExp1104511, ht := by decide },
  { original := ⟨85996, by norm_num⟩, p := 1104533, hp := Block85760.hp1104533, r := 351533, t := 517434, hrt := by decide, hc1 := Block85760.hc11104533, hpExp := Block85760.hpExp1104533, ht := by decide },
  { original := ⟨85997, by norm_num⟩, p := 1104559, hp := Block85760.hp1104559, r := 456086, t := 930446, hrt := by decide, hc1 := Block85760.hc11104559, hpExp := Block85760.hpExp1104559, ht := by decide },
  { original := ⟨85998, by norm_num⟩, p := 1104599, hp := Block85760.hp1104599, r := 878134, t := 435062, hrt := by decide, hc1 := Block85760.hc11104599, hpExp := Block85760.hpExp1104599, ht := by decide },
  { original := ⟨85999, by norm_num⟩, p := 1104613, hp := Block85760.hp1104613, r := 609701, t := 961306, hrt := by decide, hc1 := Block85760.hc11104613, hpExp := Block85760.hpExp1104613, ht := by decide },
  { original := ⟨86000, by norm_num⟩, p := 1104619, hp := Block85760.hp1104619, r := 200469, t := 684346, hrt := by decide, hc1 := Block85760.hc11104619, hpExp := Block85760.hpExp1104619, ht := by decide },
  { original := ⟨86001, by norm_num⟩, p := 1104619, hp := Block85760.hp1104619, r := 857816, t := 117468, hrt := by decide, hc1 := Block85760.hc11104619, hpExp := Block85760.hpExp1104619, ht := by decide },
  { original := ⟨86002, by norm_num⟩, p := 1104619, hp := Block85760.hp1104619, r := 981363, t := 302805, hrt := by decide, hc1 := Block85760.hc11104619, hpExp := Block85760.hpExp1104619, ht := by decide },
  { original := ⟨86003, by norm_num⟩, p := 1104659, hp := Block85760.hp1104659, r := 293820, t := 1081387, hrt := by decide, hc1 := Block85760.hc11104659, hpExp := Block85760.hpExp1104659, ht := by decide },
  { original := ⟨86004, by norm_num⟩, p := 1104661, hp := Block85760.hp1104661, r := 254736, t := 1042640, hrt := by decide, hc1 := Block85760.hc11104661, hpExp := Block85760.hpExp1104661, ht := by decide },
  { original := ⟨86005, by norm_num⟩, p := 1104703, hp := Block85760.hp1104703, r := 317822, t := 603890, hrt := by decide, hc1 := Block85760.hc11104703, hpExp := Block85760.hpExp1104703, ht := by decide },
  { original := ⟨86006, by norm_num⟩, p := 1104703, hp := Block85760.hp1104703, r := 445953, t := 1046275, hrt := by decide, hc1 := Block85760.hc11104703, hpExp := Block85760.hpExp1104703, ht := by decide },
  { original := ⟨86007, by norm_num⟩, p := 1104703, hp := Block85760.hp1104703, r := 472419, t := 559241, hrt := by decide, hc1 := Block85760.hc11104703, hpExp := Block85760.hpExp1104703, ht := by decide },
  { original := ⟨86008, by norm_num⟩, p := 1104707, hp := Block85760.hp1104707, r := 666086, t := 398431, hrt := by decide, hc1 := Block85760.hc11104707, hpExp := Block85760.hpExp1104707, ht := by decide },
  { original := ⟨86009, by norm_num⟩, p := 1104739, hp := Block85760.hp1104739, r := 1067259, t := 808263, hrt := by decide, hc1 := Block85760.hc11104739, hpExp := Block85760.hpExp1104739, ht := by decide },
  { original := ⟨86010, by norm_num⟩, p := 1104743, hp := Block85760.hp1104743, r := 86561, t := 185944, hrt := by decide, hc1 := Block85760.hc11104743, hpExp := Block85760.hpExp1104743, ht := by decide },
  { original := ⟨86011, by norm_num⟩, p := 1104751, hp := Block85760.hp1104751, r := 443622, t := 622584, hrt := by decide, hc1 := Block85760.hc11104751, hpExp := Block85760.hpExp1104751, ht := by decide },
  { original := ⟨86012, by norm_num⟩, p := 1104767, hp := Block85760.hp1104767, r := 852500, t := 202027, hrt := by decide, hc1 := Block85760.hc11104767, hpExp := Block85760.hpExp1104767, ht := by decide },
  { original := ⟨86013, by norm_num⟩, p := 1104769, hp := Block85760.hp1104769, r := 152075, t := 590944, hrt := by decide, hc1 := Block85760.hc11104769, hpExp := Block85760.hpExp1104769, ht := by decide },
  { original := ⟨86014, by norm_num⟩, p := 1104769, hp := Block85760.hp1104769, r := 508446, t := 1074644, hrt := by decide, hc1 := Block85760.hc11104769, hpExp := Block85760.hpExp1104769, ht := by decide },
  { original := ⟨86015, by norm_num⟩, p := 1104769, hp := Block85760.hp1104769, r := 575498, t := 543950, hrt := by decide, hc1 := Block85760.hc11104769, hpExp := Block85760.hpExp1104769, ht := by decide },
  { original := ⟨86016, by norm_num⟩, p := 1104787, hp := Block85760.hp1104787, r := 397731, t := 755573, hrt := by decide, hc1 := Block85760.hc11104787, hpExp := Block85760.hpExp1104787, ht := by decide },
  { original := ⟨86017, by norm_num⟩, p := 1104797, hp := Block85760.hp1104797, r := 791928, t := 529966, hrt := by decide, hc1 := Block85760.hc11104797, hpExp := Block85760.hpExp1104797, ht := by decide },
  { original := ⟨86018, by norm_num⟩, p := 1104823, hp := Block85760.hp1104823, r := 713731, t := 394848, hrt := by decide, hc1 := Block85760.hc11104823, hpExp := Block85760.hpExp1104823, ht := by decide },
  { original := ⟨86019, by norm_num⟩, p := 1104833, hp := Block85760.hp1104833, r := 737820, t := 810958, hrt := by decide, hc1 := Block85760.hc11104833, hpExp := Block85760.hpExp1104833, ht := by decide },
  { original := ⟨86020, by norm_num⟩, p := 1104877, hp := Block85760.hp1104877, r := 351059, t := 769219, hrt := by decide, hc1 := Block85760.hc11104877, hpExp := Block85760.hpExp1104877, ht := by decide },
  { original := ⟨86021, by norm_num⟩, p := 1104889, hp := Block85760.hp1104889, r := 436158, t := 735139, hrt := by decide, hc1 := Block85760.hc11104889, hpExp := Block85760.hpExp1104889, ht := by decide },
  { original := ⟨86022, by norm_num⟩, p := 1104899, hp := Block85760.hp1104899, r := 806256, t := 237378, hrt := by decide, hc1 := Block85760.hc11104899, hpExp := Block85760.hpExp1104899, ht := by decide },
  { original := ⟨86023, by norm_num⟩, p := 1104919, hp := Block85760.hp1104919, r := 731995, t := 826719, hrt := by decide, hc1 := Block85760.hc11104919, hpExp := Block85760.hpExp1104919, ht := by decide },
  { original := ⟨86024, by norm_num⟩, p := 1104937, hp := Block85760.hp1104937, r := 732028, t := 383089, hrt := by decide, hc1 := Block85760.hc11104937, hpExp := Block85760.hpExp1104937, ht := by decide },
  { original := ⟨86025, by norm_num⟩, p := 1104941, hp := Block85760.hp1104941, r := 1084536, t := 643134, hrt := by decide, hc1 := Block85760.hc11104941, hpExp := Block85760.hpExp1104941, ht := by decide },
  { original := ⟨86026, by norm_num⟩, p := 1104947, hp := Block85760.hp1104947, r := 356799, t := 580479, hrt := by decide, hc1 := Block85760.hc11104947, hpExp := Block85760.hpExp1104947, ht := by decide },
  { original := ⟨86027, by norm_num⟩, p := 1104959, hp := Block85760.hp1104959, r := 217198, t := 210615, hrt := by decide, hc1 := Block85760.hc11104959, hpExp := Block85760.hpExp1104959, ht := by decide },
  { original := ⟨86028, by norm_num⟩, p := 1105019, hp := Block85760.hp1105019, r := 151724, t := 984586, hrt := by decide, hc1 := Block85760.hc11105019, hpExp := Block85760.hpExp1105019, ht := by decide },
  { original := ⟨86029, by norm_num⟩, p := 1105033, hp := Block85760.hp1105033, r := 1012783, t := 543737, hrt := by decide, hc1 := Block85760.hc11105033, hpExp := Block85760.hpExp1105033, ht := by decide },
  { original := ⟨86030, by norm_num⟩, p := 1105061, hp := Block85760.hp1105061, r := 98131, t := 1061771, hrt := by decide, hc1 := Block85760.hc11105061, hpExp := Block85760.hpExp1105061, ht := by decide },
  { original := ⟨86031, by norm_num⟩, p := 1105067, hp := Block85760.hp1105067, r := 229192, t := 352806, hrt := by decide, hc1 := Block85760.hc11105067, hpExp := Block85760.hpExp1105067, ht := by decide },
  { original := ⟨86032, by norm_num⟩, p := 1105109, hp := Block85760.hp1105109, r := 399751, t := 886352, hrt := by decide, hc1 := Block85760.hc11105109, hpExp := Block85760.hpExp1105109, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime85760 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert85760 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert85760_original : CertSeq 85760 cert85760 := by intro i; fin_cases i <;> rfl

theorem cert85760_rawRoot (i : Fin 256) : rawEval (cert85760 i).p (cert85760 i).r = 0 := by
  exact cert_rawRoot (cert85760 i)

@[simp] theorem prime85760_absNorm (i : Fin 256) :
    (prime85760 i).asIdeal.absNorm = (cert85760 i).p := by
  simp [prime85760]

@[simp] theorem prime85760_inertiaDeg (i : Fin 256) :
    (prime85760 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime85760]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert85760_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert85760_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime85760_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime85760_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
