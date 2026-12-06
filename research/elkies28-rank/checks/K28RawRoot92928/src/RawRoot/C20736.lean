import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block20736
theorem hp234131 : Nat.Prime 234131 := by norm_num
theorem hc1234131 : (K28Cubic.c1 : ZMod 234131) ≠ 0 := by decide
theorem hpExp234131 : ¬ 234131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234149 : Nat.Prime 234149 := by norm_num
theorem hc1234149 : (K28Cubic.c1 : ZMod 234149) ≠ 0 := by decide
theorem hpExp234149 : ¬ 234149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234161 : Nat.Prime 234161 := by norm_num
theorem hc1234161 : (K28Cubic.c1 : ZMod 234161) ≠ 0 := by decide
theorem hpExp234161 : ¬ 234161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234187 : Nat.Prime 234187 := by norm_num
theorem hc1234187 : (K28Cubic.c1 : ZMod 234187) ≠ 0 := by decide
theorem hpExp234187 : ¬ 234187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234193 : Nat.Prime 234193 := by norm_num
theorem hc1234193 : (K28Cubic.c1 : ZMod 234193) ≠ 0 := by decide
theorem hpExp234193 : ¬ 234193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234203 : Nat.Prime 234203 := by norm_num
theorem hc1234203 : (K28Cubic.c1 : ZMod 234203) ≠ 0 := by decide
theorem hpExp234203 : ¬ 234203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234217 : Nat.Prime 234217 := by norm_num
theorem hc1234217 : (K28Cubic.c1 : ZMod 234217) ≠ 0 := by decide
theorem hpExp234217 : ¬ 234217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234239 : Nat.Prime 234239 := by norm_num
theorem hc1234239 : (K28Cubic.c1 : ZMod 234239) ≠ 0 := by decide
theorem hpExp234239 : ¬ 234239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234271 : Nat.Prime 234271 := by norm_num
theorem hc1234271 : (K28Cubic.c1 : ZMod 234271) ≠ 0 := by decide
theorem hpExp234271 : ¬ 234271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234287 : Nat.Prime 234287 := by norm_num
theorem hc1234287 : (K28Cubic.c1 : ZMod 234287) ≠ 0 := by decide
theorem hpExp234287 : ¬ 234287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234317 : Nat.Prime 234317 := by norm_num
theorem hc1234317 : (K28Cubic.c1 : ZMod 234317) ≠ 0 := by decide
theorem hpExp234317 : ¬ 234317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234323 : Nat.Prime 234323 := by norm_num
theorem hc1234323 : (K28Cubic.c1 : ZMod 234323) ≠ 0 := by decide
theorem hpExp234323 : ¬ 234323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234331 : Nat.Prime 234331 := by norm_num
theorem hc1234331 : (K28Cubic.c1 : ZMod 234331) ≠ 0 := by decide
theorem hpExp234331 : ¬ 234331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234341 : Nat.Prime 234341 := by norm_num
theorem hc1234341 : (K28Cubic.c1 : ZMod 234341) ≠ 0 := by decide
theorem hpExp234341 : ¬ 234341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234343 : Nat.Prime 234343 := by norm_num
theorem hc1234343 : (K28Cubic.c1 : ZMod 234343) ≠ 0 := by decide
theorem hpExp234343 : ¬ 234343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234361 : Nat.Prime 234361 := by norm_num
theorem hc1234361 : (K28Cubic.c1 : ZMod 234361) ≠ 0 := by decide
theorem hpExp234361 : ¬ 234361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234431 : Nat.Prime 234431 := by norm_num
theorem hc1234431 : (K28Cubic.c1 : ZMod 234431) ≠ 0 := by decide
theorem hpExp234431 : ¬ 234431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234457 : Nat.Prime 234457 := by norm_num
theorem hc1234457 : (K28Cubic.c1 : ZMod 234457) ≠ 0 := by decide
theorem hpExp234457 : ¬ 234457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234461 : Nat.Prime 234461 := by norm_num
theorem hc1234461 : (K28Cubic.c1 : ZMod 234461) ≠ 0 := by decide
theorem hpExp234461 : ¬ 234461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234463 : Nat.Prime 234463 := by norm_num
theorem hc1234463 : (K28Cubic.c1 : ZMod 234463) ≠ 0 := by decide
theorem hpExp234463 : ¬ 234463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234467 : Nat.Prime 234467 := by norm_num
theorem hc1234467 : (K28Cubic.c1 : ZMod 234467) ≠ 0 := by decide
theorem hpExp234467 : ¬ 234467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234473 : Nat.Prime 234473 := by norm_num
theorem hc1234473 : (K28Cubic.c1 : ZMod 234473) ≠ 0 := by decide
theorem hpExp234473 : ¬ 234473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234499 : Nat.Prime 234499 := by norm_num
theorem hc1234499 : (K28Cubic.c1 : ZMod 234499) ≠ 0 := by decide
theorem hpExp234499 : ¬ 234499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234527 : Nat.Prime 234527 := by norm_num
theorem hc1234527 : (K28Cubic.c1 : ZMod 234527) ≠ 0 := by decide
theorem hpExp234527 : ¬ 234527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234529 : Nat.Prime 234529 := by norm_num
theorem hc1234529 : (K28Cubic.c1 : ZMod 234529) ≠ 0 := by decide
theorem hpExp234529 : ¬ 234529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234539 : Nat.Prime 234539 := by norm_num
theorem hc1234539 : (K28Cubic.c1 : ZMod 234539) ≠ 0 := by decide
theorem hpExp234539 : ¬ 234539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234541 : Nat.Prime 234541 := by norm_num
theorem hc1234541 : (K28Cubic.c1 : ZMod 234541) ≠ 0 := by decide
theorem hpExp234541 : ¬ 234541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234571 : Nat.Prime 234571 := by norm_num
theorem hc1234571 : (K28Cubic.c1 : ZMod 234571) ≠ 0 := by decide
theorem hpExp234571 : ¬ 234571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234589 : Nat.Prime 234589 := by norm_num
theorem hc1234589 : (K28Cubic.c1 : ZMod 234589) ≠ 0 := by decide
theorem hpExp234589 : ¬ 234589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234613 : Nat.Prime 234613 := by norm_num
theorem hc1234613 : (K28Cubic.c1 : ZMod 234613) ≠ 0 := by decide
theorem hpExp234613 : ¬ 234613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234629 : Nat.Prime 234629 := by norm_num
theorem hc1234629 : (K28Cubic.c1 : ZMod 234629) ≠ 0 := by decide
theorem hpExp234629 : ¬ 234629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234659 : Nat.Prime 234659 := by norm_num
theorem hc1234659 : (K28Cubic.c1 : ZMod 234659) ≠ 0 := by decide
theorem hpExp234659 : ¬ 234659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234673 : Nat.Prime 234673 := by norm_num
theorem hc1234673 : (K28Cubic.c1 : ZMod 234673) ≠ 0 := by decide
theorem hpExp234673 : ¬ 234673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234683 : Nat.Prime 234683 := by norm_num
theorem hc1234683 : (K28Cubic.c1 : ZMod 234683) ≠ 0 := by decide
theorem hpExp234683 : ¬ 234683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234713 : Nat.Prime 234713 := by norm_num
theorem hc1234713 : (K28Cubic.c1 : ZMod 234713) ≠ 0 := by decide
theorem hpExp234713 : ¬ 234713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234733 : Nat.Prime 234733 := by norm_num
theorem hc1234733 : (K28Cubic.c1 : ZMod 234733) ≠ 0 := by decide
theorem hpExp234733 : ¬ 234733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234743 : Nat.Prime 234743 := by norm_num
theorem hc1234743 : (K28Cubic.c1 : ZMod 234743) ≠ 0 := by decide
theorem hpExp234743 : ¬ 234743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234749 : Nat.Prime 234749 := by norm_num
theorem hc1234749 : (K28Cubic.c1 : ZMod 234749) ≠ 0 := by decide
theorem hpExp234749 : ¬ 234749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234769 : Nat.Prime 234769 := by norm_num
theorem hc1234769 : (K28Cubic.c1 : ZMod 234769) ≠ 0 := by decide
theorem hpExp234769 : ¬ 234769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234781 : Nat.Prime 234781 := by norm_num
theorem hc1234781 : (K28Cubic.c1 : ZMod 234781) ≠ 0 := by decide
theorem hpExp234781 : ¬ 234781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234799 : Nat.Prime 234799 := by norm_num
theorem hc1234799 : (K28Cubic.c1 : ZMod 234799) ≠ 0 := by decide
theorem hpExp234799 : ¬ 234799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234809 : Nat.Prime 234809 := by norm_num
theorem hc1234809 : (K28Cubic.c1 : ZMod 234809) ≠ 0 := by decide
theorem hpExp234809 : ¬ 234809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234833 : Nat.Prime 234833 := by norm_num
theorem hc1234833 : (K28Cubic.c1 : ZMod 234833) ≠ 0 := by decide
theorem hpExp234833 : ¬ 234833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234847 : Nat.Prime 234847 := by norm_num
theorem hc1234847 : (K28Cubic.c1 : ZMod 234847) ≠ 0 := by decide
theorem hpExp234847 : ¬ 234847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234869 : Nat.Prime 234869 := by norm_num
theorem hc1234869 : (K28Cubic.c1 : ZMod 234869) ≠ 0 := by decide
theorem hpExp234869 : ¬ 234869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234893 : Nat.Prime 234893 := by norm_num
theorem hc1234893 : (K28Cubic.c1 : ZMod 234893) ≠ 0 := by decide
theorem hpExp234893 : ¬ 234893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234917 : Nat.Prime 234917 := by norm_num
theorem hc1234917 : (K28Cubic.c1 : ZMod 234917) ≠ 0 := by decide
theorem hpExp234917 : ¬ 234917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234931 : Nat.Prime 234931 := by norm_num
theorem hc1234931 : (K28Cubic.c1 : ZMod 234931) ≠ 0 := by decide
theorem hpExp234931 : ¬ 234931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234947 : Nat.Prime 234947 := by norm_num
theorem hc1234947 : (K28Cubic.c1 : ZMod 234947) ≠ 0 := by decide
theorem hpExp234947 : ¬ 234947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234959 : Nat.Prime 234959 := by norm_num
theorem hc1234959 : (K28Cubic.c1 : ZMod 234959) ≠ 0 := by decide
theorem hpExp234959 : ¬ 234959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234977 : Nat.Prime 234977 := by norm_num
theorem hc1234977 : (K28Cubic.c1 : ZMod 234977) ≠ 0 := by decide
theorem hpExp234977 : ¬ 234977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp234989 : Nat.Prime 234989 := by norm_num
theorem hc1234989 : (K28Cubic.c1 : ZMod 234989) ≠ 0 := by decide
theorem hpExp234989 : ¬ 234989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 234989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235003 : Nat.Prime 235003 := by norm_num
theorem hc1235003 : (K28Cubic.c1 : ZMod 235003) ≠ 0 := by decide
theorem hpExp235003 : ¬ 235003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235007 : Nat.Prime 235007 := by norm_num
theorem hc1235007 : (K28Cubic.c1 : ZMod 235007) ≠ 0 := by decide
theorem hpExp235007 : ¬ 235007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235051 : Nat.Prime 235051 := by norm_num
theorem hc1235051 : (K28Cubic.c1 : ZMod 235051) ≠ 0 := by decide
theorem hpExp235051 : ¬ 235051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235057 : Nat.Prime 235057 := by norm_num
theorem hc1235057 : (K28Cubic.c1 : ZMod 235057) ≠ 0 := by decide
theorem hpExp235057 : ¬ 235057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235069 : Nat.Prime 235069 := by norm_num
theorem hc1235069 : (K28Cubic.c1 : ZMod 235069) ≠ 0 := by decide
theorem hpExp235069 : ¬ 235069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235091 : Nat.Prime 235091 := by norm_num
theorem hc1235091 : (K28Cubic.c1 : ZMod 235091) ≠ 0 := by decide
theorem hpExp235091 : ¬ 235091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235159 : Nat.Prime 235159 := by norm_num
theorem hc1235159 : (K28Cubic.c1 : ZMod 235159) ≠ 0 := by decide
theorem hpExp235159 : ¬ 235159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235177 : Nat.Prime 235177 := by norm_num
theorem hc1235177 : (K28Cubic.c1 : ZMod 235177) ≠ 0 := by decide
theorem hpExp235177 : ¬ 235177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235181 : Nat.Prime 235181 := by norm_num
theorem hc1235181 : (K28Cubic.c1 : ZMod 235181) ≠ 0 := by decide
theorem hpExp235181 : ¬ 235181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235199 : Nat.Prime 235199 := by norm_num
theorem hc1235199 : (K28Cubic.c1 : ZMod 235199) ≠ 0 := by decide
theorem hpExp235199 : ¬ 235199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235211 : Nat.Prime 235211 := by norm_num
theorem hc1235211 : (K28Cubic.c1 : ZMod 235211) ≠ 0 := by decide
theorem hpExp235211 : ¬ 235211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235231 : Nat.Prime 235231 := by norm_num
theorem hc1235231 : (K28Cubic.c1 : ZMod 235231) ≠ 0 := by decide
theorem hpExp235231 : ¬ 235231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235241 : Nat.Prime 235241 := by norm_num
theorem hc1235241 : (K28Cubic.c1 : ZMod 235241) ≠ 0 := by decide
theorem hpExp235241 : ¬ 235241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235273 : Nat.Prime 235273 := by norm_num
theorem hc1235273 : (K28Cubic.c1 : ZMod 235273) ≠ 0 := by decide
theorem hpExp235273 : ¬ 235273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235289 : Nat.Prime 235289 := by norm_num
theorem hc1235289 : (K28Cubic.c1 : ZMod 235289) ≠ 0 := by decide
theorem hpExp235289 : ¬ 235289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235307 : Nat.Prime 235307 := by norm_num
theorem hc1235307 : (K28Cubic.c1 : ZMod 235307) ≠ 0 := by decide
theorem hpExp235307 : ¬ 235307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235337 : Nat.Prime 235337 := by norm_num
theorem hc1235337 : (K28Cubic.c1 : ZMod 235337) ≠ 0 := by decide
theorem hpExp235337 : ¬ 235337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235349 : Nat.Prime 235349 := by norm_num
theorem hc1235349 : (K28Cubic.c1 : ZMod 235349) ≠ 0 := by decide
theorem hpExp235349 : ¬ 235349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235369 : Nat.Prime 235369 := by norm_num
theorem hc1235369 : (K28Cubic.c1 : ZMod 235369) ≠ 0 := by decide
theorem hpExp235369 : ¬ 235369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235441 : Nat.Prime 235441 := by norm_num
theorem hc1235441 : (K28Cubic.c1 : ZMod 235441) ≠ 0 := by decide
theorem hpExp235441 : ¬ 235441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235447 : Nat.Prime 235447 := by norm_num
theorem hc1235447 : (K28Cubic.c1 : ZMod 235447) ≠ 0 := by decide
theorem hpExp235447 : ¬ 235447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235489 : Nat.Prime 235489 := by norm_num
theorem hc1235489 : (K28Cubic.c1 : ZMod 235489) ≠ 0 := by decide
theorem hpExp235489 : ¬ 235489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235513 : Nat.Prime 235513 := by norm_num
theorem hc1235513 : (K28Cubic.c1 : ZMod 235513) ≠ 0 := by decide
theorem hpExp235513 : ¬ 235513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235537 : Nat.Prime 235537 := by norm_num
theorem hc1235537 : (K28Cubic.c1 : ZMod 235537) ≠ 0 := by decide
theorem hpExp235537 : ¬ 235537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235553 : Nat.Prime 235553 := by norm_num
theorem hc1235553 : (K28Cubic.c1 : ZMod 235553) ≠ 0 := by decide
theorem hpExp235553 : ¬ 235553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235607 : Nat.Prime 235607 := by norm_num
theorem hc1235607 : (K28Cubic.c1 : ZMod 235607) ≠ 0 := by decide
theorem hpExp235607 : ¬ 235607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235661 : Nat.Prime 235661 := by norm_num
theorem hc1235661 : (K28Cubic.c1 : ZMod 235661) ≠ 0 := by decide
theorem hpExp235661 : ¬ 235661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235663 : Nat.Prime 235663 := by norm_num
theorem hc1235663 : (K28Cubic.c1 : ZMod 235663) ≠ 0 := by decide
theorem hpExp235663 : ¬ 235663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235673 : Nat.Prime 235673 := by norm_num
theorem hc1235673 : (K28Cubic.c1 : ZMod 235673) ≠ 0 := by decide
theorem hpExp235673 : ¬ 235673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235679 : Nat.Prime 235679 := by norm_num
theorem hc1235679 : (K28Cubic.c1 : ZMod 235679) ≠ 0 := by decide
theorem hpExp235679 : ¬ 235679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235699 : Nat.Prime 235699 := by norm_num
theorem hc1235699 : (K28Cubic.c1 : ZMod 235699) ≠ 0 := by decide
theorem hpExp235699 : ¬ 235699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235723 : Nat.Prime 235723 := by norm_num
theorem hc1235723 : (K28Cubic.c1 : ZMod 235723) ≠ 0 := by decide
theorem hpExp235723 : ¬ 235723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235747 : Nat.Prime 235747 := by norm_num
theorem hc1235747 : (K28Cubic.c1 : ZMod 235747) ≠ 0 := by decide
theorem hpExp235747 : ¬ 235747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235751 : Nat.Prime 235751 := by norm_num
theorem hc1235751 : (K28Cubic.c1 : ZMod 235751) ≠ 0 := by decide
theorem hpExp235751 : ¬ 235751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235783 : Nat.Prime 235783 := by norm_num
theorem hc1235783 : (K28Cubic.c1 : ZMod 235783) ≠ 0 := by decide
theorem hpExp235783 : ¬ 235783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235787 : Nat.Prime 235787 := by norm_num
theorem hc1235787 : (K28Cubic.c1 : ZMod 235787) ≠ 0 := by decide
theorem hpExp235787 : ¬ 235787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235789 : Nat.Prime 235789 := by norm_num
theorem hc1235789 : (K28Cubic.c1 : ZMod 235789) ≠ 0 := by decide
theorem hpExp235789 : ¬ 235789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235811 : Nat.Prime 235811 := by norm_num
theorem hc1235811 : (K28Cubic.c1 : ZMod 235811) ≠ 0 := by decide
theorem hpExp235811 : ¬ 235811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235813 : Nat.Prime 235813 := by norm_num
theorem hc1235813 : (K28Cubic.c1 : ZMod 235813) ≠ 0 := by decide
theorem hpExp235813 : ¬ 235813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235849 : Nat.Prime 235849 := by norm_num
theorem hc1235849 : (K28Cubic.c1 : ZMod 235849) ≠ 0 := by decide
theorem hpExp235849 : ¬ 235849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235871 : Nat.Prime 235871 := by norm_num
theorem hc1235871 : (K28Cubic.c1 : ZMod 235871) ≠ 0 := by decide
theorem hpExp235871 : ¬ 235871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235877 : Nat.Prime 235877 := by norm_num
theorem hc1235877 : (K28Cubic.c1 : ZMod 235877) ≠ 0 := by decide
theorem hpExp235877 : ¬ 235877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235891 : Nat.Prime 235891 := by norm_num
theorem hc1235891 : (K28Cubic.c1 : ZMod 235891) ≠ 0 := by decide
theorem hpExp235891 : ¬ 235891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235919 : Nat.Prime 235919 := by norm_num
theorem hc1235919 : (K28Cubic.c1 : ZMod 235919) ≠ 0 := by decide
theorem hpExp235919 : ¬ 235919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp235967 : Nat.Prime 235967 := by norm_num
theorem hc1235967 : (K28Cubic.c1 : ZMod 235967) ≠ 0 := by decide
theorem hpExp235967 : ¬ 235967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 235967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236017 : Nat.Prime 236017 := by norm_num
theorem hc1236017 : (K28Cubic.c1 : ZMod 236017) ≠ 0 := by decide
theorem hpExp236017 : ¬ 236017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236021 : Nat.Prime 236021 := by norm_num
theorem hc1236021 : (K28Cubic.c1 : ZMod 236021) ≠ 0 := by decide
theorem hpExp236021 : ¬ 236021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236053 : Nat.Prime 236053 := by norm_num
theorem hc1236053 : (K28Cubic.c1 : ZMod 236053) ≠ 0 := by decide
theorem hpExp236053 : ¬ 236053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236069 : Nat.Prime 236069 := by norm_num
theorem hc1236069 : (K28Cubic.c1 : ZMod 236069) ≠ 0 := by decide
theorem hpExp236069 : ¬ 236069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236107 : Nat.Prime 236107 := by norm_num
theorem hc1236107 : (K28Cubic.c1 : ZMod 236107) ≠ 0 := by decide
theorem hpExp236107 : ¬ 236107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236129 : Nat.Prime 236129 := by norm_num
theorem hc1236129 : (K28Cubic.c1 : ZMod 236129) ≠ 0 := by decide
theorem hpExp236129 : ¬ 236129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236153 : Nat.Prime 236153 := by norm_num
theorem hc1236153 : (K28Cubic.c1 : ZMod 236153) ≠ 0 := by decide
theorem hpExp236153 : ¬ 236153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236167 : Nat.Prime 236167 := by norm_num
theorem hc1236167 : (K28Cubic.c1 : ZMod 236167) ≠ 0 := by decide
theorem hpExp236167 : ¬ 236167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236207 : Nat.Prime 236207 := by norm_num
theorem hc1236207 : (K28Cubic.c1 : ZMod 236207) ≠ 0 := by decide
theorem hpExp236207 : ¬ 236207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236231 : Nat.Prime 236231 := by norm_num
theorem hc1236231 : (K28Cubic.c1 : ZMod 236231) ≠ 0 := by decide
theorem hpExp236231 : ¬ 236231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236261 : Nat.Prime 236261 := by norm_num
theorem hc1236261 : (K28Cubic.c1 : ZMod 236261) ≠ 0 := by decide
theorem hpExp236261 : ¬ 236261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236287 : Nat.Prime 236287 := by norm_num
theorem hc1236287 : (K28Cubic.c1 : ZMod 236287) ≠ 0 := by decide
theorem hpExp236287 : ¬ 236287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236293 : Nat.Prime 236293 := by norm_num
theorem hc1236293 : (K28Cubic.c1 : ZMod 236293) ≠ 0 := by decide
theorem hpExp236293 : ¬ 236293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236297 : Nat.Prime 236297 := by norm_num
theorem hc1236297 : (K28Cubic.c1 : ZMod 236297) ≠ 0 := by decide
theorem hpExp236297 : ¬ 236297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236377 : Nat.Prime 236377 := by norm_num
theorem hc1236377 : (K28Cubic.c1 : ZMod 236377) ≠ 0 := by decide
theorem hpExp236377 : ¬ 236377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236399 : Nat.Prime 236399 := by norm_num
theorem hc1236399 : (K28Cubic.c1 : ZMod 236399) ≠ 0 := by decide
theorem hpExp236399 : ¬ 236399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236429 : Nat.Prime 236429 := by norm_num
theorem hc1236429 : (K28Cubic.c1 : ZMod 236429) ≠ 0 := by decide
theorem hpExp236429 : ¬ 236429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236449 : Nat.Prime 236449 := by norm_num
theorem hc1236449 : (K28Cubic.c1 : ZMod 236449) ≠ 0 := by decide
theorem hpExp236449 : ¬ 236449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236471 : Nat.Prime 236471 := by norm_num
theorem hc1236471 : (K28Cubic.c1 : ZMod 236471) ≠ 0 := by decide
theorem hpExp236471 : ¬ 236471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236477 : Nat.Prime 236477 := by norm_num
theorem hc1236477 : (K28Cubic.c1 : ZMod 236477) ≠ 0 := by decide
theorem hpExp236477 : ¬ 236477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236479 : Nat.Prime 236479 := by norm_num
theorem hc1236479 : (K28Cubic.c1 : ZMod 236479) ≠ 0 := by decide
theorem hpExp236479 : ¬ 236479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236519 : Nat.Prime 236519 := by norm_num
theorem hc1236519 : (K28Cubic.c1 : ZMod 236519) ≠ 0 := by decide
theorem hpExp236519 : ¬ 236519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236549 : Nat.Prime 236549 := by norm_num
theorem hc1236549 : (K28Cubic.c1 : ZMod 236549) ≠ 0 := by decide
theorem hpExp236549 : ¬ 236549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236563 : Nat.Prime 236563 := by norm_num
theorem hc1236563 : (K28Cubic.c1 : ZMod 236563) ≠ 0 := by decide
theorem hpExp236563 : ¬ 236563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236627 : Nat.Prime 236627 := by norm_num
theorem hc1236627 : (K28Cubic.c1 : ZMod 236627) ≠ 0 := by decide
theorem hpExp236627 : ¬ 236627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236641 : Nat.Prime 236641 := by norm_num
theorem hc1236641 : (K28Cubic.c1 : ZMod 236641) ≠ 0 := by decide
theorem hpExp236641 : ¬ 236641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236653 : Nat.Prime 236653 := by norm_num
theorem hc1236653 : (K28Cubic.c1 : ZMod 236653) ≠ 0 := by decide
theorem hpExp236653 : ¬ 236653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236659 : Nat.Prime 236659 := by norm_num
theorem hc1236659 : (K28Cubic.c1 : ZMod 236659) ≠ 0 := by decide
theorem hpExp236659 : ¬ 236659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236699 : Nat.Prime 236699 := by norm_num
theorem hc1236699 : (K28Cubic.c1 : ZMod 236699) ≠ 0 := by decide
theorem hpExp236699 : ¬ 236699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236701 : Nat.Prime 236701 := by norm_num
theorem hc1236701 : (K28Cubic.c1 : ZMod 236701) ≠ 0 := by decide
theorem hpExp236701 : ¬ 236701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236707 : Nat.Prime 236707 := by norm_num
theorem hc1236707 : (K28Cubic.c1 : ZMod 236707) ≠ 0 := by decide
theorem hpExp236707 : ¬ 236707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236713 : Nat.Prime 236713 := by norm_num
theorem hc1236713 : (K28Cubic.c1 : ZMod 236713) ≠ 0 := by decide
theorem hpExp236713 : ¬ 236713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236723 : Nat.Prime 236723 := by norm_num
theorem hc1236723 : (K28Cubic.c1 : ZMod 236723) ≠ 0 := by decide
theorem hpExp236723 : ¬ 236723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236729 : Nat.Prime 236729 := by norm_num
theorem hc1236729 : (K28Cubic.c1 : ZMod 236729) ≠ 0 := by decide
theorem hpExp236729 : ¬ 236729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236737 : Nat.Prime 236737 := by norm_num
theorem hc1236737 : (K28Cubic.c1 : ZMod 236737) ≠ 0 := by decide
theorem hpExp236737 : ¬ 236737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236771 : Nat.Prime 236771 := by norm_num
theorem hc1236771 : (K28Cubic.c1 : ZMod 236771) ≠ 0 := by decide
theorem hpExp236771 : ¬ 236771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236783 : Nat.Prime 236783 := by norm_num
theorem hc1236783 : (K28Cubic.c1 : ZMod 236783) ≠ 0 := by decide
theorem hpExp236783 : ¬ 236783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236813 : Nat.Prime 236813 := by norm_num
theorem hc1236813 : (K28Cubic.c1 : ZMod 236813) ≠ 0 := by decide
theorem hpExp236813 : ¬ 236813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236869 : Nat.Prime 236869 := by norm_num
theorem hc1236869 : (K28Cubic.c1 : ZMod 236869) ≠ 0 := by decide
theorem hpExp236869 : ¬ 236869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236879 : Nat.Prime 236879 := by norm_num
theorem hc1236879 : (K28Cubic.c1 : ZMod 236879) ≠ 0 := by decide
theorem hpExp236879 : ¬ 236879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236893 : Nat.Prime 236893 := by norm_num
theorem hc1236893 : (K28Cubic.c1 : ZMod 236893) ≠ 0 := by decide
theorem hpExp236893 : ¬ 236893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236897 : Nat.Prime 236897 := by norm_num
theorem hc1236897 : (K28Cubic.c1 : ZMod 236897) ≠ 0 := by decide
theorem hpExp236897 : ¬ 236897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236909 : Nat.Prime 236909 := by norm_num
theorem hc1236909 : (K28Cubic.c1 : ZMod 236909) ≠ 0 := by decide
theorem hpExp236909 : ¬ 236909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236947 : Nat.Prime 236947 := by norm_num
theorem hc1236947 : (K28Cubic.c1 : ZMod 236947) ≠ 0 := by decide
theorem hpExp236947 : ¬ 236947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp236983 : Nat.Prime 236983 := by norm_num
theorem hc1236983 : (K28Cubic.c1 : ZMod 236983) ≠ 0 := by decide
theorem hpExp236983 : ¬ 236983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 236983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237043 : Nat.Prime 237043 := by norm_num
theorem hc1237043 : (K28Cubic.c1 : ZMod 237043) ≠ 0 := by decide
theorem hpExp237043 : ¬ 237043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237053 : Nat.Prime 237053 := by norm_num
theorem hc1237053 : (K28Cubic.c1 : ZMod 237053) ≠ 0 := by decide
theorem hpExp237053 : ¬ 237053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237067 : Nat.Prime 237067 := by norm_num
theorem hc1237067 : (K28Cubic.c1 : ZMod 237067) ≠ 0 := by decide
theorem hpExp237067 : ¬ 237067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237071 : Nat.Prime 237071 := by norm_num
theorem hc1237071 : (K28Cubic.c1 : ZMod 237071) ≠ 0 := by decide
theorem hpExp237071 : ¬ 237071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237073 : Nat.Prime 237073 := by norm_num
theorem hc1237073 : (K28Cubic.c1 : ZMod 237073) ≠ 0 := by decide
theorem hpExp237073 : ¬ 237073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237089 : Nat.Prime 237089 := by norm_num
theorem hc1237089 : (K28Cubic.c1 : ZMod 237089) ≠ 0 := by decide
theorem hpExp237089 : ¬ 237089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237137 : Nat.Prime 237137 := by norm_num
theorem hc1237137 : (K28Cubic.c1 : ZMod 237137) ≠ 0 := by decide
theorem hpExp237137 : ¬ 237137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237143 : Nat.Prime 237143 := by norm_num
theorem hc1237143 : (K28Cubic.c1 : ZMod 237143) ≠ 0 := by decide
theorem hpExp237143 : ¬ 237143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237157 : Nat.Prime 237157 := by norm_num
theorem hc1237157 : (K28Cubic.c1 : ZMod 237157) ≠ 0 := by decide
theorem hpExp237157 : ¬ 237157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237161 : Nat.Prime 237161 := by norm_num
theorem hc1237161 : (K28Cubic.c1 : ZMod 237161) ≠ 0 := by decide
theorem hpExp237161 : ¬ 237161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237163 : Nat.Prime 237163 := by norm_num
theorem hc1237163 : (K28Cubic.c1 : ZMod 237163) ≠ 0 := by decide
theorem hpExp237163 : ¬ 237163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237173 : Nat.Prime 237173 := by norm_num
theorem hc1237173 : (K28Cubic.c1 : ZMod 237173) ≠ 0 := by decide
theorem hpExp237173 : ¬ 237173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237217 : Nat.Prime 237217 := by norm_num
theorem hc1237217 : (K28Cubic.c1 : ZMod 237217) ≠ 0 := by decide
theorem hpExp237217 : ¬ 237217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237257 : Nat.Prime 237257 := by norm_num
theorem hc1237257 : (K28Cubic.c1 : ZMod 237257) ≠ 0 := by decide
theorem hpExp237257 : ¬ 237257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237271 : Nat.Prime 237271 := by norm_num
theorem hc1237271 : (K28Cubic.c1 : ZMod 237271) ≠ 0 := by decide
theorem hpExp237271 : ¬ 237271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237287 : Nat.Prime 237287 := by norm_num
theorem hc1237287 : (K28Cubic.c1 : ZMod 237287) ≠ 0 := by decide
theorem hpExp237287 : ¬ 237287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp237301 : Nat.Prime 237301 := by norm_num
theorem hc1237301 : (K28Cubic.c1 : ZMod 237301) ≠ 0 := by decide
theorem hpExp237301 : ¬ 237301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 237301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block20736

/-- Raw-root certificates 20736 through 20991; original columns are stored explicitly. -/
def cert20736 : Fin 256 → RootCert := ![
  { original := ⟨20753, by norm_num⟩, p := 234131, hp := Block20736.hp234131, r := 106553, t := 124947, hrt := by decide, hc1 := Block20736.hc1234131, hpExp := Block20736.hpExp234131, ht := by decide },
  { original := ⟨20754, by norm_num⟩, p := 234131, hp := Block20736.hp234131, r := 144853, t := 29796, hrt := by decide, hc1 := Block20736.hc1234131, hpExp := Block20736.hpExp234131, ht := by decide },
  { original := ⟨20755, by norm_num⟩, p := 234149, hp := Block20736.hp234149, r := 92105, t := 80198, hrt := by decide, hc1 := Block20736.hc1234149, hpExp := Block20736.hpExp234149, ht := by decide },
  { original := ⟨20756, by norm_num⟩, p := 234149, hp := Block20736.hp234149, r := 153451, t := 102435, hrt := by decide, hc1 := Block20736.hc1234149, hpExp := Block20736.hpExp234149, ht := by decide },
  { original := ⟨20757, by norm_num⟩, p := 234149, hp := Block20736.hp234149, r := 227648, t := 51516, hrt := by decide, hc1 := Block20736.hc1234149, hpExp := Block20736.hpExp234149, ht := by decide },
  { original := ⟨20758, by norm_num⟩, p := 234161, hp := Block20736.hp234161, r := 127836, t := 40829, hrt := by decide, hc1 := Block20736.hc1234161, hpExp := Block20736.hpExp234161, ht := by decide },
  { original := ⟨20759, by norm_num⟩, p := 234187, hp := Block20736.hp234187, r := 23055, t := 193660, hrt := by decide, hc1 := Block20736.hc1234187, hpExp := Block20736.hpExp234187, ht := by decide },
  { original := ⟨20760, by norm_num⟩, p := 234193, hp := Block20736.hp234193, r := 205304, t := 62779, hrt := by decide, hc1 := Block20736.hc1234193, hpExp := Block20736.hpExp234193, ht := by decide },
  { original := ⟨20761, by norm_num⟩, p := 234203, hp := Block20736.hp234203, r := 38071, t := 231885, hrt := by decide, hc1 := Block20736.hc1234203, hpExp := Block20736.hpExp234203, ht := by decide },
  { original := ⟨20762, by norm_num⟩, p := 234203, hp := Block20736.hp234203, r := 175498, t := 87262, hrt := by decide, hc1 := Block20736.hc1234203, hpExp := Block20736.hpExp234203, ht := by decide },
  { original := ⟨20763, by norm_num⟩, p := 234203, hp := Block20736.hp234203, r := 227855, t := 149259, hrt := by decide, hc1 := Block20736.hc1234203, hpExp := Block20736.hpExp234203, ht := by decide },
  { original := ⟨20764, by norm_num⟩, p := 234217, hp := Block20736.hp234217, r := 65353, t := 127727, hrt := by decide, hc1 := Block20736.hc1234217, hpExp := Block20736.hpExp234217, ht := by decide },
  { original := ⟨20765, by norm_num⟩, p := 234239, hp := Block20736.hp234239, r := 172898, t := 141462, hrt := by decide, hc1 := Block20736.hc1234239, hpExp := Block20736.hpExp234239, ht := by decide },
  { original := ⟨20766, by norm_num⟩, p := 234271, hp := Block20736.hp234271, r := 39645, t := 224611, hrt := by decide, hc1 := Block20736.hc1234271, hpExp := Block20736.hpExp234271, ht := by decide },
  { original := ⟨20767, by norm_num⟩, p := 234271, hp := Block20736.hp234271, r := 88466, t := 151066, hrt := by decide, hc1 := Block20736.hc1234271, hpExp := Block20736.hpExp234271, ht := by decide },
  { original := ⟨20768, by norm_num⟩, p := 234271, hp := Block20736.hp234271, r := 180390, t := 92865, hrt := by decide, hc1 := Block20736.hc1234271, hpExp := Block20736.hpExp234271, ht := by decide },
  { original := ⟨20769, by norm_num⟩, p := 234287, hp := Block20736.hp234287, r := 104921, t := 33482, hrt := by decide, hc1 := Block20736.hc1234287, hpExp := Block20736.hpExp234287, ht := by decide },
  { original := ⟨20770, by norm_num⟩, p := 234317, hp := Block20736.hp234317, r := 35552, t := 124884, hrt := by decide, hc1 := Block20736.hc1234317, hpExp := Block20736.hpExp234317, ht := by decide },
  { original := ⟨20771, by norm_num⟩, p := 234317, hp := Block20736.hp234317, r := 150428, t := 63524, hrt := by decide, hc1 := Block20736.hc1234317, hpExp := Block20736.hpExp234317, ht := by decide },
  { original := ⟨20772, by norm_num⟩, p := 234317, hp := Block20736.hp234317, r := 230071, t := 45909, hrt := by decide, hc1 := Block20736.hc1234317, hpExp := Block20736.hpExp234317, ht := by decide },
  { original := ⟨20773, by norm_num⟩, p := 234323, hp := Block20736.hp234323, r := 150547, t := 56637, hrt := by decide, hc1 := Block20736.hc1234323, hpExp := Block20736.hpExp234323, ht := by decide },
  { original := ⟨20774, by norm_num⟩, p := 234331, hp := Block20736.hp234331, r := 21796, t := 49616, hrt := by decide, hc1 := Block20736.hc1234331, hpExp := Block20736.hpExp234331, ht := by decide },
  { original := ⟨20775, by norm_num⟩, p := 234341, hp := Block20736.hp234341, r := 154624, t := 55612, hrt := by decide, hc1 := Block20736.hc1234341, hpExp := Block20736.hpExp234341, ht := by decide },
  { original := ⟨20776, by norm_num⟩, p := 234343, hp := Block20736.hp234343, r := 20841, t := 176071, hrt := by decide, hc1 := Block20736.hc1234343, hpExp := Block20736.hpExp234343, ht := by decide },
  { original := ⟨20777, by norm_num⟩, p := 234343, hp := Block20736.hp234343, r := 100656, t := 148839, hrt := by decide, hc1 := Block20736.hc1234343, hpExp := Block20736.hpExp234343, ht := by decide },
  { original := ⟨20778, by norm_num⟩, p := 234343, hp := Block20736.hp234343, r := 228889, t := 143776, hrt := by decide, hc1 := Block20736.hc1234343, hpExp := Block20736.hpExp234343, ht := by decide },
  { original := ⟨20779, by norm_num⟩, p := 234361, hp := Block20736.hp234361, r := 121409, t := 89377, hrt := by decide, hc1 := Block20736.hc1234361, hpExp := Block20736.hpExp234361, ht := by decide },
  { original := ⟨20780, by norm_num⟩, p := 234431, hp := Block20736.hp234431, r := 25502, t := 29426, hrt := by decide, hc1 := Block20736.hc1234431, hpExp := Block20736.hpExp234431, ht := by decide },
  { original := ⟨20781, by norm_num⟩, p := 234431, hp := Block20736.hp234431, r := 73521, t := 212550, hrt := by decide, hc1 := Block20736.hc1234431, hpExp := Block20736.hpExp234431, ht := by decide },
  { original := ⟨20782, by norm_num⟩, p := 234431, hp := Block20736.hp234431, r := 95556, t := 226886, hrt := by decide, hc1 := Block20736.hc1234431, hpExp := Block20736.hpExp234431, ht := by decide },
  { original := ⟨20783, by norm_num⟩, p := 234457, hp := Block20736.hp234457, r := 176364, t := 17562, hrt := by decide, hc1 := Block20736.hc1234457, hpExp := Block20736.hpExp234457, ht := by decide },
  { original := ⟨20784, by norm_num⟩, p := 234461, hp := Block20736.hp234461, r := 39083, t := 211472, hrt := by decide, hc1 := Block20736.hc1234461, hpExp := Block20736.hpExp234461, ht := by decide },
  { original := ⟨20785, by norm_num⟩, p := 234461, hp := Block20736.hp234461, r := 70761, t := 75615, hrt := by decide, hc1 := Block20736.hc1234461, hpExp := Block20736.hpExp234461, ht := by decide },
  { original := ⟨20786, by norm_num⟩, p := 234461, hp := Block20736.hp234461, r := 149189, t := 181835, hrt := by decide, hc1 := Block20736.hc1234461, hpExp := Block20736.hpExp234461, ht := by decide },
  { original := ⟨20787, by norm_num⟩, p := 234463, hp := Block20736.hp234463, r := 44011, t := 18961, hrt := by decide, hc1 := Block20736.hc1234463, hpExp := Block20736.hpExp234463, ht := by decide },
  { original := ⟨20788, by norm_num⟩, p := 234467, hp := Block20736.hp234467, r := 219872, t := 224057, hrt := by decide, hc1 := Block20736.hc1234467, hpExp := Block20736.hpExp234467, ht := by decide },
  { original := ⟨20789, by norm_num⟩, p := 234473, hp := Block20736.hp234473, r := 146896, t := 46749, hrt := by decide, hc1 := Block20736.hc1234473, hpExp := Block20736.hpExp234473, ht := by decide },
  { original := ⟨20790, by norm_num⟩, p := 234499, hp := Block20736.hp234499, r := 30697, t := 50415, hrt := by decide, hc1 := Block20736.hc1234499, hpExp := Block20736.hpExp234499, ht := by decide },
  { original := ⟨20791, by norm_num⟩, p := 234527, hp := Block20736.hp234527, r := 185420, t := 216718, hrt := by decide, hc1 := Block20736.hc1234527, hpExp := Block20736.hpExp234527, ht := by decide },
  { original := ⟨20792, by norm_num⟩, p := 234529, hp := Block20736.hp234529, r := 38137, t := 227720, hrt := by decide, hc1 := Block20736.hc1234529, hpExp := Block20736.hpExp234529, ht := by decide },
  { original := ⟨20793, by norm_num⟩, p := 234529, hp := Block20736.hp234529, r := 38563, t := 46703, hrt := by decide, hc1 := Block20736.hc1234529, hpExp := Block20736.hpExp234529, ht := by decide },
  { original := ⟨20794, by norm_num⟩, p := 234529, hp := Block20736.hp234529, r := 135670, t := 194635, hrt := by decide, hc1 := Block20736.hc1234529, hpExp := Block20736.hpExp234529, ht := by decide },
  { original := ⟨20795, by norm_num⟩, p := 234539, hp := Block20736.hp234539, r := 149899, t := 207040, hrt := by decide, hc1 := Block20736.hc1234539, hpExp := Block20736.hpExp234539, ht := by decide },
  { original := ⟨20796, by norm_num⟩, p := 234541, hp := Block20736.hp234541, r := 127145, t := 84606, hrt := by decide, hc1 := Block20736.hc1234541, hpExp := Block20736.hpExp234541, ht := by decide },
  { original := ⟨20797, by norm_num⟩, p := 234571, hp := Block20736.hp234571, r := 124586, t := 35095, hrt := by decide, hc1 := Block20736.hc1234571, hpExp := Block20736.hpExp234571, ht := by decide },
  { original := ⟨20798, by norm_num⟩, p := 234589, hp := Block20736.hp234589, r := 18155, t := 38277, hrt := by decide, hc1 := Block20736.hc1234589, hpExp := Block20736.hpExp234589, ht := by decide },
  { original := ⟨20799, by norm_num⟩, p := 234613, hp := Block20736.hp234613, r := 14422, t := 96445, hrt := by decide, hc1 := Block20736.hc1234613, hpExp := Block20736.hpExp234613, ht := by decide },
  { original := ⟨20800, by norm_num⟩, p := 234613, hp := Block20736.hp234613, r := 49886, t := 44881, hrt := by decide, hc1 := Block20736.hc1234613, hpExp := Block20736.hpExp234613, ht := by decide },
  { original := ⟨20801, by norm_num⟩, p := 234613, hp := Block20736.hp234613, r := 131489, t := 93287, hrt := by decide, hc1 := Block20736.hc1234613, hpExp := Block20736.hpExp234613, ht := by decide },
  { original := ⟨20802, by norm_num⟩, p := 234629, hp := Block20736.hp234629, r := 122413, t := 62547, hrt := by decide, hc1 := Block20736.hc1234629, hpExp := Block20736.hpExp234629, ht := by decide },
  { original := ⟨20803, by norm_num⟩, p := 234629, hp := Block20736.hp234629, r := 143728, t := 207387, hrt := by decide, hc1 := Block20736.hc1234629, hpExp := Block20736.hpExp234629, ht := by decide },
  { original := ⟨20804, by norm_num⟩, p := 234629, hp := Block20736.hp234629, r := 228632, t := 199324, hrt := by decide, hc1 := Block20736.hc1234629, hpExp := Block20736.hpExp234629, ht := by decide },
  { original := ⟨20805, by norm_num⟩, p := 234659, hp := Block20736.hp234659, r := 202213, t := 77204, hrt := by decide, hc1 := Block20736.hc1234659, hpExp := Block20736.hpExp234659, ht := by decide },
  { original := ⟨20806, by norm_num⟩, p := 234673, hp := Block20736.hp234673, r := 55486, t := 185029, hrt := by decide, hc1 := Block20736.hc1234673, hpExp := Block20736.hpExp234673, ht := by decide },
  { original := ⟨20807, by norm_num⟩, p := 234673, hp := Block20736.hp234673, r := 113521, t := 145621, hrt := by decide, hc1 := Block20736.hc1234673, hpExp := Block20736.hpExp234673, ht := by decide },
  { original := ⟨20808, by norm_num⟩, p := 234673, hp := Block20736.hp234673, r := 123487, t := 138696, hrt := by decide, hc1 := Block20736.hc1234673, hpExp := Block20736.hpExp234673, ht := by decide },
  { original := ⟨20809, by norm_num⟩, p := 234683, hp := Block20736.hp234683, r := 135395, t := 53647, hrt := by decide, hc1 := Block20736.hc1234683, hpExp := Block20736.hpExp234683, ht := by decide },
  { original := ⟨20810, by norm_num⟩, p := 234713, hp := Block20736.hp234713, r := 99876, t := 87434, hrt := by decide, hc1 := Block20736.hc1234713, hpExp := Block20736.hpExp234713, ht := by decide },
  { original := ⟨20811, by norm_num⟩, p := 234713, hp := Block20736.hp234713, r := 119459, t := 72373, hrt := by decide, hc1 := Block20736.hc1234713, hpExp := Block20736.hpExp234713, ht := by decide },
  { original := ⟨20812, by norm_num⟩, p := 234713, hp := Block20736.hp234713, r := 174871, t := 74906, hrt := by decide, hc1 := Block20736.hc1234713, hpExp := Block20736.hpExp234713, ht := by decide },
  { original := ⟨20813, by norm_num⟩, p := 234733, hp := Block20736.hp234733, r := 12825, t := 225793, hrt := by decide, hc1 := Block20736.hc1234733, hpExp := Block20736.hpExp234733, ht := by decide },
  { original := ⟨20814, by norm_num⟩, p := 234743, hp := Block20736.hp234743, r := 75936, t := 81826, hrt := by decide, hc1 := Block20736.hc1234743, hpExp := Block20736.hpExp234743, ht := by decide },
  { original := ⟨20815, by norm_num⟩, p := 234743, hp := Block20736.hp234743, r := 126298, t := 227614, hrt := by decide, hc1 := Block20736.hc1234743, hpExp := Block20736.hpExp234743, ht := by decide },
  { original := ⟨20816, by norm_num⟩, p := 234743, hp := Block20736.hp234743, r := 226798, t := 160046, hrt := by decide, hc1 := Block20736.hc1234743, hpExp := Block20736.hpExp234743, ht := by decide },
  { original := ⟨20817, by norm_num⟩, p := 234749, hp := Block20736.hp234749, r := 119352, t := 64853, hrt := by decide, hc1 := Block20736.hc1234749, hpExp := Block20736.hpExp234749, ht := by decide },
  { original := ⟨20818, by norm_num⟩, p := 234769, hp := Block20736.hp234769, r := 35855, t := 23257, hrt := by decide, hc1 := Block20736.hc1234769, hpExp := Block20736.hpExp234769, ht := by decide },
  { original := ⟨20819, by norm_num⟩, p := 234769, hp := Block20736.hp234769, r := 58818, t := 154922, hrt := by decide, hc1 := Block20736.hc1234769, hpExp := Block20736.hpExp234769, ht := by decide },
  { original := ⟨20820, by norm_num⟩, p := 234769, hp := Block20736.hp234769, r := 169130, t := 56590, hrt := by decide, hc1 := Block20736.hc1234769, hpExp := Block20736.hpExp234769, ht := by decide },
  { original := ⟨20821, by norm_num⟩, p := 234781, hp := Block20736.hp234781, r := 22995, t := 142781, hrt := by decide, hc1 := Block20736.hc1234781, hpExp := Block20736.hpExp234781, ht := by decide },
  { original := ⟨20822, by norm_num⟩, p := 234781, hp := Block20736.hp234781, r := 58342, t := 24990, hrt := by decide, hc1 := Block20736.hc1234781, hpExp := Block20736.hpExp234781, ht := by decide },
  { original := ⟨20823, by norm_num⟩, p := 234781, hp := Block20736.hp234781, r := 59960, t := 67010, hrt := by decide, hc1 := Block20736.hc1234781, hpExp := Block20736.hpExp234781, ht := by decide },
  { original := ⟨20824, by norm_num⟩, p := 234799, hp := Block20736.hp234799, r := 53149, t := 9462, hrt := by decide, hc1 := Block20736.hc1234799, hpExp := Block20736.hpExp234799, ht := by decide },
  { original := ⟨20825, by norm_num⟩, p := 234799, hp := Block20736.hp234799, r := 163065, t := 114518, hrt := by decide, hc1 := Block20736.hc1234799, hpExp := Block20736.hpExp234799, ht := by decide },
  { original := ⟨20826, by norm_num⟩, p := 234799, hp := Block20736.hp234799, r := 187615, t := 110819, hrt := by decide, hc1 := Block20736.hc1234799, hpExp := Block20736.hpExp234799, ht := by decide },
  { original := ⟨20827, by norm_num⟩, p := 234809, hp := Block20736.hp234809, r := 144459, t := 228859, hrt := by decide, hc1 := Block20736.hc1234809, hpExp := Block20736.hpExp234809, ht := by decide },
  { original := ⟨20828, by norm_num⟩, p := 234833, hp := Block20736.hp234833, r := 169559, t := 100634, hrt := by decide, hc1 := Block20736.hc1234833, hpExp := Block20736.hpExp234833, ht := by decide },
  { original := ⟨20829, by norm_num⟩, p := 234833, hp := Block20736.hp234833, r := 189031, t := 122316, hrt := by decide, hc1 := Block20736.hc1234833, hpExp := Block20736.hpExp234833, ht := by decide },
  { original := ⟨20830, by norm_num⟩, p := 234833, hp := Block20736.hp234833, r := 227925, t := 11883, hrt := by decide, hc1 := Block20736.hc1234833, hpExp := Block20736.hpExp234833, ht := by decide },
  { original := ⟨20831, by norm_num⟩, p := 234847, hp := Block20736.hp234847, r := 79280, t := 199799, hrt := by decide, hc1 := Block20736.hc1234847, hpExp := Block20736.hpExp234847, ht := by decide },
  { original := ⟨20832, by norm_num⟩, p := 234847, hp := Block20736.hp234847, r := 129982, t := 32409, hrt := by decide, hc1 := Block20736.hc1234847, hpExp := Block20736.hpExp234847, ht := by decide },
  { original := ⟨20833, by norm_num⟩, p := 234847, hp := Block20736.hp234847, r := 204505, t := 2639, hrt := by decide, hc1 := Block20736.hc1234847, hpExp := Block20736.hpExp234847, ht := by decide },
  { original := ⟨20834, by norm_num⟩, p := 234869, hp := Block20736.hp234869, r := 93892, t := 151661, hrt := by decide, hc1 := Block20736.hc1234869, hpExp := Block20736.hpExp234869, ht := by decide },
  { original := ⟨20835, by norm_num⟩, p := 234893, hp := Block20736.hp234893, r := 13110, t := 123910, hrt := by decide, hc1 := Block20736.hc1234893, hpExp := Block20736.hpExp234893, ht := by decide },
  { original := ⟨20836, by norm_num⟩, p := 234893, hp := Block20736.hp234893, r := 38157, t := 153413, hrt := by decide, hc1 := Block20736.hc1234893, hpExp := Block20736.hpExp234893, ht := by decide },
  { original := ⟨20837, by norm_num⟩, p := 234893, hp := Block20736.hp234893, r := 234356, t := 192463, hrt := by decide, hc1 := Block20736.hc1234893, hpExp := Block20736.hpExp234893, ht := by decide },
  { original := ⟨20838, by norm_num⟩, p := 234917, hp := Block20736.hp234917, r := 151371, t := 57742, hrt := by decide, hc1 := Block20736.hc1234917, hpExp := Block20736.hpExp234917, ht := by decide },
  { original := ⟨20839, by norm_num⟩, p := 234917, hp := Block20736.hp234917, r := 177432, t := 27636, hrt := by decide, hc1 := Block20736.hc1234917, hpExp := Block20736.hpExp234917, ht := by decide },
  { original := ⟨20840, by norm_num⟩, p := 234917, hp := Block20736.hp234917, r := 217972, t := 149539, hrt := by decide, hc1 := Block20736.hc1234917, hpExp := Block20736.hpExp234917, ht := by decide },
  { original := ⟨20841, by norm_num⟩, p := 234931, hp := Block20736.hp234931, r := 135969, t := 142695, hrt := by decide, hc1 := Block20736.hc1234931, hpExp := Block20736.hpExp234931, ht := by decide },
  { original := ⟨20842, by norm_num⟩, p := 234947, hp := Block20736.hp234947, r := 84923, t := 114253, hrt := by decide, hc1 := Block20736.hc1234947, hpExp := Block20736.hpExp234947, ht := by decide },
  { original := ⟨20843, by norm_num⟩, p := 234959, hp := Block20736.hp234959, r := 145378, t := 170789, hrt := by decide, hc1 := Block20736.hc1234959, hpExp := Block20736.hpExp234959, ht := by decide },
  { original := ⟨20844, by norm_num⟩, p := 234977, hp := Block20736.hp234977, r := 73669, t := 108914, hrt := by decide, hc1 := Block20736.hc1234977, hpExp := Block20736.hpExp234977, ht := by decide },
  { original := ⟨20845, by norm_num⟩, p := 234989, hp := Block20736.hp234989, r := 143090, t := 29309, hrt := by decide, hc1 := Block20736.hc1234989, hpExp := Block20736.hpExp234989, ht := by decide },
  { original := ⟨20846, by norm_num⟩, p := 235003, hp := Block20736.hp235003, r := 28525, t := 109281, hrt := by decide, hc1 := Block20736.hc1235003, hpExp := Block20736.hpExp235003, ht := by decide },
  { original := ⟨20847, by norm_num⟩, p := 235003, hp := Block20736.hp235003, r := 53336, t := 150120, hrt := by decide, hc1 := Block20736.hc1235003, hpExp := Block20736.hpExp235003, ht := by decide },
  { original := ⟨20848, by norm_num⟩, p := 235003, hp := Block20736.hp235003, r := 165252, t := 210605, hrt := by decide, hc1 := Block20736.hc1235003, hpExp := Block20736.hpExp235003, ht := by decide },
  { original := ⟨20849, by norm_num⟩, p := 235007, hp := Block20736.hp235007, r := 79576, t := 97928, hrt := by decide, hc1 := Block20736.hc1235007, hpExp := Block20736.hpExp235007, ht := by decide },
  { original := ⟨20850, by norm_num⟩, p := 235007, hp := Block20736.hp235007, r := 206133, t := 51552, hrt := by decide, hc1 := Block20736.hc1235007, hpExp := Block20736.hpExp235007, ht := by decide },
  { original := ⟨20851, by norm_num⟩, p := 235007, hp := Block20736.hp235007, r := 231372, t := 85527, hrt := by decide, hc1 := Block20736.hc1235007, hpExp := Block20736.hpExp235007, ht := by decide },
  { original := ⟨20852, by norm_num⟩, p := 235051, hp := Block20736.hp235051, r := 218033, t := 59600, hrt := by decide, hc1 := Block20736.hc1235051, hpExp := Block20736.hpExp235051, ht := by decide },
  { original := ⟨20853, by norm_num⟩, p := 235057, hp := Block20736.hp235057, r := 84422, t := 136420, hrt := by decide, hc1 := Block20736.hc1235057, hpExp := Block20736.hpExp235057, ht := by decide },
  { original := ⟨20854, by norm_num⟩, p := 235057, hp := Block20736.hp235057, r := 156198, t := 221113, hrt := by decide, hc1 := Block20736.hc1235057, hpExp := Block20736.hpExp235057, ht := by decide },
  { original := ⟨20855, by norm_num⟩, p := 235057, hp := Block20736.hp235057, r := 212020, t := 112581, hrt := by decide, hc1 := Block20736.hc1235057, hpExp := Block20736.hpExp235057, ht := by decide },
  { original := ⟨20856, by norm_num⟩, p := 235069, hp := Block20736.hp235069, r := 18844, t := 146529, hrt := by decide, hc1 := Block20736.hc1235069, hpExp := Block20736.hpExp235069, ht := by decide },
  { original := ⟨20857, by norm_num⟩, p := 235091, hp := Block20736.hp235091, r := 144674, t := 131019, hrt := by decide, hc1 := Block20736.hc1235091, hpExp := Block20736.hpExp235091, ht := by decide },
  { original := ⟨20858, by norm_num⟩, p := 235159, hp := Block20736.hp235159, r := 136417, t := 106801, hrt := by decide, hc1 := Block20736.hc1235159, hpExp := Block20736.hpExp235159, ht := by decide },
  { original := ⟨20859, by norm_num⟩, p := 235177, hp := Block20736.hp235177, r := 25965, t := 231938, hrt := by decide, hc1 := Block20736.hc1235177, hpExp := Block20736.hpExp235177, ht := by decide },
  { original := ⟨20860, by norm_num⟩, p := 235181, hp := Block20736.hp235181, r := 193022, t := 204177, hrt := by decide, hc1 := Block20736.hc1235181, hpExp := Block20736.hpExp235181, ht := by decide },
  { original := ⟨20861, by norm_num⟩, p := 235199, hp := Block20736.hp235199, r := 87039, t := 108915, hrt := by decide, hc1 := Block20736.hc1235199, hpExp := Block20736.hpExp235199, ht := by decide },
  { original := ⟨20862, by norm_num⟩, p := 235199, hp := Block20736.hp235199, r := 155505, t := 162863, hrt := by decide, hc1 := Block20736.hc1235199, hpExp := Block20736.hpExp235199, ht := by decide },
  { original := ⟨20863, by norm_num⟩, p := 235199, hp := Block20736.hp235199, r := 165998, t := 198620, hrt := by decide, hc1 := Block20736.hc1235199, hpExp := Block20736.hpExp235199, ht := by decide },
  { original := ⟨20864, by norm_num⟩, p := 235211, hp := Block20736.hp235211, r := 71546, t := 234114, hrt := by decide, hc1 := Block20736.hc1235211, hpExp := Block20736.hpExp235211, ht := by decide },
  { original := ⟨20865, by norm_num⟩, p := 235231, hp := Block20736.hp235231, r := 136437, t := 178967, hrt := by decide, hc1 := Block20736.hc1235231, hpExp := Block20736.hpExp235231, ht := by decide },
  { original := ⟨20866, by norm_num⟩, p := 235241, hp := Block20736.hp235241, r := 155379, t := 128059, hrt := by decide, hc1 := Block20736.hc1235241, hpExp := Block20736.hpExp235241, ht := by decide },
  { original := ⟨20867, by norm_num⟩, p := 235273, hp := Block20736.hp235273, r := 47626, t := 181388, hrt := by decide, hc1 := Block20736.hc1235273, hpExp := Block20736.hpExp235273, ht := by decide },
  { original := ⟨20868, by norm_num⟩, p := 235273, hp := Block20736.hp235273, r := 98501, t := 46525, hrt := by decide, hc1 := Block20736.hc1235273, hpExp := Block20736.hpExp235273, ht := by decide },
  { original := ⟨20869, by norm_num⟩, p := 235273, hp := Block20736.hp235273, r := 160233, t := 7360, hrt := by decide, hc1 := Block20736.hc1235273, hpExp := Block20736.hpExp235273, ht := by decide },
  { original := ⟨20870, by norm_num⟩, p := 235289, hp := Block20736.hp235289, r := 160737, t := 6431, hrt := by decide, hc1 := Block20736.hc1235289, hpExp := Block20736.hpExp235289, ht := by decide },
  { original := ⟨20871, by norm_num⟩, p := 235307, hp := Block20736.hp235307, r := 94367, t := 58058, hrt := by decide, hc1 := Block20736.hc1235307, hpExp := Block20736.hpExp235307, ht := by decide },
  { original := ⟨20872, by norm_num⟩, p := 235337, hp := Block20736.hp235337, r := 69967, t := 233900, hrt := by decide, hc1 := Block20736.hc1235337, hpExp := Block20736.hpExp235337, ht := by decide },
  { original := ⟨20873, by norm_num⟩, p := 235349, hp := Block20736.hp235349, r := 215227, t := 224733, hrt := by decide, hc1 := Block20736.hc1235349, hpExp := Block20736.hpExp235349, ht := by decide },
  { original := ⟨20874, by norm_num⟩, p := 235369, hp := Block20736.hp235369, r := 105779, t := 135846, hrt := by decide, hc1 := Block20736.hc1235369, hpExp := Block20736.hpExp235369, ht := by decide },
  { original := ⟨20875, by norm_num⟩, p := 235441, hp := Block20736.hp235441, r := 60887, t := 75672, hrt := by decide, hc1 := Block20736.hc1235441, hpExp := Block20736.hpExp235441, ht := by decide },
  { original := ⟨20876, by norm_num⟩, p := 235447, hp := Block20736.hp235447, r := 4408, t := 72284, hrt := by decide, hc1 := Block20736.hc1235447, hpExp := Block20736.hpExp235447, ht := by decide },
  { original := ⟨20877, by norm_num⟩, p := 235489, hp := Block20736.hp235489, r := 53350, t := 72271, hrt := by decide, hc1 := Block20736.hc1235489, hpExp := Block20736.hpExp235489, ht := by decide },
  { original := ⟨20878, by norm_num⟩, p := 235489, hp := Block20736.hp235489, r := 193242, t := 136900, hrt := by decide, hc1 := Block20736.hc1235489, hpExp := Block20736.hpExp235489, ht := by decide },
  { original := ⟨20879, by norm_num⟩, p := 235489, hp := Block20736.hp235489, r := 200099, t := 26318, hrt := by decide, hc1 := Block20736.hc1235489, hpExp := Block20736.hpExp235489, ht := by decide },
  { original := ⟨20880, by norm_num⟩, p := 235513, hp := Block20736.hp235513, r := 49845, t := 152688, hrt := by decide, hc1 := Block20736.hc1235513, hpExp := Block20736.hpExp235513, ht := by decide },
  { original := ⟨20881, by norm_num⟩, p := 235537, hp := Block20736.hp235537, r := 180890, t := 78129, hrt := by decide, hc1 := Block20736.hc1235537, hpExp := Block20736.hpExp235537, ht := by decide },
  { original := ⟨20882, by norm_num⟩, p := 235553, hp := Block20736.hp235553, r := 219632, t := 58736, hrt := by decide, hc1 := Block20736.hc1235553, hpExp := Block20736.hpExp235553, ht := by decide },
  { original := ⟨20883, by norm_num⟩, p := 235607, hp := Block20736.hp235607, r := 155980, t := 144642, hrt := by decide, hc1 := Block20736.hc1235607, hpExp := Block20736.hpExp235607, ht := by decide },
  { original := ⟨20884, by norm_num⟩, p := 235607, hp := Block20736.hp235607, r := 163917, t := 86454, hrt := by decide, hc1 := Block20736.hc1235607, hpExp := Block20736.hpExp235607, ht := by decide },
  { original := ⟨20885, by norm_num⟩, p := 235607, hp := Block20736.hp235607, r := 183739, t := 4511, hrt := by decide, hc1 := Block20736.hc1235607, hpExp := Block20736.hpExp235607, ht := by decide },
  { original := ⟨20886, by norm_num⟩, p := 235661, hp := Block20736.hp235661, r := 182599, t := 2937, hrt := by decide, hc1 := Block20736.hc1235661, hpExp := Block20736.hpExp235661, ht := by decide },
  { original := ⟨20887, by norm_num⟩, p := 235663, hp := Block20736.hp235663, r := 68201, t := 123941, hrt := by decide, hc1 := Block20736.hc1235663, hpExp := Block20736.hpExp235663, ht := by decide },
  { original := ⟨20888, by norm_num⟩, p := 235663, hp := Block20736.hp235663, r := 126299, t := 79302, hrt := by decide, hc1 := Block20736.hc1235663, hpExp := Block20736.hpExp235663, ht := by decide },
  { original := ⟨20889, by norm_num⟩, p := 235663, hp := Block20736.hp235663, r := 173305, t := 32420, hrt := by decide, hc1 := Block20736.hc1235663, hpExp := Block20736.hpExp235663, ht := by decide },
  { original := ⟨20890, by norm_num⟩, p := 235673, hp := Block20736.hp235673, r := 12330, t := 200188, hrt := by decide, hc1 := Block20736.hc1235673, hpExp := Block20736.hpExp235673, ht := by decide },
  { original := ⟨20891, by norm_num⟩, p := 235673, hp := Block20736.hp235673, r := 55527, t := 135921, hrt := by decide, hc1 := Block20736.hc1235673, hpExp := Block20736.hpExp235673, ht := by decide },
  { original := ⟨20892, by norm_num⟩, p := 235673, hp := Block20736.hp235673, r := 58143, t := 135237, hrt := by decide, hc1 := Block20736.hc1235673, hpExp := Block20736.hpExp235673, ht := by decide },
  { original := ⟨20893, by norm_num⟩, p := 235679, hp := Block20736.hp235679, r := 177418, t := 66827, hrt := by decide, hc1 := Block20736.hc1235679, hpExp := Block20736.hpExp235679, ht := by decide },
  { original := ⟨20894, by norm_num⟩, p := 235699, hp := Block20736.hp235699, r := 208602, t := 159252, hrt := by decide, hc1 := Block20736.hc1235699, hpExp := Block20736.hpExp235699, ht := by decide },
  { original := ⟨20895, by norm_num⟩, p := 235723, hp := Block20736.hp235723, r := 119781, t := 89289, hrt := by decide, hc1 := Block20736.hc1235723, hpExp := Block20736.hpExp235723, ht := by decide },
  { original := ⟨20896, by norm_num⟩, p := 235747, hp := Block20736.hp235747, r := 59789, t := 38913, hrt := by decide, hc1 := Block20736.hc1235747, hpExp := Block20736.hpExp235747, ht := by decide },
  { original := ⟨20897, by norm_num⟩, p := 235747, hp := Block20736.hp235747, r := 106652, t := 153224, hrt := by decide, hc1 := Block20736.hc1235747, hpExp := Block20736.hpExp235747, ht := by decide },
  { original := ⟨20898, by norm_num⟩, p := 235747, hp := Block20736.hp235747, r := 227992, t := 43610, hrt := by decide, hc1 := Block20736.hc1235747, hpExp := Block20736.hpExp235747, ht := by decide },
  { original := ⟨20899, by norm_num⟩, p := 235751, hp := Block20736.hp235751, r := 223571, t := 125259, hrt := by decide, hc1 := Block20736.hc1235751, hpExp := Block20736.hpExp235751, ht := by decide },
  { original := ⟨20900, by norm_num⟩, p := 235783, hp := Block20736.hp235783, r := 137572, t := 198375, hrt := by decide, hc1 := Block20736.hc1235783, hpExp := Block20736.hpExp235783, ht := by decide },
  { original := ⟨20901, by norm_num⟩, p := 235787, hp := Block20736.hp235787, r := 136735, t := 74046, hrt := by decide, hc1 := Block20736.hc1235787, hpExp := Block20736.hpExp235787, ht := by decide },
  { original := ⟨20902, by norm_num⟩, p := 235789, hp := Block20736.hp235789, r := 58106, t := 83045, hrt := by decide, hc1 := Block20736.hc1235789, hpExp := Block20736.hpExp235789, ht := by decide },
  { original := ⟨20903, by norm_num⟩, p := 235789, hp := Block20736.hp235789, r := 102887, t := 228573, hrt := by decide, hc1 := Block20736.hc1235789, hpExp := Block20736.hpExp235789, ht := by decide },
  { original := ⟨20904, by norm_num⟩, p := 235789, hp := Block20736.hp235789, r := 163636, t := 159960, hrt := by decide, hc1 := Block20736.hc1235789, hpExp := Block20736.hpExp235789, ht := by decide },
  { original := ⟨20905, by norm_num⟩, p := 235811, hp := Block20736.hp235811, r := 42297, t := 121983, hrt := by decide, hc1 := Block20736.hc1235811, hpExp := Block20736.hpExp235811, ht := by decide },
  { original := ⟨20906, by norm_num⟩, p := 235811, hp := Block20736.hp235811, r := 124994, t := 138707, hrt := by decide, hc1 := Block20736.hc1235811, hpExp := Block20736.hpExp235811, ht := by decide },
  { original := ⟨20907, by norm_num⟩, p := 235811, hp := Block20736.hp235811, r := 156377, t := 210932, hrt := by decide, hc1 := Block20736.hc1235811, hpExp := Block20736.hpExp235811, ht := by decide },
  { original := ⟨20908, by norm_num⟩, p := 235813, hp := Block20736.hp235813, r := 200998, t := 47016, hrt := by decide, hc1 := Block20736.hc1235813, hpExp := Block20736.hpExp235813, ht := by decide },
  { original := ⟨20909, by norm_num⟩, p := 235849, hp := Block20736.hp235849, r := 193088, t := 105653, hrt := by decide, hc1 := Block20736.hc1235849, hpExp := Block20736.hpExp235849, ht := by decide },
  { original := ⟨20910, by norm_num⟩, p := 235871, hp := Block20736.hp235871, r := 190034, t := 84198, hrt := by decide, hc1 := Block20736.hc1235871, hpExp := Block20736.hpExp235871, ht := by decide },
  { original := ⟨20911, by norm_num⟩, p := 235877, hp := Block20736.hp235877, r := 23599, t := 103768, hrt := by decide, hc1 := Block20736.hc1235877, hpExp := Block20736.hpExp235877, ht := by decide },
  { original := ⟨20912, by norm_num⟩, p := 235877, hp := Block20736.hp235877, r := 116040, t := 209040, hrt := by decide, hc1 := Block20736.hc1235877, hpExp := Block20736.hpExp235877, ht := by decide },
  { original := ⟨20913, by norm_num⟩, p := 235877, hp := Block20736.hp235877, r := 183685, t := 158946, hrt := by decide, hc1 := Block20736.hc1235877, hpExp := Block20736.hpExp235877, ht := by decide },
  { original := ⟨20914, by norm_num⟩, p := 235891, hp := Block20736.hp235891, r := 128002, t := 175376, hrt := by decide, hc1 := Block20736.hc1235891, hpExp := Block20736.hpExp235891, ht := by decide },
  { original := ⟨20915, by norm_num⟩, p := 235891, hp := Block20736.hp235891, r := 174979, t := 176241, hrt := by decide, hc1 := Block20736.hc1235891, hpExp := Block20736.hpExp235891, ht := by decide },
  { original := ⟨20916, by norm_num⟩, p := 235891, hp := Block20736.hp235891, r := 200785, t := 120165, hrt := by decide, hc1 := Block20736.hc1235891, hpExp := Block20736.hpExp235891, ht := by decide },
  { original := ⟨20917, by norm_num⟩, p := 235919, hp := Block20736.hp235919, r := 142991, t := 110194, hrt := by decide, hc1 := Block20736.hc1235919, hpExp := Block20736.hpExp235919, ht := by decide },
  { original := ⟨20918, by norm_num⟩, p := 235967, hp := Block20736.hp235967, r := 90788, t := 135832, hrt := by decide, hc1 := Block20736.hc1235967, hpExp := Block20736.hpExp235967, ht := by decide },
  { original := ⟨20919, by norm_num⟩, p := 235967, hp := Block20736.hp235967, r := 132394, t := 34922, hrt := by decide, hc1 := Block20736.hc1235967, hpExp := Block20736.hpExp235967, ht := by decide },
  { original := ⟨20920, by norm_num⟩, p := 235967, hp := Block20736.hp235967, r := 161313, t := 65213, hrt := by decide, hc1 := Block20736.hc1235967, hpExp := Block20736.hpExp235967, ht := by decide },
  { original := ⟨20921, by norm_num⟩, p := 236017, hp := Block20736.hp236017, r := 130600, t := 159197, hrt := by decide, hc1 := Block20736.hc1236017, hpExp := Block20736.hpExp236017, ht := by decide },
  { original := ⟨20922, by norm_num⟩, p := 236021, hp := Block20736.hp236021, r := 98991, t := 183089, hrt := by decide, hc1 := Block20736.hc1236021, hpExp := Block20736.hpExp236021, ht := by decide },
  { original := ⟨20923, by norm_num⟩, p := 236053, hp := Block20736.hp236053, r := 154327, t := 235283, hrt := by decide, hc1 := Block20736.hc1236053, hpExp := Block20736.hpExp236053, ht := by decide },
  { original := ⟨20924, by norm_num⟩, p := 236069, hp := Block20736.hp236069, r := 94864, t := 150290, hrt := by decide, hc1 := Block20736.hc1236069, hpExp := Block20736.hpExp236069, ht := by decide },
  { original := ⟨20925, by norm_num⟩, p := 236107, hp := Block20736.hp236107, r := 33004, t := 22874, hrt := by decide, hc1 := Block20736.hc1236107, hpExp := Block20736.hpExp236107, ht := by decide },
  { original := ⟨20926, by norm_num⟩, p := 236129, hp := Block20736.hp236129, r := 175075, t := 89741, hrt := by decide, hc1 := Block20736.hc1236129, hpExp := Block20736.hpExp236129, ht := by decide },
  { original := ⟨20927, by norm_num⟩, p := 236153, hp := Block20736.hp236153, r := 230584, t := 99113, hrt := by decide, hc1 := Block20736.hc1236153, hpExp := Block20736.hpExp236153, ht := by decide },
  { original := ⟨20928, by norm_num⟩, p := 236167, hp := Block20736.hp236167, r := 98774, t := 76820, hrt := by decide, hc1 := Block20736.hc1236167, hpExp := Block20736.hpExp236167, ht := by decide },
  { original := ⟨20929, by norm_num⟩, p := 236207, hp := Block20736.hp236207, r := 119819, t := 82540, hrt := by decide, hc1 := Block20736.hc1236207, hpExp := Block20736.hpExp236207, ht := by decide },
  { original := ⟨20930, by norm_num⟩, p := 236231, hp := Block20736.hp236231, r := 183768, t := 60333, hrt := by decide, hc1 := Block20736.hc1236231, hpExp := Block20736.hpExp236231, ht := by decide },
  { original := ⟨20931, by norm_num⟩, p := 236261, hp := Block20736.hp236261, r := 124146, t := 92824, hrt := by decide, hc1 := Block20736.hc1236261, hpExp := Block20736.hpExp236261, ht := by decide },
  { original := ⟨20932, by norm_num⟩, p := 236287, hp := Block20736.hp236287, r := 11733, t := 133759, hrt := by decide, hc1 := Block20736.hc1236287, hpExp := Block20736.hpExp236287, ht := by decide },
  { original := ⟨20933, by norm_num⟩, p := 236293, hp := Block20736.hp236293, r := 33934, t := 44136, hrt := by decide, hc1 := Block20736.hc1236293, hpExp := Block20736.hpExp236293, ht := by decide },
  { original := ⟨20934, by norm_num⟩, p := 236293, hp := Block20736.hp236293, r := 155315, t := 88608, hrt := by decide, hc1 := Block20736.hc1236293, hpExp := Block20736.hpExp236293, ht := by decide },
  { original := ⟨20935, by norm_num⟩, p := 236293, hp := Block20736.hp236293, r := 165421, t := 103549, hrt := by decide, hc1 := Block20736.hc1236293, hpExp := Block20736.hpExp236293, ht := by decide },
  { original := ⟨20936, by norm_num⟩, p := 236297, hp := Block20736.hp236297, r := 166388, t := 105541, hrt := by decide, hc1 := Block20736.hc1236297, hpExp := Block20736.hpExp236297, ht := by decide },
  { original := ⟨20937, by norm_num⟩, p := 236377, hp := Block20736.hp236377, r := 45453, t := 203367, hrt := by decide, hc1 := Block20736.hc1236377, hpExp := Block20736.hpExp236377, ht := by decide },
  { original := ⟨20938, by norm_num⟩, p := 236377, hp := Block20736.hp236377, r := 211866, t := 91475, hrt := by decide, hc1 := Block20736.hc1236377, hpExp := Block20736.hpExp236377, ht := by decide },
  { original := ⟨20939, by norm_num⟩, p := 236377, hp := Block20736.hp236377, r := 215018, t := 177912, hrt := by decide, hc1 := Block20736.hc1236377, hpExp := Block20736.hpExp236377, ht := by decide },
  { original := ⟨20940, by norm_num⟩, p := 236399, hp := Block20736.hp236399, r := 67772, t := 18888, hrt := by decide, hc1 := Block20736.hc1236399, hpExp := Block20736.hpExp236399, ht := by decide },
  { original := ⟨20941, by norm_num⟩, p := 236429, hp := Block20736.hp236429, r := 209257, t := 64637, hrt := by decide, hc1 := Block20736.hc1236429, hpExp := Block20736.hpExp236429, ht := by decide },
  { original := ⟨20942, by norm_num⟩, p := 236449, hp := Block20736.hp236449, r := 90834, t := 168453, hrt := by decide, hc1 := Block20736.hc1236449, hpExp := Block20736.hpExp236449, ht := by decide },
  { original := ⟨20943, by norm_num⟩, p := 236471, hp := Block20736.hp236471, r := 60768, t := 181013, hrt := by decide, hc1 := Block20736.hc1236471, hpExp := Block20736.hpExp236471, ht := by decide },
  { original := ⟨20944, by norm_num⟩, p := 236477, hp := Block20736.hp236477, r := 137180, t := 104294, hrt := by decide, hc1 := Block20736.hc1236477, hpExp := Block20736.hpExp236477, ht := by decide },
  { original := ⟨20945, by norm_num⟩, p := 236479, hp := Block20736.hp236479, r := 71803, t := 183632, hrt := by decide, hc1 := Block20736.hc1236479, hpExp := Block20736.hpExp236479, ht := by decide },
  { original := ⟨20946, by norm_num⟩, p := 236519, hp := Block20736.hp236519, r := 21049, t := 151805, hrt := by decide, hc1 := Block20736.hc1236519, hpExp := Block20736.hpExp236519, ht := by decide },
  { original := ⟨20947, by norm_num⟩, p := 236519, hp := Block20736.hp236519, r := 47670, t := 231695, hrt := by decide, hc1 := Block20736.hc1236519, hpExp := Block20736.hpExp236519, ht := by decide },
  { original := ⟨20948, by norm_num⟩, p := 236519, hp := Block20736.hp236519, r := 174094, t := 89538, hrt := by decide, hc1 := Block20736.hc1236519, hpExp := Block20736.hpExp236519, ht := by decide },
  { original := ⟨20949, by norm_num⟩, p := 236549, hp := Block20736.hp236549, r := 81585, t := 154026, hrt := by decide, hc1 := Block20736.hc1236549, hpExp := Block20736.hpExp236549, ht := by decide },
  { original := ⟨20950, by norm_num⟩, p := 236563, hp := Block20736.hp236563, r := 211663, t := 202097, hrt := by decide, hc1 := Block20736.hc1236563, hpExp := Block20736.hpExp236563, ht := by decide },
  { original := ⟨20951, by norm_num⟩, p := 236627, hp := Block20736.hp236627, r := 69748, t := 107329, hrt := by decide, hc1 := Block20736.hc1236627, hpExp := Block20736.hpExp236627, ht := by decide },
  { original := ⟨20952, by norm_num⟩, p := 236641, hp := Block20736.hp236641, r := 30208, t := 153417, hrt := by decide, hc1 := Block20736.hc1236641, hpExp := Block20736.hpExp236641, ht := by decide },
  { original := ⟨20953, by norm_num⟩, p := 236641, hp := Block20736.hp236641, r := 48887, t := 22542, hrt := by decide, hc1 := Block20736.hc1236641, hpExp := Block20736.hpExp236641, ht := by decide },
  { original := ⟨20954, by norm_num⟩, p := 236641, hp := Block20736.hp236641, r := 232910, t := 60682, hrt := by decide, hc1 := Block20736.hc1236641, hpExp := Block20736.hpExp236641, ht := by decide },
  { original := ⟨20955, by norm_num⟩, p := 236653, hp := Block20736.hp236653, r := 52610, t := 164235, hrt := by decide, hc1 := Block20736.hc1236653, hpExp := Block20736.hpExp236653, ht := by decide },
  { original := ⟨20956, by norm_num⟩, p := 236659, hp := Block20736.hp236659, r := 12064, t := 67270, hrt := by decide, hc1 := Block20736.hc1236659, hpExp := Block20736.hpExp236659, ht := by decide },
  { original := ⟨20957, by norm_num⟩, p := 236659, hp := Block20736.hp236659, r := 47389, t := 204047, hrt := by decide, hc1 := Block20736.hc1236659, hpExp := Block20736.hpExp236659, ht := by decide },
  { original := ⟨20958, by norm_num⟩, p := 236659, hp := Block20736.hp236659, r := 108930, t := 202001, hrt := by decide, hc1 := Block20736.hc1236659, hpExp := Block20736.hpExp236659, ht := by decide },
  { original := ⟨20959, by norm_num⟩, p := 236699, hp := Block20736.hp236699, r := 5254, t := 108890, hrt := by decide, hc1 := Block20736.hc1236699, hpExp := Block20736.hpExp236699, ht := by decide },
  { original := ⟨20960, by norm_num⟩, p := 236699, hp := Block20736.hp236699, r := 27212, t := 83775, hrt := by decide, hc1 := Block20736.hc1236699, hpExp := Block20736.hpExp236699, ht := by decide },
  { original := ⟨20961, by norm_num⟩, p := 236699, hp := Block20736.hp236699, r := 119146, t := 44034, hrt := by decide, hc1 := Block20736.hc1236699, hpExp := Block20736.hpExp236699, ht := by decide },
  { original := ⟨20962, by norm_num⟩, p := 236701, hp := Block20736.hp236701, r := 29358, t := 129170, hrt := by decide, hc1 := Block20736.hc1236701, hpExp := Block20736.hpExp236701, ht := by decide },
  { original := ⟨20963, by norm_num⟩, p := 236707, hp := Block20736.hp236707, r := 174132, t := 196318, hrt := by decide, hc1 := Block20736.hc1236707, hpExp := Block20736.hpExp236707, ht := by decide },
  { original := ⟨20964, by norm_num⟩, p := 236713, hp := Block20736.hp236713, r := 108215, t := 100056, hrt := by decide, hc1 := Block20736.hc1236713, hpExp := Block20736.hpExp236713, ht := by decide },
  { original := ⟨20965, by norm_num⟩, p := 236723, hp := Block20736.hp236723, r := 89, t := 207303, hrt := by decide, hc1 := Block20736.hc1236723, hpExp := Block20736.hpExp236723, ht := by decide },
  { original := ⟨20966, by norm_num⟩, p := 236723, hp := Block20736.hp236723, r := 40778, t := 16468, hrt := by decide, hc1 := Block20736.hc1236723, hpExp := Block20736.hpExp236723, ht := by decide },
  { original := ⟨20967, by norm_num⟩, p := 236723, hp := Block20736.hp236723, r := 99503, t := 12952, hrt := by decide, hc1 := Block20736.hc1236723, hpExp := Block20736.hpExp236723, ht := by decide },
  { original := ⟨20968, by norm_num⟩, p := 236729, hp := Block20736.hp236729, r := 137784, t := 194619, hrt := by decide, hc1 := Block20736.hc1236729, hpExp := Block20736.hpExp236729, ht := by decide },
  { original := ⟨20969, by norm_num⟩, p := 236737, hp := Block20736.hp236737, r := 41850, t := 46885, hrt := by decide, hc1 := Block20736.hc1236737, hpExp := Block20736.hpExp236737, ht := by decide },
  { original := ⟨20970, by norm_num⟩, p := 236771, hp := Block20736.hp236771, r := 105441, t := 203412, hrt := by decide, hc1 := Block20736.hc1236771, hpExp := Block20736.hpExp236771, ht := by decide },
  { original := ⟨20971, by norm_num⟩, p := 236771, hp := Block20736.hp236771, r := 139698, t := 156937, hrt := by decide, hc1 := Block20736.hc1236771, hpExp := Block20736.hpExp236771, ht := by decide },
  { original := ⟨20972, by norm_num⟩, p := 236771, hp := Block20736.hp236771, r := 175391, t := 113193, hrt := by decide, hc1 := Block20736.hc1236771, hpExp := Block20736.hpExp236771, ht := by decide },
  { original := ⟨20973, by norm_num⟩, p := 236783, hp := Block20736.hp236783, r := 217877, t := 154518, hrt := by decide, hc1 := Block20736.hc1236783, hpExp := Block20736.hpExp236783, ht := by decide },
  { original := ⟨20974, by norm_num⟩, p := 236813, hp := Block20736.hp236813, r := 150018, t := 176190, hrt := by decide, hc1 := Block20736.hc1236813, hpExp := Block20736.hpExp236813, ht := by decide },
  { original := ⟨20975, by norm_num⟩, p := 236869, hp := Block20736.hp236869, r := 72015, t := 93446, hrt := by decide, hc1 := Block20736.hc1236869, hpExp := Block20736.hpExp236869, ht := by decide },
  { original := ⟨20976, by norm_num⟩, p := 236869, hp := Block20736.hp236869, r := 90848, t := 49780, hrt := by decide, hc1 := Block20736.hc1236869, hpExp := Block20736.hpExp236869, ht := by decide },
  { original := ⟨20977, by norm_num⟩, p := 236869, hp := Block20736.hp236869, r := 203850, t := 93643, hrt := by decide, hc1 := Block20736.hc1236869, hpExp := Block20736.hpExp236869, ht := by decide },
  { original := ⟨20978, by norm_num⟩, p := 236879, hp := Block20736.hp236879, r := 32308, t := 176565, hrt := by decide, hc1 := Block20736.hc1236879, hpExp := Block20736.hpExp236879, ht := by decide },
  { original := ⟨20979, by norm_num⟩, p := 236893, hp := Block20736.hp236893, r := 25432, t := 195056, hrt := by decide, hc1 := Block20736.hc1236893, hpExp := Block20736.hpExp236893, ht := by decide },
  { original := ⟨20980, by norm_num⟩, p := 236897, hp := Block20736.hp236897, r := 105032, t := 225567, hrt := by decide, hc1 := Block20736.hc1236897, hpExp := Block20736.hpExp236897, ht := by decide },
  { original := ⟨20981, by norm_num⟩, p := 236909, hp := Block20736.hp236909, r := 13178, t := 175250, hrt := by decide, hc1 := Block20736.hc1236909, hpExp := Block20736.hpExp236909, ht := by decide },
  { original := ⟨20982, by norm_num⟩, p := 236909, hp := Block20736.hp236909, r := 26889, t := 129686, hrt := by decide, hc1 := Block20736.hc1236909, hpExp := Block20736.hpExp236909, ht := by decide },
  { original := ⟨20983, by norm_num⟩, p := 236909, hp := Block20736.hp236909, r := 166815, t := 168882, hrt := by decide, hc1 := Block20736.hc1236909, hpExp := Block20736.hpExp236909, ht := by decide },
  { original := ⟨20984, by norm_num⟩, p := 236947, hp := Block20736.hp236947, r := 9803, t := 45008, hrt := by decide, hc1 := Block20736.hc1236947, hpExp := Block20736.hpExp236947, ht := by decide },
  { original := ⟨20985, by norm_num⟩, p := 236983, hp := Block20736.hp236983, r := 129192, t := 139871, hrt := by decide, hc1 := Block20736.hc1236983, hpExp := Block20736.hpExp236983, ht := by decide },
  { original := ⟨20986, by norm_num⟩, p := 237043, hp := Block20736.hp237043, r := 37865, t := 7730, hrt := by decide, hc1 := Block20736.hc1237043, hpExp := Block20736.hpExp237043, ht := by decide },
  { original := ⟨20987, by norm_num⟩, p := 237053, hp := Block20736.hp237053, r := 229143, t := 184547, hrt := by decide, hc1 := Block20736.hc1237053, hpExp := Block20736.hpExp237053, ht := by decide },
  { original := ⟨20988, by norm_num⟩, p := 237067, hp := Block20736.hp237067, r := 204464, t := 71184, hrt := by decide, hc1 := Block20736.hc1237067, hpExp := Block20736.hpExp237067, ht := by decide },
  { original := ⟨20989, by norm_num⟩, p := 237071, hp := Block20736.hp237071, r := 189233, t := 19372, hrt := by decide, hc1 := Block20736.hc1237071, hpExp := Block20736.hpExp237071, ht := by decide },
  { original := ⟨20990, by norm_num⟩, p := 237073, hp := Block20736.hp237073, r := 119059, t := 104424, hrt := by decide, hc1 := Block20736.hc1237073, hpExp := Block20736.hpExp237073, ht := by decide },
  { original := ⟨20991, by norm_num⟩, p := 237089, hp := Block20736.hp237089, r := 23973, t := 2314, hrt := by decide, hc1 := Block20736.hc1237089, hpExp := Block20736.hpExp237089, ht := by decide },
  { original := ⟨20992, by norm_num⟩, p := 237137, hp := Block20736.hp237137, r := 221175, t := 8138, hrt := by decide, hc1 := Block20736.hc1237137, hpExp := Block20736.hpExp237137, ht := by decide },
  { original := ⟨20993, by norm_num⟩, p := 237143, hp := Block20736.hp237143, r := 11829, t := 45150, hrt := by decide, hc1 := Block20736.hc1237143, hpExp := Block20736.hpExp237143, ht := by decide },
  { original := ⟨20994, by norm_num⟩, p := 237143, hp := Block20736.hp237143, r := 46089, t := 113207, hrt := by decide, hc1 := Block20736.hc1237143, hpExp := Block20736.hpExp237143, ht := by decide },
  { original := ⟨20995, by norm_num⟩, p := 237143, hp := Block20736.hp237143, r := 148380, t := 78786, hrt := by decide, hc1 := Block20736.hc1237143, hpExp := Block20736.hpExp237143, ht := by decide },
  { original := ⟨20996, by norm_num⟩, p := 237157, hp := Block20736.hp237157, r := 149238, t := 163408, hrt := by decide, hc1 := Block20736.hc1237157, hpExp := Block20736.hpExp237157, ht := by decide },
  { original := ⟨20997, by norm_num⟩, p := 237161, hp := Block20736.hp237161, r := 124973, t := 84721, hrt := by decide, hc1 := Block20736.hc1237161, hpExp := Block20736.hpExp237161, ht := by decide },
  { original := ⟨20998, by norm_num⟩, p := 237163, hp := Block20736.hp237163, r := 23243, t := 27709, hrt := by decide, hc1 := Block20736.hc1237163, hpExp := Block20736.hpExp237163, ht := by decide },
  { original := ⟨20999, by norm_num⟩, p := 237163, hp := Block20736.hp237163, r := 139473, t := 178161, hrt := by decide, hc1 := Block20736.hc1237163, hpExp := Block20736.hpExp237163, ht := by decide },
  { original := ⟨21000, by norm_num⟩, p := 237163, hp := Block20736.hp237163, r := 183595, t := 31293, hrt := by decide, hc1 := Block20736.hc1237163, hpExp := Block20736.hpExp237163, ht := by decide },
  { original := ⟨21001, by norm_num⟩, p := 237173, hp := Block20736.hp237173, r := 162404, t := 79449, hrt := by decide, hc1 := Block20736.hc1237173, hpExp := Block20736.hpExp237173, ht := by decide },
  { original := ⟨21002, by norm_num⟩, p := 237217, hp := Block20736.hp237217, r := 226291, t := 81132, hrt := by decide, hc1 := Block20736.hc1237217, hpExp := Block20736.hpExp237217, ht := by decide },
  { original := ⟨21003, by norm_num⟩, p := 237257, hp := Block20736.hp237257, r := 208078, t := 107196, hrt := by decide, hc1 := Block20736.hc1237257, hpExp := Block20736.hpExp237257, ht := by decide },
  { original := ⟨21004, by norm_num⟩, p := 237271, hp := Block20736.hp237271, r := 60682, t := 143331, hrt := by decide, hc1 := Block20736.hc1237271, hpExp := Block20736.hpExp237271, ht := by decide },
  { original := ⟨21005, by norm_num⟩, p := 237271, hp := Block20736.hp237271, r := 151426, t := 187541, hrt := by decide, hc1 := Block20736.hc1237271, hpExp := Block20736.hpExp237271, ht := by decide },
  { original := ⟨21006, by norm_num⟩, p := 237271, hp := Block20736.hp237271, r := 166215, t := 143670, hrt := by decide, hc1 := Block20736.hc1237271, hpExp := Block20736.hpExp237271, ht := by decide },
  { original := ⟨21007, by norm_num⟩, p := 237287, hp := Block20736.hp237287, r := 108991, t := 106735, hrt := by decide, hc1 := Block20736.hc1237287, hpExp := Block20736.hpExp237287, ht := by decide },
  { original := ⟨21008, by norm_num⟩, p := 237301, hp := Block20736.hp237301, r := 63758, t := 122390, hrt := by decide, hc1 := Block20736.hc1237301, hpExp := Block20736.hpExp237301, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime20736 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert20736 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert20736_original : CertSeq 20736 cert20736 := by intro i; fin_cases i <;> rfl

theorem cert20736_rawRoot (i : Fin 256) : rawEval (cert20736 i).p (cert20736 i).r = 0 := by
  exact cert_rawRoot (cert20736 i)

@[simp] theorem prime20736_absNorm (i : Fin 256) :
    (prime20736 i).asIdeal.absNorm = (cert20736 i).p := by
  simp [prime20736]

@[simp] theorem prime20736_inertiaDeg (i : Fin 256) :
    (prime20736 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime20736]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert20736_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert20736_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20736_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime20736_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
