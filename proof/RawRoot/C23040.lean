import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block23040
theorem hp262567 : Nat.Prime 262567 := by norm_num
theorem hc1262567 : (K28Cubic.c1 : ZMod 262567) ≠ 0 := by decide
theorem hpExp262567 : ¬ 262567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262583 : Nat.Prime 262583 := by norm_num
theorem hc1262583 : (K28Cubic.c1 : ZMod 262583) ≠ 0 := by decide
theorem hpExp262583 : ¬ 262583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262597 : Nat.Prime 262597 := by norm_num
theorem hc1262597 : (K28Cubic.c1 : ZMod 262597) ≠ 0 := by decide
theorem hpExp262597 : ¬ 262597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262621 : Nat.Prime 262621 := by norm_num
theorem hc1262621 : (K28Cubic.c1 : ZMod 262621) ≠ 0 := by decide
theorem hpExp262621 : ¬ 262621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262627 : Nat.Prime 262627 := by norm_num
theorem hc1262627 : (K28Cubic.c1 : ZMod 262627) ≠ 0 := by decide
theorem hpExp262627 : ¬ 262627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262643 : Nat.Prime 262643 := by norm_num
theorem hc1262643 : (K28Cubic.c1 : ZMod 262643) ≠ 0 := by decide
theorem hpExp262643 : ¬ 262643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262649 : Nat.Prime 262649 := by norm_num
theorem hc1262649 : (K28Cubic.c1 : ZMod 262649) ≠ 0 := by decide
theorem hpExp262649 : ¬ 262649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262657 : Nat.Prime 262657 := by norm_num
theorem hc1262657 : (K28Cubic.c1 : ZMod 262657) ≠ 0 := by decide
theorem hpExp262657 : ¬ 262657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262693 : Nat.Prime 262693 := by norm_num
theorem hc1262693 : (K28Cubic.c1 : ZMod 262693) ≠ 0 := by decide
theorem hpExp262693 : ¬ 262693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262723 : Nat.Prime 262723 := by norm_num
theorem hc1262723 : (K28Cubic.c1 : ZMod 262723) ≠ 0 := by decide
theorem hpExp262723 : ¬ 262723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262747 : Nat.Prime 262747 := by norm_num
theorem hc1262747 : (K28Cubic.c1 : ZMod 262747) ≠ 0 := by decide
theorem hpExp262747 : ¬ 262747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262783 : Nat.Prime 262783 := by norm_num
theorem hc1262783 : (K28Cubic.c1 : ZMod 262783) ≠ 0 := by decide
theorem hpExp262783 : ¬ 262783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262807 : Nat.Prime 262807 := by norm_num
theorem hc1262807 : (K28Cubic.c1 : ZMod 262807) ≠ 0 := by decide
theorem hpExp262807 : ¬ 262807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262819 : Nat.Prime 262819 := by norm_num
theorem hc1262819 : (K28Cubic.c1 : ZMod 262819) ≠ 0 := by decide
theorem hpExp262819 : ¬ 262819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262853 : Nat.Prime 262853 := by norm_num
theorem hc1262853 : (K28Cubic.c1 : ZMod 262853) ≠ 0 := by decide
theorem hpExp262853 : ¬ 262853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262897 : Nat.Prime 262897 := by norm_num
theorem hc1262897 : (K28Cubic.c1 : ZMod 262897) ≠ 0 := by decide
theorem hpExp262897 : ¬ 262897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262937 : Nat.Prime 262937 := by norm_num
theorem hc1262937 : (K28Cubic.c1 : ZMod 262937) ≠ 0 := by decide
theorem hpExp262937 : ¬ 262937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp262981 : Nat.Prime 262981 := by norm_num
theorem hc1262981 : (K28Cubic.c1 : ZMod 262981) ≠ 0 := by decide
theorem hpExp262981 : ¬ 262981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 262981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263023 : Nat.Prime 263023 := by norm_num
theorem hc1263023 : (K28Cubic.c1 : ZMod 263023) ≠ 0 := by decide
theorem hpExp263023 : ¬ 263023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263047 : Nat.Prime 263047 := by norm_num
theorem hc1263047 : (K28Cubic.c1 : ZMod 263047) ≠ 0 := by decide
theorem hpExp263047 : ¬ 263047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263063 : Nat.Prime 263063 := by norm_num
theorem hc1263063 : (K28Cubic.c1 : ZMod 263063) ≠ 0 := by decide
theorem hpExp263063 : ¬ 263063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263077 : Nat.Prime 263077 := by norm_num
theorem hc1263077 : (K28Cubic.c1 : ZMod 263077) ≠ 0 := by decide
theorem hpExp263077 : ¬ 263077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263083 : Nat.Prime 263083 := by norm_num
theorem hc1263083 : (K28Cubic.c1 : ZMod 263083) ≠ 0 := by decide
theorem hpExp263083 : ¬ 263083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263089 : Nat.Prime 263089 := by norm_num
theorem hc1263089 : (K28Cubic.c1 : ZMod 263089) ≠ 0 := by decide
theorem hpExp263089 : ¬ 263089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263101 : Nat.Prime 263101 := by norm_num
theorem hc1263101 : (K28Cubic.c1 : ZMod 263101) ≠ 0 := by decide
theorem hpExp263101 : ¬ 263101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263111 : Nat.Prime 263111 := by norm_num
theorem hc1263111 : (K28Cubic.c1 : ZMod 263111) ≠ 0 := by decide
theorem hpExp263111 : ¬ 263111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263119 : Nat.Prime 263119 := by norm_num
theorem hc1263119 : (K28Cubic.c1 : ZMod 263119) ≠ 0 := by decide
theorem hpExp263119 : ¬ 263119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263129 : Nat.Prime 263129 := by norm_num
theorem hc1263129 : (K28Cubic.c1 : ZMod 263129) ≠ 0 := by decide
theorem hpExp263129 : ¬ 263129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263167 : Nat.Prime 263167 := by norm_num
theorem hc1263167 : (K28Cubic.c1 : ZMod 263167) ≠ 0 := by decide
theorem hpExp263167 : ¬ 263167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263183 : Nat.Prime 263183 := by norm_num
theorem hc1263183 : (K28Cubic.c1 : ZMod 263183) ≠ 0 := by decide
theorem hpExp263183 : ¬ 263183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263201 : Nat.Prime 263201 := by norm_num
theorem hc1263201 : (K28Cubic.c1 : ZMod 263201) ≠ 0 := by decide
theorem hpExp263201 : ¬ 263201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263213 : Nat.Prime 263213 := by norm_num
theorem hc1263213 : (K28Cubic.c1 : ZMod 263213) ≠ 0 := by decide
theorem hpExp263213 : ¬ 263213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263257 : Nat.Prime 263257 := by norm_num
theorem hc1263257 : (K28Cubic.c1 : ZMod 263257) ≠ 0 := by decide
theorem hpExp263257 : ¬ 263257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263269 : Nat.Prime 263269 := by norm_num
theorem hc1263269 : (K28Cubic.c1 : ZMod 263269) ≠ 0 := by decide
theorem hpExp263269 : ¬ 263269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263293 : Nat.Prime 263293 := by norm_num
theorem hc1263293 : (K28Cubic.c1 : ZMod 263293) ≠ 0 := by decide
theorem hpExp263293 : ¬ 263293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263303 : Nat.Prime 263303 := by norm_num
theorem hc1263303 : (K28Cubic.c1 : ZMod 263303) ≠ 0 := by decide
theorem hpExp263303 : ¬ 263303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263323 : Nat.Prime 263323 := by norm_num
theorem hc1263323 : (K28Cubic.c1 : ZMod 263323) ≠ 0 := by decide
theorem hpExp263323 : ¬ 263323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263369 : Nat.Prime 263369 := by norm_num
theorem hc1263369 : (K28Cubic.c1 : ZMod 263369) ≠ 0 := by decide
theorem hpExp263369 : ¬ 263369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263383 : Nat.Prime 263383 := by norm_num
theorem hc1263383 : (K28Cubic.c1 : ZMod 263383) ≠ 0 := by decide
theorem hpExp263383 : ¬ 263383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263387 : Nat.Prime 263387 := by norm_num
theorem hc1263387 : (K28Cubic.c1 : ZMod 263387) ≠ 0 := by decide
theorem hpExp263387 : ¬ 263387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263399 : Nat.Prime 263399 := by norm_num
theorem hc1263399 : (K28Cubic.c1 : ZMod 263399) ≠ 0 := by decide
theorem hpExp263399 : ¬ 263399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263401 : Nat.Prime 263401 := by norm_num
theorem hc1263401 : (K28Cubic.c1 : ZMod 263401) ≠ 0 := by decide
theorem hpExp263401 : ¬ 263401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263503 : Nat.Prime 263503 := by norm_num
theorem hc1263503 : (K28Cubic.c1 : ZMod 263503) ≠ 0 := by decide
theorem hpExp263503 : ¬ 263503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263513 : Nat.Prime 263513 := by norm_num
theorem hc1263513 : (K28Cubic.c1 : ZMod 263513) ≠ 0 := by decide
theorem hpExp263513 : ¬ 263513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263519 : Nat.Prime 263519 := by norm_num
theorem hc1263519 : (K28Cubic.c1 : ZMod 263519) ≠ 0 := by decide
theorem hpExp263519 : ¬ 263519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263521 : Nat.Prime 263521 := by norm_num
theorem hc1263521 : (K28Cubic.c1 : ZMod 263521) ≠ 0 := by decide
theorem hpExp263521 : ¬ 263521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263533 : Nat.Prime 263533 := by norm_num
theorem hc1263533 : (K28Cubic.c1 : ZMod 263533) ≠ 0 := by decide
theorem hpExp263533 : ¬ 263533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263537 : Nat.Prime 263537 := by norm_num
theorem hc1263537 : (K28Cubic.c1 : ZMod 263537) ≠ 0 := by decide
theorem hpExp263537 : ¬ 263537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263561 : Nat.Prime 263561 := by norm_num
theorem hc1263561 : (K28Cubic.c1 : ZMod 263561) ≠ 0 := by decide
theorem hpExp263561 : ¬ 263561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263567 : Nat.Prime 263567 := by norm_num
theorem hc1263567 : (K28Cubic.c1 : ZMod 263567) ≠ 0 := by decide
theorem hpExp263567 : ¬ 263567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263591 : Nat.Prime 263591 := by norm_num
theorem hc1263591 : (K28Cubic.c1 : ZMod 263591) ≠ 0 := by decide
theorem hpExp263591 : ¬ 263591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263597 : Nat.Prime 263597 := by norm_num
theorem hc1263597 : (K28Cubic.c1 : ZMod 263597) ≠ 0 := by decide
theorem hpExp263597 : ¬ 263597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263609 : Nat.Prime 263609 := by norm_num
theorem hc1263609 : (K28Cubic.c1 : ZMod 263609) ≠ 0 := by decide
theorem hpExp263609 : ¬ 263609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263621 : Nat.Prime 263621 := by norm_num
theorem hc1263621 : (K28Cubic.c1 : ZMod 263621) ≠ 0 := by decide
theorem hpExp263621 : ¬ 263621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263729 : Nat.Prime 263729 := by norm_num
theorem hc1263729 : (K28Cubic.c1 : ZMod 263729) ≠ 0 := by decide
theorem hpExp263729 : ¬ 263729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263737 : Nat.Prime 263737 := by norm_num
theorem hc1263737 : (K28Cubic.c1 : ZMod 263737) ≠ 0 := by decide
theorem hpExp263737 : ¬ 263737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263761 : Nat.Prime 263761 := by norm_num
theorem hc1263761 : (K28Cubic.c1 : ZMod 263761) ≠ 0 := by decide
theorem hpExp263761 : ¬ 263761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263803 : Nat.Prime 263803 := by norm_num
theorem hc1263803 : (K28Cubic.c1 : ZMod 263803) ≠ 0 := by decide
theorem hpExp263803 : ¬ 263803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263819 : Nat.Prime 263819 := by norm_num
theorem hc1263819 : (K28Cubic.c1 : ZMod 263819) ≠ 0 := by decide
theorem hpExp263819 : ¬ 263819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263821 : Nat.Prime 263821 := by norm_num
theorem hc1263821 : (K28Cubic.c1 : ZMod 263821) ≠ 0 := by decide
theorem hpExp263821 : ¬ 263821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263827 : Nat.Prime 263827 := by norm_num
theorem hc1263827 : (K28Cubic.c1 : ZMod 263827) ≠ 0 := by decide
theorem hpExp263827 : ¬ 263827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263849 : Nat.Prime 263849 := by norm_num
theorem hc1263849 : (K28Cubic.c1 : ZMod 263849) ≠ 0 := by decide
theorem hpExp263849 : ¬ 263849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263863 : Nat.Prime 263863 := by norm_num
theorem hc1263863 : (K28Cubic.c1 : ZMod 263863) ≠ 0 := by decide
theorem hpExp263863 : ¬ 263863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263867 : Nat.Prime 263867 := by norm_num
theorem hc1263867 : (K28Cubic.c1 : ZMod 263867) ≠ 0 := by decide
theorem hpExp263867 : ¬ 263867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263869 : Nat.Prime 263869 := by norm_num
theorem hc1263869 : (K28Cubic.c1 : ZMod 263869) ≠ 0 := by decide
theorem hpExp263869 : ¬ 263869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263881 : Nat.Prime 263881 := by norm_num
theorem hc1263881 : (K28Cubic.c1 : ZMod 263881) ≠ 0 := by decide
theorem hpExp263881 : ¬ 263881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263899 : Nat.Prime 263899 := by norm_num
theorem hc1263899 : (K28Cubic.c1 : ZMod 263899) ≠ 0 := by decide
theorem hpExp263899 : ¬ 263899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263909 : Nat.Prime 263909 := by norm_num
theorem hc1263909 : (K28Cubic.c1 : ZMod 263909) ≠ 0 := by decide
theorem hpExp263909 : ¬ 263909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263927 : Nat.Prime 263927 := by norm_num
theorem hc1263927 : (K28Cubic.c1 : ZMod 263927) ≠ 0 := by decide
theorem hpExp263927 : ¬ 263927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263933 : Nat.Prime 263933 := by norm_num
theorem hc1263933 : (K28Cubic.c1 : ZMod 263933) ≠ 0 := by decide
theorem hpExp263933 : ¬ 263933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263941 : Nat.Prime 263941 := by norm_num
theorem hc1263941 : (K28Cubic.c1 : ZMod 263941) ≠ 0 := by decide
theorem hpExp263941 : ¬ 263941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263951 : Nat.Prime 263951 := by norm_num
theorem hc1263951 : (K28Cubic.c1 : ZMod 263951) ≠ 0 := by decide
theorem hpExp263951 : ¬ 263951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp263953 : Nat.Prime 263953 := by norm_num
theorem hc1263953 : (K28Cubic.c1 : ZMod 263953) ≠ 0 := by decide
theorem hpExp263953 : ¬ 263953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264007 : Nat.Prime 264007 := by norm_num
theorem hc1264007 : (K28Cubic.c1 : ZMod 264007) ≠ 0 := by decide
theorem hpExp264007 : ¬ 264007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264013 : Nat.Prime 264013 := by norm_num
theorem hc1264013 : (K28Cubic.c1 : ZMod 264013) ≠ 0 := by decide
theorem hpExp264013 : ¬ 264013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264031 : Nat.Prime 264031 := by norm_num
theorem hc1264031 : (K28Cubic.c1 : ZMod 264031) ≠ 0 := by decide
theorem hpExp264031 : ¬ 264031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264053 : Nat.Prime 264053 := by norm_num
theorem hc1264053 : (K28Cubic.c1 : ZMod 264053) ≠ 0 := by decide
theorem hpExp264053 : ¬ 264053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264059 : Nat.Prime 264059 := by norm_num
theorem hc1264059 : (K28Cubic.c1 : ZMod 264059) ≠ 0 := by decide
theorem hpExp264059 : ¬ 264059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264083 : Nat.Prime 264083 := by norm_num
theorem hc1264083 : (K28Cubic.c1 : ZMod 264083) ≠ 0 := by decide
theorem hpExp264083 : ¬ 264083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264113 : Nat.Prime 264113 := by norm_num
theorem hc1264113 : (K28Cubic.c1 : ZMod 264113) ≠ 0 := by decide
theorem hpExp264113 : ¬ 264113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264127 : Nat.Prime 264127 := by norm_num
theorem hc1264127 : (K28Cubic.c1 : ZMod 264127) ≠ 0 := by decide
theorem hpExp264127 : ¬ 264127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264167 : Nat.Prime 264167 := by norm_num
theorem hc1264167 : (K28Cubic.c1 : ZMod 264167) ≠ 0 := by decide
theorem hpExp264167 : ¬ 264167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264169 : Nat.Prime 264169 := by norm_num
theorem hc1264169 : (K28Cubic.c1 : ZMod 264169) ≠ 0 := by decide
theorem hpExp264169 : ¬ 264169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264221 : Nat.Prime 264221 := by norm_num
theorem hc1264221 : (K28Cubic.c1 : ZMod 264221) ≠ 0 := by decide
theorem hpExp264221 : ¬ 264221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264263 : Nat.Prime 264263 := by norm_num
theorem hc1264263 : (K28Cubic.c1 : ZMod 264263) ≠ 0 := by decide
theorem hpExp264263 : ¬ 264263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264269 : Nat.Prime 264269 := by norm_num
theorem hc1264269 : (K28Cubic.c1 : ZMod 264269) ≠ 0 := by decide
theorem hpExp264269 : ¬ 264269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264289 : Nat.Prime 264289 := by norm_num
theorem hc1264289 : (K28Cubic.c1 : ZMod 264289) ≠ 0 := by decide
theorem hpExp264289 : ¬ 264289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264343 : Nat.Prime 264343 := by norm_num
theorem hc1264343 : (K28Cubic.c1 : ZMod 264343) ≠ 0 := by decide
theorem hpExp264343 : ¬ 264343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264371 : Nat.Prime 264371 := by norm_num
theorem hc1264371 : (K28Cubic.c1 : ZMod 264371) ≠ 0 := by decide
theorem hpExp264371 : ¬ 264371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264391 : Nat.Prime 264391 := by norm_num
theorem hc1264391 : (K28Cubic.c1 : ZMod 264391) ≠ 0 := by decide
theorem hpExp264391 : ¬ 264391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264443 : Nat.Prime 264443 := by norm_num
theorem hc1264443 : (K28Cubic.c1 : ZMod 264443) ≠ 0 := by decide
theorem hpExp264443 : ¬ 264443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264487 : Nat.Prime 264487 := by norm_num
theorem hc1264487 : (K28Cubic.c1 : ZMod 264487) ≠ 0 := by decide
theorem hpExp264487 : ¬ 264487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264529 : Nat.Prime 264529 := by norm_num
theorem hc1264529 : (K28Cubic.c1 : ZMod 264529) ≠ 0 := by decide
theorem hpExp264529 : ¬ 264529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264553 : Nat.Prime 264553 := by norm_num
theorem hc1264553 : (K28Cubic.c1 : ZMod 264553) ≠ 0 := by decide
theorem hpExp264553 : ¬ 264553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264577 : Nat.Prime 264577 := by norm_num
theorem hc1264577 : (K28Cubic.c1 : ZMod 264577) ≠ 0 := by decide
theorem hpExp264577 : ¬ 264577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264601 : Nat.Prime 264601 := by norm_num
theorem hc1264601 : (K28Cubic.c1 : ZMod 264601) ≠ 0 := by decide
theorem hpExp264601 : ¬ 264601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264637 : Nat.Prime 264637 := by norm_num
theorem hc1264637 : (K28Cubic.c1 : ZMod 264637) ≠ 0 := by decide
theorem hpExp264637 : ¬ 264637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264643 : Nat.Prime 264643 := by norm_num
theorem hc1264643 : (K28Cubic.c1 : ZMod 264643) ≠ 0 := by decide
theorem hpExp264643 : ¬ 264643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264731 : Nat.Prime 264731 := by norm_num
theorem hc1264731 : (K28Cubic.c1 : ZMod 264731) ≠ 0 := by decide
theorem hpExp264731 : ¬ 264731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264749 : Nat.Prime 264749 := by norm_num
theorem hc1264749 : (K28Cubic.c1 : ZMod 264749) ≠ 0 := by decide
theorem hpExp264749 : ¬ 264749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264757 : Nat.Prime 264757 := by norm_num
theorem hc1264757 : (K28Cubic.c1 : ZMod 264757) ≠ 0 := by decide
theorem hpExp264757 : ¬ 264757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264763 : Nat.Prime 264763 := by norm_num
theorem hc1264763 : (K28Cubic.c1 : ZMod 264763) ≠ 0 := by decide
theorem hpExp264763 : ¬ 264763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264769 : Nat.Prime 264769 := by norm_num
theorem hc1264769 : (K28Cubic.c1 : ZMod 264769) ≠ 0 := by decide
theorem hpExp264769 : ¬ 264769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264791 : Nat.Prime 264791 := by norm_num
theorem hc1264791 : (K28Cubic.c1 : ZMod 264791) ≠ 0 := by decide
theorem hpExp264791 : ¬ 264791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264827 : Nat.Prime 264827 := by norm_num
theorem hc1264827 : (K28Cubic.c1 : ZMod 264827) ≠ 0 := by decide
theorem hpExp264827 : ¬ 264827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264829 : Nat.Prime 264829 := by norm_num
theorem hc1264829 : (K28Cubic.c1 : ZMod 264829) ≠ 0 := by decide
theorem hpExp264829 : ¬ 264829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264889 : Nat.Prime 264889 := by norm_num
theorem hc1264889 : (K28Cubic.c1 : ZMod 264889) ≠ 0 := by decide
theorem hpExp264889 : ¬ 264889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264893 : Nat.Prime 264893 := by norm_num
theorem hc1264893 : (K28Cubic.c1 : ZMod 264893) ≠ 0 := by decide
theorem hpExp264893 : ¬ 264893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264899 : Nat.Prime 264899 := by norm_num
theorem hc1264899 : (K28Cubic.c1 : ZMod 264899) ≠ 0 := by decide
theorem hpExp264899 : ¬ 264899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264919 : Nat.Prime 264919 := by norm_num
theorem hc1264919 : (K28Cubic.c1 : ZMod 264919) ≠ 0 := by decide
theorem hpExp264919 : ¬ 264919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264931 : Nat.Prime 264931 := by norm_num
theorem hc1264931 : (K28Cubic.c1 : ZMod 264931) ≠ 0 := by decide
theorem hpExp264931 : ¬ 264931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264949 : Nat.Prime 264949 := by norm_num
theorem hc1264949 : (K28Cubic.c1 : ZMod 264949) ≠ 0 := by decide
theorem hpExp264949 : ¬ 264949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264959 : Nat.Prime 264959 := by norm_num
theorem hc1264959 : (K28Cubic.c1 : ZMod 264959) ≠ 0 := by decide
theorem hpExp264959 : ¬ 264959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264961 : Nat.Prime 264961 := by norm_num
theorem hc1264961 : (K28Cubic.c1 : ZMod 264961) ≠ 0 := by decide
theorem hpExp264961 : ¬ 264961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264977 : Nat.Prime 264977 := by norm_num
theorem hc1264977 : (K28Cubic.c1 : ZMod 264977) ≠ 0 := by decide
theorem hpExp264977 : ¬ 264977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264991 : Nat.Prime 264991 := by norm_num
theorem hc1264991 : (K28Cubic.c1 : ZMod 264991) ≠ 0 := by decide
theorem hpExp264991 : ¬ 264991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp264997 : Nat.Prime 264997 := by norm_num
theorem hc1264997 : (K28Cubic.c1 : ZMod 264997) ≠ 0 := by decide
theorem hpExp264997 : ¬ 264997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 264997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265079 : Nat.Prime 265079 := by norm_num
theorem hc1265079 : (K28Cubic.c1 : ZMod 265079) ≠ 0 := by decide
theorem hpExp265079 : ¬ 265079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265091 : Nat.Prime 265091 := by norm_num
theorem hc1265091 : (K28Cubic.c1 : ZMod 265091) ≠ 0 := by decide
theorem hpExp265091 : ¬ 265091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265093 : Nat.Prime 265093 := by norm_num
theorem hc1265093 : (K28Cubic.c1 : ZMod 265093) ≠ 0 := by decide
theorem hpExp265093 : ¬ 265093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265117 : Nat.Prime 265117 := by norm_num
theorem hc1265117 : (K28Cubic.c1 : ZMod 265117) ≠ 0 := by decide
theorem hpExp265117 : ¬ 265117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265123 : Nat.Prime 265123 := by norm_num
theorem hc1265123 : (K28Cubic.c1 : ZMod 265123) ≠ 0 := by decide
theorem hpExp265123 : ¬ 265123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265141 : Nat.Prime 265141 := by norm_num
theorem hc1265141 : (K28Cubic.c1 : ZMod 265141) ≠ 0 := by decide
theorem hpExp265141 : ¬ 265141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265163 : Nat.Prime 265163 := by norm_num
theorem hc1265163 : (K28Cubic.c1 : ZMod 265163) ≠ 0 := by decide
theorem hpExp265163 : ¬ 265163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265193 : Nat.Prime 265193 := by norm_num
theorem hc1265193 : (K28Cubic.c1 : ZMod 265193) ≠ 0 := by decide
theorem hpExp265193 : ¬ 265193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265231 : Nat.Prime 265231 := by norm_num
theorem hc1265231 : (K28Cubic.c1 : ZMod 265231) ≠ 0 := by decide
theorem hpExp265231 : ¬ 265231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265241 : Nat.Prime 265241 := by norm_num
theorem hc1265241 : (K28Cubic.c1 : ZMod 265241) ≠ 0 := by decide
theorem hpExp265241 : ¬ 265241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265249 : Nat.Prime 265249 := by norm_num
theorem hc1265249 : (K28Cubic.c1 : ZMod 265249) ≠ 0 := by decide
theorem hpExp265249 : ¬ 265249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265261 : Nat.Prime 265261 := by norm_num
theorem hc1265261 : (K28Cubic.c1 : ZMod 265261) ≠ 0 := by decide
theorem hpExp265261 : ¬ 265261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265273 : Nat.Prime 265273 := by norm_num
theorem hc1265273 : (K28Cubic.c1 : ZMod 265273) ≠ 0 := by decide
theorem hpExp265273 : ¬ 265273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265277 : Nat.Prime 265277 := by norm_num
theorem hc1265277 : (K28Cubic.c1 : ZMod 265277) ≠ 0 := by decide
theorem hpExp265277 : ¬ 265277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265333 : Nat.Prime 265333 := by norm_num
theorem hc1265333 : (K28Cubic.c1 : ZMod 265333) ≠ 0 := by decide
theorem hpExp265333 : ¬ 265333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265339 : Nat.Prime 265339 := by norm_num
theorem hc1265339 : (K28Cubic.c1 : ZMod 265339) ≠ 0 := by decide
theorem hpExp265339 : ¬ 265339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265381 : Nat.Prime 265381 := by norm_num
theorem hc1265381 : (K28Cubic.c1 : ZMod 265381) ≠ 0 := by decide
theorem hpExp265381 : ¬ 265381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265399 : Nat.Prime 265399 := by norm_num
theorem hc1265399 : (K28Cubic.c1 : ZMod 265399) ≠ 0 := by decide
theorem hpExp265399 : ¬ 265399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265403 : Nat.Prime 265403 := by norm_num
theorem hc1265403 : (K28Cubic.c1 : ZMod 265403) ≠ 0 := by decide
theorem hpExp265403 : ¬ 265403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265423 : Nat.Prime 265423 := by norm_num
theorem hc1265423 : (K28Cubic.c1 : ZMod 265423) ≠ 0 := by decide
theorem hpExp265423 : ¬ 265423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265471 : Nat.Prime 265471 := by norm_num
theorem hc1265471 : (K28Cubic.c1 : ZMod 265471) ≠ 0 := by decide
theorem hpExp265471 : ¬ 265471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265483 : Nat.Prime 265483 := by norm_num
theorem hc1265483 : (K28Cubic.c1 : ZMod 265483) ≠ 0 := by decide
theorem hpExp265483 : ¬ 265483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265493 : Nat.Prime 265493 := by norm_num
theorem hc1265493 : (K28Cubic.c1 : ZMod 265493) ≠ 0 := by decide
theorem hpExp265493 : ¬ 265493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265513 : Nat.Prime 265513 := by norm_num
theorem hc1265513 : (K28Cubic.c1 : ZMod 265513) ≠ 0 := by decide
theorem hpExp265513 : ¬ 265513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265567 : Nat.Prime 265567 := by norm_num
theorem hc1265567 : (K28Cubic.c1 : ZMod 265567) ≠ 0 := by decide
theorem hpExp265567 : ¬ 265567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265571 : Nat.Prime 265571 := by norm_num
theorem hc1265571 : (K28Cubic.c1 : ZMod 265571) ≠ 0 := by decide
theorem hpExp265571 : ¬ 265571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265613 : Nat.Prime 265613 := by norm_num
theorem hc1265613 : (K28Cubic.c1 : ZMod 265613) ≠ 0 := by decide
theorem hpExp265613 : ¬ 265613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265619 : Nat.Prime 265619 := by norm_num
theorem hc1265619 : (K28Cubic.c1 : ZMod 265619) ≠ 0 := by decide
theorem hpExp265619 : ¬ 265619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265703 : Nat.Prime 265703 := by norm_num
theorem hc1265703 : (K28Cubic.c1 : ZMod 265703) ≠ 0 := by decide
theorem hpExp265703 : ¬ 265703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265709 : Nat.Prime 265709 := by norm_num
theorem hc1265709 : (K28Cubic.c1 : ZMod 265709) ≠ 0 := by decide
theorem hpExp265709 : ¬ 265709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265711 : Nat.Prime 265711 := by norm_num
theorem hc1265711 : (K28Cubic.c1 : ZMod 265711) ≠ 0 := by decide
theorem hpExp265711 : ¬ 265711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265717 : Nat.Prime 265717 := by norm_num
theorem hc1265717 : (K28Cubic.c1 : ZMod 265717) ≠ 0 := by decide
theorem hpExp265717 : ¬ 265717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265729 : Nat.Prime 265729 := by norm_num
theorem hc1265729 : (K28Cubic.c1 : ZMod 265729) ≠ 0 := by decide
theorem hpExp265729 : ¬ 265729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265739 : Nat.Prime 265739 := by norm_num
theorem hc1265739 : (K28Cubic.c1 : ZMod 265739) ≠ 0 := by decide
theorem hpExp265739 : ¬ 265739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265747 : Nat.Prime 265747 := by norm_num
theorem hc1265747 : (K28Cubic.c1 : ZMod 265747) ≠ 0 := by decide
theorem hpExp265747 : ¬ 265747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265757 : Nat.Prime 265757 := by norm_num
theorem hc1265757 : (K28Cubic.c1 : ZMod 265757) ≠ 0 := by decide
theorem hpExp265757 : ¬ 265757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265781 : Nat.Prime 265781 := by norm_num
theorem hc1265781 : (K28Cubic.c1 : ZMod 265781) ≠ 0 := by decide
theorem hpExp265781 : ¬ 265781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265807 : Nat.Prime 265807 := by norm_num
theorem hc1265807 : (K28Cubic.c1 : ZMod 265807) ≠ 0 := by decide
theorem hpExp265807 : ¬ 265807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265813 : Nat.Prime 265813 := by norm_num
theorem hc1265813 : (K28Cubic.c1 : ZMod 265813) ≠ 0 := by decide
theorem hpExp265813 : ¬ 265813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265819 : Nat.Prime 265819 := by norm_num
theorem hc1265819 : (K28Cubic.c1 : ZMod 265819) ≠ 0 := by decide
theorem hpExp265819 : ¬ 265819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265847 : Nat.Prime 265847 := by norm_num
theorem hc1265847 : (K28Cubic.c1 : ZMod 265847) ≠ 0 := by decide
theorem hpExp265847 : ¬ 265847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265861 : Nat.Prime 265861 := by norm_num
theorem hc1265861 : (K28Cubic.c1 : ZMod 265861) ≠ 0 := by decide
theorem hpExp265861 : ¬ 265861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265871 : Nat.Prime 265871 := by norm_num
theorem hc1265871 : (K28Cubic.c1 : ZMod 265871) ≠ 0 := by decide
theorem hpExp265871 : ¬ 265871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265883 : Nat.Prime 265883 := by norm_num
theorem hc1265883 : (K28Cubic.c1 : ZMod 265883) ≠ 0 := by decide
theorem hpExp265883 : ¬ 265883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265921 : Nat.Prime 265921 := by norm_num
theorem hc1265921 : (K28Cubic.c1 : ZMod 265921) ≠ 0 := by decide
theorem hpExp265921 : ¬ 265921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265961 : Nat.Prime 265961 := by norm_num
theorem hc1265961 : (K28Cubic.c1 : ZMod 265961) ≠ 0 := by decide
theorem hpExp265961 : ¬ 265961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp265987 : Nat.Prime 265987 := by norm_num
theorem hc1265987 : (K28Cubic.c1 : ZMod 265987) ≠ 0 := by decide
theorem hpExp265987 : ¬ 265987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 265987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266003 : Nat.Prime 266003 := by norm_num
theorem hc1266003 : (K28Cubic.c1 : ZMod 266003) ≠ 0 := by decide
theorem hpExp266003 : ¬ 266003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266023 : Nat.Prime 266023 := by norm_num
theorem hc1266023 : (K28Cubic.c1 : ZMod 266023) ≠ 0 := by decide
theorem hpExp266023 : ¬ 266023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266027 : Nat.Prime 266027 := by norm_num
theorem hc1266027 : (K28Cubic.c1 : ZMod 266027) ≠ 0 := by decide
theorem hpExp266027 : ¬ 266027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp266029 : Nat.Prime 266029 := by norm_num
theorem hc1266029 : (K28Cubic.c1 : ZMod 266029) ≠ 0 := by decide
theorem hpExp266029 : ¬ 266029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 266029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block23040

/-- Raw-root certificates 23040 through 23295; original columns are stored explicitly. -/
def cert23040 : Fin 256 → RootCert := ![
  { original := ⟨23057, by norm_num⟩, p := 262567, hp := Block23040.hp262567, r := 124510, t := 247827, hrt := by decide, hc1 := Block23040.hc1262567, hpExp := Block23040.hpExp262567, ht := by decide },
  { original := ⟨23058, by norm_num⟩, p := 262583, hp := Block23040.hp262583, r := 180198, t := 122241, hrt := by decide, hc1 := Block23040.hc1262583, hpExp := Block23040.hpExp262583, ht := by decide },
  { original := ⟨23059, by norm_num⟩, p := 262597, hp := Block23040.hp262597, r := 32806, t := 113247, hrt := by decide, hc1 := Block23040.hc1262597, hpExp := Block23040.hpExp262597, ht := by decide },
  { original := ⟨23060, by norm_num⟩, p := 262597, hp := Block23040.hp262597, r := 51063, t := 97702, hrt := by decide, hc1 := Block23040.hc1262597, hpExp := Block23040.hpExp262597, ht := by decide },
  { original := ⟨23061, by norm_num⟩, p := 262597, hp := Block23040.hp262597, r := 58967, t := 51648, hrt := by decide, hc1 := Block23040.hc1262597, hpExp := Block23040.hpExp262597, ht := by decide },
  { original := ⟨23062, by norm_num⟩, p := 262621, hp := Block23040.hp262621, r := 254590, t := 55938, hrt := by decide, hc1 := Block23040.hc1262621, hpExp := Block23040.hpExp262621, ht := by decide },
  { original := ⟨23063, by norm_num⟩, p := 262627, hp := Block23040.hp262627, r := 93506, t := 176732, hrt := by decide, hc1 := Block23040.hc1262627, hpExp := Block23040.hpExp262627, ht := by decide },
  { original := ⟨23064, by norm_num⟩, p := 262627, hp := Block23040.hp262627, r := 167140, t := 244322, hrt := by decide, hc1 := Block23040.hc1262627, hpExp := Block23040.hpExp262627, ht := by decide },
  { original := ⟨23065, by norm_num⟩, p := 262627, hp := Block23040.hp262627, r := 207462, t := 104200, hrt := by decide, hc1 := Block23040.hc1262627, hpExp := Block23040.hpExp262627, ht := by decide },
  { original := ⟨23066, by norm_num⟩, p := 262643, hp := Block23040.hp262643, r := 249194, t := 227256, hrt := by decide, hc1 := Block23040.hc1262643, hpExp := Block23040.hpExp262643, ht := by decide },
  { original := ⟨23067, by norm_num⟩, p := 262649, hp := Block23040.hp262649, r := 31863, t := 24846, hrt := by decide, hc1 := Block23040.hc1262649, hpExp := Block23040.hpExp262649, ht := by decide },
  { original := ⟨23068, by norm_num⟩, p := 262657, hp := Block23040.hp262657, r := 29490, t := 165174, hrt := by decide, hc1 := Block23040.hc1262657, hpExp := Block23040.hpExp262657, ht := by decide },
  { original := ⟨23069, by norm_num⟩, p := 262693, hp := Block23040.hp262693, r := 252948, t := 240612, hrt := by decide, hc1 := Block23040.hc1262693, hpExp := Block23040.hpExp262693, ht := by decide },
  { original := ⟨23070, by norm_num⟩, p := 262723, hp := Block23040.hp262723, r := 55461, t := 22178, hrt := by decide, hc1 := Block23040.hc1262723, hpExp := Block23040.hpExp262723, ht := by decide },
  { original := ⟨23071, by norm_num⟩, p := 262747, hp := Block23040.hp262747, r := 9080, t := 68713, hrt := by decide, hc1 := Block23040.hc1262747, hpExp := Block23040.hpExp262747, ht := by decide },
  { original := ⟨23072, by norm_num⟩, p := 262747, hp := Block23040.hp262747, r := 153654, t := 131924, hrt := by decide, hc1 := Block23040.hc1262747, hpExp := Block23040.hpExp262747, ht := by decide },
  { original := ⟨23073, by norm_num⟩, p := 262747, hp := Block23040.hp262747, r := 170765, t := 62110, hrt := by decide, hc1 := Block23040.hc1262747, hpExp := Block23040.hpExp262747, ht := by decide },
  { original := ⟨23074, by norm_num⟩, p := 262783, hp := Block23040.hp262783, r := 38366, t := 169068, hrt := by decide, hc1 := Block23040.hc1262783, hpExp := Block23040.hpExp262783, ht := by decide },
  { original := ⟨23075, by norm_num⟩, p := 262783, hp := Block23040.hp262783, r := 48008, t := 22013, hrt := by decide, hc1 := Block23040.hc1262783, hpExp := Block23040.hpExp262783, ht := by decide },
  { original := ⟨23076, by norm_num⟩, p := 262783, hp := Block23040.hp262783, r := 122217, t := 71702, hrt := by decide, hc1 := Block23040.hc1262783, hpExp := Block23040.hpExp262783, ht := by decide },
  { original := ⟨23077, by norm_num⟩, p := 262807, hp := Block23040.hp262807, r := 165693, t := 113906, hrt := by decide, hc1 := Block23040.hc1262807, hpExp := Block23040.hpExp262807, ht := by decide },
  { original := ⟨23078, by norm_num⟩, p := 262819, hp := Block23040.hp262819, r := 33834, t := 231877, hrt := by decide, hc1 := Block23040.hc1262819, hpExp := Block23040.hpExp262819, ht := by decide },
  { original := ⟨23079, by norm_num⟩, p := 262853, hp := Block23040.hp262853, r := 32233, t := 140102, hrt := by decide, hc1 := Block23040.hc1262853, hpExp := Block23040.hpExp262853, ht := by decide },
  { original := ⟨23080, by norm_num⟩, p := 262853, hp := Block23040.hp262853, r := 59245, t := 15720, hrt := by decide, hc1 := Block23040.hc1262853, hpExp := Block23040.hpExp262853, ht := by decide },
  { original := ⟨23081, by norm_num⟩, p := 262853, hp := Block23040.hp262853, r := 108071, t := 107031, hrt := by decide, hc1 := Block23040.hc1262853, hpExp := Block23040.hpExp262853, ht := by decide },
  { original := ⟨23082, by norm_num⟩, p := 262897, hp := Block23040.hp262897, r := 141941, t := 56280, hrt := by decide, hc1 := Block23040.hc1262897, hpExp := Block23040.hpExp262897, ht := by decide },
  { original := ⟨23083, by norm_num⟩, p := 262937, hp := Block23040.hp262937, r := 31609, t := 260, hrt := by decide, hc1 := Block23040.hc1262937, hpExp := Block23040.hpExp262937, ht := by decide },
  { original := ⟨23084, by norm_num⟩, p := 262937, hp := Block23040.hp262937, r := 40469, t := 157591, hrt := by decide, hc1 := Block23040.hc1262937, hpExp := Block23040.hpExp262937, ht := by decide },
  { original := ⟨23085, by norm_num⟩, p := 262937, hp := Block23040.hp262937, r := 127072, t := 105086, hrt := by decide, hc1 := Block23040.hc1262937, hpExp := Block23040.hpExp262937, ht := by decide },
  { original := ⟨23086, by norm_num⟩, p := 262981, hp := Block23040.hp262981, r := 51859, t := 81958, hrt := by decide, hc1 := Block23040.hc1262981, hpExp := Block23040.hpExp262981, ht := by decide },
  { original := ⟨23087, by norm_num⟩, p := 263023, hp := Block23040.hp263023, r := 215806, t := 61006, hrt := by decide, hc1 := Block23040.hc1263023, hpExp := Block23040.hpExp263023, ht := by decide },
  { original := ⟨23088, by norm_num⟩, p := 263047, hp := Block23040.hp263047, r := 202093, t := 101661, hrt := by decide, hc1 := Block23040.hc1263047, hpExp := Block23040.hpExp263047, ht := by decide },
  { original := ⟨23089, by norm_num⟩, p := 263063, hp := Block23040.hp263063, r := 182828, t := 119680, hrt := by decide, hc1 := Block23040.hc1263063, hpExp := Block23040.hpExp263063, ht := by decide },
  { original := ⟨23090, by norm_num⟩, p := 263077, hp := Block23040.hp263077, r := 23658, t := 148628, hrt := by decide, hc1 := Block23040.hc1263077, hpExp := Block23040.hpExp263077, ht := by decide },
  { original := ⟨23091, by norm_num⟩, p := 263083, hp := Block23040.hp263083, r := 108615, t := 54902, hrt := by decide, hc1 := Block23040.hc1263083, hpExp := Block23040.hpExp263083, ht := by decide },
  { original := ⟨23092, by norm_num⟩, p := 263089, hp := Block23040.hp263089, r := 24601, t := 179207, hrt := by decide, hc1 := Block23040.hc1263089, hpExp := Block23040.hpExp263089, ht := by decide },
  { original := ⟨23093, by norm_num⟩, p := 263101, hp := Block23040.hp263101, r := 76588, t := 9545, hrt := by decide, hc1 := Block23040.hc1263101, hpExp := Block23040.hpExp263101, ht := by decide },
  { original := ⟨23094, by norm_num⟩, p := 263111, hp := Block23040.hp263111, r := 229512, t := 255232, hrt := by decide, hc1 := Block23040.hc1263111, hpExp := Block23040.hpExp263111, ht := by decide },
  { original := ⟨23095, by norm_num⟩, p := 263119, hp := Block23040.hp263119, r := 243392, t := 239467, hrt := by decide, hc1 := Block23040.hc1263119, hpExp := Block23040.hpExp263119, ht := by decide },
  { original := ⟨23096, by norm_num⟩, p := 263129, hp := Block23040.hp263129, r := 121512, t := 107157, hrt := by decide, hc1 := Block23040.hc1263129, hpExp := Block23040.hpExp263129, ht := by decide },
  { original := ⟨23097, by norm_num⟩, p := 263167, hp := Block23040.hp263167, r := 119350, t := 4667, hrt := by decide, hc1 := Block23040.hc1263167, hpExp := Block23040.hpExp263167, ht := by decide },
  { original := ⟨23098, by norm_num⟩, p := 263183, hp := Block23040.hp263183, r := 169919, t := 143537, hrt := by decide, hc1 := Block23040.hc1263183, hpExp := Block23040.hpExp263183, ht := by decide },
  { original := ⟨23099, by norm_num⟩, p := 263201, hp := Block23040.hp263201, r := 258464, t := 212956, hrt := by decide, hc1 := Block23040.hc1263201, hpExp := Block23040.hpExp263201, ht := by decide },
  { original := ⟨23100, by norm_num⟩, p := 263213, hp := Block23040.hp263213, r := 153653, t := 153176, hrt := by decide, hc1 := Block23040.hc1263213, hpExp := Block23040.hpExp263213, ht := by decide },
  { original := ⟨23101, by norm_num⟩, p := 263257, hp := Block23040.hp263257, r := 121184, t := 164832, hrt := by decide, hc1 := Block23040.hc1263257, hpExp := Block23040.hpExp263257, ht := by decide },
  { original := ⟨23102, by norm_num⟩, p := 263257, hp := Block23040.hp263257, r := 208586, t := 226136, hrt := by decide, hc1 := Block23040.hc1263257, hpExp := Block23040.hpExp263257, ht := by decide },
  { original := ⟨23103, by norm_num⟩, p := 263257, hp := Block23040.hp263257, r := 231225, t := 135546, hrt := by decide, hc1 := Block23040.hc1263257, hpExp := Block23040.hpExp263257, ht := by decide },
  { original := ⟨23104, by norm_num⟩, p := 263269, hp := Block23040.hp263269, r := 110441, t := 43750, hrt := by decide, hc1 := Block23040.hc1263269, hpExp := Block23040.hpExp263269, ht := by decide },
  { original := ⟨23105, by norm_num⟩, p := 263293, hp := Block23040.hp263293, r := 25898, t := 220782, hrt := by decide, hc1 := Block23040.hc1263293, hpExp := Block23040.hpExp263293, ht := by decide },
  { original := ⟨23106, by norm_num⟩, p := 263293, hp := Block23040.hp263293, r := 235542, t := 211994, hrt := by decide, hc1 := Block23040.hc1263293, hpExp := Block23040.hpExp263293, ht := by decide },
  { original := ⟨23107, by norm_num⟩, p := 263293, hp := Block23040.hp263293, r := 241014, t := 93810, hrt := by decide, hc1 := Block23040.hc1263293, hpExp := Block23040.hpExp263293, ht := by decide },
  { original := ⟨23108, by norm_num⟩, p := 263303, hp := Block23040.hp263303, r := 47476, t := 8746, hrt := by decide, hc1 := Block23040.hc1263303, hpExp := Block23040.hpExp263303, ht := by decide },
  { original := ⟨23109, by norm_num⟩, p := 263303, hp := Block23040.hp263303, r := 166565, t := 26833, hrt := by decide, hc1 := Block23040.hc1263303, hpExp := Block23040.hpExp263303, ht := by decide },
  { original := ⟨23110, by norm_num⟩, p := 263303, hp := Block23040.hp263303, r := 170259, t := 227724, hrt := by decide, hc1 := Block23040.hc1263303, hpExp := Block23040.hpExp263303, ht := by decide },
  { original := ⟨23111, by norm_num⟩, p := 263323, hp := Block23040.hp263323, r := 94326, t := 205823, hrt := by decide, hc1 := Block23040.hc1263323, hpExp := Block23040.hpExp263323, ht := by decide },
  { original := ⟨23112, by norm_num⟩, p := 263369, hp := Block23040.hp263369, r := 19698, t := 231882, hrt := by decide, hc1 := Block23040.hc1263369, hpExp := Block23040.hpExp263369, ht := by decide },
  { original := ⟨23113, by norm_num⟩, p := 263383, hp := Block23040.hp263383, r := 258046, t := 137153, hrt := by decide, hc1 := Block23040.hc1263383, hpExp := Block23040.hpExp263383, ht := by decide },
  { original := ⟨23114, by norm_num⟩, p := 263387, hp := Block23040.hp263387, r := 75039, t := 262324, hrt := by decide, hc1 := Block23040.hc1263387, hpExp := Block23040.hpExp263387, ht := by decide },
  { original := ⟨23115, by norm_num⟩, p := 263387, hp := Block23040.hp263387, r := 149470, t := 229884, hrt := by decide, hc1 := Block23040.hc1263387, hpExp := Block23040.hpExp263387, ht := by decide },
  { original := ⟨23116, by norm_num⟩, p := 263387, hp := Block23040.hp263387, r := 174325, t := 34566, hrt := by decide, hc1 := Block23040.hc1263387, hpExp := Block23040.hpExp263387, ht := by decide },
  { original := ⟨23117, by norm_num⟩, p := 263399, hp := Block23040.hp263399, r := 147889, t := 219229, hrt := by decide, hc1 := Block23040.hc1263399, hpExp := Block23040.hpExp263399, ht := by decide },
  { original := ⟨23118, by norm_num⟩, p := 263401, hp := Block23040.hp263401, r := 211602, t := 117542, hrt := by decide, hc1 := Block23040.hc1263401, hpExp := Block23040.hpExp263401, ht := by decide },
  { original := ⟨23119, by norm_num⟩, p := 263503, hp := Block23040.hp263503, r := 81982, t := 179483, hrt := by decide, hc1 := Block23040.hc1263503, hpExp := Block23040.hpExp263503, ht := by decide },
  { original := ⟨23120, by norm_num⟩, p := 263503, hp := Block23040.hp263503, r := 172721, t := 261259, hrt := by decide, hc1 := Block23040.hc1263503, hpExp := Block23040.hpExp263503, ht := by decide },
  { original := ⟨23121, by norm_num⟩, p := 263503, hp := Block23040.hp263503, r := 251403, t := 86264, hrt := by decide, hc1 := Block23040.hc1263503, hpExp := Block23040.hpExp263503, ht := by decide },
  { original := ⟨23122, by norm_num⟩, p := 263513, hp := Block23040.hp263513, r := 53074, t := 60779, hrt := by decide, hc1 := Block23040.hc1263513, hpExp := Block23040.hpExp263513, ht := by decide },
  { original := ⟨23123, by norm_num⟩, p := 263513, hp := Block23040.hp263513, r := 77710, t := 136490, hrt := by decide, hc1 := Block23040.hc1263513, hpExp := Block23040.hpExp263513, ht := by decide },
  { original := ⟨23124, by norm_num⟩, p := 263513, hp := Block23040.hp263513, r := 166702, t := 66244, hrt := by decide, hc1 := Block23040.hc1263513, hpExp := Block23040.hpExp263513, ht := by decide },
  { original := ⟨23125, by norm_num⟩, p := 263519, hp := Block23040.hp263519, r := 53594, t := 6327, hrt := by decide, hc1 := Block23040.hc1263519, hpExp := Block23040.hpExp263519, ht := by decide },
  { original := ⟨23126, by norm_num⟩, p := 263521, hp := Block23040.hp263521, r := 254106, t := 89055, hrt := by decide, hc1 := Block23040.hc1263521, hpExp := Block23040.hpExp263521, ht := by decide },
  { original := ⟨23127, by norm_num⟩, p := 263533, hp := Block23040.hp263533, r := 192450, t := 92180, hrt := by decide, hc1 := Block23040.hc1263533, hpExp := Block23040.hpExp263533, ht := by decide },
  { original := ⟨23128, by norm_num⟩, p := 263537, hp := Block23040.hp263537, r := 7771, t := 183540, hrt := by decide, hc1 := Block23040.hc1263537, hpExp := Block23040.hpExp263537, ht := by decide },
  { original := ⟨23129, by norm_num⟩, p := 263561, hp := Block23040.hp263561, r := 98871, t := 140636, hrt := by decide, hc1 := Block23040.hc1263561, hpExp := Block23040.hpExp263561, ht := by decide },
  { original := ⟨23130, by norm_num⟩, p := 263567, hp := Block23040.hp263567, r := 183590, t := 13670, hrt := by decide, hc1 := Block23040.hc1263567, hpExp := Block23040.hpExp263567, ht := by decide },
  { original := ⟨23131, by norm_num⟩, p := 263591, hp := Block23040.hp263591, r := 197561, t := 115135, hrt := by decide, hc1 := Block23040.hc1263591, hpExp := Block23040.hpExp263591, ht := by decide },
  { original := ⟨23132, by norm_num⟩, p := 263597, hp := Block23040.hp263597, r := 43373, t := 236321, hrt := by decide, hc1 := Block23040.hc1263597, hpExp := Block23040.hpExp263597, ht := by decide },
  { original := ⟨23133, by norm_num⟩, p := 263597, hp := Block23040.hp263597, r := 82868, t := 249456, hrt := by decide, hc1 := Block23040.hc1263597, hpExp := Block23040.hpExp263597, ht := by decide },
  { original := ⟨23134, by norm_num⟩, p := 263597, hp := Block23040.hp263597, r := 208582, t := 41417, hrt := by decide, hc1 := Block23040.hc1263597, hpExp := Block23040.hpExp263597, ht := by decide },
  { original := ⟨23135, by norm_num⟩, p := 263609, hp := Block23040.hp263609, r := 84458, t := 173950, hrt := by decide, hc1 := Block23040.hc1263609, hpExp := Block23040.hpExp263609, ht := by decide },
  { original := ⟨23136, by norm_num⟩, p := 263609, hp := Block23040.hp263609, r := 169477, t := 38730, hrt := by decide, hc1 := Block23040.hc1263609, hpExp := Block23040.hpExp263609, ht := by decide },
  { original := ⟨23137, by norm_num⟩, p := 263609, hp := Block23040.hp263609, r := 208807, t := 50929, hrt := by decide, hc1 := Block23040.hc1263609, hpExp := Block23040.hpExp263609, ht := by decide },
  { original := ⟨23138, by norm_num⟩, p := 263621, hp := Block23040.hp263621, r := 142335, t := 22992, hrt := by decide, hc1 := Block23040.hc1263621, hpExp := Block23040.hpExp263621, ht := by decide },
  { original := ⟨23139, by norm_num⟩, p := 263729, hp := Block23040.hp263729, r := 230912, t := 222987, hrt := by decide, hc1 := Block23040.hc1263729, hpExp := Block23040.hpExp263729, ht := by decide },
  { original := ⟨23140, by norm_num⟩, p := 263737, hp := Block23040.hp263737, r := 170616, t := 210619, hrt := by decide, hc1 := Block23040.hc1263737, hpExp := Block23040.hpExp263737, ht := by decide },
  { original := ⟨23141, by norm_num⟩, p := 263761, hp := Block23040.hp263761, r := 109864, t := 252108, hrt := by decide, hc1 := Block23040.hc1263761, hpExp := Block23040.hpExp263761, ht := by decide },
  { original := ⟨23142, by norm_num⟩, p := 263803, hp := Block23040.hp263803, r := 29449, t := 216845, hrt := by decide, hc1 := Block23040.hc1263803, hpExp := Block23040.hpExp263803, ht := by decide },
  { original := ⟨23143, by norm_num⟩, p := 263803, hp := Block23040.hp263803, r := 33173, t := 107376, hrt := by decide, hc1 := Block23040.hc1263803, hpExp := Block23040.hpExp263803, ht := by decide },
  { original := ⟨23144, by norm_num⟩, p := 263803, hp := Block23040.hp263803, r := 218224, t := 203385, hrt := by decide, hc1 := Block23040.hc1263803, hpExp := Block23040.hpExp263803, ht := by decide },
  { original := ⟨23145, by norm_num⟩, p := 263819, hp := Block23040.hp263819, r := 53799, t := 41754, hrt := by decide, hc1 := Block23040.hc1263819, hpExp := Block23040.hpExp263819, ht := by decide },
  { original := ⟨23146, by norm_num⟩, p := 263821, hp := Block23040.hp263821, r := 253938, t := 194596, hrt := by decide, hc1 := Block23040.hc1263821, hpExp := Block23040.hpExp263821, ht := by decide },
  { original := ⟨23147, by norm_num⟩, p := 263827, hp := Block23040.hp263827, r := 166188, t := 160254, hrt := by decide, hc1 := Block23040.hc1263827, hpExp := Block23040.hpExp263827, ht := by decide },
  { original := ⟨23148, by norm_num⟩, p := 263849, hp := Block23040.hp263849, r := 82007, t := 94550, hrt := by decide, hc1 := Block23040.hc1263849, hpExp := Block23040.hpExp263849, ht := by decide },
  { original := ⟨23149, by norm_num⟩, p := 263863, hp := Block23040.hp263863, r := 109632, t := 195462, hrt := by decide, hc1 := Block23040.hc1263863, hpExp := Block23040.hpExp263863, ht := by decide },
  { original := ⟨23150, by norm_num⟩, p := 263867, hp := Block23040.hp263867, r := 143860, t := 75213, hrt := by decide, hc1 := Block23040.hc1263867, hpExp := Block23040.hpExp263867, ht := by decide },
  { original := ⟨23151, by norm_num⟩, p := 263869, hp := Block23040.hp263869, r := 22811, t := 41020, hrt := by decide, hc1 := Block23040.hc1263869, hpExp := Block23040.hpExp263869, ht := by decide },
  { original := ⟨23152, by norm_num⟩, p := 263869, hp := Block23040.hp263869, r := 48922, t := 101776, hrt := by decide, hc1 := Block23040.hc1263869, hpExp := Block23040.hpExp263869, ht := by decide },
  { original := ⟨23153, by norm_num⟩, p := 263869, hp := Block23040.hp263869, r := 156190, t := 121073, hrt := by decide, hc1 := Block23040.hc1263869, hpExp := Block23040.hpExp263869, ht := by decide },
  { original := ⟨23154, by norm_num⟩, p := 263881, hp := Block23040.hp263881, r := 91953, t := 80903, hrt := by decide, hc1 := Block23040.hc1263881, hpExp := Block23040.hpExp263881, ht := by decide },
  { original := ⟨23155, by norm_num⟩, p := 263899, hp := Block23040.hp263899, r := 42885, t := 214119, hrt := by decide, hc1 := Block23040.hc1263899, hpExp := Block23040.hpExp263899, ht := by decide },
  { original := ⟨23156, by norm_num⟩, p := 263909, hp := Block23040.hp263909, r := 92002, t := 14195, hrt := by decide, hc1 := Block23040.hc1263909, hpExp := Block23040.hpExp263909, ht := by decide },
  { original := ⟨23157, by norm_num⟩, p := 263909, hp := Block23040.hp263909, r := 119019, t := 58936, hrt := by decide, hc1 := Block23040.hc1263909, hpExp := Block23040.hpExp263909, ht := by decide },
  { original := ⟨23158, by norm_num⟩, p := 263909, hp := Block23040.hp263909, r := 256639, t := 190778, hrt := by decide, hc1 := Block23040.hc1263909, hpExp := Block23040.hpExp263909, ht := by decide },
  { original := ⟨23159, by norm_num⟩, p := 263927, hp := Block23040.hp263927, r := 57716, t := 13132, hrt := by decide, hc1 := Block23040.hc1263927, hpExp := Block23040.hpExp263927, ht := by decide },
  { original := ⟨23160, by norm_num⟩, p := 263933, hp := Block23040.hp263933, r := 11891, t := 165326, hrt := by decide, hc1 := Block23040.hc1263933, hpExp := Block23040.hpExp263933, ht := by decide },
  { original := ⟨23161, by norm_num⟩, p := 263933, hp := Block23040.hp263933, r := 21978, t := 67895, hrt := by decide, hc1 := Block23040.hc1263933, hpExp := Block23040.hpExp263933, ht := by decide },
  { original := ⟨23162, by norm_num⟩, p := 263933, hp := Block23040.hp263933, r := 64343, t := 30712, hrt := by decide, hc1 := Block23040.hc1263933, hpExp := Block23040.hpExp263933, ht := by decide },
  { original := ⟨23163, by norm_num⟩, p := 263941, hp := Block23040.hp263941, r := 156722, t := 244978, hrt := by decide, hc1 := Block23040.hc1263941, hpExp := Block23040.hpExp263941, ht := by decide },
  { original := ⟨23164, by norm_num⟩, p := 263951, hp := Block23040.hp263951, r := 29883, t := 159032, hrt := by decide, hc1 := Block23040.hc1263951, hpExp := Block23040.hpExp263951, ht := by decide },
  { original := ⟨23165, by norm_num⟩, p := 263951, hp := Block23040.hp263951, r := 47899, t := 91214, hrt := by decide, hc1 := Block23040.hc1263951, hpExp := Block23040.hpExp263951, ht := by decide },
  { original := ⟨23166, by norm_num⟩, p := 263951, hp := Block23040.hp263951, r := 145264, t := 13705, hrt := by decide, hc1 := Block23040.hc1263951, hpExp := Block23040.hpExp263951, ht := by decide },
  { original := ⟨23167, by norm_num⟩, p := 263953, hp := Block23040.hp263953, r := 111022, t := 238730, hrt := by decide, hc1 := Block23040.hc1263953, hpExp := Block23040.hpExp263953, ht := by decide },
  { original := ⟨23168, by norm_num⟩, p := 264007, hp := Block23040.hp264007, r := 50255, t := 492, hrt := by decide, hc1 := Block23040.hc1264007, hpExp := Block23040.hpExp264007, ht := by decide },
  { original := ⟨23169, by norm_num⟩, p := 264013, hp := Block23040.hp264013, r := 236497, t := 260327, hrt := by decide, hc1 := Block23040.hc1264013, hpExp := Block23040.hpExp264013, ht := by decide },
  { original := ⟨23170, by norm_num⟩, p := 264031, hp := Block23040.hp264031, r := 187138, t := 118583, hrt := by decide, hc1 := Block23040.hc1264031, hpExp := Block23040.hpExp264031, ht := by decide },
  { original := ⟨23171, by norm_num⟩, p := 264053, hp := Block23040.hp264053, r := 5347, t := 170346, hrt := by decide, hc1 := Block23040.hc1264053, hpExp := Block23040.hpExp264053, ht := by decide },
  { original := ⟨23172, by norm_num⟩, p := 264053, hp := Block23040.hp264053, r := 18241, t := 58345, hrt := by decide, hc1 := Block23040.hc1264053, hpExp := Block23040.hpExp264053, ht := by decide },
  { original := ⟨23173, by norm_num⟩, p := 264053, hp := Block23040.hp264053, r := 57564, t := 35362, hrt := by decide, hc1 := Block23040.hc1264053, hpExp := Block23040.hpExp264053, ht := by decide },
  { original := ⟨23174, by norm_num⟩, p := 264059, hp := Block23040.hp264059, r := 186055, t := 104345, hrt := by decide, hc1 := Block23040.hc1264059, hpExp := Block23040.hpExp264059, ht := by decide },
  { original := ⟨23175, by norm_num⟩, p := 264083, hp := Block23040.hp264083, r := 6127, t := 74213, hrt := by decide, hc1 := Block23040.hc1264083, hpExp := Block23040.hpExp264083, ht := by decide },
  { original := ⟨23176, by norm_num⟩, p := 264113, hp := Block23040.hp264113, r := 195641, t := 113175, hrt := by decide, hc1 := Block23040.hc1264113, hpExp := Block23040.hpExp264113, ht := by decide },
  { original := ⟨23177, by norm_num⟩, p := 264113, hp := Block23040.hp264113, r := 227546, t := 43447, hrt := by decide, hc1 := Block23040.hc1264113, hpExp := Block23040.hpExp264113, ht := by decide },
  { original := ⟨23178, by norm_num⟩, p := 264113, hp := Block23040.hp264113, r := 229559, t := 107491, hrt := by decide, hc1 := Block23040.hc1264113, hpExp := Block23040.hpExp264113, ht := by decide },
  { original := ⟨23179, by norm_num⟩, p := 264127, hp := Block23040.hp264127, r := 126126, t := 1615, hrt := by decide, hc1 := Block23040.hc1264127, hpExp := Block23040.hpExp264127, ht := by decide },
  { original := ⟨23180, by norm_num⟩, p := 264167, hp := Block23040.hp264167, r := 186736, t := 45216, hrt := by decide, hc1 := Block23040.hc1264167, hpExp := Block23040.hpExp264167, ht := by decide },
  { original := ⟨23181, by norm_num⟩, p := 264169, hp := Block23040.hp264169, r := 166873, t := 53153, hrt := by decide, hc1 := Block23040.hc1264169, hpExp := Block23040.hpExp264169, ht := by decide },
  { original := ⟨23182, by norm_num⟩, p := 264221, hp := Block23040.hp264221, r := 9826, t := 29989, hrt := by decide, hc1 := Block23040.hc1264221, hpExp := Block23040.hpExp264221, ht := by decide },
  { original := ⟨23183, by norm_num⟩, p := 264221, hp := Block23040.hp264221, r := 105310, t := 187302, hrt := by decide, hc1 := Block23040.hc1264221, hpExp := Block23040.hpExp264221, ht := by decide },
  { original := ⟨23184, by norm_num⟩, p := 264221, hp := Block23040.hp264221, r := 211019, t := 46930, hrt := by decide, hc1 := Block23040.hc1264221, hpExp := Block23040.hpExp264221, ht := by decide },
  { original := ⟨23185, by norm_num⟩, p := 264263, hp := Block23040.hp264263, r := 42135, t := 66053, hrt := by decide, hc1 := Block23040.hc1264263, hpExp := Block23040.hpExp264263, ht := by decide },
  { original := ⟨23186, by norm_num⟩, p := 264269, hp := Block23040.hp264269, r := 162899, t := 258859, hrt := by decide, hc1 := Block23040.hc1264269, hpExp := Block23040.hpExp264269, ht := by decide },
  { original := ⟨23187, by norm_num⟩, p := 264289, hp := Block23040.hp264289, r := 71106, t := 73282, hrt := by decide, hc1 := Block23040.hc1264289, hpExp := Block23040.hpExp264289, ht := by decide },
  { original := ⟨23188, by norm_num⟩, p := 264343, hp := Block23040.hp264343, r := 102013, t := 247340, hrt := by decide, hc1 := Block23040.hc1264343, hpExp := Block23040.hpExp264343, ht := by decide },
  { original := ⟨23189, by norm_num⟩, p := 264343, hp := Block23040.hp264343, r := 132850, t := 75587, hrt := by decide, hc1 := Block23040.hc1264343, hpExp := Block23040.hpExp264343, ht := by decide },
  { original := ⟨23190, by norm_num⟩, p := 264343, hp := Block23040.hp264343, r := 213524, t := 205759, hrt := by decide, hc1 := Block23040.hc1264343, hpExp := Block23040.hpExp264343, ht := by decide },
  { original := ⟨23191, by norm_num⟩, p := 264371, hp := Block23040.hp264371, r := 84879, t := 112902, hrt := by decide, hc1 := Block23040.hc1264371, hpExp := Block23040.hpExp264371, ht := by decide },
  { original := ⟨23192, by norm_num⟩, p := 264391, hp := Block23040.hp264391, r := 74383, t := 241496, hrt := by decide, hc1 := Block23040.hc1264391, hpExp := Block23040.hpExp264391, ht := by decide },
  { original := ⟨23193, by norm_num⟩, p := 264443, hp := Block23040.hp264443, r := 52379, t := 173647, hrt := by decide, hc1 := Block23040.hc1264443, hpExp := Block23040.hpExp264443, ht := by decide },
  { original := ⟨23194, by norm_num⟩, p := 264443, hp := Block23040.hp264443, r := 79779, t := 254221, hrt := by decide, hc1 := Block23040.hc1264443, hpExp := Block23040.hpExp264443, ht := by decide },
  { original := ⟨23195, by norm_num⟩, p := 264443, hp := Block23040.hp264443, r := 87774, t := 101018, hrt := by decide, hc1 := Block23040.hc1264443, hpExp := Block23040.hpExp264443, ht := by decide },
  { original := ⟨23196, by norm_num⟩, p := 264487, hp := Block23040.hp264487, r := 179511, t := 68381, hrt := by decide, hc1 := Block23040.hc1264487, hpExp := Block23040.hpExp264487, ht := by decide },
  { original := ⟨23197, by norm_num⟩, p := 264529, hp := Block23040.hp264529, r := 257375, t := 6371, hrt := by decide, hc1 := Block23040.hc1264529, hpExp := Block23040.hpExp264529, ht := by decide },
  { original := ⟨23198, by norm_num⟩, p := 264553, hp := Block23040.hp264553, r := 96042, t := 64014, hrt := by decide, hc1 := Block23040.hc1264553, hpExp := Block23040.hpExp264553, ht := by decide },
  { original := ⟨23199, by norm_num⟩, p := 264553, hp := Block23040.hp264553, r := 125550, t := 237337, hrt := by decide, hc1 := Block23040.hc1264553, hpExp := Block23040.hpExp264553, ht := by decide },
  { original := ⟨23200, by norm_num⟩, p := 264553, hp := Block23040.hp264553, r := 250756, t := 227755, hrt := by decide, hc1 := Block23040.hc1264553, hpExp := Block23040.hpExp264553, ht := by decide },
  { original := ⟨23201, by norm_num⟩, p := 264577, hp := Block23040.hp264577, r := 185188, t := 120623, hrt := by decide, hc1 := Block23040.hc1264577, hpExp := Block23040.hpExp264577, ht := by decide },
  { original := ⟨23202, by norm_num⟩, p := 264601, hp := Block23040.hp264601, r := 12927, t := 29725, hrt := by decide, hc1 := Block23040.hc1264601, hpExp := Block23040.hpExp264601, ht := by decide },
  { original := ⟨23203, by norm_num⟩, p := 264601, hp := Block23040.hp264601, r := 103320, t := 174969, hrt := by decide, hc1 := Block23040.hc1264601, hpExp := Block23040.hpExp264601, ht := by decide },
  { original := ⟨23204, by norm_num⟩, p := 264601, hp := Block23040.hp264601, r := 201139, t := 59907, hrt := by decide, hc1 := Block23040.hc1264601, hpExp := Block23040.hpExp264601, ht := by decide },
  { original := ⟨23205, by norm_num⟩, p := 264637, hp := Block23040.hp264637, r := 151478, t := 144339, hrt := by decide, hc1 := Block23040.hc1264637, hpExp := Block23040.hpExp264637, ht := by decide },
  { original := ⟨23206, by norm_num⟩, p := 264643, hp := Block23040.hp264643, r := 9363, t := 86526, hrt := by decide, hc1 := Block23040.hc1264643, hpExp := Block23040.hpExp264643, ht := by decide },
  { original := ⟨23207, by norm_num⟩, p := 264731, hp := Block23040.hp264731, r := 123060, t := 234765, hrt := by decide, hc1 := Block23040.hc1264731, hpExp := Block23040.hpExp264731, ht := by decide },
  { original := ⟨23208, by norm_num⟩, p := 264749, hp := Block23040.hp264749, r := 226070, t := 158582, hrt := by decide, hc1 := Block23040.hc1264749, hpExp := Block23040.hpExp264749, ht := by decide },
  { original := ⟨23209, by norm_num⟩, p := 264757, hp := Block23040.hp264757, r := 62678, t := 201795, hrt := by decide, hc1 := Block23040.hc1264757, hpExp := Block23040.hpExp264757, ht := by decide },
  { original := ⟨23210, by norm_num⟩, p := 264763, hp := Block23040.hp264763, r := 3340, t := 102544, hrt := by decide, hc1 := Block23040.hc1264763, hpExp := Block23040.hpExp264763, ht := by decide },
  { original := ⟨23211, by norm_num⟩, p := 264763, hp := Block23040.hp264763, r := 85184, t := 188831, hrt := by decide, hc1 := Block23040.hc1264763, hpExp := Block23040.hpExp264763, ht := by decide },
  { original := ⟨23212, by norm_num⟩, p := 264763, hp := Block23040.hp264763, r := 115794, t := 238151, hrt := by decide, hc1 := Block23040.hc1264763, hpExp := Block23040.hpExp264763, ht := by decide },
  { original := ⟨23213, by norm_num⟩, p := 264769, hp := Block23040.hp264769, r := 64324, t := 53141, hrt := by decide, hc1 := Block23040.hc1264769, hpExp := Block23040.hpExp264769, ht := by decide },
  { original := ⟨23214, by norm_num⟩, p := 264791, hp := Block23040.hp264791, r := 164230, t := 40832, hrt := by decide, hc1 := Block23040.hc1264791, hpExp := Block23040.hpExp264791, ht := by decide },
  { original := ⟨23215, by norm_num⟩, p := 264827, hp := Block23040.hp264827, r := 55694, t := 90168, hrt := by decide, hc1 := Block23040.hc1264827, hpExp := Block23040.hpExp264827, ht := by decide },
  { original := ⟨23216, by norm_num⟩, p := 264827, hp := Block23040.hp264827, r := 191695, t := 212363, hrt := by decide, hc1 := Block23040.hc1264827, hpExp := Block23040.hpExp264827, ht := by decide },
  { original := ⟨23217, by norm_num⟩, p := 264827, hp := Block23040.hp264827, r := 194599, t := 227123, hrt := by decide, hc1 := Block23040.hc1264827, hpExp := Block23040.hpExp264827, ht := by decide },
  { original := ⟨23218, by norm_num⟩, p := 264829, hp := Block23040.hp264829, r := 15533, t := 117266, hrt := by decide, hc1 := Block23040.hc1264829, hpExp := Block23040.hpExp264829, ht := by decide },
  { original := ⟨23219, by norm_num⟩, p := 264889, hp := Block23040.hp264889, r := 93689, t := 8983, hrt := by decide, hc1 := Block23040.hc1264889, hpExp := Block23040.hpExp264889, ht := by decide },
  { original := ⟨23220, by norm_num⟩, p := 264893, hp := Block23040.hp264893, r := 63746, t := 150488, hrt := by decide, hc1 := Block23040.hc1264893, hpExp := Block23040.hpExp264893, ht := by decide },
  { original := ⟨23221, by norm_num⟩, p := 264893, hp := Block23040.hp264893, r := 146174, t := 129479, hrt := by decide, hc1 := Block23040.hc1264893, hpExp := Block23040.hpExp264893, ht := by decide },
  { original := ⟨23222, by norm_num⟩, p := 264893, hp := Block23040.hp264893, r := 152103, t := 249819, hrt := by decide, hc1 := Block23040.hc1264893, hpExp := Block23040.hpExp264893, ht := by decide },
  { original := ⟨23223, by norm_num⟩, p := 264899, hp := Block23040.hp264899, r := 132559, t := 175418, hrt := by decide, hc1 := Block23040.hc1264899, hpExp := Block23040.hpExp264899, ht := by decide },
  { original := ⟨23224, by norm_num⟩, p := 264899, hp := Block23040.hp264899, r := 134204, t := 166293, hrt := by decide, hc1 := Block23040.hc1264899, hpExp := Block23040.hpExp264899, ht := by decide },
  { original := ⟨23225, by norm_num⟩, p := 264899, hp := Block23040.hp264899, r := 173675, t := 188087, hrt := by decide, hc1 := Block23040.hc1264899, hpExp := Block23040.hpExp264899, ht := by decide },
  { original := ⟨23226, by norm_num⟩, p := 264919, hp := Block23040.hp264919, r := 190333, t := 173740, hrt := by decide, hc1 := Block23040.hc1264919, hpExp := Block23040.hpExp264919, ht := by decide },
  { original := ⟨23227, by norm_num⟩, p := 264931, hp := Block23040.hp264931, r := 232554, t := 47169, hrt := by decide, hc1 := Block23040.hc1264931, hpExp := Block23040.hpExp264931, ht := by decide },
  { original := ⟨23228, by norm_num⟩, p := 264949, hp := Block23040.hp264949, r := 135892, t := 256558, hrt := by decide, hc1 := Block23040.hc1264949, hpExp := Block23040.hpExp264949, ht := by decide },
  { original := ⟨23229, by norm_num⟩, p := 264959, hp := Block23040.hp264959, r := 236430, t := 33048, hrt := by decide, hc1 := Block23040.hc1264959, hpExp := Block23040.hpExp264959, ht := by decide },
  { original := ⟨23230, by norm_num⟩, p := 264961, hp := Block23040.hp264961, r := 66099, t := 209633, hrt := by decide, hc1 := Block23040.hc1264961, hpExp := Block23040.hpExp264961, ht := by decide },
  { original := ⟨23231, by norm_num⟩, p := 264977, hp := Block23040.hp264977, r := 33205, t := 108262, hrt := by decide, hc1 := Block23040.hc1264977, hpExp := Block23040.hpExp264977, ht := by decide },
  { original := ⟨23232, by norm_num⟩, p := 264977, hp := Block23040.hp264977, r := 226783, t := 54514, hrt := by decide, hc1 := Block23040.hc1264977, hpExp := Block23040.hpExp264977, ht := by decide },
  { original := ⟨23233, by norm_num⟩, p := 264977, hp := Block23040.hp264977, r := 248694, t := 102201, hrt := by decide, hc1 := Block23040.hc1264977, hpExp := Block23040.hpExp264977, ht := by decide },
  { original := ⟨23234, by norm_num⟩, p := 264991, hp := Block23040.hp264991, r := 27084, t := 157153, hrt := by decide, hc1 := Block23040.hc1264991, hpExp := Block23040.hpExp264991, ht := by decide },
  { original := ⟨23235, by norm_num⟩, p := 264991, hp := Block23040.hp264991, r := 36454, t := 184766, hrt := by decide, hc1 := Block23040.hc1264991, hpExp := Block23040.hpExp264991, ht := by decide },
  { original := ⟨23236, by norm_num⟩, p := 264991, hp := Block23040.hp264991, r := 121140, t := 188063, hrt := by decide, hc1 := Block23040.hc1264991, hpExp := Block23040.hpExp264991, ht := by decide },
  { original := ⟨23237, by norm_num⟩, p := 264997, hp := Block23040.hp264997, r := 243063, t := 262304, hrt := by decide, hc1 := Block23040.hc1264997, hpExp := Block23040.hpExp264997, ht := by decide },
  { original := ⟨23238, by norm_num⟩, p := 265079, hp := Block23040.hp265079, r := 156315, t := 144693, hrt := by decide, hc1 := Block23040.hc1265079, hpExp := Block23040.hpExp265079, ht := by decide },
  { original := ⟨23239, by norm_num⟩, p := 265091, hp := Block23040.hp265091, r := 190177, t := 147208, hrt := by decide, hc1 := Block23040.hc1265091, hpExp := Block23040.hpExp265091, ht := by decide },
  { original := ⟨23240, by norm_num⟩, p := 265093, hp := Block23040.hp265093, r := 181268, t := 216972, hrt := by decide, hc1 := Block23040.hc1265093, hpExp := Block23040.hpExp265093, ht := by decide },
  { original := ⟨23241, by norm_num⟩, p := 265117, hp := Block23040.hp265117, r := 249926, t := 111463, hrt := by decide, hc1 := Block23040.hc1265117, hpExp := Block23040.hpExp265117, ht := by decide },
  { original := ⟨23242, by norm_num⟩, p := 265123, hp := Block23040.hp265123, r := 1779, t := 122569, hrt := by decide, hc1 := Block23040.hc1265123, hpExp := Block23040.hpExp265123, ht := by decide },
  { original := ⟨23243, by norm_num⟩, p := 265141, hp := Block23040.hp265141, r := 72502, t := 33683, hrt := by decide, hc1 := Block23040.hc1265141, hpExp := Block23040.hpExp265141, ht := by decide },
  { original := ⟨23244, by norm_num⟩, p := 265163, hp := Block23040.hp265163, r := 169674, t := 61827, hrt := by decide, hc1 := Block23040.hc1265163, hpExp := Block23040.hpExp265163, ht := by decide },
  { original := ⟨23245, by norm_num⟩, p := 265193, hp := Block23040.hp265193, r := 119907, t := 204319, hrt := by decide, hc1 := Block23040.hc1265193, hpExp := Block23040.hpExp265193, ht := by decide },
  { original := ⟨23246, by norm_num⟩, p := 265193, hp := Block23040.hp265193, r := 147571, t := 264477, hrt := by decide, hc1 := Block23040.hc1265193, hpExp := Block23040.hpExp265193, ht := by decide },
  { original := ⟨23247, by norm_num⟩, p := 265193, hp := Block23040.hp265193, r := 196589, t := 61590, hrt := by decide, hc1 := Block23040.hc1265193, hpExp := Block23040.hpExp265193, ht := by decide },
  { original := ⟨23248, by norm_num⟩, p := 265231, hp := Block23040.hp265231, r := 146358, t := 38804, hrt := by decide, hc1 := Block23040.hc1265231, hpExp := Block23040.hpExp265231, ht := by decide },
  { original := ⟨23249, by norm_num⟩, p := 265241, hp := Block23040.hp265241, r := 50339, t := 143039, hrt := by decide, hc1 := Block23040.hc1265241, hpExp := Block23040.hpExp265241, ht := by decide },
  { original := ⟨23250, by norm_num⟩, p := 265249, hp := Block23040.hp265249, r := 180036, t := 109438, hrt := by decide, hc1 := Block23040.hc1265249, hpExp := Block23040.hpExp265249, ht := by decide },
  { original := ⟨23251, by norm_num⟩, p := 265261, hp := Block23040.hp265261, r := 198003, t := 34689, hrt := by decide, hc1 := Block23040.hc1265261, hpExp := Block23040.hpExp265261, ht := by decide },
  { original := ⟨23252, by norm_num⟩, p := 265273, hp := Block23040.hp265273, r := 36893, t := 248390, hrt := by decide, hc1 := Block23040.hc1265273, hpExp := Block23040.hpExp265273, ht := by decide },
  { original := ⟨23253, by norm_num⟩, p := 265273, hp := Block23040.hp265273, r := 42150, t := 215057, hrt := by decide, hc1 := Block23040.hc1265273, hpExp := Block23040.hpExp265273, ht := by decide },
  { original := ⟨23254, by norm_num⟩, p := 265273, hp := Block23040.hp265273, r := 63137, t := 67099, hrt := by decide, hc1 := Block23040.hc1265273, hpExp := Block23040.hpExp265273, ht := by decide },
  { original := ⟨23255, by norm_num⟩, p := 265277, hp := Block23040.hp265277, r := 138437, t := 112150, hrt := by decide, hc1 := Block23040.hc1265277, hpExp := Block23040.hpExp265277, ht := by decide },
  { original := ⟨23256, by norm_num⟩, p := 265277, hp := Block23040.hp265277, r := 148042, t := 46420, hrt := by decide, hc1 := Block23040.hc1265277, hpExp := Block23040.hpExp265277, ht := by decide },
  { original := ⟨23257, by norm_num⟩, p := 265277, hp := Block23040.hp265277, r := 245436, t := 106707, hrt := by decide, hc1 := Block23040.hc1265277, hpExp := Block23040.hpExp265277, ht := by decide },
  { original := ⟨23258, by norm_num⟩, p := 265333, hp := Block23040.hp265333, r := 226336, t := 235371, hrt := by decide, hc1 := Block23040.hc1265333, hpExp := Block23040.hpExp265333, ht := by decide },
  { original := ⟨23259, by norm_num⟩, p := 265339, hp := Block23040.hp265339, r := 240177, t := 85892, hrt := by decide, hc1 := Block23040.hc1265339, hpExp := Block23040.hpExp265339, ht := by decide },
  { original := ⟨23260, by norm_num⟩, p := 265381, hp := Block23040.hp265381, r := 168590, t := 245246, hrt := by decide, hc1 := Block23040.hc1265381, hpExp := Block23040.hpExp265381, ht := by decide },
  { original := ⟨23261, by norm_num⟩, p := 265399, hp := Block23040.hp265399, r := 169853, t := 86394, hrt := by decide, hc1 := Block23040.hc1265399, hpExp := Block23040.hpExp265399, ht := by decide },
  { original := ⟨23262, by norm_num⟩, p := 265403, hp := Block23040.hp265403, r := 133003, t := 160724, hrt := by decide, hc1 := Block23040.hc1265403, hpExp := Block23040.hpExp265403, ht := by decide },
  { original := ⟨23263, by norm_num⟩, p := 265423, hp := Block23040.hp265423, r := 158065, t := 71718, hrt := by decide, hc1 := Block23040.hc1265423, hpExp := Block23040.hpExp265423, ht := by decide },
  { original := ⟨23264, by norm_num⟩, p := 265471, hp := Block23040.hp265471, r := 94343, t := 105459, hrt := by decide, hc1 := Block23040.hc1265471, hpExp := Block23040.hpExp265471, ht := by decide },
  { original := ⟨23265, by norm_num⟩, p := 265483, hp := Block23040.hp265483, r := 8915, t := 40578, hrt := by decide, hc1 := Block23040.hc1265483, hpExp := Block23040.hpExp265483, ht := by decide },
  { original := ⟨23266, by norm_num⟩, p := 265493, hp := Block23040.hp265493, r := 51811, t := 54626, hrt := by decide, hc1 := Block23040.hc1265493, hpExp := Block23040.hpExp265493, ht := by decide },
  { original := ⟨23267, by norm_num⟩, p := 265513, hp := Block23040.hp265513, r := 131838, t := 96633, hrt := by decide, hc1 := Block23040.hc1265513, hpExp := Block23040.hpExp265513, ht := by decide },
  { original := ⟨23268, by norm_num⟩, p := 265567, hp := Block23040.hp265567, r := 76399, t := 12186, hrt := by decide, hc1 := Block23040.hc1265567, hpExp := Block23040.hpExp265567, ht := by decide },
  { original := ⟨23269, by norm_num⟩, p := 265567, hp := Block23040.hp265567, r := 85505, t := 75822, hrt := by decide, hc1 := Block23040.hc1265567, hpExp := Block23040.hpExp265567, ht := by decide },
  { original := ⟨23270, by norm_num⟩, p := 265567, hp := Block23040.hp265567, r := 191515, t := 177559, hrt := by decide, hc1 := Block23040.hc1265567, hpExp := Block23040.hpExp265567, ht := by decide },
  { original := ⟨23271, by norm_num⟩, p := 265571, hp := Block23040.hp265571, r := 34101, t := 174792, hrt := by decide, hc1 := Block23040.hc1265571, hpExp := Block23040.hpExp265571, ht := by decide },
  { original := ⟨23272, by norm_num⟩, p := 265613, hp := Block23040.hp265613, r := 239696, t := 198993, hrt := by decide, hc1 := Block23040.hc1265613, hpExp := Block23040.hpExp265613, ht := by decide },
  { original := ⟨23273, by norm_num⟩, p := 265619, hp := Block23040.hp265619, r := 172076, t := 58281, hrt := by decide, hc1 := Block23040.hc1265619, hpExp := Block23040.hpExp265619, ht := by decide },
  { original := ⟨23274, by norm_num⟩, p := 265703, hp := Block23040.hp265703, r := 11718, t := 14542, hrt := by decide, hc1 := Block23040.hc1265703, hpExp := Block23040.hpExp265703, ht := by decide },
  { original := ⟨23275, by norm_num⟩, p := 265703, hp := Block23040.hp265703, r := 95787, t := 73309, hrt := by decide, hc1 := Block23040.hc1265703, hpExp := Block23040.hpExp265703, ht := by decide },
  { original := ⟨23276, by norm_num⟩, p := 265703, hp := Block23040.hp265703, r := 111533, t := 177852, hrt := by decide, hc1 := Block23040.hc1265703, hpExp := Block23040.hpExp265703, ht := by decide },
  { original := ⟨23277, by norm_num⟩, p := 265709, hp := Block23040.hp265709, r := 68614, t := 124949, hrt := by decide, hc1 := Block23040.hc1265709, hpExp := Block23040.hpExp265709, ht := by decide },
  { original := ⟨23278, by norm_num⟩, p := 265711, hp := Block23040.hp265711, r := 39881, t := 186078, hrt := by decide, hc1 := Block23040.hc1265711, hpExp := Block23040.hpExp265711, ht := by decide },
  { original := ⟨23279, by norm_num⟩, p := 265711, hp := Block23040.hp265711, r := 98650, t := 55082, hrt := by decide, hc1 := Block23040.hc1265711, hpExp := Block23040.hpExp265711, ht := by decide },
  { original := ⟨23280, by norm_num⟩, p := 265711, hp := Block23040.hp265711, r := 250941, t := 24551, hrt := by decide, hc1 := Block23040.hc1265711, hpExp := Block23040.hpExp265711, ht := by decide },
  { original := ⟨23281, by norm_num⟩, p := 265717, hp := Block23040.hp265717, r := 33585, t := 4555, hrt := by decide, hc1 := Block23040.hc1265717, hpExp := Block23040.hpExp265717, ht := by decide },
  { original := ⟨23282, by norm_num⟩, p := 265717, hp := Block23040.hp265717, r := 157774, t := 58931, hrt := by decide, hc1 := Block23040.hc1265717, hpExp := Block23040.hpExp265717, ht := by decide },
  { original := ⟨23283, by norm_num⟩, p := 265717, hp := Block23040.hp265717, r := 199030, t := 202231, hrt := by decide, hc1 := Block23040.hc1265717, hpExp := Block23040.hpExp265717, ht := by decide },
  { original := ⟨23284, by norm_num⟩, p := 265729, hp := Block23040.hp265729, r := 124645, t := 178134, hrt := by decide, hc1 := Block23040.hc1265729, hpExp := Block23040.hpExp265729, ht := by decide },
  { original := ⟨23285, by norm_num⟩, p := 265739, hp := Block23040.hp265739, r := 139963, t := 245351, hrt := by decide, hc1 := Block23040.hc1265739, hpExp := Block23040.hpExp265739, ht := by decide },
  { original := ⟨23286, by norm_num⟩, p := 265739, hp := Block23040.hp265739, r := 156741, t := 108871, hrt := by decide, hc1 := Block23040.hc1265739, hpExp := Block23040.hpExp265739, ht := by decide },
  { original := ⟨23287, by norm_num⟩, p := 265739, hp := Block23040.hp265739, r := 251199, t := 177256, hrt := by decide, hc1 := Block23040.hc1265739, hpExp := Block23040.hpExp265739, ht := by decide },
  { original := ⟨23288, by norm_num⟩, p := 265747, hp := Block23040.hp265747, r := 174558, t := 259773, hrt := by decide, hc1 := Block23040.hc1265747, hpExp := Block23040.hpExp265747, ht := by decide },
  { original := ⟨23289, by norm_num⟩, p := 265757, hp := Block23040.hp265757, r := 243392, t := 17954, hrt := by decide, hc1 := Block23040.hc1265757, hpExp := Block23040.hpExp265757, ht := by decide },
  { original := ⟨23290, by norm_num⟩, p := 265781, hp := Block23040.hp265781, r := 124173, t := 72872, hrt := by decide, hc1 := Block23040.hc1265781, hpExp := Block23040.hpExp265781, ht := by decide },
  { original := ⟨23291, by norm_num⟩, p := 265807, hp := Block23040.hp265807, r := 219533, t := 205344, hrt := by decide, hc1 := Block23040.hc1265807, hpExp := Block23040.hpExp265807, ht := by decide },
  { original := ⟨23292, by norm_num⟩, p := 265813, hp := Block23040.hp265813, r := 209826, t := 202557, hrt := by decide, hc1 := Block23040.hc1265813, hpExp := Block23040.hpExp265813, ht := by decide },
  { original := ⟨23293, by norm_num⟩, p := 265819, hp := Block23040.hp265819, r := 30594, t := 234432, hrt := by decide, hc1 := Block23040.hc1265819, hpExp := Block23040.hpExp265819, ht := by decide },
  { original := ⟨23294, by norm_num⟩, p := 265819, hp := Block23040.hp265819, r := 113750, t := 141180, hrt := by decide, hc1 := Block23040.hc1265819, hpExp := Block23040.hpExp265819, ht := by decide },
  { original := ⟨23295, by norm_num⟩, p := 265819, hp := Block23040.hp265819, r := 152243, t := 156026, hrt := by decide, hc1 := Block23040.hc1265819, hpExp := Block23040.hpExp265819, ht := by decide },
  { original := ⟨23296, by norm_num⟩, p := 265847, hp := Block23040.hp265847, r := 61575, t := 179046, hrt := by decide, hc1 := Block23040.hc1265847, hpExp := Block23040.hpExp265847, ht := by decide },
  { original := ⟨23297, by norm_num⟩, p := 265847, hp := Block23040.hp265847, r := 98984, t := 129204, hrt := by decide, hc1 := Block23040.hc1265847, hpExp := Block23040.hpExp265847, ht := by decide },
  { original := ⟨23298, by norm_num⟩, p := 265847, hp := Block23040.hp265847, r := 116825, t := 223444, hrt := by decide, hc1 := Block23040.hc1265847, hpExp := Block23040.hpExp265847, ht := by decide },
  { original := ⟨23299, by norm_num⟩, p := 265861, hp := Block23040.hp265861, r := 244009, t := 111671, hrt := by decide, hc1 := Block23040.hc1265861, hpExp := Block23040.hpExp265861, ht := by decide },
  { original := ⟨23300, by norm_num⟩, p := 265871, hp := Block23040.hp265871, r := 160563, t := 203318, hrt := by decide, hc1 := Block23040.hc1265871, hpExp := Block23040.hpExp265871, ht := by decide },
  { original := ⟨23301, by norm_num⟩, p := 265883, hp := Block23040.hp265883, r := 251629, t := 111050, hrt := by decide, hc1 := Block23040.hc1265883, hpExp := Block23040.hpExp265883, ht := by decide },
  { original := ⟨23302, by norm_num⟩, p := 265921, hp := Block23040.hp265921, r := 20366, t := 175348, hrt := by decide, hc1 := Block23040.hc1265921, hpExp := Block23040.hpExp265921, ht := by decide },
  { original := ⟨23303, by norm_num⟩, p := 265961, hp := Block23040.hp265961, r := 81417, t := 226306, hrt := by decide, hc1 := Block23040.hc1265961, hpExp := Block23040.hpExp265961, ht := by decide },
  { original := ⟨23304, by norm_num⟩, p := 265987, hp := Block23040.hp265987, r := 27638, t := 244112, hrt := by decide, hc1 := Block23040.hc1265987, hpExp := Block23040.hpExp265987, ht := by decide },
  { original := ⟨23305, by norm_num⟩, p := 266003, hp := Block23040.hp266003, r := 262633, t := 156583, hrt := by decide, hc1 := Block23040.hc1266003, hpExp := Block23040.hpExp266003, ht := by decide },
  { original := ⟨23306, by norm_num⟩, p := 266023, hp := Block23040.hp266023, r := 60196, t := 2249, hrt := by decide, hc1 := Block23040.hc1266023, hpExp := Block23040.hpExp266023, ht := by decide },
  { original := ⟨23307, by norm_num⟩, p := 266023, hp := Block23040.hp266023, r := 155316, t := 235121, hrt := by decide, hc1 := Block23040.hc1266023, hpExp := Block23040.hpExp266023, ht := by decide },
  { original := ⟨23308, by norm_num⟩, p := 266023, hp := Block23040.hp266023, r := 254005, t := 28653, hrt := by decide, hc1 := Block23040.hc1266023, hpExp := Block23040.hpExp266023, ht := by decide },
  { original := ⟨23309, by norm_num⟩, p := 266027, hp := Block23040.hp266027, r := 83197, t := 21609, hrt := by decide, hc1 := Block23040.hc1266027, hpExp := Block23040.hpExp266027, ht := by decide },
  { original := ⟨23310, by norm_num⟩, p := 266029, hp := Block23040.hp266029, r := 23640, t := 259038, hrt := by decide, hc1 := Block23040.hc1266029, hpExp := Block23040.hpExp266029, ht := by decide },
  { original := ⟨23311, by norm_num⟩, p := 266029, hp := Block23040.hp266029, r := 151692, t := 82182, hrt := by decide, hc1 := Block23040.hc1266029, hpExp := Block23040.hpExp266029, ht := by decide },
  { original := ⟨23312, by norm_num⟩, p := 266029, hp := Block23040.hp266029, r := 181937, t := 190838, hrt := by decide, hc1 := Block23040.hc1266029, hpExp := Block23040.hpExp266029, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime23040 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert23040 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert23040_original : CertSeq 23040 cert23040 := by intro i; fin_cases i <;> rfl

theorem cert23040_rawRoot (i : Fin 256) : rawEval (cert23040 i).p (cert23040 i).r = 0 := by
  exact cert_rawRoot (cert23040 i)

@[simp] theorem prime23040_absNorm (i : Fin 256) :
    (prime23040 i).asIdeal.absNorm = (cert23040 i).p := by
  simp [prime23040]

@[simp] theorem prime23040_inertiaDeg (i : Fin 256) :
    (prime23040 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime23040]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert23040_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert23040_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23040_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime23040_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
