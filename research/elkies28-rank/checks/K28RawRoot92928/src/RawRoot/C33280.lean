import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block33280
theorem hp393649 : Nat.Prime 393649 := by norm_num
theorem hc1393649 : (K28Cubic.c1 : ZMod 393649) ≠ 0 := by decide
theorem hpExp393649 : ¬ 393649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393667 : Nat.Prime 393667 := by norm_num
theorem hc1393667 : (K28Cubic.c1 : ZMod 393667) ≠ 0 := by decide
theorem hpExp393667 : ¬ 393667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393671 : Nat.Prime 393671 := by norm_num
theorem hc1393671 : (K28Cubic.c1 : ZMod 393671) ≠ 0 := by decide
theorem hpExp393671 : ¬ 393671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393697 : Nat.Prime 393697 := by norm_num
theorem hc1393697 : (K28Cubic.c1 : ZMod 393697) ≠ 0 := by decide
theorem hpExp393697 : ¬ 393697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393709 : Nat.Prime 393709 := by norm_num
theorem hc1393709 : (K28Cubic.c1 : ZMod 393709) ≠ 0 := by decide
theorem hpExp393709 : ¬ 393709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393739 : Nat.Prime 393739 := by norm_num
theorem hc1393739 : (K28Cubic.c1 : ZMod 393739) ≠ 0 := by decide
theorem hpExp393739 : ¬ 393739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393761 : Nat.Prime 393761 := by norm_num
theorem hc1393761 : (K28Cubic.c1 : ZMod 393761) ≠ 0 := by decide
theorem hpExp393761 : ¬ 393761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393779 : Nat.Prime 393779 := by norm_num
theorem hc1393779 : (K28Cubic.c1 : ZMod 393779) ≠ 0 := by decide
theorem hpExp393779 : ¬ 393779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393797 : Nat.Prime 393797 := by norm_num
theorem hc1393797 : (K28Cubic.c1 : ZMod 393797) ≠ 0 := by decide
theorem hpExp393797 : ¬ 393797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393853 : Nat.Prime 393853 := by norm_num
theorem hc1393853 : (K28Cubic.c1 : ZMod 393853) ≠ 0 := by decide
theorem hpExp393853 : ¬ 393853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393863 : Nat.Prime 393863 := by norm_num
theorem hc1393863 : (K28Cubic.c1 : ZMod 393863) ≠ 0 := by decide
theorem hpExp393863 : ¬ 393863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393871 : Nat.Prime 393871 := by norm_num
theorem hc1393871 : (K28Cubic.c1 : ZMod 393871) ≠ 0 := by decide
theorem hpExp393871 : ¬ 393871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393929 : Nat.Prime 393929 := by norm_num
theorem hc1393929 : (K28Cubic.c1 : ZMod 393929) ≠ 0 := by decide
theorem hpExp393929 : ¬ 393929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393931 : Nat.Prime 393931 := by norm_num
theorem hc1393931 : (K28Cubic.c1 : ZMod 393931) ≠ 0 := by decide
theorem hpExp393931 : ¬ 393931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393961 : Nat.Prime 393961 := by norm_num
theorem hc1393961 : (K28Cubic.c1 : ZMod 393961) ≠ 0 := by decide
theorem hpExp393961 : ¬ 393961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393977 : Nat.Prime 393977 := by norm_num
theorem hc1393977 : (K28Cubic.c1 : ZMod 393977) ≠ 0 := by decide
theorem hpExp393977 : ¬ 393977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp393997 : Nat.Prime 393997 := by norm_num
theorem hc1393997 : (K28Cubic.c1 : ZMod 393997) ≠ 0 := by decide
theorem hpExp393997 : ¬ 393997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 393997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394007 : Nat.Prime 394007 := by norm_num
theorem hc1394007 : (K28Cubic.c1 : ZMod 394007) ≠ 0 := by decide
theorem hpExp394007 : ¬ 394007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394039 : Nat.Prime 394039 := by norm_num
theorem hc1394039 : (K28Cubic.c1 : ZMod 394039) ≠ 0 := by decide
theorem hpExp394039 : ¬ 394039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394049 : Nat.Prime 394049 := by norm_num
theorem hc1394049 : (K28Cubic.c1 : ZMod 394049) ≠ 0 := by decide
theorem hpExp394049 : ¬ 394049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394063 : Nat.Prime 394063 := by norm_num
theorem hc1394063 : (K28Cubic.c1 : ZMod 394063) ≠ 0 := by decide
theorem hpExp394063 : ¬ 394063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394073 : Nat.Prime 394073 := by norm_num
theorem hc1394073 : (K28Cubic.c1 : ZMod 394073) ≠ 0 := by decide
theorem hpExp394073 : ¬ 394073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394099 : Nat.Prime 394099 := by norm_num
theorem hc1394099 : (K28Cubic.c1 : ZMod 394099) ≠ 0 := by decide
theorem hpExp394099 : ¬ 394099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394123 : Nat.Prime 394123 := by norm_num
theorem hc1394123 : (K28Cubic.c1 : ZMod 394123) ≠ 0 := by decide
theorem hpExp394123 : ¬ 394123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394157 : Nat.Prime 394157 := by norm_num
theorem hc1394157 : (K28Cubic.c1 : ZMod 394157) ≠ 0 := by decide
theorem hpExp394157 : ¬ 394157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394169 : Nat.Prime 394169 := by norm_num
theorem hc1394169 : (K28Cubic.c1 : ZMod 394169) ≠ 0 := by decide
theorem hpExp394169 : ¬ 394169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394187 : Nat.Prime 394187 := by norm_num
theorem hc1394187 : (K28Cubic.c1 : ZMod 394187) ≠ 0 := by decide
theorem hpExp394187 : ¬ 394187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394241 : Nat.Prime 394241 := by norm_num
theorem hc1394241 : (K28Cubic.c1 : ZMod 394241) ≠ 0 := by decide
theorem hpExp394241 : ¬ 394241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394249 : Nat.Prime 394249 := by norm_num
theorem hc1394249 : (K28Cubic.c1 : ZMod 394249) ≠ 0 := by decide
theorem hpExp394249 : ¬ 394249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394259 : Nat.Prime 394259 := by norm_num
theorem hc1394259 : (K28Cubic.c1 : ZMod 394259) ≠ 0 := by decide
theorem hpExp394259 : ¬ 394259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394291 : Nat.Prime 394291 := by norm_num
theorem hc1394291 : (K28Cubic.c1 : ZMod 394291) ≠ 0 := by decide
theorem hpExp394291 : ¬ 394291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394319 : Nat.Prime 394319 := by norm_num
theorem hc1394319 : (K28Cubic.c1 : ZMod 394319) ≠ 0 := by decide
theorem hpExp394319 : ¬ 394319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394327 : Nat.Prime 394327 := by norm_num
theorem hc1394327 : (K28Cubic.c1 : ZMod 394327) ≠ 0 := by decide
theorem hpExp394327 : ¬ 394327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394363 : Nat.Prime 394363 := by norm_num
theorem hc1394363 : (K28Cubic.c1 : ZMod 394363) ≠ 0 := by decide
theorem hpExp394363 : ¬ 394363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394367 : Nat.Prime 394367 := by norm_num
theorem hc1394367 : (K28Cubic.c1 : ZMod 394367) ≠ 0 := by decide
theorem hpExp394367 : ¬ 394367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394369 : Nat.Prime 394369 := by norm_num
theorem hc1394369 : (K28Cubic.c1 : ZMod 394369) ≠ 0 := by decide
theorem hpExp394369 : ¬ 394369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394409 : Nat.Prime 394409 := by norm_num
theorem hc1394409 : (K28Cubic.c1 : ZMod 394409) ≠ 0 := by decide
theorem hpExp394409 : ¬ 394409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394453 : Nat.Prime 394453 := by norm_num
theorem hc1394453 : (K28Cubic.c1 : ZMod 394453) ≠ 0 := by decide
theorem hpExp394453 : ¬ 394453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394481 : Nat.Prime 394481 := by norm_num
theorem hc1394481 : (K28Cubic.c1 : ZMod 394481) ≠ 0 := by decide
theorem hpExp394481 : ¬ 394481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394489 : Nat.Prime 394489 := by norm_num
theorem hc1394489 : (K28Cubic.c1 : ZMod 394489) ≠ 0 := by decide
theorem hpExp394489 : ¬ 394489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394507 : Nat.Prime 394507 := by norm_num
theorem hc1394507 : (K28Cubic.c1 : ZMod 394507) ≠ 0 := by decide
theorem hpExp394507 : ¬ 394507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394529 : Nat.Prime 394529 := by norm_num
theorem hc1394529 : (K28Cubic.c1 : ZMod 394529) ≠ 0 := by decide
theorem hpExp394529 : ¬ 394529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394549 : Nat.Prime 394549 := by norm_num
theorem hc1394549 : (K28Cubic.c1 : ZMod 394549) ≠ 0 := by decide
theorem hpExp394549 : ¬ 394549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394571 : Nat.Prime 394571 := by norm_num
theorem hc1394571 : (K28Cubic.c1 : ZMod 394571) ≠ 0 := by decide
theorem hpExp394571 : ¬ 394571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394577 : Nat.Prime 394577 := by norm_num
theorem hc1394577 : (K28Cubic.c1 : ZMod 394577) ≠ 0 := by decide
theorem hpExp394577 : ¬ 394577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394579 : Nat.Prime 394579 := by norm_num
theorem hc1394579 : (K28Cubic.c1 : ZMod 394579) ≠ 0 := by decide
theorem hpExp394579 : ¬ 394579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394601 : Nat.Prime 394601 := by norm_num
theorem hc1394601 : (K28Cubic.c1 : ZMod 394601) ≠ 0 := by decide
theorem hpExp394601 : ¬ 394601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394633 : Nat.Prime 394633 := by norm_num
theorem hc1394633 : (K28Cubic.c1 : ZMod 394633) ≠ 0 := by decide
theorem hpExp394633 : ¬ 394633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394673 : Nat.Prime 394673 := by norm_num
theorem hc1394673 : (K28Cubic.c1 : ZMod 394673) ≠ 0 := by decide
theorem hpExp394673 : ¬ 394673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394721 : Nat.Prime 394721 := by norm_num
theorem hc1394721 : (K28Cubic.c1 : ZMod 394721) ≠ 0 := by decide
theorem hpExp394721 : ¬ 394721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394729 : Nat.Prime 394729 := by norm_num
theorem hc1394729 : (K28Cubic.c1 : ZMod 394729) ≠ 0 := by decide
theorem hpExp394729 : ¬ 394729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394733 : Nat.Prime 394733 := by norm_num
theorem hc1394733 : (K28Cubic.c1 : ZMod 394733) ≠ 0 := by decide
theorem hpExp394733 : ¬ 394733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394739 : Nat.Prime 394739 := by norm_num
theorem hc1394739 : (K28Cubic.c1 : ZMod 394739) ≠ 0 := by decide
theorem hpExp394739 : ¬ 394739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394747 : Nat.Prime 394747 := by norm_num
theorem hc1394747 : (K28Cubic.c1 : ZMod 394747) ≠ 0 := by decide
theorem hpExp394747 : ¬ 394747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394813 : Nat.Prime 394813 := by norm_num
theorem hc1394813 : (K28Cubic.c1 : ZMod 394813) ≠ 0 := by decide
theorem hpExp394813 : ¬ 394813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394817 : Nat.Prime 394817 := by norm_num
theorem hc1394817 : (K28Cubic.c1 : ZMod 394817) ≠ 0 := by decide
theorem hpExp394817 : ¬ 394817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394819 : Nat.Prime 394819 := by norm_num
theorem hc1394819 : (K28Cubic.c1 : ZMod 394819) ≠ 0 := by decide
theorem hpExp394819 : ¬ 394819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394829 : Nat.Prime 394829 := by norm_num
theorem hc1394829 : (K28Cubic.c1 : ZMod 394829) ≠ 0 := by decide
theorem hpExp394829 : ¬ 394829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394837 : Nat.Prime 394837 := by norm_num
theorem hc1394837 : (K28Cubic.c1 : ZMod 394837) ≠ 0 := by decide
theorem hpExp394837 : ¬ 394837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394861 : Nat.Prime 394861 := by norm_num
theorem hc1394861 : (K28Cubic.c1 : ZMod 394861) ≠ 0 := by decide
theorem hpExp394861 : ¬ 394861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394879 : Nat.Prime 394879 := by norm_num
theorem hc1394879 : (K28Cubic.c1 : ZMod 394879) ≠ 0 := by decide
theorem hpExp394879 : ¬ 394879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394897 : Nat.Prime 394897 := by norm_num
theorem hc1394897 : (K28Cubic.c1 : ZMod 394897) ≠ 0 := by decide
theorem hpExp394897 : ¬ 394897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394931 : Nat.Prime 394931 := by norm_num
theorem hc1394931 : (K28Cubic.c1 : ZMod 394931) ≠ 0 := by decide
theorem hpExp394931 : ¬ 394931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394963 : Nat.Prime 394963 := by norm_num
theorem hc1394963 : (K28Cubic.c1 : ZMod 394963) ≠ 0 := by decide
theorem hpExp394963 : ¬ 394963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394967 : Nat.Prime 394967 := by norm_num
theorem hc1394967 : (K28Cubic.c1 : ZMod 394967) ≠ 0 := by decide
theorem hpExp394967 : ¬ 394967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394969 : Nat.Prime 394969 := by norm_num
theorem hc1394969 : (K28Cubic.c1 : ZMod 394969) ≠ 0 := by decide
theorem hpExp394969 : ¬ 394969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp394987 : Nat.Prime 394987 := by norm_num
theorem hc1394987 : (K28Cubic.c1 : ZMod 394987) ≠ 0 := by decide
theorem hpExp394987 : ¬ 394987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 394987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395027 : Nat.Prime 395027 := by norm_num
theorem hc1395027 : (K28Cubic.c1 : ZMod 395027) ≠ 0 := by decide
theorem hpExp395027 : ¬ 395027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395039 : Nat.Prime 395039 := by norm_num
theorem hc1395039 : (K28Cubic.c1 : ZMod 395039) ≠ 0 := by decide
theorem hpExp395039 : ¬ 395039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395047 : Nat.Prime 395047 := by norm_num
theorem hc1395047 : (K28Cubic.c1 : ZMod 395047) ≠ 0 := by decide
theorem hpExp395047 : ¬ 395047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395111 : Nat.Prime 395111 := by norm_num
theorem hc1395111 : (K28Cubic.c1 : ZMod 395111) ≠ 0 := by decide
theorem hpExp395111 : ¬ 395111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395119 : Nat.Prime 395119 := by norm_num
theorem hc1395119 : (K28Cubic.c1 : ZMod 395119) ≠ 0 := by decide
theorem hpExp395119 : ¬ 395119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395137 : Nat.Prime 395137 := by norm_num
theorem hc1395137 : (K28Cubic.c1 : ZMod 395137) ≠ 0 := by decide
theorem hpExp395137 : ¬ 395137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395159 : Nat.Prime 395159 := by norm_num
theorem hc1395159 : (K28Cubic.c1 : ZMod 395159) ≠ 0 := by decide
theorem hpExp395159 : ¬ 395159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395173 : Nat.Prime 395173 := by norm_num
theorem hc1395173 : (K28Cubic.c1 : ZMod 395173) ≠ 0 := by decide
theorem hpExp395173 : ¬ 395173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395189 : Nat.Prime 395189 := by norm_num
theorem hc1395189 : (K28Cubic.c1 : ZMod 395189) ≠ 0 := by decide
theorem hpExp395189 : ¬ 395189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395243 : Nat.Prime 395243 := by norm_num
theorem hc1395243 : (K28Cubic.c1 : ZMod 395243) ≠ 0 := by decide
theorem hpExp395243 : ¬ 395243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395251 : Nat.Prime 395251 := by norm_num
theorem hc1395251 : (K28Cubic.c1 : ZMod 395251) ≠ 0 := by decide
theorem hpExp395251 : ¬ 395251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395261 : Nat.Prime 395261 := by norm_num
theorem hc1395261 : (K28Cubic.c1 : ZMod 395261) ≠ 0 := by decide
theorem hpExp395261 : ¬ 395261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395273 : Nat.Prime 395273 := by norm_num
theorem hc1395273 : (K28Cubic.c1 : ZMod 395273) ≠ 0 := by decide
theorem hpExp395273 : ¬ 395273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395287 : Nat.Prime 395287 := by norm_num
theorem hc1395287 : (K28Cubic.c1 : ZMod 395287) ≠ 0 := by decide
theorem hpExp395287 : ¬ 395287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395293 : Nat.Prime 395293 := by norm_num
theorem hc1395293 : (K28Cubic.c1 : ZMod 395293) ≠ 0 := by decide
theorem hpExp395293 : ¬ 395293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395303 : Nat.Prime 395303 := by norm_num
theorem hc1395303 : (K28Cubic.c1 : ZMod 395303) ≠ 0 := by decide
theorem hpExp395303 : ¬ 395303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395309 : Nat.Prime 395309 := by norm_num
theorem hc1395309 : (K28Cubic.c1 : ZMod 395309) ≠ 0 := by decide
theorem hpExp395309 : ¬ 395309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395377 : Nat.Prime 395377 := by norm_num
theorem hc1395377 : (K28Cubic.c1 : ZMod 395377) ≠ 0 := by decide
theorem hpExp395377 : ¬ 395377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395383 : Nat.Prime 395383 := by norm_num
theorem hc1395383 : (K28Cubic.c1 : ZMod 395383) ≠ 0 := by decide
theorem hpExp395383 : ¬ 395383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395431 : Nat.Prime 395431 := by norm_num
theorem hc1395431 : (K28Cubic.c1 : ZMod 395431) ≠ 0 := by decide
theorem hpExp395431 : ¬ 395431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395459 : Nat.Prime 395459 := by norm_num
theorem hc1395459 : (K28Cubic.c1 : ZMod 395459) ≠ 0 := by decide
theorem hpExp395459 : ¬ 395459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395533 : Nat.Prime 395533 := by norm_num
theorem hc1395533 : (K28Cubic.c1 : ZMod 395533) ≠ 0 := by decide
theorem hpExp395533 : ¬ 395533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395543 : Nat.Prime 395543 := by norm_num
theorem hc1395543 : (K28Cubic.c1 : ZMod 395543) ≠ 0 := by decide
theorem hpExp395543 : ¬ 395543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395581 : Nat.Prime 395581 := by norm_num
theorem hc1395581 : (K28Cubic.c1 : ZMod 395581) ≠ 0 := by decide
theorem hpExp395581 : ¬ 395581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395597 : Nat.Prime 395597 := by norm_num
theorem hc1395597 : (K28Cubic.c1 : ZMod 395597) ≠ 0 := by decide
theorem hpExp395597 : ¬ 395597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395621 : Nat.Prime 395621 := by norm_num
theorem hc1395621 : (K28Cubic.c1 : ZMod 395621) ≠ 0 := by decide
theorem hpExp395621 : ¬ 395621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395671 : Nat.Prime 395671 := by norm_num
theorem hc1395671 : (K28Cubic.c1 : ZMod 395671) ≠ 0 := by decide
theorem hpExp395671 : ¬ 395671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395701 : Nat.Prime 395701 := by norm_num
theorem hc1395701 : (K28Cubic.c1 : ZMod 395701) ≠ 0 := by decide
theorem hpExp395701 : ¬ 395701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395719 : Nat.Prime 395719 := by norm_num
theorem hc1395719 : (K28Cubic.c1 : ZMod 395719) ≠ 0 := by decide
theorem hpExp395719 : ¬ 395719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395737 : Nat.Prime 395737 := by norm_num
theorem hc1395737 : (K28Cubic.c1 : ZMod 395737) ≠ 0 := by decide
theorem hpExp395737 : ¬ 395737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395767 : Nat.Prime 395767 := by norm_num
theorem hc1395767 : (K28Cubic.c1 : ZMod 395767) ≠ 0 := by decide
theorem hpExp395767 : ¬ 395767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395803 : Nat.Prime 395803 := by norm_num
theorem hc1395803 : (K28Cubic.c1 : ZMod 395803) ≠ 0 := by decide
theorem hpExp395803 : ¬ 395803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395873 : Nat.Prime 395873 := by norm_num
theorem hc1395873 : (K28Cubic.c1 : ZMod 395873) ≠ 0 := by decide
theorem hpExp395873 : ¬ 395873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395897 : Nat.Prime 395897 := by norm_num
theorem hc1395897 : (K28Cubic.c1 : ZMod 395897) ≠ 0 := by decide
theorem hpExp395897 : ¬ 395897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395921 : Nat.Prime 395921 := by norm_num
theorem hc1395921 : (K28Cubic.c1 : ZMod 395921) ≠ 0 := by decide
theorem hpExp395921 : ¬ 395921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395959 : Nat.Prime 395959 := by norm_num
theorem hc1395959 : (K28Cubic.c1 : ZMod 395959) ≠ 0 := by decide
theorem hpExp395959 : ¬ 395959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp395971 : Nat.Prime 395971 := by norm_num
theorem hc1395971 : (K28Cubic.c1 : ZMod 395971) ≠ 0 := by decide
theorem hpExp395971 : ¬ 395971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 395971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396001 : Nat.Prime 396001 := by norm_num
theorem hc1396001 : (K28Cubic.c1 : ZMod 396001) ≠ 0 := by decide
theorem hpExp396001 : ¬ 396001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396029 : Nat.Prime 396029 := by norm_num
theorem hc1396029 : (K28Cubic.c1 : ZMod 396029) ≠ 0 := by decide
theorem hpExp396029 : ¬ 396029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396041 : Nat.Prime 396041 := by norm_num
theorem hc1396041 : (K28Cubic.c1 : ZMod 396041) ≠ 0 := by decide
theorem hpExp396041 : ¬ 396041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396043 : Nat.Prime 396043 := by norm_num
theorem hc1396043 : (K28Cubic.c1 : ZMod 396043) ≠ 0 := by decide
theorem hpExp396043 : ¬ 396043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396061 : Nat.Prime 396061 := by norm_num
theorem hc1396061 : (K28Cubic.c1 : ZMod 396061) ≠ 0 := by decide
theorem hpExp396061 : ¬ 396061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396079 : Nat.Prime 396079 := by norm_num
theorem hc1396079 : (K28Cubic.c1 : ZMod 396079) ≠ 0 := by decide
theorem hpExp396079 : ¬ 396079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396091 : Nat.Prime 396091 := by norm_num
theorem hc1396091 : (K28Cubic.c1 : ZMod 396091) ≠ 0 := by decide
theorem hpExp396091 : ¬ 396091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396107 : Nat.Prime 396107 := by norm_num
theorem hc1396107 : (K28Cubic.c1 : ZMod 396107) ≠ 0 := by decide
theorem hpExp396107 : ¬ 396107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396157 : Nat.Prime 396157 := by norm_num
theorem hc1396157 : (K28Cubic.c1 : ZMod 396157) ≠ 0 := by decide
theorem hpExp396157 : ¬ 396157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396173 : Nat.Prime 396173 := by norm_num
theorem hc1396173 : (K28Cubic.c1 : ZMod 396173) ≠ 0 := by decide
theorem hpExp396173 : ¬ 396173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396181 : Nat.Prime 396181 := by norm_num
theorem hc1396181 : (K28Cubic.c1 : ZMod 396181) ≠ 0 := by decide
theorem hpExp396181 : ¬ 396181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396197 : Nat.Prime 396197 := by norm_num
theorem hc1396197 : (K28Cubic.c1 : ZMod 396197) ≠ 0 := by decide
theorem hpExp396197 : ¬ 396197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396199 : Nat.Prime 396199 := by norm_num
theorem hc1396199 : (K28Cubic.c1 : ZMod 396199) ≠ 0 := by decide
theorem hpExp396199 : ¬ 396199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396203 : Nat.Prime 396203 := by norm_num
theorem hc1396203 : (K28Cubic.c1 : ZMod 396203) ≠ 0 := by decide
theorem hpExp396203 : ¬ 396203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396217 : Nat.Prime 396217 := by norm_num
theorem hc1396217 : (K28Cubic.c1 : ZMod 396217) ≠ 0 := by decide
theorem hpExp396217 : ¬ 396217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396293 : Nat.Prime 396293 := by norm_num
theorem hc1396293 : (K28Cubic.c1 : ZMod 396293) ≠ 0 := by decide
theorem hpExp396293 : ¬ 396293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396299 : Nat.Prime 396299 := by norm_num
theorem hc1396299 : (K28Cubic.c1 : ZMod 396299) ≠ 0 := by decide
theorem hpExp396299 : ¬ 396299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396301 : Nat.Prime 396301 := by norm_num
theorem hc1396301 : (K28Cubic.c1 : ZMod 396301) ≠ 0 := by decide
theorem hpExp396301 : ¬ 396301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396349 : Nat.Prime 396349 := by norm_num
theorem hc1396349 : (K28Cubic.c1 : ZMod 396349) ≠ 0 := by decide
theorem hpExp396349 : ¬ 396349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396353 : Nat.Prime 396353 := by norm_num
theorem hc1396353 : (K28Cubic.c1 : ZMod 396353) ≠ 0 := by decide
theorem hpExp396353 : ¬ 396353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396373 : Nat.Prime 396373 := by norm_num
theorem hc1396373 : (K28Cubic.c1 : ZMod 396373) ≠ 0 := by decide
theorem hpExp396373 : ¬ 396373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396379 : Nat.Prime 396379 := by norm_num
theorem hc1396379 : (K28Cubic.c1 : ZMod 396379) ≠ 0 := by decide
theorem hpExp396379 : ¬ 396379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396427 : Nat.Prime 396427 := by norm_num
theorem hc1396427 : (K28Cubic.c1 : ZMod 396427) ≠ 0 := by decide
theorem hpExp396427 : ¬ 396427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396437 : Nat.Prime 396437 := by norm_num
theorem hc1396437 : (K28Cubic.c1 : ZMod 396437) ≠ 0 := by decide
theorem hpExp396437 : ¬ 396437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396443 : Nat.Prime 396443 := by norm_num
theorem hc1396443 : (K28Cubic.c1 : ZMod 396443) ≠ 0 := by decide
theorem hpExp396443 : ¬ 396443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396449 : Nat.Prime 396449 := by norm_num
theorem hc1396449 : (K28Cubic.c1 : ZMod 396449) ≠ 0 := by decide
theorem hpExp396449 : ¬ 396449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396479 : Nat.Prime 396479 := by norm_num
theorem hc1396479 : (K28Cubic.c1 : ZMod 396479) ≠ 0 := by decide
theorem hpExp396479 : ¬ 396479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396523 : Nat.Prime 396523 := by norm_num
theorem hc1396523 : (K28Cubic.c1 : ZMod 396523) ≠ 0 := by decide
theorem hpExp396523 : ¬ 396523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396527 : Nat.Prime 396527 := by norm_num
theorem hc1396527 : (K28Cubic.c1 : ZMod 396527) ≠ 0 := by decide
theorem hpExp396527 : ¬ 396527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396541 : Nat.Prime 396541 := by norm_num
theorem hc1396541 : (K28Cubic.c1 : ZMod 396541) ≠ 0 := by decide
theorem hpExp396541 : ¬ 396541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396547 : Nat.Prime 396547 := by norm_num
theorem hc1396547 : (K28Cubic.c1 : ZMod 396547) ≠ 0 := by decide
theorem hpExp396547 : ¬ 396547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396563 : Nat.Prime 396563 := by norm_num
theorem hc1396563 : (K28Cubic.c1 : ZMod 396563) ≠ 0 := by decide
theorem hpExp396563 : ¬ 396563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396577 : Nat.Prime 396577 := by norm_num
theorem hc1396577 : (K28Cubic.c1 : ZMod 396577) ≠ 0 := by decide
theorem hpExp396577 : ¬ 396577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396619 : Nat.Prime 396619 := by norm_num
theorem hc1396619 : (K28Cubic.c1 : ZMod 396619) ≠ 0 := by decide
theorem hpExp396619 : ¬ 396619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396629 : Nat.Prime 396629 := by norm_num
theorem hc1396629 : (K28Cubic.c1 : ZMod 396629) ≠ 0 := by decide
theorem hpExp396629 : ¬ 396629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396631 : Nat.Prime 396631 := by norm_num
theorem hc1396631 : (K28Cubic.c1 : ZMod 396631) ≠ 0 := by decide
theorem hpExp396631 : ¬ 396631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396637 : Nat.Prime 396637 := by norm_num
theorem hc1396637 : (K28Cubic.c1 : ZMod 396637) ≠ 0 := by decide
theorem hpExp396637 : ¬ 396637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396647 : Nat.Prime 396647 := by norm_num
theorem hc1396647 : (K28Cubic.c1 : ZMod 396647) ≠ 0 := by decide
theorem hpExp396647 : ¬ 396647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396667 : Nat.Prime 396667 := by norm_num
theorem hc1396667 : (K28Cubic.c1 : ZMod 396667) ≠ 0 := by decide
theorem hpExp396667 : ¬ 396667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396679 : Nat.Prime 396679 := by norm_num
theorem hc1396679 : (K28Cubic.c1 : ZMod 396679) ≠ 0 := by decide
theorem hpExp396679 : ¬ 396679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396709 : Nat.Prime 396709 := by norm_num
theorem hc1396709 : (K28Cubic.c1 : ZMod 396709) ≠ 0 := by decide
theorem hpExp396709 : ¬ 396709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396713 : Nat.Prime 396713 := by norm_num
theorem hc1396713 : (K28Cubic.c1 : ZMod 396713) ≠ 0 := by decide
theorem hpExp396713 : ¬ 396713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396719 : Nat.Prime 396719 := by norm_num
theorem hc1396719 : (K28Cubic.c1 : ZMod 396719) ≠ 0 := by decide
theorem hpExp396719 : ¬ 396719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396733 : Nat.Prime 396733 := by norm_num
theorem hc1396733 : (K28Cubic.c1 : ZMod 396733) ≠ 0 := by decide
theorem hpExp396733 : ¬ 396733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396833 : Nat.Prime 396833 := by norm_num
theorem hc1396833 : (K28Cubic.c1 : ZMod 396833) ≠ 0 := by decide
theorem hpExp396833 : ¬ 396833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396881 : Nat.Prime 396881 := by norm_num
theorem hc1396881 : (K28Cubic.c1 : ZMod 396881) ≠ 0 := by decide
theorem hpExp396881 : ¬ 396881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396883 : Nat.Prime 396883 := by norm_num
theorem hc1396883 : (K28Cubic.c1 : ZMod 396883) ≠ 0 := by decide
theorem hpExp396883 : ¬ 396883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396887 : Nat.Prime 396887 := by norm_num
theorem hc1396887 : (K28Cubic.c1 : ZMod 396887) ≠ 0 := by decide
theorem hpExp396887 : ¬ 396887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396919 : Nat.Prime 396919 := by norm_num
theorem hc1396919 : (K28Cubic.c1 : ZMod 396919) ≠ 0 := by decide
theorem hpExp396919 : ¬ 396919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396937 : Nat.Prime 396937 := by norm_num
theorem hc1396937 : (K28Cubic.c1 : ZMod 396937) ≠ 0 := by decide
theorem hpExp396937 : ¬ 396937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396947 : Nat.Prime 396947 := by norm_num
theorem hc1396947 : (K28Cubic.c1 : ZMod 396947) ≠ 0 := by decide
theorem hpExp396947 : ¬ 396947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396971 : Nat.Prime 396971 := by norm_num
theorem hc1396971 : (K28Cubic.c1 : ZMod 396971) ≠ 0 := by decide
theorem hpExp396971 : ¬ 396971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396983 : Nat.Prime 396983 := by norm_num
theorem hc1396983 : (K28Cubic.c1 : ZMod 396983) ≠ 0 := by decide
theorem hpExp396983 : ¬ 396983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp396997 : Nat.Prime 396997 := by norm_num
theorem hc1396997 : (K28Cubic.c1 : ZMod 396997) ≠ 0 := by decide
theorem hpExp396997 : ¬ 396997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 396997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397013 : Nat.Prime 397013 := by norm_num
theorem hc1397013 : (K28Cubic.c1 : ZMod 397013) ≠ 0 := by decide
theorem hpExp397013 : ¬ 397013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397027 : Nat.Prime 397027 := by norm_num
theorem hc1397027 : (K28Cubic.c1 : ZMod 397027) ≠ 0 := by decide
theorem hpExp397027 : ¬ 397027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397037 : Nat.Prime 397037 := by norm_num
theorem hc1397037 : (K28Cubic.c1 : ZMod 397037) ≠ 0 := by decide
theorem hpExp397037 : ¬ 397037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397057 : Nat.Prime 397057 := by norm_num
theorem hc1397057 : (K28Cubic.c1 : ZMod 397057) ≠ 0 := by decide
theorem hpExp397057 : ¬ 397057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397073 : Nat.Prime 397073 := by norm_num
theorem hc1397073 : (K28Cubic.c1 : ZMod 397073) ≠ 0 := by decide
theorem hpExp397073 : ¬ 397073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397093 : Nat.Prime 397093 := by norm_num
theorem hc1397093 : (K28Cubic.c1 : ZMod 397093) ≠ 0 := by decide
theorem hpExp397093 : ¬ 397093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397099 : Nat.Prime 397099 := by norm_num
theorem hc1397099 : (K28Cubic.c1 : ZMod 397099) ≠ 0 := by decide
theorem hpExp397099 : ¬ 397099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397127 : Nat.Prime 397127 := by norm_num
theorem hc1397127 : (K28Cubic.c1 : ZMod 397127) ≠ 0 := by decide
theorem hpExp397127 : ¬ 397127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397151 : Nat.Prime 397151 := by norm_num
theorem hc1397151 : (K28Cubic.c1 : ZMod 397151) ≠ 0 := by decide
theorem hpExp397151 : ¬ 397151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397181 : Nat.Prime 397181 := by norm_num
theorem hc1397181 : (K28Cubic.c1 : ZMod 397181) ≠ 0 := by decide
theorem hpExp397181 : ¬ 397181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397217 : Nat.Prime 397217 := by norm_num
theorem hc1397217 : (K28Cubic.c1 : ZMod 397217) ≠ 0 := by decide
theorem hpExp397217 : ¬ 397217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397253 : Nat.Prime 397253 := by norm_num
theorem hc1397253 : (K28Cubic.c1 : ZMod 397253) ≠ 0 := by decide
theorem hpExp397253 : ¬ 397253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397259 : Nat.Prime 397259 := by norm_num
theorem hc1397259 : (K28Cubic.c1 : ZMod 397259) ≠ 0 := by decide
theorem hpExp397259 : ¬ 397259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397289 : Nat.Prime 397289 := by norm_num
theorem hc1397289 : (K28Cubic.c1 : ZMod 397289) ≠ 0 := by decide
theorem hpExp397289 : ¬ 397289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397301 : Nat.Prime 397301 := by norm_num
theorem hc1397301 : (K28Cubic.c1 : ZMod 397301) ≠ 0 := by decide
theorem hpExp397301 : ¬ 397301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397337 : Nat.Prime 397337 := by norm_num
theorem hc1397337 : (K28Cubic.c1 : ZMod 397337) ≠ 0 := by decide
theorem hpExp397337 : ¬ 397337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397379 : Nat.Prime 397379 := by norm_num
theorem hc1397379 : (K28Cubic.c1 : ZMod 397379) ≠ 0 := by decide
theorem hpExp397379 : ¬ 397379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397427 : Nat.Prime 397427 := by norm_num
theorem hc1397427 : (K28Cubic.c1 : ZMod 397427) ≠ 0 := by decide
theorem hpExp397427 : ¬ 397427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397429 : Nat.Prime 397429 := by norm_num
theorem hc1397429 : (K28Cubic.c1 : ZMod 397429) ≠ 0 := by decide
theorem hpExp397429 : ¬ 397429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397433 : Nat.Prime 397433 := by norm_num
theorem hc1397433 : (K28Cubic.c1 : ZMod 397433) ≠ 0 := by decide
theorem hpExp397433 : ¬ 397433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397459 : Nat.Prime 397459 := by norm_num
theorem hc1397459 : (K28Cubic.c1 : ZMod 397459) ≠ 0 := by decide
theorem hpExp397459 : ¬ 397459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp397493 : Nat.Prime 397493 := by norm_num
theorem hc1397493 : (K28Cubic.c1 : ZMod 397493) ≠ 0 := by decide
theorem hpExp397493 : ¬ 397493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block33280

/-- Raw-root certificates 33280 through 33535; original columns are stored explicitly. -/
def cert33280 : Fin 256 → RootCert := ![
  { original := ⟨33297, by norm_num⟩, p := 393649, hp := Block33280.hp393649, r := 102112, t := 138802, hrt := by decide, hc1 := Block33280.hc1393649, hpExp := Block33280.hpExp393649, ht := by decide },
  { original := ⟨33298, by norm_num⟩, p := 393667, hp := Block33280.hp393667, r := 61779, t := 46035, hrt := by decide, hc1 := Block33280.hc1393667, hpExp := Block33280.hpExp393667, ht := by decide },
  { original := ⟨33299, by norm_num⟩, p := 393667, hp := Block33280.hp393667, r := 66516, t := 12564, hrt := by decide, hc1 := Block33280.hc1393667, hpExp := Block33280.hpExp393667, ht := by decide },
  { original := ⟨33300, by norm_num⟩, p := 393667, hp := Block33280.hp393667, r := 193449, t := 335068, hrt := by decide, hc1 := Block33280.hc1393667, hpExp := Block33280.hpExp393667, ht := by decide },
  { original := ⟨33301, by norm_num⟩, p := 393671, hp := Block33280.hp393671, r := 87230, t := 371217, hrt := by decide, hc1 := Block33280.hc1393671, hpExp := Block33280.hpExp393671, ht := by decide },
  { original := ⟨33302, by norm_num⟩, p := 393671, hp := Block33280.hp393671, r := 150523, t := 211807, hrt := by decide, hc1 := Block33280.hc1393671, hpExp := Block33280.hpExp393671, ht := by decide },
  { original := ⟨33303, by norm_num⟩, p := 393671, hp := Block33280.hp393671, r := 212699, t := 204318, hrt := by decide, hc1 := Block33280.hc1393671, hpExp := Block33280.hpExp393671, ht := by decide },
  { original := ⟨33304, by norm_num⟩, p := 393697, hp := Block33280.hp393697, r := 145046, t := 269593, hrt := by decide, hc1 := Block33280.hc1393697, hpExp := Block33280.hpExp393697, ht := by decide },
  { original := ⟨33305, by norm_num⟩, p := 393709, hp := Block33280.hp393709, r := 387959, t := 207705, hrt := by decide, hc1 := Block33280.hc1393709, hpExp := Block33280.hpExp393709, ht := by decide },
  { original := ⟨33306, by norm_num⟩, p := 393739, hp := Block33280.hp393739, r := 202721, t := 60709, hrt := by decide, hc1 := Block33280.hc1393739, hpExp := Block33280.hpExp393739, ht := by decide },
  { original := ⟨33307, by norm_num⟩, p := 393761, hp := Block33280.hp393761, r := 135467, t := 3213, hrt := by decide, hc1 := Block33280.hc1393761, hpExp := Block33280.hpExp393761, ht := by decide },
  { original := ⟨33308, by norm_num⟩, p := 393779, hp := Block33280.hp393779, r := 114606, t := 210336, hrt := by decide, hc1 := Block33280.hc1393779, hpExp := Block33280.hpExp393779, ht := by decide },
  { original := ⟨33309, by norm_num⟩, p := 393797, hp := Block33280.hp393797, r := 138676, t := 290537, hrt := by decide, hc1 := Block33280.hc1393797, hpExp := Block33280.hpExp393797, ht := by decide },
  { original := ⟨33310, by norm_num⟩, p := 393853, hp := Block33280.hp393853, r := 67717, t := 78129, hrt := by decide, hc1 := Block33280.hc1393853, hpExp := Block33280.hpExp393853, ht := by decide },
  { original := ⟨33311, by norm_num⟩, p := 393863, hp := Block33280.hp393863, r := 318694, t := 230830, hrt := by decide, hc1 := Block33280.hc1393863, hpExp := Block33280.hpExp393863, ht := by decide },
  { original := ⟨33312, by norm_num⟩, p := 393871, hp := Block33280.hp393871, r := 166295, t := 138306, hrt := by decide, hc1 := Block33280.hc1393871, hpExp := Block33280.hpExp393871, ht := by decide },
  { original := ⟨33313, by norm_num⟩, p := 393929, hp := Block33280.hp393929, r := 115045, t := 2884, hrt := by decide, hc1 := Block33280.hc1393929, hpExp := Block33280.hpExp393929, ht := by decide },
  { original := ⟨33314, by norm_num⟩, p := 393931, hp := Block33280.hp393931, r := 188376, t := 346624, hrt := by decide, hc1 := Block33280.hc1393931, hpExp := Block33280.hpExp393931, ht := by decide },
  { original := ⟨33315, by norm_num⟩, p := 393961, hp := Block33280.hp393961, r := 153984, t := 372176, hrt := by decide, hc1 := Block33280.hc1393961, hpExp := Block33280.hpExp393961, ht := by decide },
  { original := ⟨33316, by norm_num⟩, p := 393977, hp := Block33280.hp393977, r := 74364, t := 310162, hrt := by decide, hc1 := Block33280.hc1393977, hpExp := Block33280.hpExp393977, ht := by decide },
  { original := ⟨33317, by norm_num⟩, p := 393997, hp := Block33280.hp393997, r := 303240, t := 291786, hrt := by decide, hc1 := Block33280.hc1393997, hpExp := Block33280.hpExp393997, ht := by decide },
  { original := ⟨33318, by norm_num⟩, p := 394007, hp := Block33280.hp394007, r := 292248, t := 22060, hrt := by decide, hc1 := Block33280.hc1394007, hpExp := Block33280.hpExp394007, ht := by decide },
  { original := ⟨33319, by norm_num⟩, p := 394039, hp := Block33280.hp394039, r := 352416, t := 170109, hrt := by decide, hc1 := Block33280.hc1394039, hpExp := Block33280.hpExp394039, ht := by decide },
  { original := ⟨33320, by norm_num⟩, p := 394049, hp := Block33280.hp394049, r := 16921, t := 76559, hrt := by decide, hc1 := Block33280.hc1394049, hpExp := Block33280.hpExp394049, ht := by decide },
  { original := ⟨33321, by norm_num⟩, p := 394049, hp := Block33280.hp394049, r := 32424, t := 280083, hrt := by decide, hc1 := Block33280.hc1394049, hpExp := Block33280.hpExp394049, ht := by decide },
  { original := ⟨33322, by norm_num⟩, p := 394049, hp := Block33280.hp394049, r := 102900, t := 37407, hrt := by decide, hc1 := Block33280.hc1394049, hpExp := Block33280.hpExp394049, ht := by decide },
  { original := ⟨33323, by norm_num⟩, p := 394063, hp := Block33280.hp394063, r := 240713, t := 257145, hrt := by decide, hc1 := Block33280.hc1394063, hpExp := Block33280.hpExp394063, ht := by decide },
  { original := ⟨33324, by norm_num⟩, p := 394073, hp := Block33280.hp394073, r := 208877, t := 373855, hrt := by decide, hc1 := Block33280.hc1394073, hpExp := Block33280.hpExp394073, ht := by decide },
  { original := ⟨33325, by norm_num⟩, p := 394099, hp := Block33280.hp394099, r := 103727, t := 326253, hrt := by decide, hc1 := Block33280.hc1394099, hpExp := Block33280.hpExp394099, ht := by decide },
  { original := ⟨33326, by norm_num⟩, p := 394123, hp := Block33280.hp394123, r := 67782, t := 160543, hrt := by decide, hc1 := Block33280.hc1394123, hpExp := Block33280.hpExp394123, ht := by decide },
  { original := ⟨33327, by norm_num⟩, p := 394123, hp := Block33280.hp394123, r := 96801, t := 330736, hrt := by decide, hc1 := Block33280.hc1394123, hpExp := Block33280.hpExp394123, ht := by decide },
  { original := ⟨33328, by norm_num⟩, p := 394123, hp := Block33280.hp394123, r := 101728, t := 296967, hrt := by decide, hc1 := Block33280.hc1394123, hpExp := Block33280.hpExp394123, ht := by decide },
  { original := ⟨33329, by norm_num⟩, p := 394157, hp := Block33280.hp394157, r := 175184, t := 250129, hrt := by decide, hc1 := Block33280.hc1394157, hpExp := Block33280.hpExp394157, ht := by decide },
  { original := ⟨33330, by norm_num⟩, p := 394169, hp := Block33280.hp394169, r := 45788, t := 48949, hrt := by decide, hc1 := Block33280.hc1394169, hpExp := Block33280.hpExp394169, ht := by decide },
  { original := ⟨33331, by norm_num⟩, p := 394187, hp := Block33280.hp394187, r := 60684, t := 164033, hrt := by decide, hc1 := Block33280.hc1394187, hpExp := Block33280.hpExp394187, ht := by decide },
  { original := ⟨33332, by norm_num⟩, p := 394187, hp := Block33280.hp394187, r := 139985, t := 116785, hrt := by decide, hc1 := Block33280.hc1394187, hpExp := Block33280.hpExp394187, ht := by decide },
  { original := ⟨33333, by norm_num⟩, p := 394187, hp := Block33280.hp394187, r := 382858, t := 113369, hrt := by decide, hc1 := Block33280.hc1394187, hpExp := Block33280.hpExp394187, ht := by decide },
  { original := ⟨33334, by norm_num⟩, p := 394241, hp := Block33280.hp394241, r := 346010, t := 231938, hrt := by decide, hc1 := Block33280.hc1394241, hpExp := Block33280.hpExp394241, ht := by decide },
  { original := ⟨33335, by norm_num⟩, p := 394249, hp := Block33280.hp394249, r := 155597, t := 307108, hrt := by decide, hc1 := Block33280.hc1394249, hpExp := Block33280.hpExp394249, ht := by decide },
  { original := ⟨33336, by norm_num⟩, p := 394249, hp := Block33280.hp394249, r := 252721, t := 384383, hrt := by decide, hc1 := Block33280.hc1394249, hpExp := Block33280.hpExp394249, ht := by decide },
  { original := ⟨33337, by norm_num⟩, p := 394249, hp := Block33280.hp394249, r := 382209, t := 97007, hrt := by decide, hc1 := Block33280.hc1394249, hpExp := Block33280.hpExp394249, ht := by decide },
  { original := ⟨33338, by norm_num⟩, p := 394259, hp := Block33280.hp394259, r := 38694, t := 55910, hrt := by decide, hc1 := Block33280.hc1394259, hpExp := Block33280.hpExp394259, ht := by decide },
  { original := ⟨33339, by norm_num⟩, p := 394291, hp := Block33280.hp394291, r := 75309, t := 334670, hrt := by decide, hc1 := Block33280.hc1394291, hpExp := Block33280.hpExp394291, ht := by decide },
  { original := ⟨33340, by norm_num⟩, p := 394319, hp := Block33280.hp394319, r := 82376, t := 213075, hrt := by decide, hc1 := Block33280.hc1394319, hpExp := Block33280.hpExp394319, ht := by decide },
  { original := ⟨33341, by norm_num⟩, p := 394327, hp := Block33280.hp394327, r := 205437, t := 269511, hrt := by decide, hc1 := Block33280.hc1394327, hpExp := Block33280.hpExp394327, ht := by decide },
  { original := ⟨33342, by norm_num⟩, p := 394363, hp := Block33280.hp394363, r := 295593, t := 176976, hrt := by decide, hc1 := Block33280.hc1394363, hpExp := Block33280.hpExp394363, ht := by decide },
  { original := ⟨33343, by norm_num⟩, p := 394367, hp := Block33280.hp394367, r := 53707, t := 157997, hrt := by decide, hc1 := Block33280.hc1394367, hpExp := Block33280.hpExp394367, ht := by decide },
  { original := ⟨33344, by norm_num⟩, p := 394369, hp := Block33280.hp394369, r := 277967, t := 346335, hrt := by decide, hc1 := Block33280.hc1394369, hpExp := Block33280.hpExp394369, ht := by decide },
  { original := ⟨33345, by norm_num⟩, p := 394409, hp := Block33280.hp394409, r := 43054, t := 362301, hrt := by decide, hc1 := Block33280.hc1394409, hpExp := Block33280.hpExp394409, ht := by decide },
  { original := ⟨33346, by norm_num⟩, p := 394409, hp := Block33280.hp394409, r := 241994, t := 11788, hrt := by decide, hc1 := Block33280.hc1394409, hpExp := Block33280.hpExp394409, ht := by decide },
  { original := ⟨33347, by norm_num⟩, p := 394409, hp := Block33280.hp394409, r := 318399, t := 20320, hrt := by decide, hc1 := Block33280.hc1394409, hpExp := Block33280.hpExp394409, ht := by decide },
  { original := ⟨33348, by norm_num⟩, p := 394453, hp := Block33280.hp394453, r := 164051, t := 70369, hrt := by decide, hc1 := Block33280.hc1394453, hpExp := Block33280.hpExp394453, ht := by decide },
  { original := ⟨33349, by norm_num⟩, p := 394481, hp := Block33280.hp394481, r := 173474, t := 280438, hrt := by decide, hc1 := Block33280.hc1394481, hpExp := Block33280.hpExp394481, ht := by decide },
  { original := ⟨33350, by norm_num⟩, p := 394489, hp := Block33280.hp394489, r := 58833, t := 60399, hrt := by decide, hc1 := Block33280.hc1394489, hpExp := Block33280.hpExp394489, ht := by decide },
  { original := ⟨33351, by norm_num⟩, p := 394489, hp := Block33280.hp394489, r := 165859, t := 216239, hrt := by decide, hc1 := Block33280.hc1394489, hpExp := Block33280.hpExp394489, ht := by decide },
  { original := ⟨33352, by norm_num⟩, p := 394489, hp := Block33280.hp394489, r := 379150, t := 117851, hrt := by decide, hc1 := Block33280.hc1394489, hpExp := Block33280.hpExp394489, ht := by decide },
  { original := ⟨33353, by norm_num⟩, p := 394507, hp := Block33280.hp394507, r := 343972, t := 31037, hrt := by decide, hc1 := Block33280.hc1394507, hpExp := Block33280.hpExp394507, ht := by decide },
  { original := ⟨33354, by norm_num⟩, p := 394529, hp := Block33280.hp394529, r := 34297, t := 256861, hrt := by decide, hc1 := Block33280.hc1394529, hpExp := Block33280.hpExp394529, ht := by decide },
  { original := ⟨33355, by norm_num⟩, p := 394549, hp := Block33280.hp394549, r := 38047, t := 147482, hrt := by decide, hc1 := Block33280.hc1394549, hpExp := Block33280.hpExp394549, ht := by decide },
  { original := ⟨33356, by norm_num⟩, p := 394571, hp := Block33280.hp394571, r := 142552, t := 330538, hrt := by decide, hc1 := Block33280.hc1394571, hpExp := Block33280.hpExp394571, ht := by decide },
  { original := ⟨33357, by norm_num⟩, p := 394577, hp := Block33280.hp394577, r := 19053, t := 171993, hrt := by decide, hc1 := Block33280.hc1394577, hpExp := Block33280.hpExp394577, ht := by decide },
  { original := ⟨33358, by norm_num⟩, p := 394577, hp := Block33280.hp394577, r := 195426, t := 314192, hrt := by decide, hc1 := Block33280.hc1394577, hpExp := Block33280.hpExp394577, ht := by decide },
  { original := ⟨33359, by norm_num⟩, p := 394577, hp := Block33280.hp394577, r := 261368, t := 302969, hrt := by decide, hc1 := Block33280.hc1394577, hpExp := Block33280.hpExp394577, ht := by decide },
  { original := ⟨33360, by norm_num⟩, p := 394579, hp := Block33280.hp394579, r := 289699, t := 156942, hrt := by decide, hc1 := Block33280.hc1394579, hpExp := Block33280.hpExp394579, ht := by decide },
  { original := ⟨33361, by norm_num⟩, p := 394601, hp := Block33280.hp394601, r := 35305, t := 309351, hrt := by decide, hc1 := Block33280.hc1394601, hpExp := Block33280.hpExp394601, ht := by decide },
  { original := ⟨33362, by norm_num⟩, p := 394601, hp := Block33280.hp394601, r := 143921, t := 357477, hrt := by decide, hc1 := Block33280.hc1394601, hpExp := Block33280.hpExp394601, ht := by decide },
  { original := ⟨33363, by norm_num⟩, p := 394601, hp := Block33280.hp394601, r := 188498, t := 122374, hrt := by decide, hc1 := Block33280.hc1394601, hpExp := Block33280.hpExp394601, ht := by decide },
  { original := ⟨33364, by norm_num⟩, p := 394633, hp := Block33280.hp394633, r := 189317, t := 24028, hrt := by decide, hc1 := Block33280.hc1394633, hpExp := Block33280.hpExp394633, ht := by decide },
  { original := ⟨33365, by norm_num⟩, p := 394633, hp := Block33280.hp394633, r := 245693, t := 231185, hrt := by decide, hc1 := Block33280.hc1394633, hpExp := Block33280.hpExp394633, ht := by decide },
  { original := ⟨33366, by norm_num⟩, p := 394633, hp := Block33280.hp394633, r := 288974, t := 139420, hrt := by decide, hc1 := Block33280.hc1394633, hpExp := Block33280.hpExp394633, ht := by decide },
  { original := ⟨33367, by norm_num⟩, p := 394673, hp := Block33280.hp394673, r := 139282, t := 255032, hrt := by decide, hc1 := Block33280.hc1394673, hpExp := Block33280.hpExp394673, ht := by decide },
  { original := ⟨33368, by norm_num⟩, p := 394721, hp := Block33280.hp394721, r := 196550, t := 186336, hrt := by decide, hc1 := Block33280.hc1394721, hpExp := Block33280.hpExp394721, ht := by decide },
  { original := ⟨33369, by norm_num⟩, p := 394729, hp := Block33280.hp394729, r := 269656, t := 13790, hrt := by decide, hc1 := Block33280.hc1394729, hpExp := Block33280.hpExp394729, ht := by decide },
  { original := ⟨33370, by norm_num⟩, p := 394733, hp := Block33280.hp394733, r := 281010, t := 21541, hrt := by decide, hc1 := Block33280.hc1394733, hpExp := Block33280.hpExp394733, ht := by decide },
  { original := ⟨33371, by norm_num⟩, p := 394739, hp := Block33280.hp394739, r := 198337, t := 166700, hrt := by decide, hc1 := Block33280.hc1394739, hpExp := Block33280.hpExp394739, ht := by decide },
  { original := ⟨33372, by norm_num⟩, p := 394747, hp := Block33280.hp394747, r := 54129, t := 242678, hrt := by decide, hc1 := Block33280.hc1394747, hpExp := Block33280.hpExp394747, ht := by decide },
  { original := ⟨33373, by norm_num⟩, p := 394813, hp := Block33280.hp394813, r := 35215, t := 117051, hrt := by decide, hc1 := Block33280.hc1394813, hpExp := Block33280.hpExp394813, ht := by decide },
  { original := ⟨33374, by norm_num⟩, p := 394817, hp := Block33280.hp394817, r := 248429, t := 371409, hrt := by decide, hc1 := Block33280.hc1394817, hpExp := Block33280.hpExp394817, ht := by decide },
  { original := ⟨33375, by norm_num⟩, p := 394819, hp := Block33280.hp394819, r := 27915, t := 167765, hrt := by decide, hc1 := Block33280.hc1394819, hpExp := Block33280.hpExp394819, ht := by decide },
  { original := ⟨33376, by norm_num⟩, p := 394829, hp := Block33280.hp394829, r := 182841, t := 94868, hrt := by decide, hc1 := Block33280.hc1394829, hpExp := Block33280.hpExp394829, ht := by decide },
  { original := ⟨33377, by norm_num⟩, p := 394837, hp := Block33280.hp394837, r := 116854, t := 243920, hrt := by decide, hc1 := Block33280.hc1394837, hpExp := Block33280.hpExp394837, ht := by decide },
  { original := ⟨33378, by norm_num⟩, p := 394861, hp := Block33280.hp394861, r := 51443, t := 60637, hrt := by decide, hc1 := Block33280.hc1394861, hpExp := Block33280.hpExp394861, ht := by decide },
  { original := ⟨33379, by norm_num⟩, p := 394879, hp := Block33280.hp394879, r := 319557, t := 254469, hrt := by decide, hc1 := Block33280.hc1394879, hpExp := Block33280.hpExp394879, ht := by decide },
  { original := ⟨33380, by norm_num⟩, p := 394897, hp := Block33280.hp394897, r := 357537, t := 196736, hrt := by decide, hc1 := Block33280.hc1394897, hpExp := Block33280.hpExp394897, ht := by decide },
  { original := ⟨33381, by norm_num⟩, p := 394931, hp := Block33280.hp394931, r := 284242, t := 332538, hrt := by decide, hc1 := Block33280.hc1394931, hpExp := Block33280.hpExp394931, ht := by decide },
  { original := ⟨33382, by norm_num⟩, p := 394963, hp := Block33280.hp394963, r := 213999, t := 228059, hrt := by decide, hc1 := Block33280.hc1394963, hpExp := Block33280.hpExp394963, ht := by decide },
  { original := ⟨33383, by norm_num⟩, p := 394967, hp := Block33280.hp394967, r := 25893, t := 335951, hrt := by decide, hc1 := Block33280.hc1394967, hpExp := Block33280.hpExp394967, ht := by decide },
  { original := ⟨33384, by norm_num⟩, p := 394969, hp := Block33280.hp394969, r := 94635, t := 380899, hrt := by decide, hc1 := Block33280.hc1394969, hpExp := Block33280.hpExp394969, ht := by decide },
  { original := ⟨33385, by norm_num⟩, p := 394987, hp := Block33280.hp394987, r := 206409, t := 58845, hrt := by decide, hc1 := Block33280.hc1394987, hpExp := Block33280.hpExp394987, ht := by decide },
  { original := ⟨33386, by norm_num⟩, p := 395027, hp := Block33280.hp395027, r := 9153, t := 94775, hrt := by decide, hc1 := Block33280.hc1395027, hpExp := Block33280.hpExp395027, ht := by decide },
  { original := ⟨33387, by norm_num⟩, p := 395039, hp := Block33280.hp395039, r := 173815, t := 40281, hrt := by decide, hc1 := Block33280.hc1395039, hpExp := Block33280.hpExp395039, ht := by decide },
  { original := ⟨33388, by norm_num⟩, p := 395047, hp := Block33280.hp395047, r := 10095, t := 354932, hrt := by decide, hc1 := Block33280.hc1395047, hpExp := Block33280.hpExp395047, ht := by decide },
  { original := ⟨33389, by norm_num⟩, p := 395111, hp := Block33280.hp395111, r := 146648, t := 114097, hrt := by decide, hc1 := Block33280.hc1395111, hpExp := Block33280.hpExp395111, ht := by decide },
  { original := ⟨33390, by norm_num⟩, p := 395119, hp := Block33280.hp395119, r := 284888, t := 37018, hrt := by decide, hc1 := Block33280.hc1395119, hpExp := Block33280.hpExp395119, ht := by decide },
  { original := ⟨33391, by norm_num⟩, p := 395137, hp := Block33280.hp395137, r := 132030, t := 142041, hrt := by decide, hc1 := Block33280.hc1395137, hpExp := Block33280.hpExp395137, ht := by decide },
  { original := ⟨33392, by norm_num⟩, p := 395159, hp := Block33280.hp395159, r := 176335, t := 102761, hrt := by decide, hc1 := Block33280.hc1395159, hpExp := Block33280.hpExp395159, ht := by decide },
  { original := ⟨33393, by norm_num⟩, p := 395159, hp := Block33280.hp395159, r := 199092, t := 339872, hrt := by decide, hc1 := Block33280.hc1395159, hpExp := Block33280.hpExp395159, ht := by decide },
  { original := ⟨33394, by norm_num⟩, p := 395159, hp := Block33280.hp395159, r := 202805, t := 347685, hrt := by decide, hc1 := Block33280.hc1395159, hpExp := Block33280.hpExp395159, ht := by decide },
  { original := ⟨33395, by norm_num⟩, p := 395173, hp := Block33280.hp395173, r := 268863, t := 164631, hrt := by decide, hc1 := Block33280.hc1395173, hpExp := Block33280.hpExp395173, ht := by decide },
  { original := ⟨33396, by norm_num⟩, p := 395189, hp := Block33280.hp395189, r := 146951, t := 318658, hrt := by decide, hc1 := Block33280.hc1395189, hpExp := Block33280.hpExp395189, ht := by decide },
  { original := ⟨33397, by norm_num⟩, p := 395243, hp := Block33280.hp395243, r := 354599, t := 147722, hrt := by decide, hc1 := Block33280.hc1395243, hpExp := Block33280.hpExp395243, ht := by decide },
  { original := ⟨33398, by norm_num⟩, p := 395251, hp := Block33280.hp395251, r := 100547, t := 30514, hrt := by decide, hc1 := Block33280.hc1395251, hpExp := Block33280.hpExp395251, ht := by decide },
  { original := ⟨33399, by norm_num⟩, p := 395251, hp := Block33280.hp395251, r := 352316, t := 308507, hrt := by decide, hc1 := Block33280.hc1395251, hpExp := Block33280.hpExp395251, ht := by decide },
  { original := ⟨33400, by norm_num⟩, p := 395251, hp := Block33280.hp395251, r := 387634, t := 56230, hrt := by decide, hc1 := Block33280.hc1395251, hpExp := Block33280.hpExp395251, ht := by decide },
  { original := ⟨33401, by norm_num⟩, p := 395261, hp := Block33280.hp395261, r := 31228, t := 63456, hrt := by decide, hc1 := Block33280.hc1395261, hpExp := Block33280.hpExp395261, ht := by decide },
  { original := ⟨33402, by norm_num⟩, p := 395273, hp := Block33280.hp395273, r := 30083, t := 123255, hrt := by decide, hc1 := Block33280.hc1395273, hpExp := Block33280.hpExp395273, ht := by decide },
  { original := ⟨33403, by norm_num⟩, p := 395273, hp := Block33280.hp395273, r := 61099, t := 25281, hrt := by decide, hc1 := Block33280.hc1395273, hpExp := Block33280.hpExp395273, ht := by decide },
  { original := ⟨33404, by norm_num⟩, p := 395273, hp := Block33280.hp395273, r := 186131, t := 246737, hrt := by decide, hc1 := Block33280.hc1395273, hpExp := Block33280.hpExp395273, ht := by decide },
  { original := ⟨33405, by norm_num⟩, p := 395287, hp := Block33280.hp395287, r := 14324, t := 109691, hrt := by decide, hc1 := Block33280.hc1395287, hpExp := Block33280.hpExp395287, ht := by decide },
  { original := ⟨33406, by norm_num⟩, p := 395287, hp := Block33280.hp395287, r := 245730, t := 95578, hrt := by decide, hc1 := Block33280.hc1395287, hpExp := Block33280.hpExp395287, ht := by decide },
  { original := ⟨33407, by norm_num⟩, p := 395287, hp := Block33280.hp395287, r := 246728, t := 190018, hrt := by decide, hc1 := Block33280.hc1395287, hpExp := Block33280.hpExp395287, ht := by decide },
  { original := ⟨33408, by norm_num⟩, p := 395293, hp := Block33280.hp395293, r := 287200, t := 176957, hrt := by decide, hc1 := Block33280.hc1395293, hpExp := Block33280.hpExp395293, ht := by decide },
  { original := ⟨33409, by norm_num⟩, p := 395303, hp := Block33280.hp395303, r := 357137, t := 250118, hrt := by decide, hc1 := Block33280.hc1395303, hpExp := Block33280.hpExp395303, ht := by decide },
  { original := ⟨33410, by norm_num⟩, p := 395309, hp := Block33280.hp395309, r := 218596, t := 219201, hrt := by decide, hc1 := Block33280.hc1395309, hpExp := Block33280.hpExp395309, ht := by decide },
  { original := ⟨33411, by norm_num⟩, p := 395377, hp := Block33280.hp395377, r := 268614, t := 159037, hrt := by decide, hc1 := Block33280.hc1395377, hpExp := Block33280.hpExp395377, ht := by decide },
  { original := ⟨33412, by norm_num⟩, p := 395383, hp := Block33280.hp395383, r := 37299, t := 337183, hrt := by decide, hc1 := Block33280.hc1395383, hpExp := Block33280.hpExp395383, ht := by decide },
  { original := ⟨33413, by norm_num⟩, p := 395431, hp := Block33280.hp395431, r := 9174, t := 105594, hrt := by decide, hc1 := Block33280.hc1395431, hpExp := Block33280.hpExp395431, ht := by decide },
  { original := ⟨33414, by norm_num⟩, p := 395459, hp := Block33280.hp395459, r := 288942, t := 178802, hrt := by decide, hc1 := Block33280.hc1395459, hpExp := Block33280.hpExp395459, ht := by decide },
  { original := ⟨33415, by norm_num⟩, p := 395533, hp := Block33280.hp395533, r := 269706, t := 34786, hrt := by decide, hc1 := Block33280.hc1395533, hpExp := Block33280.hpExp395533, ht := by decide },
  { original := ⟨33416, by norm_num⟩, p := 395543, hp := Block33280.hp395543, r := 316068, t := 227500, hrt := by decide, hc1 := Block33280.hc1395543, hpExp := Block33280.hpExp395543, ht := by decide },
  { original := ⟨33417, by norm_num⟩, p := 395581, hp := Block33280.hp395581, r := 315474, t := 263012, hrt := by decide, hc1 := Block33280.hc1395581, hpExp := Block33280.hpExp395581, ht := by decide },
  { original := ⟨33418, by norm_num⟩, p := 395597, hp := Block33280.hp395597, r := 344140, t := 159297, hrt := by decide, hc1 := Block33280.hc1395597, hpExp := Block33280.hpExp395597, ht := by decide },
  { original := ⟨33419, by norm_num⟩, p := 395621, hp := Block33280.hp395621, r := 89326, t := 374676, hrt := by decide, hc1 := Block33280.hc1395621, hpExp := Block33280.hpExp395621, ht := by decide },
  { original := ⟨33420, by norm_num⟩, p := 395621, hp := Block33280.hp395621, r := 116321, t := 103983, hrt := by decide, hc1 := Block33280.hc1395621, hpExp := Block33280.hpExp395621, ht := by decide },
  { original := ⟨33421, by norm_num⟩, p := 395621, hp := Block33280.hp395621, r := 341042, t := 312583, hrt := by decide, hc1 := Block33280.hc1395621, hpExp := Block33280.hpExp395621, ht := by decide },
  { original := ⟨33422, by norm_num⟩, p := 395671, hp := Block33280.hp395671, r := 182864, t := 2638, hrt := by decide, hc1 := Block33280.hc1395671, hpExp := Block33280.hpExp395671, ht := by decide },
  { original := ⟨33423, by norm_num⟩, p := 395701, hp := Block33280.hp395701, r := 223685, t := 297050, hrt := by decide, hc1 := Block33280.hc1395701, hpExp := Block33280.hpExp395701, ht := by decide },
  { original := ⟨33424, by norm_num⟩, p := 395701, hp := Block33280.hp395701, r := 260089, t := 21015, hrt := by decide, hc1 := Block33280.hc1395701, hpExp := Block33280.hpExp395701, ht := by decide },
  { original := ⟨33425, by norm_num⟩, p := 395701, hp := Block33280.hp395701, r := 280237, t := 77636, hrt := by decide, hc1 := Block33280.hc1395701, hpExp := Block33280.hpExp395701, ht := by decide },
  { original := ⟨33426, by norm_num⟩, p := 395719, hp := Block33280.hp395719, r := 137331, t := 87362, hrt := by decide, hc1 := Block33280.hc1395719, hpExp := Block33280.hpExp395719, ht := by decide },
  { original := ⟨33427, by norm_num⟩, p := 395737, hp := Block33280.hp395737, r := 145106, t := 135497, hrt := by decide, hc1 := Block33280.hc1395737, hpExp := Block33280.hpExp395737, ht := by decide },
  { original := ⟨33428, by norm_num⟩, p := 395767, hp := Block33280.hp395767, r := 74293, t := 303779, hrt := by decide, hc1 := Block33280.hc1395767, hpExp := Block33280.hpExp395767, ht := by decide },
  { original := ⟨33429, by norm_num⟩, p := 395803, hp := Block33280.hp395803, r := 85623, t := 326284, hrt := by decide, hc1 := Block33280.hc1395803, hpExp := Block33280.hpExp395803, ht := by decide },
  { original := ⟨33430, by norm_num⟩, p := 395873, hp := Block33280.hp395873, r := 60101, t := 167954, hrt := by decide, hc1 := Block33280.hc1395873, hpExp := Block33280.hpExp395873, ht := by decide },
  { original := ⟨33431, by norm_num⟩, p := 395897, hp := Block33280.hp395897, r := 392482, t := 376515, hrt := by decide, hc1 := Block33280.hc1395897, hpExp := Block33280.hpExp395897, ht := by decide },
  { original := ⟨33432, by norm_num⟩, p := 395921, hp := Block33280.hp395921, r := 143515, t := 300797, hrt := by decide, hc1 := Block33280.hc1395921, hpExp := Block33280.hpExp395921, ht := by decide },
  { original := ⟨33433, by norm_num⟩, p := 395959, hp := Block33280.hp395959, r := 96757, t := 177078, hrt := by decide, hc1 := Block33280.hc1395959, hpExp := Block33280.hpExp395959, ht := by decide },
  { original := ⟨33434, by norm_num⟩, p := 395971, hp := Block33280.hp395971, r := 301612, t := 15948, hrt := by decide, hc1 := Block33280.hc1395971, hpExp := Block33280.hpExp395971, ht := by decide },
  { original := ⟨33435, by norm_num⟩, p := 396001, hp := Block33280.hp396001, r := 36729, t := 26265, hrt := by decide, hc1 := Block33280.hc1396001, hpExp := Block33280.hpExp396001, ht := by decide },
  { original := ⟨33436, by norm_num⟩, p := 396001, hp := Block33280.hp396001, r := 160435, t := 96259, hrt := by decide, hc1 := Block33280.hc1396001, hpExp := Block33280.hpExp396001, ht := by decide },
  { original := ⟨33437, by norm_num⟩, p := 396001, hp := Block33280.hp396001, r := 235143, t := 273477, hrt := by decide, hc1 := Block33280.hc1396001, hpExp := Block33280.hpExp396001, ht := by decide },
  { original := ⟨33438, by norm_num⟩, p := 396029, hp := Block33280.hp396029, r := 285068, t := 311855, hrt := by decide, hc1 := Block33280.hc1396029, hpExp := Block33280.hpExp396029, ht := by decide },
  { original := ⟨33439, by norm_num⟩, p := 396041, hp := Block33280.hp396041, r := 169085, t := 167938, hrt := by decide, hc1 := Block33280.hc1396041, hpExp := Block33280.hpExp396041, ht := by decide },
  { original := ⟨33440, by norm_num⟩, p := 396043, hp := Block33280.hp396043, r := 113068, t := 139737, hrt := by decide, hc1 := Block33280.hc1396043, hpExp := Block33280.hpExp396043, ht := by decide },
  { original := ⟨33441, by norm_num⟩, p := 396061, hp := Block33280.hp396061, r := 259041, t := 249369, hrt := by decide, hc1 := Block33280.hc1396061, hpExp := Block33280.hpExp396061, ht := by decide },
  { original := ⟨33442, by norm_num⟩, p := 396079, hp := Block33280.hp396079, r := 345774, t := 268806, hrt := by decide, hc1 := Block33280.hc1396079, hpExp := Block33280.hpExp396079, ht := by decide },
  { original := ⟨33443, by norm_num⟩, p := 396091, hp := Block33280.hp396091, r := 331569, t := 222007, hrt := by decide, hc1 := Block33280.hc1396091, hpExp := Block33280.hpExp396091, ht := by decide },
  { original := ⟨33444, by norm_num⟩, p := 396107, hp := Block33280.hp396107, r := 87900, t := 124461, hrt := by decide, hc1 := Block33280.hc1396107, hpExp := Block33280.hpExp396107, ht := by decide },
  { original := ⟨33445, by norm_num⟩, p := 396107, hp := Block33280.hp396107, r := 92223, t := 25868, hrt := by decide, hc1 := Block33280.hc1396107, hpExp := Block33280.hpExp396107, ht := by decide },
  { original := ⟨33446, by norm_num⟩, p := 396107, hp := Block33280.hp396107, r := 179011, t := 245778, hrt := by decide, hc1 := Block33280.hc1396107, hpExp := Block33280.hpExp396107, ht := by decide },
  { original := ⟨33447, by norm_num⟩, p := 396157, hp := Block33280.hp396157, r := 95193, t := 134479, hrt := by decide, hc1 := Block33280.hc1396157, hpExp := Block33280.hpExp396157, ht := by decide },
  { original := ⟨33448, by norm_num⟩, p := 396157, hp := Block33280.hp396157, r := 212591, t := 183620, hrt := by decide, hc1 := Block33280.hc1396157, hpExp := Block33280.hpExp396157, ht := by decide },
  { original := ⟨33449, by norm_num⟩, p := 396157, hp := Block33280.hp396157, r := 259377, t := 78058, hrt := by decide, hc1 := Block33280.hc1396157, hpExp := Block33280.hpExp396157, ht := by decide },
  { original := ⟨33450, by norm_num⟩, p := 396173, hp := Block33280.hp396173, r := 325963, t := 110158, hrt := by decide, hc1 := Block33280.hc1396173, hpExp := Block33280.hpExp396173, ht := by decide },
  { original := ⟨33451, by norm_num⟩, p := 396181, hp := Block33280.hp396181, r := 364850, t := 334181, hrt := by decide, hc1 := Block33280.hc1396181, hpExp := Block33280.hpExp396181, ht := by decide },
  { original := ⟨33452, by norm_num⟩, p := 396197, hp := Block33280.hp396197, r := 116353, t := 36583, hrt := by decide, hc1 := Block33280.hc1396197, hpExp := Block33280.hpExp396197, ht := by decide },
  { original := ⟨33453, by norm_num⟩, p := 396199, hp := Block33280.hp396199, r := 203205, t := 2602, hrt := by decide, hc1 := Block33280.hc1396199, hpExp := Block33280.hpExp396199, ht := by decide },
  { original := ⟨33454, by norm_num⟩, p := 396203, hp := Block33280.hp396203, r := 50382, t := 178276, hrt := by decide, hc1 := Block33280.hc1396203, hpExp := Block33280.hpExp396203, ht := by decide },
  { original := ⟨33455, by norm_num⟩, p := 396217, hp := Block33280.hp396217, r := 392741, t := 62947, hrt := by decide, hc1 := Block33280.hc1396217, hpExp := Block33280.hpExp396217, ht := by decide },
  { original := ⟨33456, by norm_num⟩, p := 396293, hp := Block33280.hp396293, r := 336279, t := 388328, hrt := by decide, hc1 := Block33280.hc1396293, hpExp := Block33280.hpExp396293, ht := by decide },
  { original := ⟨33457, by norm_num⟩, p := 396299, hp := Block33280.hp396299, r := 121801, t := 160899, hrt := by decide, hc1 := Block33280.hc1396299, hpExp := Block33280.hpExp396299, ht := by decide },
  { original := ⟨33458, by norm_num⟩, p := 396301, hp := Block33280.hp396301, r := 377543, t := 102484, hrt := by decide, hc1 := Block33280.hc1396301, hpExp := Block33280.hpExp396301, ht := by decide },
  { original := ⟨33459, by norm_num⟩, p := 396349, hp := Block33280.hp396349, r := 10646, t := 113829, hrt := by decide, hc1 := Block33280.hc1396349, hpExp := Block33280.hpExp396349, ht := by decide },
  { original := ⟨33460, by norm_num⟩, p := 396353, hp := Block33280.hp396353, r := 199247, t := 269358, hrt := by decide, hc1 := Block33280.hc1396353, hpExp := Block33280.hpExp396353, ht := by decide },
  { original := ⟨33461, by norm_num⟩, p := 396373, hp := Block33280.hp396373, r := 204214, t := 141899, hrt := by decide, hc1 := Block33280.hc1396373, hpExp := Block33280.hpExp396373, ht := by decide },
  { original := ⟨33462, by norm_num⟩, p := 396373, hp := Block33280.hp396373, r := 351701, t := 308920, hrt := by decide, hc1 := Block33280.hc1396373, hpExp := Block33280.hpExp396373, ht := by decide },
  { original := ⟨33463, by norm_num⟩, p := 396373, hp := Block33280.hp396373, r := 354790, t := 341927, hrt := by decide, hc1 := Block33280.hc1396373, hpExp := Block33280.hpExp396373, ht := by decide },
  { original := ⟨33464, by norm_num⟩, p := 396379, hp := Block33280.hp396379, r := 185274, t := 367636, hrt := by decide, hc1 := Block33280.hc1396379, hpExp := Block33280.hpExp396379, ht := by decide },
  { original := ⟨33465, by norm_num⟩, p := 396379, hp := Block33280.hp396379, r := 214537, t := 209892, hrt := by decide, hc1 := Block33280.hc1396379, hpExp := Block33280.hpExp396379, ht := by decide },
  { original := ⟨33466, by norm_num⟩, p := 396379, hp := Block33280.hp396379, r := 265818, t := 215230, hrt := by decide, hc1 := Block33280.hc1396379, hpExp := Block33280.hpExp396379, ht := by decide },
  { original := ⟨33467, by norm_num⟩, p := 396427, hp := Block33280.hp396427, r := 116475, t := 306848, hrt := by decide, hc1 := Block33280.hc1396427, hpExp := Block33280.hpExp396427, ht := by decide },
  { original := ⟨33468, by norm_num⟩, p := 396437, hp := Block33280.hp396437, r := 62945, t := 327240, hrt := by decide, hc1 := Block33280.hc1396437, hpExp := Block33280.hpExp396437, ht := by decide },
  { original := ⟨33469, by norm_num⟩, p := 396443, hp := Block33280.hp396443, r := 11117, t := 89281, hrt := by decide, hc1 := Block33280.hc1396443, hpExp := Block33280.hpExp396443, ht := by decide },
  { original := ⟨33470, by norm_num⟩, p := 396449, hp := Block33280.hp396449, r := 44476, t := 323193, hrt := by decide, hc1 := Block33280.hc1396449, hpExp := Block33280.hpExp396449, ht := by decide },
  { original := ⟨33471, by norm_num⟩, p := 396449, hp := Block33280.hp396449, r := 288868, t := 11866, hrt := by decide, hc1 := Block33280.hc1396449, hpExp := Block33280.hpExp396449, ht := by decide },
  { original := ⟨33472, by norm_num⟩, p := 396449, hp := Block33280.hp396449, r := 320898, t := 61390, hrt := by decide, hc1 := Block33280.hc1396449, hpExp := Block33280.hpExp396449, ht := by decide },
  { original := ⟨33473, by norm_num⟩, p := 396479, hp := Block33280.hp396479, r := 47904, t := 189517, hrt := by decide, hc1 := Block33280.hc1396479, hpExp := Block33280.hpExp396479, ht := by decide },
  { original := ⟨33474, by norm_num⟩, p := 396523, hp := Block33280.hp396523, r := 30974, t := 395420, hrt := by decide, hc1 := Block33280.hc1396523, hpExp := Block33280.hpExp396523, ht := by decide },
  { original := ⟨33475, by norm_num⟩, p := 396523, hp := Block33280.hp396523, r := 107369, t := 190772, hrt := by decide, hc1 := Block33280.hc1396523, hpExp := Block33280.hpExp396523, ht := by decide },
  { original := ⟨33476, by norm_num⟩, p := 396523, hp := Block33280.hp396523, r := 249277, t := 206854, hrt := by decide, hc1 := Block33280.hc1396523, hpExp := Block33280.hpExp396523, ht := by decide },
  { original := ⟨33477, by norm_num⟩, p := 396527, hp := Block33280.hp396527, r := 384092, t := 321167, hrt := by decide, hc1 := Block33280.hc1396527, hpExp := Block33280.hpExp396527, ht := by decide },
  { original := ⟨33478, by norm_num⟩, p := 396541, hp := Block33280.hp396541, r := 104482, t := 193548, hrt := by decide, hc1 := Block33280.hc1396541, hpExp := Block33280.hpExp396541, ht := by decide },
  { original := ⟨33479, by norm_num⟩, p := 396541, hp := Block33280.hp396541, r := 105280, t := 89713, hrt := by decide, hc1 := Block33280.hc1396541, hpExp := Block33280.hpExp396541, ht := by decide },
  { original := ⟨33480, by norm_num⟩, p := 396541, hp := Block33280.hp396541, r := 289329, t := 113280, hrt := by decide, hc1 := Block33280.hc1396541, hpExp := Block33280.hpExp396541, ht := by decide },
  { original := ⟨33481, by norm_num⟩, p := 396547, hp := Block33280.hp396547, r := 183499, t := 148231, hrt := by decide, hc1 := Block33280.hc1396547, hpExp := Block33280.hpExp396547, ht := by decide },
  { original := ⟨33482, by norm_num⟩, p := 396563, hp := Block33280.hp396563, r := 154624, t := 148830, hrt := by decide, hc1 := Block33280.hc1396563, hpExp := Block33280.hpExp396563, ht := by decide },
  { original := ⟨33483, by norm_num⟩, p := 396563, hp := Block33280.hp396563, r := 339427, t := 314524, hrt := by decide, hc1 := Block33280.hc1396563, hpExp := Block33280.hpExp396563, ht := by decide },
  { original := ⟨33484, by norm_num⟩, p := 396563, hp := Block33280.hp396563, r := 356400, t := 329772, hrt := by decide, hc1 := Block33280.hc1396563, hpExp := Block33280.hpExp396563, ht := by decide },
  { original := ⟨33485, by norm_num⟩, p := 396577, hp := Block33280.hp396577, r := 25955, t := 282611, hrt := by decide, hc1 := Block33280.hc1396577, hpExp := Block33280.hpExp396577, ht := by decide },
  { original := ⟨33486, by norm_num⟩, p := 396619, hp := Block33280.hp396619, r := 23330, t := 105491, hrt := by decide, hc1 := Block33280.hc1396619, hpExp := Block33280.hpExp396619, ht := by decide },
  { original := ⟨33487, by norm_num⟩, p := 396619, hp := Block33280.hp396619, r := 129174, t := 294734, hrt := by decide, hc1 := Block33280.hc1396619, hpExp := Block33280.hpExp396619, ht := by decide },
  { original := ⟨33488, by norm_num⟩, p := 396619, hp := Block33280.hp396619, r := 296991, t := 393013, hrt := by decide, hc1 := Block33280.hc1396619, hpExp := Block33280.hpExp396619, ht := by decide },
  { original := ⟨33489, by norm_num⟩, p := 396629, hp := Block33280.hp396629, r := 112983, t := 224362, hrt := by decide, hc1 := Block33280.hc1396629, hpExp := Block33280.hpExp396629, ht := by decide },
  { original := ⟨33490, by norm_num⟩, p := 396629, hp := Block33280.hp396629, r := 122123, t := 378261, hrt := by decide, hc1 := Block33280.hc1396629, hpExp := Block33280.hpExp396629, ht := by decide },
  { original := ⟨33491, by norm_num⟩, p := 396629, hp := Block33280.hp396629, r := 136051, t := 190635, hrt := by decide, hc1 := Block33280.hc1396629, hpExp := Block33280.hpExp396629, ht := by decide },
  { original := ⟨33492, by norm_num⟩, p := 396631, hp := Block33280.hp396631, r := 241563, t := 98280, hrt := by decide, hc1 := Block33280.hc1396631, hpExp := Block33280.hpExp396631, ht := by decide },
  { original := ⟨33493, by norm_num⟩, p := 396637, hp := Block33280.hp396637, r := 296554, t := 363749, hrt := by decide, hc1 := Block33280.hc1396637, hpExp := Block33280.hpExp396637, ht := by decide },
  { original := ⟨33494, by norm_num⟩, p := 396647, hp := Block33280.hp396647, r := 109230, t := 335696, hrt := by decide, hc1 := Block33280.hc1396647, hpExp := Block33280.hpExp396647, ht := by decide },
  { original := ⟨33495, by norm_num⟩, p := 396667, hp := Block33280.hp396667, r := 362226, t := 296983, hrt := by decide, hc1 := Block33280.hc1396667, hpExp := Block33280.hpExp396667, ht := by decide },
  { original := ⟨33496, by norm_num⟩, p := 396679, hp := Block33280.hp396679, r := 173082, t := 82060, hrt := by decide, hc1 := Block33280.hc1396679, hpExp := Block33280.hpExp396679, ht := by decide },
  { original := ⟨33497, by norm_num⟩, p := 396679, hp := Block33280.hp396679, r := 191553, t := 333232, hrt := by decide, hc1 := Block33280.hc1396679, hpExp := Block33280.hpExp396679, ht := by decide },
  { original := ⟨33498, by norm_num⟩, p := 396679, hp := Block33280.hp396679, r := 203710, t := 378066, hrt := by decide, hc1 := Block33280.hc1396679, hpExp := Block33280.hpExp396679, ht := by decide },
  { original := ⟨33499, by norm_num⟩, p := 396709, hp := Block33280.hp396709, r := 15918, t := 49683, hrt := by decide, hc1 := Block33280.hc1396709, hpExp := Block33280.hpExp396709, ht := by decide },
  { original := ⟨33500, by norm_num⟩, p := 396709, hp := Block33280.hp396709, r := 160764, t := 345494, hrt := by decide, hc1 := Block33280.hc1396709, hpExp := Block33280.hpExp396709, ht := by decide },
  { original := ⟨33501, by norm_num⟩, p := 396709, hp := Block33280.hp396709, r := 393341, t := 1532, hrt := by decide, hc1 := Block33280.hc1396709, hpExp := Block33280.hpExp396709, ht := by decide },
  { original := ⟨33502, by norm_num⟩, p := 396713, hp := Block33280.hp396713, r := 310145, t := 3494, hrt := by decide, hc1 := Block33280.hc1396713, hpExp := Block33280.hpExp396713, ht := by decide },
  { original := ⟨33503, by norm_num⟩, p := 396719, hp := Block33280.hp396719, r := 115557, t := 154919, hrt := by decide, hc1 := Block33280.hc1396719, hpExp := Block33280.hpExp396719, ht := by decide },
  { original := ⟨33504, by norm_num⟩, p := 396733, hp := Block33280.hp396733, r := 276685, t := 306329, hrt := by decide, hc1 := Block33280.hc1396733, hpExp := Block33280.hpExp396733, ht := by decide },
  { original := ⟨33505, by norm_num⟩, p := 396833, hp := Block33280.hp396833, r := 45710, t := 172506, hrt := by decide, hc1 := Block33280.hc1396833, hpExp := Block33280.hpExp396833, ht := by decide },
  { original := ⟨33506, by norm_num⟩, p := 396881, hp := Block33280.hp396881, r := 288428, t := 272255, hrt := by decide, hc1 := Block33280.hc1396881, hpExp := Block33280.hpExp396881, ht := by decide },
  { original := ⟨33507, by norm_num⟩, p := 396883, hp := Block33280.hp396883, r := 199601, t := 391238, hrt := by decide, hc1 := Block33280.hc1396883, hpExp := Block33280.hpExp396883, ht := by decide },
  { original := ⟨33508, by norm_num⟩, p := 396887, hp := Block33280.hp396887, r := 21754, t := 158576, hrt := by decide, hc1 := Block33280.hc1396887, hpExp := Block33280.hpExp396887, ht := by decide },
  { original := ⟨33509, by norm_num⟩, p := 396919, hp := Block33280.hp396919, r := 220474, t := 198126, hrt := by decide, hc1 := Block33280.hc1396919, hpExp := Block33280.hpExp396919, ht := by decide },
  { original := ⟨33510, by norm_num⟩, p := 396937, hp := Block33280.hp396937, r := 80989, t := 125087, hrt := by decide, hc1 := Block33280.hc1396937, hpExp := Block33280.hpExp396937, ht := by decide },
  { original := ⟨33511, by norm_num⟩, p := 396937, hp := Block33280.hp396937, r := 329937, t := 20941, hrt := by decide, hc1 := Block33280.hc1396937, hpExp := Block33280.hpExp396937, ht := by decide },
  { original := ⟨33512, by norm_num⟩, p := 396937, hp := Block33280.hp396937, r := 350474, t := 250909, hrt := by decide, hc1 := Block33280.hc1396937, hpExp := Block33280.hpExp396937, ht := by decide },
  { original := ⟨33513, by norm_num⟩, p := 396947, hp := Block33280.hp396947, r := 253886, t := 8338, hrt := by decide, hc1 := Block33280.hc1396947, hpExp := Block33280.hpExp396947, ht := by decide },
  { original := ⟨33514, by norm_num⟩, p := 396971, hp := Block33280.hp396971, r := 145366, t := 264457, hrt := by decide, hc1 := Block33280.hc1396971, hpExp := Block33280.hpExp396971, ht := by decide },
  { original := ⟨33515, by norm_num⟩, p := 396983, hp := Block33280.hp396983, r := 343056, t := 116173, hrt := by decide, hc1 := Block33280.hc1396983, hpExp := Block33280.hpExp396983, ht := by decide },
  { original := ⟨33516, by norm_num⟩, p := 396997, hp := Block33280.hp396997, r := 169757, t := 140131, hrt := by decide, hc1 := Block33280.hc1396997, hpExp := Block33280.hpExp396997, ht := by decide },
  { original := ⟨33517, by norm_num⟩, p := 396997, hp := Block33280.hp396997, r := 269465, t := 156898, hrt := by decide, hc1 := Block33280.hc1396997, hpExp := Block33280.hpExp396997, ht := by decide },
  { original := ⟨33518, by norm_num⟩, p := 396997, hp := Block33280.hp396997, r := 355904, t := 99968, hrt := by decide, hc1 := Block33280.hc1396997, hpExp := Block33280.hpExp396997, ht := by decide },
  { original := ⟨33519, by norm_num⟩, p := 397013, hp := Block33280.hp397013, r := 366386, t := 208372, hrt := by decide, hc1 := Block33280.hc1397013, hpExp := Block33280.hpExp397013, ht := by decide },
  { original := ⟨33520, by norm_num⟩, p := 397027, hp := Block33280.hp397027, r := 26665, t := 20604, hrt := by decide, hc1 := Block33280.hc1397027, hpExp := Block33280.hpExp397027, ht := by decide },
  { original := ⟨33521, by norm_num⟩, p := 397037, hp := Block33280.hp397037, r := 127116, t := 75716, hrt := by decide, hc1 := Block33280.hc1397037, hpExp := Block33280.hpExp397037, ht := by decide },
  { original := ⟨33522, by norm_num⟩, p := 397037, hp := Block33280.hp397037, r := 218221, t := 15298, hrt := by decide, hc1 := Block33280.hc1397037, hpExp := Block33280.hpExp397037, ht := by decide },
  { original := ⟨33523, by norm_num⟩, p := 397037, hp := Block33280.hp397037, r := 344608, t := 306023, hrt := by decide, hc1 := Block33280.hc1397037, hpExp := Block33280.hpExp397037, ht := by decide },
  { original := ⟨33524, by norm_num⟩, p := 397057, hp := Block33280.hp397057, r := 157263, t := 85041, hrt := by decide, hc1 := Block33280.hc1397057, hpExp := Block33280.hpExp397057, ht := by decide },
  { original := ⟨33525, by norm_num⟩, p := 397073, hp := Block33280.hp397073, r := 143590, t := 130524, hrt := by decide, hc1 := Block33280.hc1397073, hpExp := Block33280.hpExp397073, ht := by decide },
  { original := ⟨33526, by norm_num⟩, p := 397093, hp := Block33280.hp397093, r := 212448, t := 108301, hrt := by decide, hc1 := Block33280.hc1397093, hpExp := Block33280.hpExp397093, ht := by decide },
  { original := ⟨33527, by norm_num⟩, p := 397093, hp := Block33280.hp397093, r := 233399, t := 240194, hrt := by decide, hc1 := Block33280.hc1397093, hpExp := Block33280.hpExp397093, ht := by decide },
  { original := ⟨33528, by norm_num⟩, p := 397093, hp := Block33280.hp397093, r := 340214, t := 48598, hrt := by decide, hc1 := Block33280.hc1397093, hpExp := Block33280.hpExp397093, ht := by decide },
  { original := ⟨33529, by norm_num⟩, p := 397099, hp := Block33280.hp397099, r := 181168, t := 56943, hrt := by decide, hc1 := Block33280.hc1397099, hpExp := Block33280.hpExp397099, ht := by decide },
  { original := ⟨33530, by norm_num⟩, p := 397127, hp := Block33280.hp397127, r := 121496, t := 341774, hrt := by decide, hc1 := Block33280.hc1397127, hpExp := Block33280.hpExp397127, ht := by decide },
  { original := ⟨33531, by norm_num⟩, p := 397127, hp := Block33280.hp397127, r := 278026, t := 234766, hrt := by decide, hc1 := Block33280.hc1397127, hpExp := Block33280.hpExp397127, ht := by decide },
  { original := ⟨33532, by norm_num⟩, p := 397127, hp := Block33280.hp397127, r := 372532, t := 217714, hrt := by decide, hc1 := Block33280.hc1397127, hpExp := Block33280.hpExp397127, ht := by decide },
  { original := ⟨33533, by norm_num⟩, p := 397151, hp := Block33280.hp397151, r := 148606, t := 40960, hrt := by decide, hc1 := Block33280.hc1397151, hpExp := Block33280.hpExp397151, ht := by decide },
  { original := ⟨33534, by norm_num⟩, p := 397151, hp := Block33280.hp397151, r := 370975, t := 106306, hrt := by decide, hc1 := Block33280.hc1397151, hpExp := Block33280.hpExp397151, ht := by decide },
  { original := ⟨33535, by norm_num⟩, p := 397151, hp := Block33280.hp397151, r := 385272, t := 249885, hrt := by decide, hc1 := Block33280.hc1397151, hpExp := Block33280.hpExp397151, ht := by decide },
  { original := ⟨33536, by norm_num⟩, p := 397181, hp := Block33280.hp397181, r := 258853, t := 314836, hrt := by decide, hc1 := Block33280.hc1397181, hpExp := Block33280.hpExp397181, ht := by decide },
  { original := ⟨33537, by norm_num⟩, p := 397217, hp := Block33280.hp397217, r := 383826, t := 26801, hrt := by decide, hc1 := Block33280.hc1397217, hpExp := Block33280.hpExp397217, ht := by decide },
  { original := ⟨33538, by norm_num⟩, p := 397253, hp := Block33280.hp397253, r := 137380, t := 177137, hrt := by decide, hc1 := Block33280.hc1397253, hpExp := Block33280.hpExp397253, ht := by decide },
  { original := ⟨33539, by norm_num⟩, p := 397259, hp := Block33280.hp397259, r := 226783, t := 160416, hrt := by decide, hc1 := Block33280.hc1397259, hpExp := Block33280.hpExp397259, ht := by decide },
  { original := ⟨33540, by norm_num⟩, p := 397289, hp := Block33280.hp397289, r := 263940, t := 321565, hrt := by decide, hc1 := Block33280.hc1397289, hpExp := Block33280.hpExp397289, ht := by decide },
  { original := ⟨33541, by norm_num⟩, p := 397301, hp := Block33280.hp397301, r := 151905, t := 346362, hrt := by decide, hc1 := Block33280.hc1397301, hpExp := Block33280.hpExp397301, ht := by decide },
  { original := ⟨33542, by norm_num⟩, p := 397301, hp := Block33280.hp397301, r := 338224, t := 42452, hrt := by decide, hc1 := Block33280.hc1397301, hpExp := Block33280.hpExp397301, ht := by decide },
  { original := ⟨33543, by norm_num⟩, p := 397301, hp := Block33280.hp397301, r := 355550, t := 8487, hrt := by decide, hc1 := Block33280.hc1397301, hpExp := Block33280.hpExp397301, ht := by decide },
  { original := ⟨33544, by norm_num⟩, p := 397337, hp := Block33280.hp397337, r := 175756, t := 207082, hrt := by decide, hc1 := Block33280.hc1397337, hpExp := Block33280.hpExp397337, ht := by decide },
  { original := ⟨33545, by norm_num⟩, p := 397379, hp := Block33280.hp397379, r := 59252, t := 16296, hrt := by decide, hc1 := Block33280.hc1397379, hpExp := Block33280.hpExp397379, ht := by decide },
  { original := ⟨33546, by norm_num⟩, p := 397379, hp := Block33280.hp397379, r := 300251, t := 358442, hrt := by decide, hc1 := Block33280.hc1397379, hpExp := Block33280.hpExp397379, ht := by decide },
  { original := ⟨33547, by norm_num⟩, p := 397379, hp := Block33280.hp397379, r := 343992, t := 22641, hrt := by decide, hc1 := Block33280.hc1397379, hpExp := Block33280.hpExp397379, ht := by decide },
  { original := ⟨33548, by norm_num⟩, p := 397427, hp := Block33280.hp397427, r := 345435, t := 131928, hrt := by decide, hc1 := Block33280.hc1397427, hpExp := Block33280.hpExp397427, ht := by decide },
  { original := ⟨33549, by norm_num⟩, p := 397429, hp := Block33280.hp397429, r := 195806, t := 372873, hrt := by decide, hc1 := Block33280.hc1397429, hpExp := Block33280.hpExp397429, ht := by decide },
  { original := ⟨33550, by norm_num⟩, p := 397433, hp := Block33280.hp397433, r := 151427, t := 85587, hrt := by decide, hc1 := Block33280.hc1397433, hpExp := Block33280.hpExp397433, ht := by decide },
  { original := ⟨33551, by norm_num⟩, p := 397459, hp := Block33280.hp397459, r := 225173, t := 13013, hrt := by decide, hc1 := Block33280.hc1397459, hpExp := Block33280.hpExp397459, ht := by decide },
  { original := ⟨33552, by norm_num⟩, p := 397493, hp := Block33280.hp397493, r := 360414, t := 326102, hrt := by decide, hc1 := Block33280.hc1397493, hpExp := Block33280.hpExp397493, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime33280 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert33280 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert33280_original : CertSeq 33280 cert33280 := by intro i; fin_cases i <;> rfl

theorem cert33280_rawRoot (i : Fin 256) : rawEval (cert33280 i).p (cert33280 i).r = 0 := by
  exact cert_rawRoot (cert33280 i)

@[simp] theorem prime33280_absNorm (i : Fin 256) :
    (prime33280 i).asIdeal.absNorm = (cert33280 i).p := by
  simp [prime33280]

@[simp] theorem prime33280_inertiaDeg (i : Fin 256) :
    (prime33280 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime33280]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert33280_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert33280_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33280_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33280_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
