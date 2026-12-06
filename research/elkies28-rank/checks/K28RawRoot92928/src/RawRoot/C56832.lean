import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block56832
theorem hp706669 : Nat.Prime 706669 := by norm_num
theorem hc1706669 : (K28Cubic.c1 : ZMod 706669) ≠ 0 := by decide
theorem hpExp706669 : ¬ 706669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706679 : Nat.Prime 706679 := by norm_num
theorem hc1706679 : (K28Cubic.c1 : ZMod 706679) ≠ 0 := by decide
theorem hpExp706679 : ¬ 706679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706703 : Nat.Prime 706703 := by norm_num
theorem hc1706703 : (K28Cubic.c1 : ZMod 706703) ≠ 0 := by decide
theorem hpExp706703 : ¬ 706703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706709 : Nat.Prime 706709 := by norm_num
theorem hc1706709 : (K28Cubic.c1 : ZMod 706709) ≠ 0 := by decide
theorem hpExp706709 : ¬ 706709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706729 : Nat.Prime 706729 := by norm_num
theorem hc1706729 : (K28Cubic.c1 : ZMod 706729) ≠ 0 := by decide
theorem hpExp706729 : ¬ 706729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706733 : Nat.Prime 706733 := by norm_num
theorem hc1706733 : (K28Cubic.c1 : ZMod 706733) ≠ 0 := by decide
theorem hpExp706733 : ¬ 706733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706747 : Nat.Prime 706747 := by norm_num
theorem hc1706747 : (K28Cubic.c1 : ZMod 706747) ≠ 0 := by decide
theorem hpExp706747 : ¬ 706747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706753 : Nat.Prime 706753 := by norm_num
theorem hc1706753 : (K28Cubic.c1 : ZMod 706753) ≠ 0 := by decide
theorem hpExp706753 : ¬ 706753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706787 : Nat.Prime 706787 := by norm_num
theorem hc1706787 : (K28Cubic.c1 : ZMod 706787) ≠ 0 := by decide
theorem hpExp706787 : ¬ 706787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706793 : Nat.Prime 706793 := by norm_num
theorem hc1706793 : (K28Cubic.c1 : ZMod 706793) ≠ 0 := by decide
theorem hpExp706793 : ¬ 706793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706801 : Nat.Prime 706801 := by norm_num
theorem hc1706801 : (K28Cubic.c1 : ZMod 706801) ≠ 0 := by decide
theorem hpExp706801 : ¬ 706801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706829 : Nat.Prime 706829 := by norm_num
theorem hc1706829 : (K28Cubic.c1 : ZMod 706829) ≠ 0 := by decide
theorem hpExp706829 : ¬ 706829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706841 : Nat.Prime 706841 := by norm_num
theorem hc1706841 : (K28Cubic.c1 : ZMod 706841) ≠ 0 := by decide
theorem hpExp706841 : ¬ 706841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706847 : Nat.Prime 706847 := by norm_num
theorem hc1706847 : (K28Cubic.c1 : ZMod 706847) ≠ 0 := by decide
theorem hpExp706847 : ¬ 706847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706919 : Nat.Prime 706919 := by norm_num
theorem hc1706919 : (K28Cubic.c1 : ZMod 706919) ≠ 0 := by decide
theorem hpExp706919 : ¬ 706919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706921 : Nat.Prime 706921 := by norm_num
theorem hc1706921 : (K28Cubic.c1 : ZMod 706921) ≠ 0 := by decide
theorem hpExp706921 : ¬ 706921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706943 : Nat.Prime 706943 := by norm_num
theorem hc1706943 : (K28Cubic.c1 : ZMod 706943) ≠ 0 := by decide
theorem hpExp706943 : ¬ 706943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp706999 : Nat.Prime 706999 := by norm_num
theorem hc1706999 : (K28Cubic.c1 : ZMod 706999) ≠ 0 := by decide
theorem hpExp706999 : ¬ 706999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 706999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707027 : Nat.Prime 707027 := by norm_num
theorem hc1707027 : (K28Cubic.c1 : ZMod 707027) ≠ 0 := by decide
theorem hpExp707027 : ¬ 707027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707029 : Nat.Prime 707029 := by norm_num
theorem hc1707029 : (K28Cubic.c1 : ZMod 707029) ≠ 0 := by decide
theorem hpExp707029 : ¬ 707029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707053 : Nat.Prime 707053 := by norm_num
theorem hc1707053 : (K28Cubic.c1 : ZMod 707053) ≠ 0 := by decide
theorem hpExp707053 : ¬ 707053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707071 : Nat.Prime 707071 := by norm_num
theorem hc1707071 : (K28Cubic.c1 : ZMod 707071) ≠ 0 := by decide
theorem hpExp707071 : ¬ 707071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707099 : Nat.Prime 707099 := by norm_num
theorem hc1707099 : (K28Cubic.c1 : ZMod 707099) ≠ 0 := by decide
theorem hpExp707099 : ¬ 707099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707143 : Nat.Prime 707143 := by norm_num
theorem hc1707143 : (K28Cubic.c1 : ZMod 707143) ≠ 0 := by decide
theorem hpExp707143 : ¬ 707143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707159 : Nat.Prime 707159 := by norm_num
theorem hc1707159 : (K28Cubic.c1 : ZMod 707159) ≠ 0 := by decide
theorem hpExp707159 : ¬ 707159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707177 : Nat.Prime 707177 := by norm_num
theorem hc1707177 : (K28Cubic.c1 : ZMod 707177) ≠ 0 := by decide
theorem hpExp707177 : ¬ 707177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707191 : Nat.Prime 707191 := by norm_num
theorem hc1707191 : (K28Cubic.c1 : ZMod 707191) ≠ 0 := by decide
theorem hpExp707191 : ¬ 707191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707197 : Nat.Prime 707197 := by norm_num
theorem hc1707197 : (K28Cubic.c1 : ZMod 707197) ≠ 0 := by decide
theorem hpExp707197 : ¬ 707197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707219 : Nat.Prime 707219 := by norm_num
theorem hc1707219 : (K28Cubic.c1 : ZMod 707219) ≠ 0 := by decide
theorem hpExp707219 : ¬ 707219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707261 : Nat.Prime 707261 := by norm_num
theorem hc1707261 : (K28Cubic.c1 : ZMod 707261) ≠ 0 := by decide
theorem hpExp707261 : ¬ 707261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707279 : Nat.Prime 707279 := by norm_num
theorem hc1707279 : (K28Cubic.c1 : ZMod 707279) ≠ 0 := by decide
theorem hpExp707279 : ¬ 707279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707293 : Nat.Prime 707293 := by norm_num
theorem hc1707293 : (K28Cubic.c1 : ZMod 707293) ≠ 0 := by decide
theorem hpExp707293 : ¬ 707293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707299 : Nat.Prime 707299 := by norm_num
theorem hc1707299 : (K28Cubic.c1 : ZMod 707299) ≠ 0 := by decide
theorem hpExp707299 : ¬ 707299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707341 : Nat.Prime 707341 := by norm_num
theorem hc1707341 : (K28Cubic.c1 : ZMod 707341) ≠ 0 := by decide
theorem hpExp707341 : ¬ 707341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707359 : Nat.Prime 707359 := by norm_num
theorem hc1707359 : (K28Cubic.c1 : ZMod 707359) ≠ 0 := by decide
theorem hpExp707359 : ¬ 707359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707383 : Nat.Prime 707383 := by norm_num
theorem hc1707383 : (K28Cubic.c1 : ZMod 707383) ≠ 0 := by decide
theorem hpExp707383 : ¬ 707383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707407 : Nat.Prime 707407 := by norm_num
theorem hc1707407 : (K28Cubic.c1 : ZMod 707407) ≠ 0 := by decide
theorem hpExp707407 : ¬ 707407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707437 : Nat.Prime 707437 := by norm_num
theorem hc1707437 : (K28Cubic.c1 : ZMod 707437) ≠ 0 := by decide
theorem hpExp707437 : ¬ 707437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707467 : Nat.Prime 707467 := by norm_num
theorem hc1707467 : (K28Cubic.c1 : ZMod 707467) ≠ 0 := by decide
theorem hpExp707467 : ¬ 707467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707543 : Nat.Prime 707543 := by norm_num
theorem hc1707543 : (K28Cubic.c1 : ZMod 707543) ≠ 0 := by decide
theorem hpExp707543 : ¬ 707543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707561 : Nat.Prime 707561 := by norm_num
theorem hc1707561 : (K28Cubic.c1 : ZMod 707561) ≠ 0 := by decide
theorem hpExp707561 : ¬ 707561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707563 : Nat.Prime 707563 := by norm_num
theorem hc1707563 : (K28Cubic.c1 : ZMod 707563) ≠ 0 := by decide
theorem hpExp707563 : ¬ 707563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707573 : Nat.Prime 707573 := by norm_num
theorem hc1707573 : (K28Cubic.c1 : ZMod 707573) ≠ 0 := by decide
theorem hpExp707573 : ¬ 707573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707633 : Nat.Prime 707633 := by norm_num
theorem hc1707633 : (K28Cubic.c1 : ZMod 707633) ≠ 0 := by decide
theorem hpExp707633 : ¬ 707633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707647 : Nat.Prime 707647 := by norm_num
theorem hc1707647 : (K28Cubic.c1 : ZMod 707647) ≠ 0 := by decide
theorem hpExp707647 : ¬ 707647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707671 : Nat.Prime 707671 := by norm_num
theorem hc1707671 : (K28Cubic.c1 : ZMod 707671) ≠ 0 := by decide
theorem hpExp707671 : ¬ 707671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707677 : Nat.Prime 707677 := by norm_num
theorem hc1707677 : (K28Cubic.c1 : ZMod 707677) ≠ 0 := by decide
theorem hpExp707677 : ¬ 707677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707683 : Nat.Prime 707683 := by norm_num
theorem hc1707683 : (K28Cubic.c1 : ZMod 707683) ≠ 0 := by decide
theorem hpExp707683 : ¬ 707683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707717 : Nat.Prime 707717 := by norm_num
theorem hc1707717 : (K28Cubic.c1 : ZMod 707717) ≠ 0 := by decide
theorem hpExp707717 : ¬ 707717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707747 : Nat.Prime 707747 := by norm_num
theorem hc1707747 : (K28Cubic.c1 : ZMod 707747) ≠ 0 := by decide
theorem hpExp707747 : ¬ 707747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707753 : Nat.Prime 707753 := by norm_num
theorem hc1707753 : (K28Cubic.c1 : ZMod 707753) ≠ 0 := by decide
theorem hpExp707753 : ¬ 707753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707789 : Nat.Prime 707789 := by norm_num
theorem hc1707789 : (K28Cubic.c1 : ZMod 707789) ≠ 0 := by decide
theorem hpExp707789 : ¬ 707789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707797 : Nat.Prime 707797 := by norm_num
theorem hc1707797 : (K28Cubic.c1 : ZMod 707797) ≠ 0 := by decide
theorem hpExp707797 : ¬ 707797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707801 : Nat.Prime 707801 := by norm_num
theorem hc1707801 : (K28Cubic.c1 : ZMod 707801) ≠ 0 := by decide
theorem hpExp707801 : ¬ 707801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707827 : Nat.Prime 707827 := by norm_num
theorem hc1707827 : (K28Cubic.c1 : ZMod 707827) ≠ 0 := by decide
theorem hpExp707827 : ¬ 707827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707831 : Nat.Prime 707831 := by norm_num
theorem hc1707831 : (K28Cubic.c1 : ZMod 707831) ≠ 0 := by decide
theorem hpExp707831 : ¬ 707831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707849 : Nat.Prime 707849 := by norm_num
theorem hc1707849 : (K28Cubic.c1 : ZMod 707849) ≠ 0 := by decide
theorem hpExp707849 : ¬ 707849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707857 : Nat.Prime 707857 := by norm_num
theorem hc1707857 : (K28Cubic.c1 : ZMod 707857) ≠ 0 := by decide
theorem hpExp707857 : ¬ 707857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707873 : Nat.Prime 707873 := by norm_num
theorem hc1707873 : (K28Cubic.c1 : ZMod 707873) ≠ 0 := by decide
theorem hpExp707873 : ¬ 707873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707887 : Nat.Prime 707887 := by norm_num
theorem hc1707887 : (K28Cubic.c1 : ZMod 707887) ≠ 0 := by decide
theorem hpExp707887 : ¬ 707887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707911 : Nat.Prime 707911 := by norm_num
theorem hc1707911 : (K28Cubic.c1 : ZMod 707911) ≠ 0 := by decide
theorem hpExp707911 : ¬ 707911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707923 : Nat.Prime 707923 := by norm_num
theorem hc1707923 : (K28Cubic.c1 : ZMod 707923) ≠ 0 := by decide
theorem hpExp707923 : ¬ 707923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707929 : Nat.Prime 707929 := by norm_num
theorem hc1707929 : (K28Cubic.c1 : ZMod 707929) ≠ 0 := by decide
theorem hpExp707929 : ¬ 707929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707933 : Nat.Prime 707933 := by norm_num
theorem hc1707933 : (K28Cubic.c1 : ZMod 707933) ≠ 0 := by decide
theorem hpExp707933 : ¬ 707933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707953 : Nat.Prime 707953 := by norm_num
theorem hc1707953 : (K28Cubic.c1 : ZMod 707953) ≠ 0 := by decide
theorem hpExp707953 : ¬ 707953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707957 : Nat.Prime 707957 := by norm_num
theorem hc1707957 : (K28Cubic.c1 : ZMod 707957) ≠ 0 := by decide
theorem hpExp707957 : ¬ 707957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707969 : Nat.Prime 707969 := by norm_num
theorem hc1707969 : (K28Cubic.c1 : ZMod 707969) ≠ 0 := by decide
theorem hpExp707969 : ¬ 707969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp707981 : Nat.Prime 707981 := by norm_num
theorem hc1707981 : (K28Cubic.c1 : ZMod 707981) ≠ 0 := by decide
theorem hpExp707981 : ¬ 707981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 707981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708007 : Nat.Prime 708007 := by norm_num
theorem hc1708007 : (K28Cubic.c1 : ZMod 708007) ≠ 0 := by decide
theorem hpExp708007 : ¬ 708007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708011 : Nat.Prime 708011 := by norm_num
theorem hc1708011 : (K28Cubic.c1 : ZMod 708011) ≠ 0 := by decide
theorem hpExp708011 : ¬ 708011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708023 : Nat.Prime 708023 := by norm_num
theorem hc1708023 : (K28Cubic.c1 : ZMod 708023) ≠ 0 := by decide
theorem hpExp708023 : ¬ 708023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708031 : Nat.Prime 708031 := by norm_num
theorem hc1708031 : (K28Cubic.c1 : ZMod 708031) ≠ 0 := by decide
theorem hpExp708031 : ¬ 708031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708041 : Nat.Prime 708041 := by norm_num
theorem hc1708041 : (K28Cubic.c1 : ZMod 708041) ≠ 0 := by decide
theorem hpExp708041 : ¬ 708041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708047 : Nat.Prime 708047 := by norm_num
theorem hc1708047 : (K28Cubic.c1 : ZMod 708047) ≠ 0 := by decide
theorem hpExp708047 : ¬ 708047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708061 : Nat.Prime 708061 := by norm_num
theorem hc1708061 : (K28Cubic.c1 : ZMod 708061) ≠ 0 := by decide
theorem hpExp708061 : ¬ 708061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708131 : Nat.Prime 708131 := by norm_num
theorem hc1708131 : (K28Cubic.c1 : ZMod 708131) ≠ 0 := by decide
theorem hpExp708131 : ¬ 708131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708137 : Nat.Prime 708137 := by norm_num
theorem hc1708137 : (K28Cubic.c1 : ZMod 708137) ≠ 0 := by decide
theorem hpExp708137 : ¬ 708137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708161 : Nat.Prime 708161 := by norm_num
theorem hc1708161 : (K28Cubic.c1 : ZMod 708161) ≠ 0 := by decide
theorem hpExp708161 : ¬ 708161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708179 : Nat.Prime 708179 := by norm_num
theorem hc1708179 : (K28Cubic.c1 : ZMod 708179) ≠ 0 := by decide
theorem hpExp708179 : ¬ 708179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708199 : Nat.Prime 708199 := by norm_num
theorem hc1708199 : (K28Cubic.c1 : ZMod 708199) ≠ 0 := by decide
theorem hpExp708199 : ¬ 708199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708223 : Nat.Prime 708223 := by norm_num
theorem hc1708223 : (K28Cubic.c1 : ZMod 708223) ≠ 0 := by decide
theorem hpExp708223 : ¬ 708223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708229 : Nat.Prime 708229 := by norm_num
theorem hc1708229 : (K28Cubic.c1 : ZMod 708229) ≠ 0 := by decide
theorem hpExp708229 : ¬ 708229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708251 : Nat.Prime 708251 := by norm_num
theorem hc1708251 : (K28Cubic.c1 : ZMod 708251) ≠ 0 := by decide
theorem hpExp708251 : ¬ 708251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708269 : Nat.Prime 708269 := by norm_num
theorem hc1708269 : (K28Cubic.c1 : ZMod 708269) ≠ 0 := by decide
theorem hpExp708269 : ¬ 708269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708287 : Nat.Prime 708287 := by norm_num
theorem hc1708287 : (K28Cubic.c1 : ZMod 708287) ≠ 0 := by decide
theorem hpExp708287 : ¬ 708287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708293 : Nat.Prime 708293 := by norm_num
theorem hc1708293 : (K28Cubic.c1 : ZMod 708293) ≠ 0 := by decide
theorem hpExp708293 : ¬ 708293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708311 : Nat.Prime 708311 := by norm_num
theorem hc1708311 : (K28Cubic.c1 : ZMod 708311) ≠ 0 := by decide
theorem hpExp708311 : ¬ 708311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708329 : Nat.Prime 708329 := by norm_num
theorem hc1708329 : (K28Cubic.c1 : ZMod 708329) ≠ 0 := by decide
theorem hpExp708329 : ¬ 708329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708347 : Nat.Prime 708347 := by norm_num
theorem hc1708347 : (K28Cubic.c1 : ZMod 708347) ≠ 0 := by decide
theorem hpExp708347 : ¬ 708347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708353 : Nat.Prime 708353 := by norm_num
theorem hc1708353 : (K28Cubic.c1 : ZMod 708353) ≠ 0 := by decide
theorem hpExp708353 : ¬ 708353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708359 : Nat.Prime 708359 := by norm_num
theorem hc1708359 : (K28Cubic.c1 : ZMod 708359) ≠ 0 := by decide
theorem hpExp708359 : ¬ 708359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708371 : Nat.Prime 708371 := by norm_num
theorem hc1708371 : (K28Cubic.c1 : ZMod 708371) ≠ 0 := by decide
theorem hpExp708371 : ¬ 708371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708403 : Nat.Prime 708403 := by norm_num
theorem hc1708403 : (K28Cubic.c1 : ZMod 708403) ≠ 0 := by decide
theorem hpExp708403 : ¬ 708403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708457 : Nat.Prime 708457 := by norm_num
theorem hc1708457 : (K28Cubic.c1 : ZMod 708457) ≠ 0 := by decide
theorem hpExp708457 : ¬ 708457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708473 : Nat.Prime 708473 := by norm_num
theorem hc1708473 : (K28Cubic.c1 : ZMod 708473) ≠ 0 := by decide
theorem hpExp708473 : ¬ 708473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708479 : Nat.Prime 708479 := by norm_num
theorem hc1708479 : (K28Cubic.c1 : ZMod 708479) ≠ 0 := by decide
theorem hpExp708479 : ¬ 708479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708481 : Nat.Prime 708481 := by norm_num
theorem hc1708481 : (K28Cubic.c1 : ZMod 708481) ≠ 0 := by decide
theorem hpExp708481 : ¬ 708481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708493 : Nat.Prime 708493 := by norm_num
theorem hc1708493 : (K28Cubic.c1 : ZMod 708493) ≠ 0 := by decide
theorem hpExp708493 : ¬ 708493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708497 : Nat.Prime 708497 := by norm_num
theorem hc1708497 : (K28Cubic.c1 : ZMod 708497) ≠ 0 := by decide
theorem hpExp708497 : ¬ 708497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708527 : Nat.Prime 708527 := by norm_num
theorem hc1708527 : (K28Cubic.c1 : ZMod 708527) ≠ 0 := by decide
theorem hpExp708527 : ¬ 708527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708559 : Nat.Prime 708559 := by norm_num
theorem hc1708559 : (K28Cubic.c1 : ZMod 708559) ≠ 0 := by decide
theorem hpExp708559 : ¬ 708559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708563 : Nat.Prime 708563 := by norm_num
theorem hc1708563 : (K28Cubic.c1 : ZMod 708563) ≠ 0 := by decide
theorem hpExp708563 : ¬ 708563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708569 : Nat.Prime 708569 := by norm_num
theorem hc1708569 : (K28Cubic.c1 : ZMod 708569) ≠ 0 := by decide
theorem hpExp708569 : ¬ 708569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708593 : Nat.Prime 708593 := by norm_num
theorem hc1708593 : (K28Cubic.c1 : ZMod 708593) ≠ 0 := by decide
theorem hpExp708593 : ¬ 708593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708599 : Nat.Prime 708599 := by norm_num
theorem hc1708599 : (K28Cubic.c1 : ZMod 708599) ≠ 0 := by decide
theorem hpExp708599 : ¬ 708599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708601 : Nat.Prime 708601 := by norm_num
theorem hc1708601 : (K28Cubic.c1 : ZMod 708601) ≠ 0 := by decide
theorem hpExp708601 : ¬ 708601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708689 : Nat.Prime 708689 := by norm_num
theorem hc1708689 : (K28Cubic.c1 : ZMod 708689) ≠ 0 := by decide
theorem hpExp708689 : ¬ 708689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708703 : Nat.Prime 708703 := by norm_num
theorem hc1708703 : (K28Cubic.c1 : ZMod 708703) ≠ 0 := by decide
theorem hpExp708703 : ¬ 708703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708733 : Nat.Prime 708733 := by norm_num
theorem hc1708733 : (K28Cubic.c1 : ZMod 708733) ≠ 0 := by decide
theorem hpExp708733 : ¬ 708733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708751 : Nat.Prime 708751 := by norm_num
theorem hc1708751 : (K28Cubic.c1 : ZMod 708751) ≠ 0 := by decide
theorem hpExp708751 : ¬ 708751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708803 : Nat.Prime 708803 := by norm_num
theorem hc1708803 : (K28Cubic.c1 : ZMod 708803) ≠ 0 := by decide
theorem hpExp708803 : ¬ 708803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708823 : Nat.Prime 708823 := by norm_num
theorem hc1708823 : (K28Cubic.c1 : ZMod 708823) ≠ 0 := by decide
theorem hpExp708823 : ¬ 708823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708857 : Nat.Prime 708857 := by norm_num
theorem hc1708857 : (K28Cubic.c1 : ZMod 708857) ≠ 0 := by decide
theorem hpExp708857 : ¬ 708857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708899 : Nat.Prime 708899 := by norm_num
theorem hc1708899 : (K28Cubic.c1 : ZMod 708899) ≠ 0 := by decide
theorem hpExp708899 : ¬ 708899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708907 : Nat.Prime 708907 := by norm_num
theorem hc1708907 : (K28Cubic.c1 : ZMod 708907) ≠ 0 := by decide
theorem hpExp708907 : ¬ 708907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708923 : Nat.Prime 708923 := by norm_num
theorem hc1708923 : (K28Cubic.c1 : ZMod 708923) ≠ 0 := by decide
theorem hpExp708923 : ¬ 708923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708937 : Nat.Prime 708937 := by norm_num
theorem hc1708937 : (K28Cubic.c1 : ZMod 708937) ≠ 0 := by decide
theorem hpExp708937 : ¬ 708937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708943 : Nat.Prime 708943 := by norm_num
theorem hc1708943 : (K28Cubic.c1 : ZMod 708943) ≠ 0 := by decide
theorem hpExp708943 : ¬ 708943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708959 : Nat.Prime 708959 := by norm_num
theorem hc1708959 : (K28Cubic.c1 : ZMod 708959) ≠ 0 := by decide
theorem hpExp708959 : ¬ 708959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708979 : Nat.Prime 708979 := by norm_num
theorem hc1708979 : (K28Cubic.c1 : ZMod 708979) ≠ 0 := by decide
theorem hpExp708979 : ¬ 708979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp708989 : Nat.Prime 708989 := by norm_num
theorem hc1708989 : (K28Cubic.c1 : ZMod 708989) ≠ 0 := by decide
theorem hpExp708989 : ¬ 708989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 708989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709057 : Nat.Prime 709057 := by norm_num
theorem hc1709057 : (K28Cubic.c1 : ZMod 709057) ≠ 0 := by decide
theorem hpExp709057 : ¬ 709057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709097 : Nat.Prime 709097 := by norm_num
theorem hc1709097 : (K28Cubic.c1 : ZMod 709097) ≠ 0 := by decide
theorem hpExp709097 : ¬ 709097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709139 : Nat.Prime 709139 := by norm_num
theorem hc1709139 : (K28Cubic.c1 : ZMod 709139) ≠ 0 := by decide
theorem hpExp709139 : ¬ 709139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709141 : Nat.Prime 709141 := by norm_num
theorem hc1709141 : (K28Cubic.c1 : ZMod 709141) ≠ 0 := by decide
theorem hpExp709141 : ¬ 709141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709153 : Nat.Prime 709153 := by norm_num
theorem hc1709153 : (K28Cubic.c1 : ZMod 709153) ≠ 0 := by decide
theorem hpExp709153 : ¬ 709153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709157 : Nat.Prime 709157 := by norm_num
theorem hc1709157 : (K28Cubic.c1 : ZMod 709157) ≠ 0 := by decide
theorem hpExp709157 : ¬ 709157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709201 : Nat.Prime 709201 := by norm_num
theorem hc1709201 : (K28Cubic.c1 : ZMod 709201) ≠ 0 := by decide
theorem hpExp709201 : ¬ 709201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709217 : Nat.Prime 709217 := by norm_num
theorem hc1709217 : (K28Cubic.c1 : ZMod 709217) ≠ 0 := by decide
theorem hpExp709217 : ¬ 709217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709231 : Nat.Prime 709231 := by norm_num
theorem hc1709231 : (K28Cubic.c1 : ZMod 709231) ≠ 0 := by decide
theorem hpExp709231 : ¬ 709231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709237 : Nat.Prime 709237 := by norm_num
theorem hc1709237 : (K28Cubic.c1 : ZMod 709237) ≠ 0 := by decide
theorem hpExp709237 : ¬ 709237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709279 : Nat.Prime 709279 := by norm_num
theorem hc1709279 : (K28Cubic.c1 : ZMod 709279) ≠ 0 := by decide
theorem hpExp709279 : ¬ 709279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709283 : Nat.Prime 709283 := by norm_num
theorem hc1709283 : (K28Cubic.c1 : ZMod 709283) ≠ 0 := by decide
theorem hpExp709283 : ¬ 709283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709307 : Nat.Prime 709307 := by norm_num
theorem hc1709307 : (K28Cubic.c1 : ZMod 709307) ≠ 0 := by decide
theorem hpExp709307 : ¬ 709307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709321 : Nat.Prime 709321 := by norm_num
theorem hc1709321 : (K28Cubic.c1 : ZMod 709321) ≠ 0 := by decide
theorem hpExp709321 : ¬ 709321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709349 : Nat.Prime 709349 := by norm_num
theorem hc1709349 : (K28Cubic.c1 : ZMod 709349) ≠ 0 := by decide
theorem hpExp709349 : ¬ 709349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709351 : Nat.Prime 709351 := by norm_num
theorem hc1709351 : (K28Cubic.c1 : ZMod 709351) ≠ 0 := by decide
theorem hpExp709351 : ¬ 709351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709381 : Nat.Prime 709381 := by norm_num
theorem hc1709381 : (K28Cubic.c1 : ZMod 709381) ≠ 0 := by decide
theorem hpExp709381 : ¬ 709381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709409 : Nat.Prime 709409 := by norm_num
theorem hc1709409 : (K28Cubic.c1 : ZMod 709409) ≠ 0 := by decide
theorem hpExp709409 : ¬ 709409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709417 : Nat.Prime 709417 := by norm_num
theorem hc1709417 : (K28Cubic.c1 : ZMod 709417) ≠ 0 := by decide
theorem hpExp709417 : ¬ 709417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709421 : Nat.Prime 709421 := by norm_num
theorem hc1709421 : (K28Cubic.c1 : ZMod 709421) ≠ 0 := by decide
theorem hpExp709421 : ¬ 709421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709469 : Nat.Prime 709469 := by norm_num
theorem hc1709469 : (K28Cubic.c1 : ZMod 709469) ≠ 0 := by decide
theorem hpExp709469 : ¬ 709469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709519 : Nat.Prime 709519 := by norm_num
theorem hc1709519 : (K28Cubic.c1 : ZMod 709519) ≠ 0 := by decide
theorem hpExp709519 : ¬ 709519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709531 : Nat.Prime 709531 := by norm_num
theorem hc1709531 : (K28Cubic.c1 : ZMod 709531) ≠ 0 := by decide
theorem hpExp709531 : ¬ 709531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709547 : Nat.Prime 709547 := by norm_num
theorem hc1709547 : (K28Cubic.c1 : ZMod 709547) ≠ 0 := by decide
theorem hpExp709547 : ¬ 709547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709651 : Nat.Prime 709651 := by norm_num
theorem hc1709651 : (K28Cubic.c1 : ZMod 709651) ≠ 0 := by decide
theorem hpExp709651 : ¬ 709651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709663 : Nat.Prime 709663 := by norm_num
theorem hc1709663 : (K28Cubic.c1 : ZMod 709663) ≠ 0 := by decide
theorem hpExp709663 : ¬ 709663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709673 : Nat.Prime 709673 := by norm_num
theorem hc1709673 : (K28Cubic.c1 : ZMod 709673) ≠ 0 := by decide
theorem hpExp709673 : ¬ 709673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709679 : Nat.Prime 709679 := by norm_num
theorem hc1709679 : (K28Cubic.c1 : ZMod 709679) ≠ 0 := by decide
theorem hpExp709679 : ¬ 709679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709693 : Nat.Prime 709693 := by norm_num
theorem hc1709693 : (K28Cubic.c1 : ZMod 709693) ≠ 0 := by decide
theorem hpExp709693 : ¬ 709693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709703 : Nat.Prime 709703 := by norm_num
theorem hc1709703 : (K28Cubic.c1 : ZMod 709703) ≠ 0 := by decide
theorem hpExp709703 : ¬ 709703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709741 : Nat.Prime 709741 := by norm_num
theorem hc1709741 : (K28Cubic.c1 : ZMod 709741) ≠ 0 := by decide
theorem hpExp709741 : ¬ 709741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709769 : Nat.Prime 709769 := by norm_num
theorem hc1709769 : (K28Cubic.c1 : ZMod 709769) ≠ 0 := by decide
theorem hpExp709769 : ¬ 709769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709777 : Nat.Prime 709777 := by norm_num
theorem hc1709777 : (K28Cubic.c1 : ZMod 709777) ≠ 0 := by decide
theorem hpExp709777 : ¬ 709777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709789 : Nat.Prime 709789 := by norm_num
theorem hc1709789 : (K28Cubic.c1 : ZMod 709789) ≠ 0 := by decide
theorem hpExp709789 : ¬ 709789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709817 : Nat.Prime 709817 := by norm_num
theorem hc1709817 : (K28Cubic.c1 : ZMod 709817) ≠ 0 := by decide
theorem hpExp709817 : ¬ 709817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709831 : Nat.Prime 709831 := by norm_num
theorem hc1709831 : (K28Cubic.c1 : ZMod 709831) ≠ 0 := by decide
theorem hpExp709831 : ¬ 709831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709853 : Nat.Prime 709853 := by norm_num
theorem hc1709853 : (K28Cubic.c1 : ZMod 709853) ≠ 0 := by decide
theorem hpExp709853 : ¬ 709853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709871 : Nat.Prime 709871 := by norm_num
theorem hc1709871 : (K28Cubic.c1 : ZMod 709871) ≠ 0 := by decide
theorem hpExp709871 : ¬ 709871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709879 : Nat.Prime 709879 := by norm_num
theorem hc1709879 : (K28Cubic.c1 : ZMod 709879) ≠ 0 := by decide
theorem hpExp709879 : ¬ 709879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709913 : Nat.Prime 709913 := by norm_num
theorem hc1709913 : (K28Cubic.c1 : ZMod 709913) ≠ 0 := by decide
theorem hpExp709913 : ¬ 709913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709927 : Nat.Prime 709927 := by norm_num
theorem hc1709927 : (K28Cubic.c1 : ZMod 709927) ≠ 0 := by decide
theorem hpExp709927 : ¬ 709927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709963 : Nat.Prime 709963 := by norm_num
theorem hc1709963 : (K28Cubic.c1 : ZMod 709963) ≠ 0 := by decide
theorem hpExp709963 : ¬ 709963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp709991 : Nat.Prime 709991 := by norm_num
theorem hc1709991 : (K28Cubic.c1 : ZMod 709991) ≠ 0 := by decide
theorem hpExp709991 : ¬ 709991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp710009 : Nat.Prime 710009 := by norm_num
theorem hc1710009 : (K28Cubic.c1 : ZMod 710009) ≠ 0 := by decide
theorem hpExp710009 : ¬ 710009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 710009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block56832

/-- Raw-root certificates 56832 through 57087; original columns are stored explicitly. -/
def cert56832 : Fin 256 → RootCert := ![
  { original := ⟨56849, by norm_num⟩, p := 706669, hp := Block56832.hp706669, r := 385592, t := 321288, hrt := by decide, hc1 := Block56832.hc1706669, hpExp := Block56832.hpExp706669, ht := by decide },
  { original := ⟨56850, by norm_num⟩, p := 706669, hp := Block56832.hp706669, r := 658925, t := 18617, hrt := by decide, hc1 := Block56832.hc1706669, hpExp := Block56832.hpExp706669, ht := by decide },
  { original := ⟨56851, by norm_num⟩, p := 706679, hp := Block56832.hp706679, r := 231056, t := 201997, hrt := by decide, hc1 := Block56832.hc1706679, hpExp := Block56832.hpExp706679, ht := by decide },
  { original := ⟨56852, by norm_num⟩, p := 706703, hp := Block56832.hp706703, r := 543437, t := 70151, hrt := by decide, hc1 := Block56832.hc1706703, hpExp := Block56832.hpExp706703, ht := by decide },
  { original := ⟨56853, by norm_num⟩, p := 706709, hp := Block56832.hp706709, r := 219677, t := 349896, hrt := by decide, hc1 := Block56832.hc1706709, hpExp := Block56832.hpExp706709, ht := by decide },
  { original := ⟨56854, by norm_num⟩, p := 706709, hp := Block56832.hp706709, r := 509558, t := 643466, hrt := by decide, hc1 := Block56832.hc1706709, hpExp := Block56832.hpExp706709, ht := by decide },
  { original := ⟨56855, by norm_num⟩, p := 706709, hp := Block56832.hp706709, r := 642683, t := 420056, hrt := by decide, hc1 := Block56832.hc1706709, hpExp := Block56832.hpExp706709, ht := by decide },
  { original := ⟨56856, by norm_num⟩, p := 706729, hp := Block56832.hp706729, r := 111476, t := 358620, hrt := by decide, hc1 := Block56832.hc1706729, hpExp := Block56832.hpExp706729, ht := by decide },
  { original := ⟨56857, by norm_num⟩, p := 706733, hp := Block56832.hp706733, r := 109700, t := 233674, hrt := by decide, hc1 := Block56832.hc1706733, hpExp := Block56832.hpExp706733, ht := by decide },
  { original := ⟨56858, by norm_num⟩, p := 706747, hp := Block56832.hp706747, r := 183638, t := 24034, hrt := by decide, hc1 := Block56832.hc1706747, hpExp := Block56832.hpExp706747, ht := by decide },
  { original := ⟨56859, by norm_num⟩, p := 706753, hp := Block56832.hp706753, r := 585407, t := 30754, hrt := by decide, hc1 := Block56832.hc1706753, hpExp := Block56832.hpExp706753, ht := by decide },
  { original := ⟨56860, by norm_num⟩, p := 706787, hp := Block56832.hp706787, r := 294957, t := 660903, hrt := by decide, hc1 := Block56832.hc1706787, hpExp := Block56832.hpExp706787, ht := by decide },
  { original := ⟨56861, by norm_num⟩, p := 706793, hp := Block56832.hp706793, r := 274207, t := 594593, hrt := by decide, hc1 := Block56832.hc1706793, hpExp := Block56832.hpExp706793, ht := by decide },
  { original := ⟨56862, by norm_num⟩, p := 706793, hp := Block56832.hp706793, r := 443498, t := 636907, hrt := by decide, hc1 := Block56832.hc1706793, hpExp := Block56832.hpExp706793, ht := by decide },
  { original := ⟨56863, by norm_num⟩, p := 706793, hp := Block56832.hp706793, r := 523012, t := 182086, hrt := by decide, hc1 := Block56832.hc1706793, hpExp := Block56832.hpExp706793, ht := by decide },
  { original := ⟨56864, by norm_num⟩, p := 706801, hp := Block56832.hp706801, r := 290700, t := 188511, hrt := by decide, hc1 := Block56832.hc1706801, hpExp := Block56832.hpExp706801, ht := by decide },
  { original := ⟨56865, by norm_num⟩, p := 706829, hp := Block56832.hp706829, r := 247782, t := 622272, hrt := by decide, hc1 := Block56832.hc1706829, hpExp := Block56832.hpExp706829, ht := by decide },
  { original := ⟨56866, by norm_num⟩, p := 706841, hp := Block56832.hp706841, r := 630826, t := 464678, hrt := by decide, hc1 := Block56832.hc1706841, hpExp := Block56832.hpExp706841, ht := by decide },
  { original := ⟨56867, by norm_num⟩, p := 706847, hp := Block56832.hp706847, r := 156939, t := 82832, hrt := by decide, hc1 := Block56832.hc1706847, hpExp := Block56832.hpExp706847, ht := by decide },
  { original := ⟨56868, by norm_num⟩, p := 706847, hp := Block56832.hp706847, r := 239073, t := 10999, hrt := by decide, hc1 := Block56832.hc1706847, hpExp := Block56832.hpExp706847, ht := by decide },
  { original := ⟨56869, by norm_num⟩, p := 706847, hp := Block56832.hp706847, r := 537869, t := 613016, hrt := by decide, hc1 := Block56832.hc1706847, hpExp := Block56832.hpExp706847, ht := by decide },
  { original := ⟨56870, by norm_num⟩, p := 706919, hp := Block56832.hp706919, r := 502064, t := 400283, hrt := by decide, hc1 := Block56832.hc1706919, hpExp := Block56832.hpExp706919, ht := by decide },
  { original := ⟨56871, by norm_num⟩, p := 706921, hp := Block56832.hp706921, r := 32942, t := 332850, hrt := by decide, hc1 := Block56832.hc1706921, hpExp := Block56832.hpExp706921, ht := by decide },
  { original := ⟨56872, by norm_num⟩, p := 706943, hp := Block56832.hp706943, r := 517777, t := 365039, hrt := by decide, hc1 := Block56832.hc1706943, hpExp := Block56832.hpExp706943, ht := by decide },
  { original := ⟨56873, by norm_num⟩, p := 706999, hp := Block56832.hp706999, r := 140508, t := 245492, hrt := by decide, hc1 := Block56832.hc1706999, hpExp := Block56832.hpExp706999, ht := by decide },
  { original := ⟨56874, by norm_num⟩, p := 707027, hp := Block56832.hp707027, r := 500039, t := 214628, hrt := by decide, hc1 := Block56832.hc1707027, hpExp := Block56832.hpExp707027, ht := by decide },
  { original := ⟨56875, by norm_num⟩, p := 707029, hp := Block56832.hp707029, r := 634689, t := 277809, hrt := by decide, hc1 := Block56832.hc1707029, hpExp := Block56832.hpExp707029, ht := by decide },
  { original := ⟨56876, by norm_num⟩, p := 707053, hp := Block56832.hp707053, r := 43098, t := 470367, hrt := by decide, hc1 := Block56832.hc1707053, hpExp := Block56832.hpExp707053, ht := by decide },
  { original := ⟨56877, by norm_num⟩, p := 707071, hp := Block56832.hp707071, r := 34855, t := 400261, hrt := by decide, hc1 := Block56832.hc1707071, hpExp := Block56832.hpExp707071, ht := by decide },
  { original := ⟨56878, by norm_num⟩, p := 707099, hp := Block56832.hp707099, r := 145812, t := 525168, hrt := by decide, hc1 := Block56832.hc1707099, hpExp := Block56832.hpExp707099, ht := by decide },
  { original := ⟨56879, by norm_num⟩, p := 707099, hp := Block56832.hp707099, r := 362834, t := 578090, hrt := by decide, hc1 := Block56832.hc1707099, hpExp := Block56832.hpExp707099, ht := by decide },
  { original := ⟨56880, by norm_num⟩, p := 707099, hp := Block56832.hp707099, r := 683430, t := 310940, hrt := by decide, hc1 := Block56832.hc1707099, hpExp := Block56832.hpExp707099, ht := by decide },
  { original := ⟨56881, by norm_num⟩, p := 707143, hp := Block56832.hp707143, r := 470317, t := 332571, hrt := by decide, hc1 := Block56832.hc1707143, hpExp := Block56832.hpExp707143, ht := by decide },
  { original := ⟨56882, by norm_num⟩, p := 707159, hp := Block56832.hp707159, r := 128679, t := 621379, hrt := by decide, hc1 := Block56832.hc1707159, hpExp := Block56832.hpExp707159, ht := by decide },
  { original := ⟨56883, by norm_num⟩, p := 707159, hp := Block56832.hp707159, r := 251035, t := 287391, hrt := by decide, hc1 := Block56832.hc1707159, hpExp := Block56832.hpExp707159, ht := by decide },
  { original := ⟨56884, by norm_num⟩, p := 707159, hp := Block56832.hp707159, r := 354143, t := 505548, hrt := by decide, hc1 := Block56832.hc1707159, hpExp := Block56832.hpExp707159, ht := by decide },
  { original := ⟨56885, by norm_num⟩, p := 707177, hp := Block56832.hp707177, r := 592010, t := 253530, hrt := by decide, hc1 := Block56832.hc1707177, hpExp := Block56832.hpExp707177, ht := by decide },
  { original := ⟨56886, by norm_num⟩, p := 707191, hp := Block56832.hp707191, r := 193515, t := 279615, hrt := by decide, hc1 := Block56832.hc1707191, hpExp := Block56832.hpExp707191, ht := by decide },
  { original := ⟨56887, by norm_num⟩, p := 707191, hp := Block56832.hp707191, r := 365240, t := 323682, hrt := by decide, hc1 := Block56832.hc1707191, hpExp := Block56832.hpExp707191, ht := by decide },
  { original := ⟨56888, by norm_num⟩, p := 707191, hp := Block56832.hp707191, r := 591190, t := 103894, hrt := by decide, hc1 := Block56832.hc1707191, hpExp := Block56832.hpExp707191, ht := by decide },
  { original := ⟨56889, by norm_num⟩, p := 707197, hp := Block56832.hp707197, r := 321018, t := 158089, hrt := by decide, hc1 := Block56832.hc1707197, hpExp := Block56832.hpExp707197, ht := by decide },
  { original := ⟨56890, by norm_num⟩, p := 707219, hp := Block56832.hp707219, r := 297429, t := 559302, hrt := by decide, hc1 := Block56832.hc1707219, hpExp := Block56832.hpExp707219, ht := by decide },
  { original := ⟨56891, by norm_num⟩, p := 707261, hp := Block56832.hp707261, r := 92215, t := 528049, hrt := by decide, hc1 := Block56832.hc1707261, hpExp := Block56832.hpExp707261, ht := by decide },
  { original := ⟨56892, by norm_num⟩, p := 707261, hp := Block56832.hp707261, r := 600236, t := 538143, hrt := by decide, hc1 := Block56832.hc1707261, hpExp := Block56832.hpExp707261, ht := by decide },
  { original := ⟨56893, by norm_num⟩, p := 707261, hp := Block56832.hp707261, r := 639162, t := 348330, hrt := by decide, hc1 := Block56832.hc1707261, hpExp := Block56832.hpExp707261, ht := by decide },
  { original := ⟨56894, by norm_num⟩, p := 707279, hp := Block56832.hp707279, r := 413696, t := 221201, hrt := by decide, hc1 := Block56832.hc1707279, hpExp := Block56832.hpExp707279, ht := by decide },
  { original := ⟨56895, by norm_num⟩, p := 707293, hp := Block56832.hp707293, r := 687381, t := 350242, hrt := by decide, hc1 := Block56832.hc1707293, hpExp := Block56832.hpExp707293, ht := by decide },
  { original := ⟨56896, by norm_num⟩, p := 707299, hp := Block56832.hp707299, r := 609394, t := 243536, hrt := by decide, hc1 := Block56832.hc1707299, hpExp := Block56832.hpExp707299, ht := by decide },
  { original := ⟨56897, by norm_num⟩, p := 707341, hp := Block56832.hp707341, r := 386995, t := 5816, hrt := by decide, hc1 := Block56832.hc1707341, hpExp := Block56832.hpExp707341, ht := by decide },
  { original := ⟨56898, by norm_num⟩, p := 707341, hp := Block56832.hp707341, r := 453299, t := 480486, hrt := by decide, hc1 := Block56832.hc1707341, hpExp := Block56832.hpExp707341, ht := by decide },
  { original := ⟨56899, by norm_num⟩, p := 707341, hp := Block56832.hp707341, r := 596517, t := 221039, hrt := by decide, hc1 := Block56832.hc1707341, hpExp := Block56832.hpExp707341, ht := by decide },
  { original := ⟨56900, by norm_num⟩, p := 707359, hp := Block56832.hp707359, r := 196373, t := 390792, hrt := by decide, hc1 := Block56832.hc1707359, hpExp := Block56832.hpExp707359, ht := by decide },
  { original := ⟨56901, by norm_num⟩, p := 707359, hp := Block56832.hp707359, r := 282222, t := 81532, hrt := by decide, hc1 := Block56832.hc1707359, hpExp := Block56832.hpExp707359, ht := by decide },
  { original := ⟨56902, by norm_num⟩, p := 707359, hp := Block56832.hp707359, r := 537396, t := 235035, hrt := by decide, hc1 := Block56832.hc1707359, hpExp := Block56832.hpExp707359, ht := by decide },
  { original := ⟨56903, by norm_num⟩, p := 707383, hp := Block56832.hp707383, r := 303122, t := 703933, hrt := by decide, hc1 := Block56832.hc1707383, hpExp := Block56832.hpExp707383, ht := by decide },
  { original := ⟨56904, by norm_num⟩, p := 707407, hp := Block56832.hp707407, r := 36543, t := 440936, hrt := by decide, hc1 := Block56832.hc1707407, hpExp := Block56832.hpExp707407, ht := by decide },
  { original := ⟨56905, by norm_num⟩, p := 707437, hp := Block56832.hp707437, r := 137560, t := 203843, hrt := by decide, hc1 := Block56832.hc1707437, hpExp := Block56832.hpExp707437, ht := by decide },
  { original := ⟨56906, by norm_num⟩, p := 707437, hp := Block56832.hp707437, r := 144101, t := 559096, hrt := by decide, hc1 := Block56832.hc1707437, hpExp := Block56832.hpExp707437, ht := by decide },
  { original := ⟨56907, by norm_num⟩, p := 707437, hp := Block56832.hp707437, r := 246860, t := 651935, hrt := by decide, hc1 := Block56832.hc1707437, hpExp := Block56832.hpExp707437, ht := by decide },
  { original := ⟨56908, by norm_num⟩, p := 707467, hp := Block56832.hp707467, r := 171492, t := 610752, hrt := by decide, hc1 := Block56832.hc1707467, hpExp := Block56832.hpExp707467, ht := by decide },
  { original := ⟨56909, by norm_num⟩, p := 707543, hp := Block56832.hp707543, r := 11205, t := 18275, hrt := by decide, hc1 := Block56832.hc1707543, hpExp := Block56832.hpExp707543, ht := by decide },
  { original := ⟨56910, by norm_num⟩, p := 707561, hp := Block56832.hp707561, r := 375963, t := 521809, hrt := by decide, hc1 := Block56832.hc1707561, hpExp := Block56832.hpExp707561, ht := by decide },
  { original := ⟨56911, by norm_num⟩, p := 707563, hp := Block56832.hp707563, r := 9098, t := 149000, hrt := by decide, hc1 := Block56832.hc1707563, hpExp := Block56832.hpExp707563, ht := by decide },
  { original := ⟨56912, by norm_num⟩, p := 707573, hp := Block56832.hp707573, r := 514501, t := 273251, hrt := by decide, hc1 := Block56832.hc1707573, hpExp := Block56832.hpExp707573, ht := by decide },
  { original := ⟨56913, by norm_num⟩, p := 707573, hp := Block56832.hp707573, r := 520067, t := 436529, hrt := by decide, hc1 := Block56832.hc1707573, hpExp := Block56832.hpExp707573, ht := by decide },
  { original := ⟨56914, by norm_num⟩, p := 707573, hp := Block56832.hp707573, r := 655693, t := 705366, hrt := by decide, hc1 := Block56832.hc1707573, hpExp := Block56832.hpExp707573, ht := by decide },
  { original := ⟨56915, by norm_num⟩, p := 707633, hp := Block56832.hp707633, r := 14522, t := 444254, hrt := by decide, hc1 := Block56832.hc1707633, hpExp := Block56832.hpExp707633, ht := by decide },
  { original := ⟨56916, by norm_num⟩, p := 707633, hp := Block56832.hp707633, r := 22059, t := 455710, hrt := by decide, hc1 := Block56832.hc1707633, hpExp := Block56832.hpExp707633, ht := by decide },
  { original := ⟨56917, by norm_num⟩, p := 707633, hp := Block56832.hp707633, r := 384938, t := 515302, hrt := by decide, hc1 := Block56832.hc1707633, hpExp := Block56832.hpExp707633, ht := by decide },
  { original := ⟨56918, by norm_num⟩, p := 707647, hp := Block56832.hp707647, r := 331227, t := 383743, hrt := by decide, hc1 := Block56832.hc1707647, hpExp := Block56832.hpExp707647, ht := by decide },
  { original := ⟨56919, by norm_num⟩, p := 707671, hp := Block56832.hp707671, r := 663861, t := 534792, hrt := by decide, hc1 := Block56832.hc1707671, hpExp := Block56832.hpExp707671, ht := by decide },
  { original := ⟨56920, by norm_num⟩, p := 707677, hp := Block56832.hp707677, r := 92689, t := 435110, hrt := by decide, hc1 := Block56832.hc1707677, hpExp := Block56832.hpExp707677, ht := by decide },
  { original := ⟨56921, by norm_num⟩, p := 707683, hp := Block56832.hp707683, r := 34636, t := 695348, hrt := by decide, hc1 := Block56832.hc1707683, hpExp := Block56832.hpExp707683, ht := by decide },
  { original := ⟨56922, by norm_num⟩, p := 707717, hp := Block56832.hp707717, r := 534954, t := 477629, hrt := by decide, hc1 := Block56832.hc1707717, hpExp := Block56832.hpExp707717, ht := by decide },
  { original := ⟨56923, by norm_num⟩, p := 707747, hp := Block56832.hp707747, r := 502227, t := 34204, hrt := by decide, hc1 := Block56832.hc1707747, hpExp := Block56832.hpExp707747, ht := by decide },
  { original := ⟨56924, by norm_num⟩, p := 707753, hp := Block56832.hp707753, r := 491514, t := 469226, hrt := by decide, hc1 := Block56832.hc1707753, hpExp := Block56832.hpExp707753, ht := by decide },
  { original := ⟨56925, by norm_num⟩, p := 707789, hp := Block56832.hp707789, r := 289360, t := 427570, hrt := by decide, hc1 := Block56832.hc1707789, hpExp := Block56832.hpExp707789, ht := by decide },
  { original := ⟨56926, by norm_num⟩, p := 707797, hp := Block56832.hp707797, r := 294227, t := 175548, hrt := by decide, hc1 := Block56832.hc1707797, hpExp := Block56832.hpExp707797, ht := by decide },
  { original := ⟨56927, by norm_num⟩, p := 707801, hp := Block56832.hp707801, r := 24961, t := 107934, hrt := by decide, hc1 := Block56832.hc1707801, hpExp := Block56832.hpExp707801, ht := by decide },
  { original := ⟨56928, by norm_num⟩, p := 707801, hp := Block56832.hp707801, r := 188825, t := 75954, hrt := by decide, hc1 := Block56832.hc1707801, hpExp := Block56832.hpExp707801, ht := by decide },
  { original := ⟨56929, by norm_num⟩, p := 707801, hp := Block56832.hp707801, r := 648041, t := 523913, hrt := by decide, hc1 := Block56832.hc1707801, hpExp := Block56832.hpExp707801, ht := by decide },
  { original := ⟨56930, by norm_num⟩, p := 707827, hp := Block56832.hp707827, r := 144340, t := 290810, hrt := by decide, hc1 := Block56832.hc1707827, hpExp := Block56832.hpExp707827, ht := by decide },
  { original := ⟨56931, by norm_num⟩, p := 707831, hp := Block56832.hp707831, r := 607694, t := 550821, hrt := by decide, hc1 := Block56832.hc1707831, hpExp := Block56832.hpExp707831, ht := by decide },
  { original := ⟨56932, by norm_num⟩, p := 707849, hp := Block56832.hp707849, r := 618004, t := 153133, hrt := by decide, hc1 := Block56832.hc1707849, hpExp := Block56832.hpExp707849, ht := by decide },
  { original := ⟨56933, by norm_num⟩, p := 707857, hp := Block56832.hp707857, r := 251288, t := 649956, hrt := by decide, hc1 := Block56832.hc1707857, hpExp := Block56832.hpExp707857, ht := by decide },
  { original := ⟨56934, by norm_num⟩, p := 707873, hp := Block56832.hp707873, r := 226340, t := 639532, hrt := by decide, hc1 := Block56832.hc1707873, hpExp := Block56832.hpExp707873, ht := by decide },
  { original := ⟨56935, by norm_num⟩, p := 707873, hp := Block56832.hp707873, r := 231137, t := 163842, hrt := by decide, hc1 := Block56832.hc1707873, hpExp := Block56832.hpExp707873, ht := by decide },
  { original := ⟨56936, by norm_num⟩, p := 707873, hp := Block56832.hp707873, r := 531153, t := 612372, hrt := by decide, hc1 := Block56832.hc1707873, hpExp := Block56832.hpExp707873, ht := by decide },
  { original := ⟨56937, by norm_num⟩, p := 707887, hp := Block56832.hp707887, r := 409209, t := 101090, hrt := by decide, hc1 := Block56832.hc1707887, hpExp := Block56832.hpExp707887, ht := by decide },
  { original := ⟨56938, by norm_num⟩, p := 707911, hp := Block56832.hp707911, r := 244037, t := 626813, hrt := by decide, hc1 := Block56832.hc1707911, hpExp := Block56832.hpExp707911, ht := by decide },
  { original := ⟨56939, by norm_num⟩, p := 707923, hp := Block56832.hp707923, r := 141290, t := 626635, hrt := by decide, hc1 := Block56832.hc1707923, hpExp := Block56832.hpExp707923, ht := by decide },
  { original := ⟨56940, by norm_num⟩, p := 707929, hp := Block56832.hp707929, r := 38561, t := 394150, hrt := by decide, hc1 := Block56832.hc1707929, hpExp := Block56832.hpExp707929, ht := by decide },
  { original := ⟨56941, by norm_num⟩, p := 707929, hp := Block56832.hp707929, r := 156303, t := 475469, hrt := by decide, hc1 := Block56832.hc1707929, hpExp := Block56832.hpExp707929, ht := by decide },
  { original := ⟨56942, by norm_num⟩, p := 707929, hp := Block56832.hp707929, r := 402831, t := 546239, hrt := by decide, hc1 := Block56832.hc1707929, hpExp := Block56832.hpExp707929, ht := by decide },
  { original := ⟨56943, by norm_num⟩, p := 707933, hp := Block56832.hp707933, r := 648257, t := 123522, hrt := by decide, hc1 := Block56832.hc1707933, hpExp := Block56832.hpExp707933, ht := by decide },
  { original := ⟨56944, by norm_num⟩, p := 707953, hp := Block56832.hp707953, r := 534479, t := 580616, hrt := by decide, hc1 := Block56832.hc1707953, hpExp := Block56832.hpExp707953, ht := by decide },
  { original := ⟨56945, by norm_num⟩, p := 707957, hp := Block56832.hp707957, r := 279483, t := 213754, hrt := by decide, hc1 := Block56832.hc1707957, hpExp := Block56832.hpExp707957, ht := by decide },
  { original := ⟨56946, by norm_num⟩, p := 707969, hp := Block56832.hp707969, r := 82022, t := 30341, hrt := by decide, hc1 := Block56832.hc1707969, hpExp := Block56832.hpExp707969, ht := by decide },
  { original := ⟨56947, by norm_num⟩, p := 707969, hp := Block56832.hp707969, r := 330499, t := 624639, hrt := by decide, hc1 := Block56832.hc1707969, hpExp := Block56832.hpExp707969, ht := by decide },
  { original := ⟨56948, by norm_num⟩, p := 707969, hp := Block56832.hp707969, r := 614761, t := 52989, hrt := by decide, hc1 := Block56832.hc1707969, hpExp := Block56832.hpExp707969, ht := by decide },
  { original := ⟨56949, by norm_num⟩, p := 707981, hp := Block56832.hp707981, r := 581821, t := 288566, hrt := by decide, hc1 := Block56832.hc1707981, hpExp := Block56832.hpExp707981, ht := by decide },
  { original := ⟨56950, by norm_num⟩, p := 708007, hp := Block56832.hp708007, r := 140733, t := 450935, hrt := by decide, hc1 := Block56832.hc1708007, hpExp := Block56832.hpExp708007, ht := by decide },
  { original := ⟨56951, by norm_num⟩, p := 708007, hp := Block56832.hp708007, r := 261309, t := 678365, hrt := by decide, hc1 := Block56832.hc1708007, hpExp := Block56832.hpExp708007, ht := by decide },
  { original := ⟨56952, by norm_num⟩, p := 708007, hp := Block56832.hp708007, r := 393112, t := 286714, hrt := by decide, hc1 := Block56832.hc1708007, hpExp := Block56832.hpExp708007, ht := by decide },
  { original := ⟨56953, by norm_num⟩, p := 708011, hp := Block56832.hp708011, r := 145491, t := 688295, hrt := by decide, hc1 := Block56832.hc1708011, hpExp := Block56832.hpExp708011, ht := by decide },
  { original := ⟨56954, by norm_num⟩, p := 708023, hp := Block56832.hp708023, r := 144364, t := 150502, hrt := by decide, hc1 := Block56832.hc1708023, hpExp := Block56832.hpExp708023, ht := by decide },
  { original := ⟨56955, by norm_num⟩, p := 708023, hp := Block56832.hp708023, r := 262258, t := 577130, hrt := by decide, hc1 := Block56832.hc1708023, hpExp := Block56832.hpExp708023, ht := by decide },
  { original := ⟨56956, by norm_num⟩, p := 708023, hp := Block56832.hp708023, r := 426666, t := 688414, hrt := by decide, hc1 := Block56832.hc1708023, hpExp := Block56832.hpExp708023, ht := by decide },
  { original := ⟨56957, by norm_num⟩, p := 708031, hp := Block56832.hp708031, r := 15064, t := 168416, hrt := by decide, hc1 := Block56832.hc1708031, hpExp := Block56832.hpExp708031, ht := by decide },
  { original := ⟨56958, by norm_num⟩, p := 708031, hp := Block56832.hp708031, r := 385296, t := 475239, hrt := by decide, hc1 := Block56832.hc1708031, hpExp := Block56832.hpExp708031, ht := by decide },
  { original := ⟨56959, by norm_num⟩, p := 708031, hp := Block56832.hp708031, r := 402636, t := 64376, hrt := by decide, hc1 := Block56832.hc1708031, hpExp := Block56832.hpExp708031, ht := by decide },
  { original := ⟨56960, by norm_num⟩, p := 708041, hp := Block56832.hp708041, r := 137944, t := 48086, hrt := by decide, hc1 := Block56832.hc1708041, hpExp := Block56832.hpExp708041, ht := by decide },
  { original := ⟨56961, by norm_num⟩, p := 708047, hp := Block56832.hp708047, r := 695381, t := 291237, hrt := by decide, hc1 := Block56832.hc1708047, hpExp := Block56832.hpExp708047, ht := by decide },
  { original := ⟨56962, by norm_num⟩, p := 708061, hp := Block56832.hp708061, r := 546596, t := 561919, hrt := by decide, hc1 := Block56832.hc1708061, hpExp := Block56832.hpExp708061, ht := by decide },
  { original := ⟨56963, by norm_num⟩, p := 708131, hp := Block56832.hp708131, r := 553280, t := 391358, hrt := by decide, hc1 := Block56832.hc1708131, hpExp := Block56832.hpExp708131, ht := by decide },
  { original := ⟨56964, by norm_num⟩, p := 708137, hp := Block56832.hp708137, r := 183711, t := 493943, hrt := by decide, hc1 := Block56832.hc1708137, hpExp := Block56832.hpExp708137, ht := by decide },
  { original := ⟨56965, by norm_num⟩, p := 708161, hp := Block56832.hp708161, r := 454844, t := 4651, hrt := by decide, hc1 := Block56832.hc1708161, hpExp := Block56832.hpExp708161, ht := by decide },
  { original := ⟨56966, by norm_num⟩, p := 708161, hp := Block56832.hp708161, r := 475132, t := 230369, hrt := by decide, hc1 := Block56832.hc1708161, hpExp := Block56832.hpExp708161, ht := by decide },
  { original := ⟨56967, by norm_num⟩, p := 708161, hp := Block56832.hp708161, r := 509038, t := 473141, hrt := by decide, hc1 := Block56832.hc1708161, hpExp := Block56832.hpExp708161, ht := by decide },
  { original := ⟨56968, by norm_num⟩, p := 708179, hp := Block56832.hp708179, r := 395036, t := 617000, hrt := by decide, hc1 := Block56832.hc1708179, hpExp := Block56832.hpExp708179, ht := by decide },
  { original := ⟨56969, by norm_num⟩, p := 708179, hp := Block56832.hp708179, r := 578959, t := 421566, hrt := by decide, hc1 := Block56832.hc1708179, hpExp := Block56832.hpExp708179, ht := by decide },
  { original := ⟨56970, by norm_num⟩, p := 708179, hp := Block56832.hp708179, r := 674009, t := 377792, hrt := by decide, hc1 := Block56832.hc1708179, hpExp := Block56832.hpExp708179, ht := by decide },
  { original := ⟨56971, by norm_num⟩, p := 708199, hp := Block56832.hp708199, r := 123903, t := 355140, hrt := by decide, hc1 := Block56832.hc1708199, hpExp := Block56832.hpExp708199, ht := by decide },
  { original := ⟨56972, by norm_num⟩, p := 708199, hp := Block56832.hp708199, r := 140299, t := 673976, hrt := by decide, hc1 := Block56832.hc1708199, hpExp := Block56832.hpExp708199, ht := by decide },
  { original := ⟨56973, by norm_num⟩, p := 708199, hp := Block56832.hp708199, r := 227589, t := 387282, hrt := by decide, hc1 := Block56832.hc1708199, hpExp := Block56832.hpExp708199, ht := by decide },
  { original := ⟨56974, by norm_num⟩, p := 708223, hp := Block56832.hp708223, r := 253959, t := 139087, hrt := by decide, hc1 := Block56832.hc1708223, hpExp := Block56832.hpExp708223, ht := by decide },
  { original := ⟨56975, by norm_num⟩, p := 708229, hp := Block56832.hp708229, r := 241268, t := 436830, hrt := by decide, hc1 := Block56832.hc1708229, hpExp := Block56832.hpExp708229, ht := by decide },
  { original := ⟨56976, by norm_num⟩, p := 708251, hp := Block56832.hp708251, r := 513632, t := 547419, hrt := by decide, hc1 := Block56832.hc1708251, hpExp := Block56832.hpExp708251, ht := by decide },
  { original := ⟨56977, by norm_num⟩, p := 708269, hp := Block56832.hp708269, r := 43125, t := 153477, hrt := by decide, hc1 := Block56832.hc1708269, hpExp := Block56832.hpExp708269, ht := by decide },
  { original := ⟨56978, by norm_num⟩, p := 708287, hp := Block56832.hp708287, r := 405003, t := 284857, hrt := by decide, hc1 := Block56832.hc1708287, hpExp := Block56832.hpExp708287, ht := by decide },
  { original := ⟨56979, by norm_num⟩, p := 708293, hp := Block56832.hp708293, r := 115291, t := 245601, hrt := by decide, hc1 := Block56832.hc1708293, hpExp := Block56832.hpExp708293, ht := by decide },
  { original := ⟨56980, by norm_num⟩, p := 708311, hp := Block56832.hp708311, r := 680994, t := 556639, hrt := by decide, hc1 := Block56832.hc1708311, hpExp := Block56832.hpExp708311, ht := by decide },
  { original := ⟨56981, by norm_num⟩, p := 708329, hp := Block56832.hp708329, r := 666136, t := 513580, hrt := by decide, hc1 := Block56832.hc1708329, hpExp := Block56832.hpExp708329, ht := by decide },
  { original := ⟨56982, by norm_num⟩, p := 708347, hp := Block56832.hp708347, r := 124355, t := 646013, hrt := by decide, hc1 := Block56832.hc1708347, hpExp := Block56832.hpExp708347, ht := by decide },
  { original := ⟨56983, by norm_num⟩, p := 708353, hp := Block56832.hp708353, r := 96442, t := 137048, hrt := by decide, hc1 := Block56832.hc1708353, hpExp := Block56832.hpExp708353, ht := by decide },
  { original := ⟨56984, by norm_num⟩, p := 708359, hp := Block56832.hp708359, r := 222868, t := 157595, hrt := by decide, hc1 := Block56832.hc1708359, hpExp := Block56832.hpExp708359, ht := by decide },
  { original := ⟨56985, by norm_num⟩, p := 708371, hp := Block56832.hp708371, r := 103148, t := 352764, hrt := by decide, hc1 := Block56832.hc1708371, hpExp := Block56832.hpExp708371, ht := by decide },
  { original := ⟨56986, by norm_num⟩, p := 708371, hp := Block56832.hp708371, r := 476829, t := 310915, hrt := by decide, hc1 := Block56832.hc1708371, hpExp := Block56832.hpExp708371, ht := by decide },
  { original := ⟨56987, by norm_num⟩, p := 708371, hp := Block56832.hp708371, r := 493830, t := 44692, hrt := by decide, hc1 := Block56832.hc1708371, hpExp := Block56832.hpExp708371, ht := by decide },
  { original := ⟨56988, by norm_num⟩, p := 708403, hp := Block56832.hp708403, r := 40295, t := 117007, hrt := by decide, hc1 := Block56832.hc1708403, hpExp := Block56832.hpExp708403, ht := by decide },
  { original := ⟨56989, by norm_num⟩, p := 708403, hp := Block56832.hp708403, r := 397511, t := 490300, hrt := by decide, hc1 := Block56832.hc1708403, hpExp := Block56832.hpExp708403, ht := by decide },
  { original := ⟨56990, by norm_num⟩, p := 708403, hp := Block56832.hp708403, r := 693273, t := 101096, hrt := by decide, hc1 := Block56832.hc1708403, hpExp := Block56832.hpExp708403, ht := by decide },
  { original := ⟨56991, by norm_num⟩, p := 708457, hp := Block56832.hp708457, r := 487886, t := 659650, hrt := by decide, hc1 := Block56832.hc1708457, hpExp := Block56832.hpExp708457, ht := by decide },
  { original := ⟨56992, by norm_num⟩, p := 708473, hp := Block56832.hp708473, r := 501437, t := 434016, hrt := by decide, hc1 := Block56832.hc1708473, hpExp := Block56832.hpExp708473, ht := by decide },
  { original := ⟨56993, by norm_num⟩, p := 708479, hp := Block56832.hp708479, r := 659025, t := 108894, hrt := by decide, hc1 := Block56832.hc1708479, hpExp := Block56832.hpExp708479, ht := by decide },
  { original := ⟨56994, by norm_num⟩, p := 708481, hp := Block56832.hp708481, r := 214796, t := 206032, hrt := by decide, hc1 := Block56832.hc1708481, hpExp := Block56832.hpExp708481, ht := by decide },
  { original := ⟨56995, by norm_num⟩, p := 708493, hp := Block56832.hp708493, r := 246546, t := 99390, hrt := by decide, hc1 := Block56832.hc1708493, hpExp := Block56832.hpExp708493, ht := by decide },
  { original := ⟨56996, by norm_num⟩, p := 708497, hp := Block56832.hp708497, r := 92386, t := 278145, hrt := by decide, hc1 := Block56832.hc1708497, hpExp := Block56832.hpExp708497, ht := by decide },
  { original := ⟨56997, by norm_num⟩, p := 708497, hp := Block56832.hp708497, r := 291659, t := 598720, hrt := by decide, hc1 := Block56832.hc1708497, hpExp := Block56832.hpExp708497, ht := by decide },
  { original := ⟨56998, by norm_num⟩, p := 708497, hp := Block56832.hp708497, r := 405842, t := 540129, hrt := by decide, hc1 := Block56832.hc1708497, hpExp := Block56832.hpExp708497, ht := by decide },
  { original := ⟨56999, by norm_num⟩, p := 708527, hp := Block56832.hp708527, r := 8947, t := 88607, hrt := by decide, hc1 := Block56832.hc1708527, hpExp := Block56832.hpExp708527, ht := by decide },
  { original := ⟨57000, by norm_num⟩, p := 708559, hp := Block56832.hp708559, r := 424323, t := 604222, hrt := by decide, hc1 := Block56832.hc1708559, hpExp := Block56832.hpExp708559, ht := by decide },
  { original := ⟨57001, by norm_num⟩, p := 708559, hp := Block56832.hp708559, r := 552098, t := 501861, hrt := by decide, hc1 := Block56832.hc1708559, hpExp := Block56832.hpExp708559, ht := by decide },
  { original := ⟨57002, by norm_num⟩, p := 708559, hp := Block56832.hp708559, r := 641434, t := 311035, hrt := by decide, hc1 := Block56832.hc1708559, hpExp := Block56832.hpExp708559, ht := by decide },
  { original := ⟨57003, by norm_num⟩, p := 708563, hp := Block56832.hp708563, r := 290956, t := 96868, hrt := by decide, hc1 := Block56832.hc1708563, hpExp := Block56832.hpExp708563, ht := by decide },
  { original := ⟨57004, by norm_num⟩, p := 708563, hp := Block56832.hp708563, r := 554679, t := 211646, hrt := by decide, hc1 := Block56832.hc1708563, hpExp := Block56832.hpExp708563, ht := by decide },
  { original := ⟨57005, by norm_num⟩, p := 708563, hp := Block56832.hp708563, r := 587197, t := 400049, hrt := by decide, hc1 := Block56832.hc1708563, hpExp := Block56832.hpExp708563, ht := by decide },
  { original := ⟨57006, by norm_num⟩, p := 708569, hp := Block56832.hp708569, r := 225689, t := 524192, hrt := by decide, hc1 := Block56832.hc1708569, hpExp := Block56832.hpExp708569, ht := by decide },
  { original := ⟨57007, by norm_num⟩, p := 708593, hp := Block56832.hp708593, r := 474414, t := 574244, hrt := by decide, hc1 := Block56832.hc1708593, hpExp := Block56832.hpExp708593, ht := by decide },
  { original := ⟨57008, by norm_num⟩, p := 708593, hp := Block56832.hp708593, r := 579166, t := 245401, hrt := by decide, hc1 := Block56832.hc1708593, hpExp := Block56832.hpExp708593, ht := by decide },
  { original := ⟨57009, by norm_num⟩, p := 708593, hp := Block56832.hp708593, r := 678709, t := 597541, hrt := by decide, hc1 := Block56832.hc1708593, hpExp := Block56832.hpExp708593, ht := by decide },
  { original := ⟨57010, by norm_num⟩, p := 708599, hp := Block56832.hp708599, r := 113106, t := 370242, hrt := by decide, hc1 := Block56832.hc1708599, hpExp := Block56832.hpExp708599, ht := by decide },
  { original := ⟨57011, by norm_num⟩, p := 708599, hp := Block56832.hp708599, r := 357437, t := 102301, hrt := by decide, hc1 := Block56832.hc1708599, hpExp := Block56832.hpExp708599, ht := by decide },
  { original := ⟨57012, by norm_num⟩, p := 708599, hp := Block56832.hp708599, r := 483445, t := 236056, hrt := by decide, hc1 := Block56832.hc1708599, hpExp := Block56832.hpExp708599, ht := by decide },
  { original := ⟨57013, by norm_num⟩, p := 708601, hp := Block56832.hp708601, r := 405674, t := 610596, hrt := by decide, hc1 := Block56832.hc1708601, hpExp := Block56832.hpExp708601, ht := by decide },
  { original := ⟨57014, by norm_num⟩, p := 708689, hp := Block56832.hp708689, r := 46676, t := 1315, hrt := by decide, hc1 := Block56832.hc1708689, hpExp := Block56832.hpExp708689, ht := by decide },
  { original := ⟨57015, by norm_num⟩, p := 708689, hp := Block56832.hp708689, r := 697107, t := 628837, hrt := by decide, hc1 := Block56832.hc1708689, hpExp := Block56832.hpExp708689, ht := by decide },
  { original := ⟨57016, by norm_num⟩, p := 708689, hp := Block56832.hp708689, r := 705091, t := 78537, hrt := by decide, hc1 := Block56832.hc1708689, hpExp := Block56832.hpExp708689, ht := by decide },
  { original := ⟨57017, by norm_num⟩, p := 708703, hp := Block56832.hp708703, r := 129222, t := 705532, hrt := by decide, hc1 := Block56832.hc1708703, hpExp := Block56832.hpExp708703, ht := by decide },
  { original := ⟨57018, by norm_num⟩, p := 708733, hp := Block56832.hp708733, r := 332679, t := 614052, hrt := by decide, hc1 := Block56832.hc1708733, hpExp := Block56832.hpExp708733, ht := by decide },
  { original := ⟨57019, by norm_num⟩, p := 708751, hp := Block56832.hp708751, r := 16088, t := 241702, hrt := by decide, hc1 := Block56832.hc1708751, hpExp := Block56832.hpExp708751, ht := by decide },
  { original := ⟨57020, by norm_num⟩, p := 708803, hp := Block56832.hp708803, r := 191858, t := 235796, hrt := by decide, hc1 := Block56832.hc1708803, hpExp := Block56832.hpExp708803, ht := by decide },
  { original := ⟨57021, by norm_num⟩, p := 708823, hp := Block56832.hp708823, r := 348771, t := 18686, hrt := by decide, hc1 := Block56832.hc1708823, hpExp := Block56832.hpExp708823, ht := by decide },
  { original := ⟨57022, by norm_num⟩, p := 708857, hp := Block56832.hp708857, r := 609504, t := 545698, hrt := by decide, hc1 := Block56832.hc1708857, hpExp := Block56832.hpExp708857, ht := by decide },
  { original := ⟨57023, by norm_num⟩, p := 708899, hp := Block56832.hp708899, r := 39976, t := 484682, hrt := by decide, hc1 := Block56832.hc1708899, hpExp := Block56832.hpExp708899, ht := by decide },
  { original := ⟨57024, by norm_num⟩, p := 708899, hp := Block56832.hp708899, r := 361385, t := 642094, hrt := by decide, hc1 := Block56832.hc1708899, hpExp := Block56832.hpExp708899, ht := by decide },
  { original := ⟨57025, by norm_num⟩, p := 708899, hp := Block56832.hp708899, r := 511309, t := 291022, hrt := by decide, hc1 := Block56832.hc1708899, hpExp := Block56832.hpExp708899, ht := by decide },
  { original := ⟨57026, by norm_num⟩, p := 708907, hp := Block56832.hp708907, r := 93807, t := 702998, hrt := by decide, hc1 := Block56832.hc1708907, hpExp := Block56832.hpExp708907, ht := by decide },
  { original := ⟨57027, by norm_num⟩, p := 708923, hp := Block56832.hp708923, r := 278002, t := 427655, hrt := by decide, hc1 := Block56832.hc1708923, hpExp := Block56832.hpExp708923, ht := by decide },
  { original := ⟨57028, by norm_num⟩, p := 708937, hp := Block56832.hp708937, r := 143514, t := 445916, hrt := by decide, hc1 := Block56832.hc1708937, hpExp := Block56832.hpExp708937, ht := by decide },
  { original := ⟨57029, by norm_num⟩, p := 708943, hp := Block56832.hp708943, r := 138736, t := 605250, hrt := by decide, hc1 := Block56832.hc1708943, hpExp := Block56832.hpExp708943, ht := by decide },
  { original := ⟨57030, by norm_num⟩, p := 708943, hp := Block56832.hp708943, r := 552277, t := 594209, hrt := by decide, hc1 := Block56832.hc1708943, hpExp := Block56832.hpExp708943, ht := by decide },
  { original := ⟨57031, by norm_num⟩, p := 708943, hp := Block56832.hp708943, r := 644441, t := 218427, hrt := by decide, hc1 := Block56832.hc1708943, hpExp := Block56832.hpExp708943, ht := by decide },
  { original := ⟨57032, by norm_num⟩, p := 708959, hp := Block56832.hp708959, r := 223940, t := 474623, hrt := by decide, hc1 := Block56832.hc1708959, hpExp := Block56832.hpExp708959, ht := by decide },
  { original := ⟨57033, by norm_num⟩, p := 708979, hp := Block56832.hp708979, r := 682094, t := 324269, hrt := by decide, hc1 := Block56832.hc1708979, hpExp := Block56832.hpExp708979, ht := by decide },
  { original := ⟨57034, by norm_num⟩, p := 708989, hp := Block56832.hp708989, r := 63703, t := 12758, hrt := by decide, hc1 := Block56832.hc1708989, hpExp := Block56832.hpExp708989, ht := by decide },
  { original := ⟨57035, by norm_num⟩, p := 708989, hp := Block56832.hp708989, r := 150934, t := 692798, hrt := by decide, hc1 := Block56832.hc1708989, hpExp := Block56832.hpExp708989, ht := by decide },
  { original := ⟨57036, by norm_num⟩, p := 708989, hp := Block56832.hp708989, r := 160107, t := 3433, hrt := by decide, hc1 := Block56832.hc1708989, hpExp := Block56832.hpExp708989, ht := by decide },
  { original := ⟨57037, by norm_num⟩, p := 709057, hp := Block56832.hp709057, r := 177884, t := 94470, hrt := by decide, hc1 := Block56832.hc1709057, hpExp := Block56832.hpExp709057, ht := by decide },
  { original := ⟨57038, by norm_num⟩, p := 709097, hp := Block56832.hp709097, r := 15946, t := 201598, hrt := by decide, hc1 := Block56832.hc1709097, hpExp := Block56832.hpExp709097, ht := by decide },
  { original := ⟨57039, by norm_num⟩, p := 709139, hp := Block56832.hp709139, r := 706373, t := 52865, hrt := by decide, hc1 := Block56832.hc1709139, hpExp := Block56832.hpExp709139, ht := by decide },
  { original := ⟨57040, by norm_num⟩, p := 709141, hp := Block56832.hp709141, r := 478155, t := 584716, hrt := by decide, hc1 := Block56832.hc1709141, hpExp := Block56832.hpExp709141, ht := by decide },
  { original := ⟨57041, by norm_num⟩, p := 709153, hp := Block56832.hp709153, r := 205004, t := 378544, hrt := by decide, hc1 := Block56832.hc1709153, hpExp := Block56832.hpExp709153, ht := by decide },
  { original := ⟨57042, by norm_num⟩, p := 709157, hp := Block56832.hp709157, r := 262547, t := 103677, hrt := by decide, hc1 := Block56832.hc1709157, hpExp := Block56832.hpExp709157, ht := by decide },
  { original := ⟨57043, by norm_num⟩, p := 709201, hp := Block56832.hp709201, r := 461669, t := 522468, hrt := by decide, hc1 := Block56832.hc1709201, hpExp := Block56832.hpExp709201, ht := by decide },
  { original := ⟨57044, by norm_num⟩, p := 709217, hp := Block56832.hp709217, r := 91810, t := 390810, hrt := by decide, hc1 := Block56832.hc1709217, hpExp := Block56832.hpExp709217, ht := by decide },
  { original := ⟨57045, by norm_num⟩, p := 709231, hp := Block56832.hp709231, r := 467241, t := 589784, hrt := by decide, hc1 := Block56832.hc1709231, hpExp := Block56832.hpExp709231, ht := by decide },
  { original := ⟨57046, by norm_num⟩, p := 709231, hp := Block56832.hp709231, r := 526779, t := 336202, hrt := by decide, hc1 := Block56832.hc1709231, hpExp := Block56832.hpExp709231, ht := by decide },
  { original := ⟨57047, by norm_num⟩, p := 709231, hp := Block56832.hp709231, r := 568903, t := 492476, hrt := by decide, hc1 := Block56832.hc1709231, hpExp := Block56832.hpExp709231, ht := by decide },
  { original := ⟨57048, by norm_num⟩, p := 709237, hp := Block56832.hp709237, r := 347004, t := 700558, hrt := by decide, hc1 := Block56832.hc1709237, hpExp := Block56832.hpExp709237, ht := by decide },
  { original := ⟨57049, by norm_num⟩, p := 709237, hp := Block56832.hp709237, r := 643027, t := 244449, hrt := by decide, hc1 := Block56832.hc1709237, hpExp := Block56832.hpExp709237, ht := by decide },
  { original := ⟨57050, by norm_num⟩, p := 709237, hp := Block56832.hp709237, r := 666154, t := 473467, hrt := by decide, hc1 := Block56832.hc1709237, hpExp := Block56832.hpExp709237, ht := by decide },
  { original := ⟨57051, by norm_num⟩, p := 709279, hp := Block56832.hp709279, r := 147797, t := 370716, hrt := by decide, hc1 := Block56832.hc1709279, hpExp := Block56832.hpExp709279, ht := by decide },
  { original := ⟨57052, by norm_num⟩, p := 709283, hp := Block56832.hp709283, r := 9013, t := 34218, hrt := by decide, hc1 := Block56832.hc1709283, hpExp := Block56832.hpExp709283, ht := by decide },
  { original := ⟨57053, by norm_num⟩, p := 709283, hp := Block56832.hp709283, r := 183728, t := 102128, hrt := by decide, hc1 := Block56832.hc1709283, hpExp := Block56832.hpExp709283, ht := by decide },
  { original := ⟨57054, by norm_num⟩, p := 709283, hp := Block56832.hp709283, r := 335252, t := 572937, hrt := by decide, hc1 := Block56832.hc1709283, hpExp := Block56832.hpExp709283, ht := by decide },
  { original := ⟨57055, by norm_num⟩, p := 709307, hp := Block56832.hp709307, r := 154329, t := 679431, hrt := by decide, hc1 := Block56832.hc1709307, hpExp := Block56832.hpExp709307, ht := by decide },
  { original := ⟨57056, by norm_num⟩, p := 709321, hp := Block56832.hp709321, r := 124345, t := 356775, hrt := by decide, hc1 := Block56832.hc1709321, hpExp := Block56832.hpExp709321, ht := by decide },
  { original := ⟨57057, by norm_num⟩, p := 709349, hp := Block56832.hp709349, r := 707020, t := 671267, hrt := by decide, hc1 := Block56832.hc1709349, hpExp := Block56832.hpExp709349, ht := by decide },
  { original := ⟨57058, by norm_num⟩, p := 709351, hp := Block56832.hp709351, r := 490569, t := 285000, hrt := by decide, hc1 := Block56832.hc1709351, hpExp := Block56832.hpExp709351, ht := by decide },
  { original := ⟨57059, by norm_num⟩, p := 709381, hp := Block56832.hp709381, r := 345743, t := 238339, hrt := by decide, hc1 := Block56832.hc1709381, hpExp := Block56832.hpExp709381, ht := by decide },
  { original := ⟨57060, by norm_num⟩, p := 709409, hp := Block56832.hp709409, r := 104433, t := 443889, hrt := by decide, hc1 := Block56832.hc1709409, hpExp := Block56832.hpExp709409, ht := by decide },
  { original := ⟨57061, by norm_num⟩, p := 709417, hp := Block56832.hp709417, r := 158268, t := 697770, hrt := by decide, hc1 := Block56832.hc1709417, hpExp := Block56832.hpExp709417, ht := by decide },
  { original := ⟨57062, by norm_num⟩, p := 709421, hp := Block56832.hp709421, r := 33202, t := 558199, hrt := by decide, hc1 := Block56832.hc1709421, hpExp := Block56832.hpExp709421, ht := by decide },
  { original := ⟨57063, by norm_num⟩, p := 709469, hp := Block56832.hp709469, r := 369427, t := 146424, hrt := by decide, hc1 := Block56832.hc1709469, hpExp := Block56832.hpExp709469, ht := by decide },
  { original := ⟨57064, by norm_num⟩, p := 709469, hp := Block56832.hp709469, r := 573607, t := 429606, hrt := by decide, hc1 := Block56832.hc1709469, hpExp := Block56832.hpExp709469, ht := by decide },
  { original := ⟨57065, by norm_num⟩, p := 709469, hp := Block56832.hp709469, r := 624569, t := 133439, hrt := by decide, hc1 := Block56832.hc1709469, hpExp := Block56832.hpExp709469, ht := by decide },
  { original := ⟨57066, by norm_num⟩, p := 709519, hp := Block56832.hp709519, r := 587704, t := 683311, hrt := by decide, hc1 := Block56832.hc1709519, hpExp := Block56832.hpExp709519, ht := by decide },
  { original := ⟨57067, by norm_num⟩, p := 709531, hp := Block56832.hp709531, r := 222109, t := 277708, hrt := by decide, hc1 := Block56832.hc1709531, hpExp := Block56832.hpExp709531, ht := by decide },
  { original := ⟨57068, by norm_num⟩, p := 709531, hp := Block56832.hp709531, r := 643097, t := 596806, hrt := by decide, hc1 := Block56832.hc1709531, hpExp := Block56832.hpExp709531, ht := by decide },
  { original := ⟨57069, by norm_num⟩, p := 709531, hp := Block56832.hp709531, r := 677410, t := 544548, hrt := by decide, hc1 := Block56832.hc1709531, hpExp := Block56832.hpExp709531, ht := by decide },
  { original := ⟨57070, by norm_num⟩, p := 709547, hp := Block56832.hp709547, r := 309386, t := 380803, hrt := by decide, hc1 := Block56832.hc1709547, hpExp := Block56832.hpExp709547, ht := by decide },
  { original := ⟨57071, by norm_num⟩, p := 709547, hp := Block56832.hp709547, r := 541214, t := 44201, hrt := by decide, hc1 := Block56832.hc1709547, hpExp := Block56832.hpExp709547, ht := by decide },
  { original := ⟨57072, by norm_num⟩, p := 709547, hp := Block56832.hp709547, r := 708616, t := 284543, hrt := by decide, hc1 := Block56832.hc1709547, hpExp := Block56832.hpExp709547, ht := by decide },
  { original := ⟨57073, by norm_num⟩, p := 709651, hp := Block56832.hp709651, r := 41637, t := 105518, hrt := by decide, hc1 := Block56832.hc1709651, hpExp := Block56832.hpExp709651, ht := by decide },
  { original := ⟨57074, by norm_num⟩, p := 709663, hp := Block56832.hp709663, r := 387243, t := 336861, hrt := by decide, hc1 := Block56832.hc1709663, hpExp := Block56832.hpExp709663, ht := by decide },
  { original := ⟨57075, by norm_num⟩, p := 709673, hp := Block56832.hp709673, r := 4160, t := 455840, hrt := by decide, hc1 := Block56832.hc1709673, hpExp := Block56832.hpExp709673, ht := by decide },
  { original := ⟨57076, by norm_num⟩, p := 709673, hp := Block56832.hp709673, r := 22653, t := 22380, hrt := by decide, hc1 := Block56832.hc1709673, hpExp := Block56832.hpExp709673, ht := by decide },
  { original := ⟨57077, by norm_num⟩, p := 709673, hp := Block56832.hp709673, r := 54194, t := 231453, hrt := by decide, hc1 := Block56832.hc1709673, hpExp := Block56832.hpExp709673, ht := by decide },
  { original := ⟨57078, by norm_num⟩, p := 709679, hp := Block56832.hp709679, r := 242514, t := 112940, hrt := by decide, hc1 := Block56832.hc1709679, hpExp := Block56832.hpExp709679, ht := by decide },
  { original := ⟨57079, by norm_num⟩, p := 709693, hp := Block56832.hp709693, r := 549127, t := 98965, hrt := by decide, hc1 := Block56832.hc1709693, hpExp := Block56832.hpExp709693, ht := by decide },
  { original := ⟨57080, by norm_num⟩, p := 709703, hp := Block56832.hp709703, r := 707236, t := 181638, hrt := by decide, hc1 := Block56832.hc1709703, hpExp := Block56832.hpExp709703, ht := by decide },
  { original := ⟨57081, by norm_num⟩, p := 709741, hp := Block56832.hp709741, r := 171681, t := 313118, hrt := by decide, hc1 := Block56832.hc1709741, hpExp := Block56832.hpExp709741, ht := by decide },
  { original := ⟨57082, by norm_num⟩, p := 709741, hp := Block56832.hp709741, r := 445446, t := 262786, hrt := by decide, hc1 := Block56832.hc1709741, hpExp := Block56832.hpExp709741, ht := by decide },
  { original := ⟨57083, by norm_num⟩, p := 709741, hp := Block56832.hp709741, r := 572214, t := 133837, hrt := by decide, hc1 := Block56832.hc1709741, hpExp := Block56832.hpExp709741, ht := by decide },
  { original := ⟨57084, by norm_num⟩, p := 709769, hp := Block56832.hp709769, r := 706582, t := 34438, hrt := by decide, hc1 := Block56832.hc1709769, hpExp := Block56832.hpExp709769, ht := by decide },
  { original := ⟨57085, by norm_num⟩, p := 709777, hp := Block56832.hp709777, r := 204925, t := 454027, hrt := by decide, hc1 := Block56832.hc1709777, hpExp := Block56832.hpExp709777, ht := by decide },
  { original := ⟨57086, by norm_num⟩, p := 709777, hp := Block56832.hp709777, r := 282560, t := 41240, hrt := by decide, hc1 := Block56832.hc1709777, hpExp := Block56832.hpExp709777, ht := by decide },
  { original := ⟨57087, by norm_num⟩, p := 709777, hp := Block56832.hp709777, r := 409230, t := 214510, hrt := by decide, hc1 := Block56832.hc1709777, hpExp := Block56832.hpExp709777, ht := by decide },
  { original := ⟨57088, by norm_num⟩, p := 709789, hp := Block56832.hp709789, r := 654038, t := 627949, hrt := by decide, hc1 := Block56832.hc1709789, hpExp := Block56832.hpExp709789, ht := by decide },
  { original := ⟨57089, by norm_num⟩, p := 709817, hp := Block56832.hp709817, r := 592342, t := 456407, hrt := by decide, hc1 := Block56832.hc1709817, hpExp := Block56832.hpExp709817, ht := by decide },
  { original := ⟨57090, by norm_num⟩, p := 709831, hp := Block56832.hp709831, r := 18752, t := 107337, hrt := by decide, hc1 := Block56832.hc1709831, hpExp := Block56832.hpExp709831, ht := by decide },
  { original := ⟨57091, by norm_num⟩, p := 709831, hp := Block56832.hp709831, r := 496911, t := 120435, hrt := by decide, hc1 := Block56832.hc1709831, hpExp := Block56832.hpExp709831, ht := by decide },
  { original := ⟨57092, by norm_num⟩, p := 709831, hp := Block56832.hp709831, r := 544087, t := 482059, hrt := by decide, hc1 := Block56832.hc1709831, hpExp := Block56832.hpExp709831, ht := by decide },
  { original := ⟨57093, by norm_num⟩, p := 709853, hp := Block56832.hp709853, r := 204836, t := 474539, hrt := by decide, hc1 := Block56832.hc1709853, hpExp := Block56832.hpExp709853, ht := by decide },
  { original := ⟨57094, by norm_num⟩, p := 709871, hp := Block56832.hp709871, r := 432873, t := 215593, hrt := by decide, hc1 := Block56832.hc1709871, hpExp := Block56832.hpExp709871, ht := by decide },
  { original := ⟨57095, by norm_num⟩, p := 709879, hp := Block56832.hp709879, r := 286792, t := 174438, hrt := by decide, hc1 := Block56832.hc1709879, hpExp := Block56832.hpExp709879, ht := by decide },
  { original := ⟨57096, by norm_num⟩, p := 709913, hp := Block56832.hp709913, r := 304999, t := 83547, hrt := by decide, hc1 := Block56832.hc1709913, hpExp := Block56832.hpExp709913, ht := by decide },
  { original := ⟨57097, by norm_num⟩, p := 709927, hp := Block56832.hp709927, r := 200879, t := 146345, hrt := by decide, hc1 := Block56832.hc1709927, hpExp := Block56832.hpExp709927, ht := by decide },
  { original := ⟨57098, by norm_num⟩, p := 709927, hp := Block56832.hp709927, r := 547179, t := 394215, hrt := by decide, hc1 := Block56832.hc1709927, hpExp := Block56832.hpExp709927, ht := by decide },
  { original := ⟨57099, by norm_num⟩, p := 709927, hp := Block56832.hp709927, r := 555456, t := 169367, hrt := by decide, hc1 := Block56832.hc1709927, hpExp := Block56832.hpExp709927, ht := by decide },
  { original := ⟨57100, by norm_num⟩, p := 709963, hp := Block56832.hp709963, r := 228905, t := 329728, hrt := by decide, hc1 := Block56832.hc1709963, hpExp := Block56832.hpExp709963, ht := by decide },
  { original := ⟨57101, by norm_num⟩, p := 709991, hp := Block56832.hp709991, r := 175229, t := 708234, hrt := by decide, hc1 := Block56832.hc1709991, hpExp := Block56832.hpExp709991, ht := by decide },
  { original := ⟨57102, by norm_num⟩, p := 710009, hp := Block56832.hp710009, r := 58337, t := 182080, hrt := by decide, hc1 := Block56832.hc1710009, hpExp := Block56832.hpExp710009, ht := by decide },
  { original := ⟨57103, by norm_num⟩, p := 710009, hp := Block56832.hp710009, r := 188312, t := 525725, hrt := by decide, hc1 := Block56832.hc1710009, hpExp := Block56832.hpExp710009, ht := by decide },
  { original := ⟨57104, by norm_num⟩, p := 710009, hp := Block56832.hp710009, r := 257679, t := 2204, hrt := by decide, hc1 := Block56832.hc1710009, hpExp := Block56832.hpExp710009, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime56832 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert56832 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert56832_original : CertSeq 56832 cert56832 := by intro i; fin_cases i <;> rfl

theorem cert56832_rawRoot (i : Fin 256) : rawEval (cert56832 i).p (cert56832 i).r = 0 := by
  exact cert_rawRoot (cert56832 i)

@[simp] theorem prime56832_absNorm (i : Fin 256) :
    (prime56832 i).asIdeal.absNorm = (cert56832 i).p := by
  simp [prime56832]

@[simp] theorem prime56832_inertiaDeg (i : Fin 256) :
    (prime56832 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime56832]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert56832_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert56832_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56832_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime56832_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
