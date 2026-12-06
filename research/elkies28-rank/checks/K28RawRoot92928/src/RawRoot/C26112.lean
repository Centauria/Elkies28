import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block26112
theorem hp301493 : Nat.Prime 301493 := by norm_num
theorem hc1301493 : (K28Cubic.c1 : ZMod 301493) ≠ 0 := by decide
theorem hpExp301493 : ¬ 301493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301577 : Nat.Prime 301577 := by norm_num
theorem hc1301577 : (K28Cubic.c1 : ZMod 301577) ≠ 0 := by decide
theorem hpExp301577 : ¬ 301577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301579 : Nat.Prime 301579 := by norm_num
theorem hc1301579 : (K28Cubic.c1 : ZMod 301579) ≠ 0 := by decide
theorem hpExp301579 : ¬ 301579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301583 : Nat.Prime 301583 := by norm_num
theorem hc1301583 : (K28Cubic.c1 : ZMod 301583) ≠ 0 := by decide
theorem hpExp301583 : ¬ 301583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301591 : Nat.Prime 301591 := by norm_num
theorem hc1301591 : (K28Cubic.c1 : ZMod 301591) ≠ 0 := by decide
theorem hpExp301591 : ¬ 301591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301601 : Nat.Prime 301601 := by norm_num
theorem hc1301601 : (K28Cubic.c1 : ZMod 301601) ≠ 0 := by decide
theorem hpExp301601 : ¬ 301601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301627 : Nat.Prime 301627 := by norm_num
theorem hc1301627 : (K28Cubic.c1 : ZMod 301627) ≠ 0 := by decide
theorem hpExp301627 : ¬ 301627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301649 : Nat.Prime 301649 := by norm_num
theorem hc1301649 : (K28Cubic.c1 : ZMod 301649) ≠ 0 := by decide
theorem hpExp301649 : ¬ 301649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301657 : Nat.Prime 301657 := by norm_num
theorem hc1301657 : (K28Cubic.c1 : ZMod 301657) ≠ 0 := by decide
theorem hpExp301657 : ¬ 301657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301669 : Nat.Prime 301669 := by norm_num
theorem hc1301669 : (K28Cubic.c1 : ZMod 301669) ≠ 0 := by decide
theorem hpExp301669 : ¬ 301669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301681 : Nat.Prime 301681 := by norm_num
theorem hc1301681 : (K28Cubic.c1 : ZMod 301681) ≠ 0 := by decide
theorem hpExp301681 : ¬ 301681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301703 : Nat.Prime 301703 := by norm_num
theorem hc1301703 : (K28Cubic.c1 : ZMod 301703) ≠ 0 := by decide
theorem hpExp301703 : ¬ 301703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301711 : Nat.Prime 301711 := by norm_num
theorem hc1301711 : (K28Cubic.c1 : ZMod 301711) ≠ 0 := by decide
theorem hpExp301711 : ¬ 301711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301747 : Nat.Prime 301747 := by norm_num
theorem hc1301747 : (K28Cubic.c1 : ZMod 301747) ≠ 0 := by decide
theorem hpExp301747 : ¬ 301747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301751 : Nat.Prime 301751 := by norm_num
theorem hc1301751 : (K28Cubic.c1 : ZMod 301751) ≠ 0 := by decide
theorem hpExp301751 : ¬ 301751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301753 : Nat.Prime 301753 := by norm_num
theorem hc1301753 : (K28Cubic.c1 : ZMod 301753) ≠ 0 := by decide
theorem hpExp301753 : ¬ 301753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301789 : Nat.Prime 301789 := by norm_num
theorem hc1301789 : (K28Cubic.c1 : ZMod 301789) ≠ 0 := by decide
theorem hpExp301789 : ¬ 301789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301793 : Nat.Prime 301793 := by norm_num
theorem hc1301793 : (K28Cubic.c1 : ZMod 301793) ≠ 0 := by decide
theorem hpExp301793 : ¬ 301793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301813 : Nat.Prime 301813 := by norm_num
theorem hc1301813 : (K28Cubic.c1 : ZMod 301813) ≠ 0 := by decide
theorem hpExp301813 : ¬ 301813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301841 : Nat.Prime 301841 := by norm_num
theorem hc1301841 : (K28Cubic.c1 : ZMod 301841) ≠ 0 := by decide
theorem hpExp301841 : ¬ 301841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301843 : Nat.Prime 301843 := by norm_num
theorem hc1301843 : (K28Cubic.c1 : ZMod 301843) ≠ 0 := by decide
theorem hpExp301843 : ¬ 301843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301877 : Nat.Prime 301877 := by norm_num
theorem hc1301877 : (K28Cubic.c1 : ZMod 301877) ≠ 0 := by decide
theorem hpExp301877 : ¬ 301877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301907 : Nat.Prime 301907 := by norm_num
theorem hc1301907 : (K28Cubic.c1 : ZMod 301907) ≠ 0 := by decide
theorem hpExp301907 : ¬ 301907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301927 : Nat.Prime 301927 := by norm_num
theorem hc1301927 : (K28Cubic.c1 : ZMod 301927) ≠ 0 := by decide
theorem hpExp301927 : ¬ 301927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301933 : Nat.Prime 301933 := by norm_num
theorem hc1301933 : (K28Cubic.c1 : ZMod 301933) ≠ 0 := by decide
theorem hpExp301933 : ¬ 301933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301943 : Nat.Prime 301943 := by norm_num
theorem hc1301943 : (K28Cubic.c1 : ZMod 301943) ≠ 0 := by decide
theorem hpExp301943 : ¬ 301943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301949 : Nat.Prime 301949 := by norm_num
theorem hc1301949 : (K28Cubic.c1 : ZMod 301949) ≠ 0 := by decide
theorem hpExp301949 : ¬ 301949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301979 : Nat.Prime 301979 := by norm_num
theorem hc1301979 : (K28Cubic.c1 : ZMod 301979) ≠ 0 := by decide
theorem hpExp301979 : ¬ 301979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301993 : Nat.Prime 301993 := by norm_num
theorem hc1301993 : (K28Cubic.c1 : ZMod 301993) ≠ 0 := by decide
theorem hpExp301993 : ¬ 301993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301997 : Nat.Prime 301997 := by norm_num
theorem hc1301997 : (K28Cubic.c1 : ZMod 301997) ≠ 0 := by decide
theorem hpExp301997 : ¬ 301997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp301999 : Nat.Prime 301999 := by norm_num
theorem hc1301999 : (K28Cubic.c1 : ZMod 301999) ≠ 0 := by decide
theorem hpExp301999 : ¬ 301999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 301999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302009 : Nat.Prime 302009 := by norm_num
theorem hc1302009 : (K28Cubic.c1 : ZMod 302009) ≠ 0 := by decide
theorem hpExp302009 : ¬ 302009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302111 : Nat.Prime 302111 := by norm_num
theorem hc1302111 : (K28Cubic.c1 : ZMod 302111) ≠ 0 := by decide
theorem hpExp302111 : ¬ 302111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302123 : Nat.Prime 302123 := by norm_num
theorem hc1302123 : (K28Cubic.c1 : ZMod 302123) ≠ 0 := by decide
theorem hpExp302123 : ¬ 302123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302167 : Nat.Prime 302167 := by norm_num
theorem hc1302167 : (K28Cubic.c1 : ZMod 302167) ≠ 0 := by decide
theorem hpExp302167 : ¬ 302167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302171 : Nat.Prime 302171 := by norm_num
theorem hc1302171 : (K28Cubic.c1 : ZMod 302171) ≠ 0 := by decide
theorem hpExp302171 : ¬ 302171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302173 : Nat.Prime 302173 := by norm_num
theorem hc1302173 : (K28Cubic.c1 : ZMod 302173) ≠ 0 := by decide
theorem hpExp302173 : ¬ 302173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302189 : Nat.Prime 302189 := by norm_num
theorem hc1302189 : (K28Cubic.c1 : ZMod 302189) ≠ 0 := by decide
theorem hpExp302189 : ¬ 302189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302191 : Nat.Prime 302191 := by norm_num
theorem hc1302191 : (K28Cubic.c1 : ZMod 302191) ≠ 0 := by decide
theorem hpExp302191 : ¬ 302191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302221 : Nat.Prime 302221 := by norm_num
theorem hc1302221 : (K28Cubic.c1 : ZMod 302221) ≠ 0 := by decide
theorem hpExp302221 : ¬ 302221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302261 : Nat.Prime 302261 := by norm_num
theorem hc1302261 : (K28Cubic.c1 : ZMod 302261) ≠ 0 := by decide
theorem hpExp302261 : ¬ 302261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302297 : Nat.Prime 302297 := by norm_num
theorem hc1302297 : (K28Cubic.c1 : ZMod 302297) ≠ 0 := by decide
theorem hpExp302297 : ¬ 302297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302299 : Nat.Prime 302299 := by norm_num
theorem hc1302299 : (K28Cubic.c1 : ZMod 302299) ≠ 0 := by decide
theorem hpExp302299 : ¬ 302299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302317 : Nat.Prime 302317 := by norm_num
theorem hc1302317 : (K28Cubic.c1 : ZMod 302317) ≠ 0 := by decide
theorem hpExp302317 : ¬ 302317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302329 : Nat.Prime 302329 := by norm_num
theorem hc1302329 : (K28Cubic.c1 : ZMod 302329) ≠ 0 := by decide
theorem hpExp302329 : ¬ 302329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302411 : Nat.Prime 302411 := by norm_num
theorem hc1302411 : (K28Cubic.c1 : ZMod 302411) ≠ 0 := by decide
theorem hpExp302411 : ¬ 302411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302417 : Nat.Prime 302417 := by norm_num
theorem hc1302417 : (K28Cubic.c1 : ZMod 302417) ≠ 0 := by decide
theorem hpExp302417 : ¬ 302417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302443 : Nat.Prime 302443 := by norm_num
theorem hc1302443 : (K28Cubic.c1 : ZMod 302443) ≠ 0 := by decide
theorem hpExp302443 : ¬ 302443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302483 : Nat.Prime 302483 := by norm_num
theorem hc1302483 : (K28Cubic.c1 : ZMod 302483) ≠ 0 := by decide
theorem hpExp302483 : ¬ 302483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302507 : Nat.Prime 302507 := by norm_num
theorem hc1302507 : (K28Cubic.c1 : ZMod 302507) ≠ 0 := by decide
theorem hpExp302507 : ¬ 302507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302513 : Nat.Prime 302513 := by norm_num
theorem hc1302513 : (K28Cubic.c1 : ZMod 302513) ≠ 0 := by decide
theorem hpExp302513 : ¬ 302513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302567 : Nat.Prime 302567 := by norm_num
theorem hc1302567 : (K28Cubic.c1 : ZMod 302567) ≠ 0 := by decide
theorem hpExp302567 : ¬ 302567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302573 : Nat.Prime 302573 := by norm_num
theorem hc1302573 : (K28Cubic.c1 : ZMod 302573) ≠ 0 := by decide
theorem hpExp302573 : ¬ 302573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302581 : Nat.Prime 302581 := by norm_num
theorem hc1302581 : (K28Cubic.c1 : ZMod 302581) ≠ 0 := by decide
theorem hpExp302581 : ¬ 302581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302587 : Nat.Prime 302587 := by norm_num
theorem hc1302587 : (K28Cubic.c1 : ZMod 302587) ≠ 0 := by decide
theorem hpExp302587 : ¬ 302587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302593 : Nat.Prime 302593 := by norm_num
theorem hc1302593 : (K28Cubic.c1 : ZMod 302593) ≠ 0 := by decide
theorem hpExp302593 : ¬ 302593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302609 : Nat.Prime 302609 := by norm_num
theorem hc1302609 : (K28Cubic.c1 : ZMod 302609) ≠ 0 := by decide
theorem hpExp302609 : ¬ 302609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302629 : Nat.Prime 302629 := by norm_num
theorem hc1302629 : (K28Cubic.c1 : ZMod 302629) ≠ 0 := by decide
theorem hpExp302629 : ¬ 302629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302647 : Nat.Prime 302647 := by norm_num
theorem hc1302647 : (K28Cubic.c1 : ZMod 302647) ≠ 0 := by decide
theorem hpExp302647 : ¬ 302647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302663 : Nat.Prime 302663 := by norm_num
theorem hc1302663 : (K28Cubic.c1 : ZMod 302663) ≠ 0 := by decide
theorem hpExp302663 : ¬ 302663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302711 : Nat.Prime 302711 := by norm_num
theorem hc1302711 : (K28Cubic.c1 : ZMod 302711) ≠ 0 := by decide
theorem hpExp302711 : ¬ 302711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302747 : Nat.Prime 302747 := by norm_num
theorem hc1302747 : (K28Cubic.c1 : ZMod 302747) ≠ 0 := by decide
theorem hpExp302747 : ¬ 302747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302767 : Nat.Prime 302767 := by norm_num
theorem hc1302767 : (K28Cubic.c1 : ZMod 302767) ≠ 0 := by decide
theorem hpExp302767 : ¬ 302767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302779 : Nat.Prime 302779 := by norm_num
theorem hc1302779 : (K28Cubic.c1 : ZMod 302779) ≠ 0 := by decide
theorem hpExp302779 : ¬ 302779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302791 : Nat.Prime 302791 := by norm_num
theorem hc1302791 : (K28Cubic.c1 : ZMod 302791) ≠ 0 := by decide
theorem hpExp302791 : ¬ 302791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302837 : Nat.Prime 302837 := by norm_num
theorem hc1302837 : (K28Cubic.c1 : ZMod 302837) ≠ 0 := by decide
theorem hpExp302837 : ¬ 302837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302843 : Nat.Prime 302843 := by norm_num
theorem hc1302843 : (K28Cubic.c1 : ZMod 302843) ≠ 0 := by decide
theorem hpExp302843 : ¬ 302843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302851 : Nat.Prime 302851 := by norm_num
theorem hc1302851 : (K28Cubic.c1 : ZMod 302851) ≠ 0 := by decide
theorem hpExp302851 : ¬ 302851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302873 : Nat.Prime 302873 := by norm_num
theorem hc1302873 : (K28Cubic.c1 : ZMod 302873) ≠ 0 := by decide
theorem hpExp302873 : ¬ 302873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302891 : Nat.Prime 302891 := by norm_num
theorem hc1302891 : (K28Cubic.c1 : ZMod 302891) ≠ 0 := by decide
theorem hpExp302891 : ¬ 302891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302903 : Nat.Prime 302903 := by norm_num
theorem hc1302903 : (K28Cubic.c1 : ZMod 302903) ≠ 0 := by decide
theorem hpExp302903 : ¬ 302903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302921 : Nat.Prime 302921 := by norm_num
theorem hc1302921 : (K28Cubic.c1 : ZMod 302921) ≠ 0 := by decide
theorem hpExp302921 : ¬ 302921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302941 : Nat.Prime 302941 := by norm_num
theorem hc1302941 : (K28Cubic.c1 : ZMod 302941) ≠ 0 := by decide
theorem hpExp302941 : ¬ 302941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302971 : Nat.Prime 302971 := by norm_num
theorem hc1302971 : (K28Cubic.c1 : ZMod 302971) ≠ 0 := by decide
theorem hpExp302971 : ¬ 302971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302977 : Nat.Prime 302977 := by norm_num
theorem hc1302977 : (K28Cubic.c1 : ZMod 302977) ≠ 0 := by decide
theorem hpExp302977 : ¬ 302977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302983 : Nat.Prime 302983 := by norm_num
theorem hc1302983 : (K28Cubic.c1 : ZMod 302983) ≠ 0 := by decide
theorem hpExp302983 : ¬ 302983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302989 : Nat.Prime 302989 := by norm_num
theorem hc1302989 : (K28Cubic.c1 : ZMod 302989) ≠ 0 := by decide
theorem hpExp302989 : ¬ 302989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp302999 : Nat.Prime 302999 := by norm_num
theorem hc1302999 : (K28Cubic.c1 : ZMod 302999) ≠ 0 := by decide
theorem hpExp302999 : ¬ 302999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 302999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303007 : Nat.Prime 303007 := by norm_num
theorem hc1303007 : (K28Cubic.c1 : ZMod 303007) ≠ 0 := by decide
theorem hpExp303007 : ¬ 303007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303011 : Nat.Prime 303011 := by norm_num
theorem hc1303011 : (K28Cubic.c1 : ZMod 303011) ≠ 0 := by decide
theorem hpExp303011 : ¬ 303011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303029 : Nat.Prime 303029 := by norm_num
theorem hc1303029 : (K28Cubic.c1 : ZMod 303029) ≠ 0 := by decide
theorem hpExp303029 : ¬ 303029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303049 : Nat.Prime 303049 := by norm_num
theorem hc1303049 : (K28Cubic.c1 : ZMod 303049) ≠ 0 := by decide
theorem hpExp303049 : ¬ 303049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303091 : Nat.Prime 303091 := by norm_num
theorem hc1303091 : (K28Cubic.c1 : ZMod 303091) ≠ 0 := by decide
theorem hpExp303091 : ¬ 303091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303139 : Nat.Prime 303139 := by norm_num
theorem hc1303139 : (K28Cubic.c1 : ZMod 303139) ≠ 0 := by decide
theorem hpExp303139 : ¬ 303139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303143 : Nat.Prime 303143 := by norm_num
theorem hc1303143 : (K28Cubic.c1 : ZMod 303143) ≠ 0 := by decide
theorem hpExp303143 : ¬ 303143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303157 : Nat.Prime 303157 := by norm_num
theorem hc1303157 : (K28Cubic.c1 : ZMod 303157) ≠ 0 := by decide
theorem hpExp303157 : ¬ 303157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303187 : Nat.Prime 303187 := by norm_num
theorem hc1303187 : (K28Cubic.c1 : ZMod 303187) ≠ 0 := by decide
theorem hpExp303187 : ¬ 303187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303257 : Nat.Prime 303257 := by norm_num
theorem hc1303257 : (K28Cubic.c1 : ZMod 303257) ≠ 0 := by decide
theorem hpExp303257 : ¬ 303257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303271 : Nat.Prime 303271 := by norm_num
theorem hc1303271 : (K28Cubic.c1 : ZMod 303271) ≠ 0 := by decide
theorem hpExp303271 : ¬ 303271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303293 : Nat.Prime 303293 := by norm_num
theorem hc1303293 : (K28Cubic.c1 : ZMod 303293) ≠ 0 := by decide
theorem hpExp303293 : ¬ 303293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303299 : Nat.Prime 303299 := by norm_num
theorem hc1303299 : (K28Cubic.c1 : ZMod 303299) ≠ 0 := by decide
theorem hpExp303299 : ¬ 303299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303341 : Nat.Prime 303341 := by norm_num
theorem hc1303341 : (K28Cubic.c1 : ZMod 303341) ≠ 0 := by decide
theorem hpExp303341 : ¬ 303341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303361 : Nat.Prime 303361 := by norm_num
theorem hc1303361 : (K28Cubic.c1 : ZMod 303361) ≠ 0 := by decide
theorem hpExp303361 : ¬ 303361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303371 : Nat.Prime 303371 := by norm_num
theorem hc1303371 : (K28Cubic.c1 : ZMod 303371) ≠ 0 := by decide
theorem hpExp303371 : ¬ 303371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303377 : Nat.Prime 303377 := by norm_num
theorem hc1303377 : (K28Cubic.c1 : ZMod 303377) ≠ 0 := by decide
theorem hpExp303377 : ¬ 303377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303379 : Nat.Prime 303379 := by norm_num
theorem hc1303379 : (K28Cubic.c1 : ZMod 303379) ≠ 0 := by decide
theorem hpExp303379 : ¬ 303379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303389 : Nat.Prime 303389 := by norm_num
theorem hc1303389 : (K28Cubic.c1 : ZMod 303389) ≠ 0 := by decide
theorem hpExp303389 : ¬ 303389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303409 : Nat.Prime 303409 := by norm_num
theorem hc1303409 : (K28Cubic.c1 : ZMod 303409) ≠ 0 := by decide
theorem hpExp303409 : ¬ 303409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303421 : Nat.Prime 303421 := by norm_num
theorem hc1303421 : (K28Cubic.c1 : ZMod 303421) ≠ 0 := by decide
theorem hpExp303421 : ¬ 303421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303431 : Nat.Prime 303431 := by norm_num
theorem hc1303431 : (K28Cubic.c1 : ZMod 303431) ≠ 0 := by decide
theorem hpExp303431 : ¬ 303431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303463 : Nat.Prime 303463 := by norm_num
theorem hc1303463 : (K28Cubic.c1 : ZMod 303463) ≠ 0 := by decide
theorem hpExp303463 : ¬ 303463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303469 : Nat.Prime 303469 := by norm_num
theorem hc1303469 : (K28Cubic.c1 : ZMod 303469) ≠ 0 := by decide
theorem hpExp303469 : ¬ 303469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303473 : Nat.Prime 303473 := by norm_num
theorem hc1303473 : (K28Cubic.c1 : ZMod 303473) ≠ 0 := by decide
theorem hpExp303473 : ¬ 303473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303493 : Nat.Prime 303493 := by norm_num
theorem hc1303493 : (K28Cubic.c1 : ZMod 303493) ≠ 0 := by decide
theorem hpExp303493 : ¬ 303493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303497 : Nat.Prime 303497 := by norm_num
theorem hc1303497 : (K28Cubic.c1 : ZMod 303497) ≠ 0 := by decide
theorem hpExp303497 : ¬ 303497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303529 : Nat.Prime 303529 := by norm_num
theorem hc1303529 : (K28Cubic.c1 : ZMod 303529) ≠ 0 := by decide
theorem hpExp303529 : ¬ 303529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303539 : Nat.Prime 303539 := by norm_num
theorem hc1303539 : (K28Cubic.c1 : ZMod 303539) ≠ 0 := by decide
theorem hpExp303539 : ¬ 303539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303547 : Nat.Prime 303547 := by norm_num
theorem hc1303547 : (K28Cubic.c1 : ZMod 303547) ≠ 0 := by decide
theorem hpExp303547 : ¬ 303547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303551 : Nat.Prime 303551 := by norm_num
theorem hc1303551 : (K28Cubic.c1 : ZMod 303551) ≠ 0 := by decide
theorem hpExp303551 : ¬ 303551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303553 : Nat.Prime 303553 := by norm_num
theorem hc1303553 : (K28Cubic.c1 : ZMod 303553) ≠ 0 := by decide
theorem hpExp303553 : ¬ 303553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303571 : Nat.Prime 303571 := by norm_num
theorem hc1303571 : (K28Cubic.c1 : ZMod 303571) ≠ 0 := by decide
theorem hpExp303571 : ¬ 303571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303587 : Nat.Prime 303587 := by norm_num
theorem hc1303587 : (K28Cubic.c1 : ZMod 303587) ≠ 0 := by decide
theorem hpExp303587 : ¬ 303587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303593 : Nat.Prime 303593 := by norm_num
theorem hc1303593 : (K28Cubic.c1 : ZMod 303593) ≠ 0 := by decide
theorem hpExp303593 : ¬ 303593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303613 : Nat.Prime 303613 := by norm_num
theorem hc1303613 : (K28Cubic.c1 : ZMod 303613) ≠ 0 := by decide
theorem hpExp303613 : ¬ 303613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303647 : Nat.Prime 303647 := by norm_num
theorem hc1303647 : (K28Cubic.c1 : ZMod 303647) ≠ 0 := by decide
theorem hpExp303647 : ¬ 303647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303649 : Nat.Prime 303649 := by norm_num
theorem hc1303649 : (K28Cubic.c1 : ZMod 303649) ≠ 0 := by decide
theorem hpExp303649 : ¬ 303649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303679 : Nat.Prime 303679 := by norm_num
theorem hc1303679 : (K28Cubic.c1 : ZMod 303679) ≠ 0 := by decide
theorem hpExp303679 : ¬ 303679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303691 : Nat.Prime 303691 := by norm_num
theorem hc1303691 : (K28Cubic.c1 : ZMod 303691) ≠ 0 := by decide
theorem hpExp303691 : ¬ 303691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303703 : Nat.Prime 303703 := by norm_num
theorem hc1303703 : (K28Cubic.c1 : ZMod 303703) ≠ 0 := by decide
theorem hpExp303703 : ¬ 303703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303727 : Nat.Prime 303727 := by norm_num
theorem hc1303727 : (K28Cubic.c1 : ZMod 303727) ≠ 0 := by decide
theorem hpExp303727 : ¬ 303727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303731 : Nat.Prime 303731 := by norm_num
theorem hc1303731 : (K28Cubic.c1 : ZMod 303731) ≠ 0 := by decide
theorem hpExp303731 : ¬ 303731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303781 : Nat.Prime 303781 := by norm_num
theorem hc1303781 : (K28Cubic.c1 : ZMod 303781) ≠ 0 := by decide
theorem hpExp303781 : ¬ 303781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303839 : Nat.Prime 303839 := by norm_num
theorem hc1303839 : (K28Cubic.c1 : ZMod 303839) ≠ 0 := by decide
theorem hpExp303839 : ¬ 303839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303859 : Nat.Prime 303859 := by norm_num
theorem hc1303859 : (K28Cubic.c1 : ZMod 303859) ≠ 0 := by decide
theorem hpExp303859 : ¬ 303859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303889 : Nat.Prime 303889 := by norm_num
theorem hc1303889 : (K28Cubic.c1 : ZMod 303889) ≠ 0 := by decide
theorem hpExp303889 : ¬ 303889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303917 : Nat.Prime 303917 := by norm_num
theorem hc1303917 : (K28Cubic.c1 : ZMod 303917) ≠ 0 := by decide
theorem hpExp303917 : ¬ 303917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303931 : Nat.Prime 303931 := by norm_num
theorem hc1303931 : (K28Cubic.c1 : ZMod 303931) ≠ 0 := by decide
theorem hpExp303931 : ¬ 303931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303959 : Nat.Prime 303959 := by norm_num
theorem hc1303959 : (K28Cubic.c1 : ZMod 303959) ≠ 0 := by decide
theorem hpExp303959 : ¬ 303959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303983 : Nat.Prime 303983 := by norm_num
theorem hc1303983 : (K28Cubic.c1 : ZMod 303983) ≠ 0 := by decide
theorem hpExp303983 : ¬ 303983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp303997 : Nat.Prime 303997 := by norm_num
theorem hc1303997 : (K28Cubic.c1 : ZMod 303997) ≠ 0 := by decide
theorem hpExp303997 : ¬ 303997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 303997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304009 : Nat.Prime 304009 := by norm_num
theorem hc1304009 : (K28Cubic.c1 : ZMod 304009) ≠ 0 := by decide
theorem hpExp304009 : ¬ 304009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304013 : Nat.Prime 304013 := by norm_num
theorem hc1304013 : (K28Cubic.c1 : ZMod 304013) ≠ 0 := by decide
theorem hpExp304013 : ¬ 304013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304021 : Nat.Prime 304021 := by norm_num
theorem hc1304021 : (K28Cubic.c1 : ZMod 304021) ≠ 0 := by decide
theorem hpExp304021 : ¬ 304021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304033 : Nat.Prime 304033 := by norm_num
theorem hc1304033 : (K28Cubic.c1 : ZMod 304033) ≠ 0 := by decide
theorem hpExp304033 : ¬ 304033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304039 : Nat.Prime 304039 := by norm_num
theorem hc1304039 : (K28Cubic.c1 : ZMod 304039) ≠ 0 := by decide
theorem hpExp304039 : ¬ 304039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304049 : Nat.Prime 304049 := by norm_num
theorem hc1304049 : (K28Cubic.c1 : ZMod 304049) ≠ 0 := by decide
theorem hpExp304049 : ¬ 304049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304067 : Nat.Prime 304067 := by norm_num
theorem hc1304067 : (K28Cubic.c1 : ZMod 304067) ≠ 0 := by decide
theorem hpExp304067 : ¬ 304067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304081 : Nat.Prime 304081 := by norm_num
theorem hc1304081 : (K28Cubic.c1 : ZMod 304081) ≠ 0 := by decide
theorem hpExp304081 : ¬ 304081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304091 : Nat.Prime 304091 := by norm_num
theorem hc1304091 : (K28Cubic.c1 : ZMod 304091) ≠ 0 := by decide
theorem hpExp304091 : ¬ 304091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304099 : Nat.Prime 304099 := by norm_num
theorem hc1304099 : (K28Cubic.c1 : ZMod 304099) ≠ 0 := by decide
theorem hpExp304099 : ¬ 304099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304127 : Nat.Prime 304127 := by norm_num
theorem hc1304127 : (K28Cubic.c1 : ZMod 304127) ≠ 0 := by decide
theorem hpExp304127 : ¬ 304127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304151 : Nat.Prime 304151 := by norm_num
theorem hc1304151 : (K28Cubic.c1 : ZMod 304151) ≠ 0 := by decide
theorem hpExp304151 : ¬ 304151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304153 : Nat.Prime 304153 := by norm_num
theorem hc1304153 : (K28Cubic.c1 : ZMod 304153) ≠ 0 := by decide
theorem hpExp304153 : ¬ 304153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304163 : Nat.Prime 304163 := by norm_num
theorem hc1304163 : (K28Cubic.c1 : ZMod 304163) ≠ 0 := by decide
theorem hpExp304163 : ¬ 304163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304169 : Nat.Prime 304169 := by norm_num
theorem hc1304169 : (K28Cubic.c1 : ZMod 304169) ≠ 0 := by decide
theorem hpExp304169 : ¬ 304169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304193 : Nat.Prime 304193 := by norm_num
theorem hc1304193 : (K28Cubic.c1 : ZMod 304193) ≠ 0 := by decide
theorem hpExp304193 : ¬ 304193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304211 : Nat.Prime 304211 := by norm_num
theorem hc1304211 : (K28Cubic.c1 : ZMod 304211) ≠ 0 := by decide
theorem hpExp304211 : ¬ 304211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304217 : Nat.Prime 304217 := by norm_num
theorem hc1304217 : (K28Cubic.c1 : ZMod 304217) ≠ 0 := by decide
theorem hpExp304217 : ¬ 304217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304223 : Nat.Prime 304223 := by norm_num
theorem hc1304223 : (K28Cubic.c1 : ZMod 304223) ≠ 0 := by decide
theorem hpExp304223 : ¬ 304223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304253 : Nat.Prime 304253 := by norm_num
theorem hc1304253 : (K28Cubic.c1 : ZMod 304253) ≠ 0 := by decide
theorem hpExp304253 : ¬ 304253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304301 : Nat.Prime 304301 := by norm_num
theorem hc1304301 : (K28Cubic.c1 : ZMod 304301) ≠ 0 := by decide
theorem hpExp304301 : ¬ 304301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304331 : Nat.Prime 304331 := by norm_num
theorem hc1304331 : (K28Cubic.c1 : ZMod 304331) ≠ 0 := by decide
theorem hpExp304331 : ¬ 304331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304349 : Nat.Prime 304349 := by norm_num
theorem hc1304349 : (K28Cubic.c1 : ZMod 304349) ≠ 0 := by decide
theorem hpExp304349 : ¬ 304349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304357 : Nat.Prime 304357 := by norm_num
theorem hc1304357 : (K28Cubic.c1 : ZMod 304357) ≠ 0 := by decide
theorem hpExp304357 : ¬ 304357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304391 : Nat.Prime 304391 := by norm_num
theorem hc1304391 : (K28Cubic.c1 : ZMod 304391) ≠ 0 := by decide
theorem hpExp304391 : ¬ 304391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304393 : Nat.Prime 304393 := by norm_num
theorem hc1304393 : (K28Cubic.c1 : ZMod 304393) ≠ 0 := by decide
theorem hpExp304393 : ¬ 304393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304411 : Nat.Prime 304411 := by norm_num
theorem hc1304411 : (K28Cubic.c1 : ZMod 304411) ≠ 0 := by decide
theorem hpExp304411 : ¬ 304411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304417 : Nat.Prime 304417 := by norm_num
theorem hc1304417 : (K28Cubic.c1 : ZMod 304417) ≠ 0 := by decide
theorem hpExp304417 : ¬ 304417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304429 : Nat.Prime 304429 := by norm_num
theorem hc1304429 : (K28Cubic.c1 : ZMod 304429) ≠ 0 := by decide
theorem hpExp304429 : ¬ 304429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304433 : Nat.Prime 304433 := by norm_num
theorem hc1304433 : (K28Cubic.c1 : ZMod 304433) ≠ 0 := by decide
theorem hpExp304433 : ¬ 304433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304501 : Nat.Prime 304501 := by norm_num
theorem hc1304501 : (K28Cubic.c1 : ZMod 304501) ≠ 0 := by decide
theorem hpExp304501 : ¬ 304501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304517 : Nat.Prime 304517 := by norm_num
theorem hc1304517 : (K28Cubic.c1 : ZMod 304517) ≠ 0 := by decide
theorem hpExp304517 : ¬ 304517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304523 : Nat.Prime 304523 := by norm_num
theorem hc1304523 : (K28Cubic.c1 : ZMod 304523) ≠ 0 := by decide
theorem hpExp304523 : ¬ 304523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304541 : Nat.Prime 304541 := by norm_num
theorem hc1304541 : (K28Cubic.c1 : ZMod 304541) ≠ 0 := by decide
theorem hpExp304541 : ¬ 304541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304553 : Nat.Prime 304553 := by norm_num
theorem hc1304553 : (K28Cubic.c1 : ZMod 304553) ≠ 0 := by decide
theorem hpExp304553 : ¬ 304553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304559 : Nat.Prime 304559 := by norm_num
theorem hc1304559 : (K28Cubic.c1 : ZMod 304559) ≠ 0 := by decide
theorem hpExp304559 : ¬ 304559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304561 : Nat.Prime 304561 := by norm_num
theorem hc1304561 : (K28Cubic.c1 : ZMod 304561) ≠ 0 := by decide
theorem hpExp304561 : ¬ 304561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304631 : Nat.Prime 304631 := by norm_num
theorem hc1304631 : (K28Cubic.c1 : ZMod 304631) ≠ 0 := by decide
theorem hpExp304631 : ¬ 304631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304651 : Nat.Prime 304651 := by norm_num
theorem hc1304651 : (K28Cubic.c1 : ZMod 304651) ≠ 0 := by decide
theorem hpExp304651 : ¬ 304651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304663 : Nat.Prime 304663 := by norm_num
theorem hc1304663 : (K28Cubic.c1 : ZMod 304663) ≠ 0 := by decide
theorem hpExp304663 : ¬ 304663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304709 : Nat.Prime 304709 := by norm_num
theorem hc1304709 : (K28Cubic.c1 : ZMod 304709) ≠ 0 := by decide
theorem hpExp304709 : ¬ 304709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304729 : Nat.Prime 304729 := by norm_num
theorem hc1304729 : (K28Cubic.c1 : ZMod 304729) ≠ 0 := by decide
theorem hpExp304729 : ¬ 304729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304739 : Nat.Prime 304739 := by norm_num
theorem hc1304739 : (K28Cubic.c1 : ZMod 304739) ≠ 0 := by decide
theorem hpExp304739 : ¬ 304739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304751 : Nat.Prime 304751 := by norm_num
theorem hc1304751 : (K28Cubic.c1 : ZMod 304751) ≠ 0 := by decide
theorem hpExp304751 : ¬ 304751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304757 : Nat.Prime 304757 := by norm_num
theorem hc1304757 : (K28Cubic.c1 : ZMod 304757) ≠ 0 := by decide
theorem hpExp304757 : ¬ 304757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304763 : Nat.Prime 304763 := by norm_num
theorem hc1304763 : (K28Cubic.c1 : ZMod 304763) ≠ 0 := by decide
theorem hpExp304763 : ¬ 304763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304771 : Nat.Prime 304771 := by norm_num
theorem hc1304771 : (K28Cubic.c1 : ZMod 304771) ≠ 0 := by decide
theorem hpExp304771 : ¬ 304771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304781 : Nat.Prime 304781 := by norm_num
theorem hc1304781 : (K28Cubic.c1 : ZMod 304781) ≠ 0 := by decide
theorem hpExp304781 : ¬ 304781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block26112

/-- Raw-root certificates 26112 through 26367; original columns are stored explicitly. -/
def cert26112 : Fin 256 → RootCert := ![
  { original := ⟨26129, by norm_num⟩, p := 301493, hp := Block26112.hp301493, r := 55710, t := 44990, hrt := by decide, hc1 := Block26112.hc1301493, hpExp := Block26112.hpExp301493, ht := by decide },
  { original := ⟨26130, by norm_num⟩, p := 301577, hp := Block26112.hp301577, r := 266016, t := 100366, hrt := by decide, hc1 := Block26112.hc1301577, hpExp := Block26112.hpExp301577, ht := by decide },
  { original := ⟨26131, by norm_num⟩, p := 301577, hp := Block26112.hp301577, r := 283635, t := 133808, hrt := by decide, hc1 := Block26112.hc1301577, hpExp := Block26112.hpExp301577, ht := by decide },
  { original := ⟨26132, by norm_num⟩, p := 301577, hp := Block26112.hp301577, r := 286227, t := 67403, hrt := by decide, hc1 := Block26112.hc1301577, hpExp := Block26112.hpExp301577, ht := by decide },
  { original := ⟨26133, by norm_num⟩, p := 301579, hp := Block26112.hp301579, r := 230552, t := 155928, hrt := by decide, hc1 := Block26112.hc1301579, hpExp := Block26112.hpExp301579, ht := by decide },
  { original := ⟨26134, by norm_num⟩, p := 301583, hp := Block26112.hp301583, r := 20418, t := 179078, hrt := by decide, hc1 := Block26112.hc1301583, hpExp := Block26112.hpExp301583, ht := by decide },
  { original := ⟨26135, by norm_num⟩, p := 301591, hp := Block26112.hp301591, r := 164510, t := 285917, hrt := by decide, hc1 := Block26112.hc1301591, hpExp := Block26112.hpExp301591, ht := by decide },
  { original := ⟨26136, by norm_num⟩, p := 301601, hp := Block26112.hp301601, r := 183773, t := 300843, hrt := by decide, hc1 := Block26112.hc1301601, hpExp := Block26112.hpExp301601, ht := by decide },
  { original := ⟨26137, by norm_num⟩, p := 301627, hp := Block26112.hp301627, r := 286139, t := 122627, hrt := by decide, hc1 := Block26112.hc1301627, hpExp := Block26112.hpExp301627, ht := by decide },
  { original := ⟨26138, by norm_num⟩, p := 301649, hp := Block26112.hp301649, r := 11690, t := 48686, hrt := by decide, hc1 := Block26112.hc1301649, hpExp := Block26112.hpExp301649, ht := by decide },
  { original := ⟨26139, by norm_num⟩, p := 301657, hp := Block26112.hp301657, r := 186076, t := 193988, hrt := by decide, hc1 := Block26112.hc1301657, hpExp := Block26112.hpExp301657, ht := by decide },
  { original := ⟨26140, by norm_num⟩, p := 301669, hp := Block26112.hp301669, r := 196272, t := 54823, hrt := by decide, hc1 := Block26112.hc1301669, hpExp := Block26112.hpExp301669, ht := by decide },
  { original := ⟨26141, by norm_num⟩, p := 301681, hp := Block26112.hp301681, r := 272498, t := 201948, hrt := by decide, hc1 := Block26112.hc1301681, hpExp := Block26112.hpExp301681, ht := by decide },
  { original := ⟨26142, by norm_num⟩, p := 301703, hp := Block26112.hp301703, r := 259447, t := 161858, hrt := by decide, hc1 := Block26112.hc1301703, hpExp := Block26112.hpExp301703, ht := by decide },
  { original := ⟨26143, by norm_num⟩, p := 301711, hp := Block26112.hp301711, r := 109171, t := 127804, hrt := by decide, hc1 := Block26112.hc1301711, hpExp := Block26112.hpExp301711, ht := by decide },
  { original := ⟨26144, by norm_num⟩, p := 301747, hp := Block26112.hp301747, r := 219512, t := 146444, hrt := by decide, hc1 := Block26112.hc1301747, hpExp := Block26112.hpExp301747, ht := by decide },
  { original := ⟨26145, by norm_num⟩, p := 301751, hp := Block26112.hp301751, r := 128328, t := 9893, hrt := by decide, hc1 := Block26112.hc1301751, hpExp := Block26112.hpExp301751, ht := by decide },
  { original := ⟨26146, by norm_num⟩, p := 301753, hp := Block26112.hp301753, r := 171800, t := 126903, hrt := by decide, hc1 := Block26112.hc1301753, hpExp := Block26112.hpExp301753, ht := by decide },
  { original := ⟨26147, by norm_num⟩, p := 301753, hp := Block26112.hp301753, r := 195053, t := 32003, hrt := by decide, hc1 := Block26112.hc1301753, hpExp := Block26112.hpExp301753, ht := by decide },
  { original := ⟨26148, by norm_num⟩, p := 301753, hp := Block26112.hp301753, r := 274235, t := 142847, hrt := by decide, hc1 := Block26112.hc1301753, hpExp := Block26112.hpExp301753, ht := by decide },
  { original := ⟨26149, by norm_num⟩, p := 301789, hp := Block26112.hp301789, r := 158154, t := 12930, hrt := by decide, hc1 := Block26112.hc1301789, hpExp := Block26112.hpExp301789, ht := by decide },
  { original := ⟨26150, by norm_num⟩, p := 301793, hp := Block26112.hp301793, r := 238102, t := 68739, hrt := by decide, hc1 := Block26112.hc1301793, hpExp := Block26112.hpExp301793, ht := by decide },
  { original := ⟨26151, by norm_num⟩, p := 301813, hp := Block26112.hp301813, r := 3439, t := 295006, hrt := by decide, hc1 := Block26112.hc1301813, hpExp := Block26112.hpExp301813, ht := by decide },
  { original := ⟨26152, by norm_num⟩, p := 301813, hp := Block26112.hp301813, r := 121130, t := 167395, hrt := by decide, hc1 := Block26112.hc1301813, hpExp := Block26112.hpExp301813, ht := by decide },
  { original := ⟨26153, by norm_num⟩, p := 301813, hp := Block26112.hp301813, r := 286992, t := 141225, hrt := by decide, hc1 := Block26112.hc1301813, hpExp := Block26112.hpExp301813, ht := by decide },
  { original := ⟨26154, by norm_num⟩, p := 301841, hp := Block26112.hp301841, r := 278977, t := 283922, hrt := by decide, hc1 := Block26112.hc1301841, hpExp := Block26112.hpExp301841, ht := by decide },
  { original := ⟨26155, by norm_num⟩, p := 301843, hp := Block26112.hp301843, r := 62946, t := 209341, hrt := by decide, hc1 := Block26112.hc1301843, hpExp := Block26112.hpExp301843, ht := by decide },
  { original := ⟨26156, by norm_num⟩, p := 301843, hp := Block26112.hp301843, r := 212504, t := 4267, hrt := by decide, hc1 := Block26112.hc1301843, hpExp := Block26112.hpExp301843, ht := by decide },
  { original := ⟨26157, by norm_num⟩, p := 301843, hp := Block26112.hp301843, r := 258605, t := 88235, hrt := by decide, hc1 := Block26112.hc1301843, hpExp := Block26112.hpExp301843, ht := by decide },
  { original := ⟨26158, by norm_num⟩, p := 301877, hp := Block26112.hp301877, r := 172571, t := 39457, hrt := by decide, hc1 := Block26112.hc1301877, hpExp := Block26112.hpExp301877, ht := by decide },
  { original := ⟨26159, by norm_num⟩, p := 301877, hp := Block26112.hp301877, r := 220816, t := 142958, hrt := by decide, hc1 := Block26112.hc1301877, hpExp := Block26112.hpExp301877, ht := by decide },
  { original := ⟨26160, by norm_num⟩, p := 301877, hp := Block26112.hp301877, r := 251012, t := 119462, hrt := by decide, hc1 := Block26112.hc1301877, hpExp := Block26112.hpExp301877, ht := by decide },
  { original := ⟨26161, by norm_num⟩, p := 301907, hp := Block26112.hp301907, r := 68392, t := 249324, hrt := by decide, hc1 := Block26112.hc1301907, hpExp := Block26112.hpExp301907, ht := by decide },
  { original := ⟨26162, by norm_num⟩, p := 301907, hp := Block26112.hp301907, r := 198018, t := 91169, hrt := by decide, hc1 := Block26112.hc1301907, hpExp := Block26112.hpExp301907, ht := by decide },
  { original := ⟨26163, by norm_num⟩, p := 301907, hp := Block26112.hp301907, r := 218236, t := 263321, hrt := by decide, hc1 := Block26112.hc1301907, hpExp := Block26112.hpExp301907, ht := by decide },
  { original := ⟨26164, by norm_num⟩, p := 301927, hp := Block26112.hp301927, r := 81358, t := 126521, hrt := by decide, hc1 := Block26112.hc1301927, hpExp := Block26112.hpExp301927, ht := by decide },
  { original := ⟨26165, by norm_num⟩, p := 301933, hp := Block26112.hp301933, r := 190072, t := 23089, hrt := by decide, hc1 := Block26112.hc1301933, hpExp := Block26112.hpExp301933, ht := by decide },
  { original := ⟨26166, by norm_num⟩, p := 301943, hp := Block26112.hp301943, r := 154340, t := 46311, hrt := by decide, hc1 := Block26112.hc1301943, hpExp := Block26112.hpExp301943, ht := by decide },
  { original := ⟨26167, by norm_num⟩, p := 301949, hp := Block26112.hp301949, r := 96986, t := 140743, hrt := by decide, hc1 := Block26112.hc1301949, hpExp := Block26112.hpExp301949, ht := by decide },
  { original := ⟨26168, by norm_num⟩, p := 301949, hp := Block26112.hp301949, r := 271342, t := 264612, hrt := by decide, hc1 := Block26112.hc1301949, hpExp := Block26112.hpExp301949, ht := by decide },
  { original := ⟨26169, by norm_num⟩, p := 301949, hp := Block26112.hp301949, r := 277776, t := 198543, hrt := by decide, hc1 := Block26112.hc1301949, hpExp := Block26112.hpExp301949, ht := by decide },
  { original := ⟨26170, by norm_num⟩, p := 301979, hp := Block26112.hp301979, r := 122524, t := 247586, hrt := by decide, hc1 := Block26112.hc1301979, hpExp := Block26112.hpExp301979, ht := by decide },
  { original := ⟨26171, by norm_num⟩, p := 301993, hp := Block26112.hp301993, r := 88958, t := 217623, hrt := by decide, hc1 := Block26112.hc1301993, hpExp := Block26112.hpExp301993, ht := by decide },
  { original := ⟨26172, by norm_num⟩, p := 301993, hp := Block26112.hp301993, r := 189399, t := 10807, hrt := by decide, hc1 := Block26112.hc1301993, hpExp := Block26112.hpExp301993, ht := by decide },
  { original := ⟨26173, by norm_num⟩, p := 301993, hp := Block26112.hp301993, r := 202850, t := 73563, hrt := by decide, hc1 := Block26112.hc1301993, hpExp := Block26112.hpExp301993, ht := by decide },
  { original := ⟨26174, by norm_num⟩, p := 301997, hp := Block26112.hp301997, r := 157501, t := 296692, hrt := by decide, hc1 := Block26112.hc1301997, hpExp := Block26112.hpExp301997, ht := by decide },
  { original := ⟨26175, by norm_num⟩, p := 301999, hp := Block26112.hp301999, r := 144823, t := 181736, hrt := by decide, hc1 := Block26112.hc1301999, hpExp := Block26112.hpExp301999, ht := by decide },
  { original := ⟨26176, by norm_num⟩, p := 302009, hp := Block26112.hp302009, r := 219003, t := 243350, hrt := by decide, hc1 := Block26112.hc1302009, hpExp := Block26112.hpExp302009, ht := by decide },
  { original := ⟨26177, by norm_num⟩, p := 302111, hp := Block26112.hp302111, r := 201226, t := 63752, hrt := by decide, hc1 := Block26112.hc1302111, hpExp := Block26112.hpExp302111, ht := by decide },
  { original := ⟨26178, by norm_num⟩, p := 302123, hp := Block26112.hp302123, r := 263953, t := 140762, hrt := by decide, hc1 := Block26112.hc1302123, hpExp := Block26112.hpExp302123, ht := by decide },
  { original := ⟨26179, by norm_num⟩, p := 302167, hp := Block26112.hp302167, r := 40364, t := 300544, hrt := by decide, hc1 := Block26112.hc1302167, hpExp := Block26112.hpExp302167, ht := by decide },
  { original := ⟨26180, by norm_num⟩, p := 302171, hp := Block26112.hp302171, r := 112282, t := 55756, hrt := by decide, hc1 := Block26112.hc1302171, hpExp := Block26112.hpExp302171, ht := by decide },
  { original := ⟨26181, by norm_num⟩, p := 302173, hp := Block26112.hp302173, r := 127540, t := 221726, hrt := by decide, hc1 := Block26112.hc1302173, hpExp := Block26112.hpExp302173, ht := by decide },
  { original := ⟨26182, by norm_num⟩, p := 302189, hp := Block26112.hp302189, r := 180117, t := 64586, hrt := by decide, hc1 := Block26112.hc1302189, hpExp := Block26112.hpExp302189, ht := by decide },
  { original := ⟨26183, by norm_num⟩, p := 302191, hp := Block26112.hp302191, r := 181960, t := 17273, hrt := by decide, hc1 := Block26112.hc1302191, hpExp := Block26112.hpExp302191, ht := by decide },
  { original := ⟨26184, by norm_num⟩, p := 302221, hp := Block26112.hp302221, r := 95281, t := 170236, hrt := by decide, hc1 := Block26112.hc1302221, hpExp := Block26112.hpExp302221, ht := by decide },
  { original := ⟨26185, by norm_num⟩, p := 302261, hp := Block26112.hp302261, r := 150063, t := 220188, hrt := by decide, hc1 := Block26112.hc1302261, hpExp := Block26112.hpExp302261, ht := by decide },
  { original := ⟨26186, by norm_num⟩, p := 302261, hp := Block26112.hp302261, r := 251839, t := 144077, hrt := by decide, hc1 := Block26112.hc1302261, hpExp := Block26112.hpExp302261, ht := by decide },
  { original := ⟨26187, by norm_num⟩, p := 302261, hp := Block26112.hp302261, r := 297222, t := 240257, hrt := by decide, hc1 := Block26112.hc1302261, hpExp := Block26112.hpExp302261, ht := by decide },
  { original := ⟨26188, by norm_num⟩, p := 302297, hp := Block26112.hp302297, r := 41850, t := 153773, hrt := by decide, hc1 := Block26112.hc1302297, hpExp := Block26112.hpExp302297, ht := by decide },
  { original := ⟨26189, by norm_num⟩, p := 302297, hp := Block26112.hp302297, r := 112629, t := 54489, hrt := by decide, hc1 := Block26112.hc1302297, hpExp := Block26112.hpExp302297, ht := by decide },
  { original := ⟨26190, by norm_num⟩, p := 302297, hp := Block26112.hp302297, r := 215429, t := 94035, hrt := by decide, hc1 := Block26112.hc1302297, hpExp := Block26112.hpExp302297, ht := by decide },
  { original := ⟨26191, by norm_num⟩, p := 302299, hp := Block26112.hp302299, r := 39679, t := 105720, hrt := by decide, hc1 := Block26112.hc1302299, hpExp := Block26112.hpExp302299, ht := by decide },
  { original := ⟨26192, by norm_num⟩, p := 302317, hp := Block26112.hp302317, r := 287794, t := 269936, hrt := by decide, hc1 := Block26112.hc1302317, hpExp := Block26112.hpExp302317, ht := by decide },
  { original := ⟨26193, by norm_num⟩, p := 302329, hp := Block26112.hp302329, r := 249746, t := 118813, hrt := by decide, hc1 := Block26112.hc1302329, hpExp := Block26112.hpExp302329, ht := by decide },
  { original := ⟨26194, by norm_num⟩, p := 302411, hp := Block26112.hp302411, r := 6701, t := 14869, hrt := by decide, hc1 := Block26112.hc1302411, hpExp := Block26112.hpExp302411, ht := by decide },
  { original := ⟨26195, by norm_num⟩, p := 302417, hp := Block26112.hp302417, r := 154527, t := 283118, hrt := by decide, hc1 := Block26112.hc1302417, hpExp := Block26112.hpExp302417, ht := by decide },
  { original := ⟨26196, by norm_num⟩, p := 302443, hp := Block26112.hp302443, r := 68095, t := 140045, hrt := by decide, hc1 := Block26112.hc1302443, hpExp := Block26112.hpExp302443, ht := by decide },
  { original := ⟨26197, by norm_num⟩, p := 302483, hp := Block26112.hp302483, r := 203541, t := 82157, hrt := by decide, hc1 := Block26112.hc1302483, hpExp := Block26112.hpExp302483, ht := by decide },
  { original := ⟨26198, by norm_num⟩, p := 302507, hp := Block26112.hp302507, r := 156810, t := 81685, hrt := by decide, hc1 := Block26112.hc1302507, hpExp := Block26112.hpExp302507, ht := by decide },
  { original := ⟨26199, by norm_num⟩, p := 302513, hp := Block26112.hp302513, r := 22675, t := 204916, hrt := by decide, hc1 := Block26112.hc1302513, hpExp := Block26112.hpExp302513, ht := by decide },
  { original := ⟨26200, by norm_num⟩, p := 302567, hp := Block26112.hp302567, r := 163233, t := 124959, hrt := by decide, hc1 := Block26112.hc1302567, hpExp := Block26112.hpExp302567, ht := by decide },
  { original := ⟨26201, by norm_num⟩, p := 302573, hp := Block26112.hp302573, r := 115532, t := 75770, hrt := by decide, hc1 := Block26112.hc1302573, hpExp := Block26112.hpExp302573, ht := by decide },
  { original := ⟨26202, by norm_num⟩, p := 302581, hp := Block26112.hp302581, r := 286537, t := 53134, hrt := by decide, hc1 := Block26112.hc1302581, hpExp := Block26112.hpExp302581, ht := by decide },
  { original := ⟨26203, by norm_num⟩, p := 302587, hp := Block26112.hp302587, r := 203970, t := 68828, hrt := by decide, hc1 := Block26112.hc1302587, hpExp := Block26112.hpExp302587, ht := by decide },
  { original := ⟨26204, by norm_num⟩, p := 302587, hp := Block26112.hp302587, r := 210127, t := 121449, hrt := by decide, hc1 := Block26112.hc1302587, hpExp := Block26112.hpExp302587, ht := by decide },
  { original := ⟨26205, by norm_num⟩, p := 302587, hp := Block26112.hp302587, r := 210409, t := 112310, hrt := by decide, hc1 := Block26112.hc1302587, hpExp := Block26112.hpExp302587, ht := by decide },
  { original := ⟨26206, by norm_num⟩, p := 302593, hp := Block26112.hp302593, r := 48567, t := 121418, hrt := by decide, hc1 := Block26112.hc1302593, hpExp := Block26112.hpExp302593, ht := by decide },
  { original := ⟨26207, by norm_num⟩, p := 302609, hp := Block26112.hp302609, r := 208169, t := 36110, hrt := by decide, hc1 := Block26112.hc1302609, hpExp := Block26112.hpExp302609, ht := by decide },
  { original := ⟨26208, by norm_num⟩, p := 302629, hp := Block26112.hp302629, r := 143711, t := 10968, hrt := by decide, hc1 := Block26112.hc1302629, hpExp := Block26112.hpExp302629, ht := by decide },
  { original := ⟨26209, by norm_num⟩, p := 302647, hp := Block26112.hp302647, r := 56304, t := 134344, hrt := by decide, hc1 := Block26112.hc1302647, hpExp := Block26112.hpExp302647, ht := by decide },
  { original := ⟨26210, by norm_num⟩, p := 302663, hp := Block26112.hp302663, r := 183088, t := 13405, hrt := by decide, hc1 := Block26112.hc1302663, hpExp := Block26112.hpExp302663, ht := by decide },
  { original := ⟨26211, by norm_num⟩, p := 302711, hp := Block26112.hp302711, r := 299789, t := 13354, hrt := by decide, hc1 := Block26112.hc1302711, hpExp := Block26112.hpExp302711, ht := by decide },
  { original := ⟨26212, by norm_num⟩, p := 302747, hp := Block26112.hp302747, r := 176730, t := 288741, hrt := by decide, hc1 := Block26112.hc1302747, hpExp := Block26112.hpExp302747, ht := by decide },
  { original := ⟨26213, by norm_num⟩, p := 302767, hp := Block26112.hp302767, r := 211436, t := 16749, hrt := by decide, hc1 := Block26112.hc1302767, hpExp := Block26112.hpExp302767, ht := by decide },
  { original := ⟨26214, by norm_num⟩, p := 302779, hp := Block26112.hp302779, r := 50415, t := 218412, hrt := by decide, hc1 := Block26112.hc1302779, hpExp := Block26112.hpExp302779, ht := by decide },
  { original := ⟨26215, by norm_num⟩, p := 302791, hp := Block26112.hp302791, r := 103880, t := 77142, hrt := by decide, hc1 := Block26112.hc1302791, hpExp := Block26112.hpExp302791, ht := by decide },
  { original := ⟨26216, by norm_num⟩, p := 302837, hp := Block26112.hp302837, r := 114728, t := 201019, hrt := by decide, hc1 := Block26112.hc1302837, hpExp := Block26112.hpExp302837, ht := by decide },
  { original := ⟨26217, by norm_num⟩, p := 302837, hp := Block26112.hp302837, r := 239530, t := 262313, hrt := by decide, hc1 := Block26112.hc1302837, hpExp := Block26112.hpExp302837, ht := by decide },
  { original := ⟨26218, by norm_num⟩, p := 302837, hp := Block26112.hp302837, r := 284465, t := 142342, hrt := by decide, hc1 := Block26112.hc1302837, hpExp := Block26112.hpExp302837, ht := by decide },
  { original := ⟨26219, by norm_num⟩, p := 302843, hp := Block26112.hp302843, r := 57515, t := 148004, hrt := by decide, hc1 := Block26112.hc1302843, hpExp := Block26112.hpExp302843, ht := by decide },
  { original := ⟨26220, by norm_num⟩, p := 302843, hp := Block26112.hp302843, r := 68109, t := 52518, hrt := by decide, hc1 := Block26112.hc1302843, hpExp := Block26112.hpExp302843, ht := by decide },
  { original := ⟨26221, by norm_num⟩, p := 302843, hp := Block26112.hp302843, r := 213932, t := 102321, hrt := by decide, hc1 := Block26112.hc1302843, hpExp := Block26112.hpExp302843, ht := by decide },
  { original := ⟨26222, by norm_num⟩, p := 302851, hp := Block26112.hp302851, r := 261544, t := 144625, hrt := by decide, hc1 := Block26112.hc1302851, hpExp := Block26112.hpExp302851, ht := by decide },
  { original := ⟨26223, by norm_num⟩, p := 302873, hp := Block26112.hp302873, r := 249196, t := 113989, hrt := by decide, hc1 := Block26112.hc1302873, hpExp := Block26112.hpExp302873, ht := by decide },
  { original := ⟨26224, by norm_num⟩, p := 302891, hp := Block26112.hp302891, r := 201292, t := 232642, hrt := by decide, hc1 := Block26112.hc1302891, hpExp := Block26112.hpExp302891, ht := by decide },
  { original := ⟨26225, by norm_num⟩, p := 302903, hp := Block26112.hp302903, r := 238475, t := 273121, hrt := by decide, hc1 := Block26112.hc1302903, hpExp := Block26112.hpExp302903, ht := by decide },
  { original := ⟨26226, by norm_num⟩, p := 302921, hp := Block26112.hp302921, r := 44145, t := 21302, hrt := by decide, hc1 := Block26112.hc1302921, hpExp := Block26112.hpExp302921, ht := by decide },
  { original := ⟨26227, by norm_num⟩, p := 302941, hp := Block26112.hp302941, r := 90397, t := 98780, hrt := by decide, hc1 := Block26112.hc1302941, hpExp := Block26112.hpExp302941, ht := by decide },
  { original := ⟨26228, by norm_num⟩, p := 302971, hp := Block26112.hp302971, r := 81190, t := 180493, hrt := by decide, hc1 := Block26112.hc1302971, hpExp := Block26112.hpExp302971, ht := by decide },
  { original := ⟨26229, by norm_num⟩, p := 302977, hp := Block26112.hp302977, r := 17061, t := 200810, hrt := by decide, hc1 := Block26112.hc1302977, hpExp := Block26112.hpExp302977, ht := by decide },
  { original := ⟨26230, by norm_num⟩, p := 302977, hp := Block26112.hp302977, r := 120768, t := 69097, hrt := by decide, hc1 := Block26112.hc1302977, hpExp := Block26112.hpExp302977, ht := by decide },
  { original := ⟨26231, by norm_num⟩, p := 302977, hp := Block26112.hp302977, r := 175137, t := 33070, hrt := by decide, hc1 := Block26112.hc1302977, hpExp := Block26112.hpExp302977, ht := by decide },
  { original := ⟨26232, by norm_num⟩, p := 302983, hp := Block26112.hp302983, r := 148555, t := 185015, hrt := by decide, hc1 := Block26112.hc1302983, hpExp := Block26112.hpExp302983, ht := by decide },
  { original := ⟨26233, by norm_num⟩, p := 302989, hp := Block26112.hp302989, r := 18137, t := 226778, hrt := by decide, hc1 := Block26112.hc1302989, hpExp := Block26112.hpExp302989, ht := by decide },
  { original := ⟨26234, by norm_num⟩, p := 302989, hp := Block26112.hp302989, r := 85603, t := 278179, hrt := by decide, hc1 := Block26112.hc1302989, hpExp := Block26112.hpExp302989, ht := by decide },
  { original := ⟨26235, by norm_num⟩, p := 302989, hp := Block26112.hp302989, r := 113812, t := 101021, hrt := by decide, hc1 := Block26112.hc1302989, hpExp := Block26112.hpExp302989, ht := by decide },
  { original := ⟨26236, by norm_num⟩, p := 302999, hp := Block26112.hp302999, r := 131021, t := 227855, hrt := by decide, hc1 := Block26112.hc1302999, hpExp := Block26112.hpExp302999, ht := by decide },
  { original := ⟨26237, by norm_num⟩, p := 303007, hp := Block26112.hp303007, r := 13777, t := 6728, hrt := by decide, hc1 := Block26112.hc1303007, hpExp := Block26112.hpExp303007, ht := by decide },
  { original := ⟨26238, by norm_num⟩, p := 303011, hp := Block26112.hp303011, r := 128491, t := 62376, hrt := by decide, hc1 := Block26112.hc1303011, hpExp := Block26112.hpExp303011, ht := by decide },
  { original := ⟨26239, by norm_num⟩, p := 303011, hp := Block26112.hp303011, r := 138698, t := 226204, hrt := by decide, hc1 := Block26112.hc1303011, hpExp := Block26112.hpExp303011, ht := by decide },
  { original := ⟨26240, by norm_num⟩, p := 303011, hp := Block26112.hp303011, r := 206502, t := 14431, hrt := by decide, hc1 := Block26112.hc1303011, hpExp := Block26112.hpExp303011, ht := by decide },
  { original := ⟨26241, by norm_num⟩, p := 303029, hp := Block26112.hp303029, r := 55789, t := 210912, hrt := by decide, hc1 := Block26112.hc1303029, hpExp := Block26112.hpExp303029, ht := by decide },
  { original := ⟨26242, by norm_num⟩, p := 303029, hp := Block26112.hp303029, r := 235967, t := 11216, hrt := by decide, hc1 := Block26112.hc1303029, hpExp := Block26112.hpExp303029, ht := by decide },
  { original := ⟨26243, by norm_num⟩, p := 303029, hp := Block26112.hp303029, r := 269096, t := 80901, hrt := by decide, hc1 := Block26112.hc1303029, hpExp := Block26112.hpExp303029, ht := by decide },
  { original := ⟨26244, by norm_num⟩, p := 303049, hp := Block26112.hp303049, r := 56716, t := 25515, hrt := by decide, hc1 := Block26112.hc1303049, hpExp := Block26112.hpExp303049, ht := by decide },
  { original := ⟨26245, by norm_num⟩, p := 303091, hp := Block26112.hp303091, r := 293429, t := 7128, hrt := by decide, hc1 := Block26112.hc1303091, hpExp := Block26112.hpExp303091, ht := by decide },
  { original := ⟨26246, by norm_num⟩, p := 303139, hp := Block26112.hp303139, r := 190855, t := 79411, hrt := by decide, hc1 := Block26112.hc1303139, hpExp := Block26112.hpExp303139, ht := by decide },
  { original := ⟨26247, by norm_num⟩, p := 303143, hp := Block26112.hp303143, r := 133651, t := 298568, hrt := by decide, hc1 := Block26112.hc1303143, hpExp := Block26112.hpExp303143, ht := by decide },
  { original := ⟨26248, by norm_num⟩, p := 303157, hp := Block26112.hp303157, r := 288540, t := 16687, hrt := by decide, hc1 := Block26112.hc1303157, hpExp := Block26112.hpExp303157, ht := by decide },
  { original := ⟨26249, by norm_num⟩, p := 303187, hp := Block26112.hp303187, r := 139351, t := 284284, hrt := by decide, hc1 := Block26112.hc1303187, hpExp := Block26112.hpExp303187, ht := by decide },
  { original := ⟨26250, by norm_num⟩, p := 303257, hp := Block26112.hp303257, r := 107935, t := 245271, hrt := by decide, hc1 := Block26112.hc1303257, hpExp := Block26112.hpExp303257, ht := by decide },
  { original := ⟨26251, by norm_num⟩, p := 303271, hp := Block26112.hp303271, r := 71834, t := 247449, hrt := by decide, hc1 := Block26112.hc1303271, hpExp := Block26112.hpExp303271, ht := by decide },
  { original := ⟨26252, by norm_num⟩, p := 303293, hp := Block26112.hp303293, r := 249681, t := 76196, hrt := by decide, hc1 := Block26112.hc1303293, hpExp := Block26112.hpExp303293, ht := by decide },
  { original := ⟨26253, by norm_num⟩, p := 303299, hp := Block26112.hp303299, r := 302634, t := 265975, hrt := by decide, hc1 := Block26112.hc1303299, hpExp := Block26112.hpExp303299, ht := by decide },
  { original := ⟨26254, by norm_num⟩, p := 303341, hp := Block26112.hp303341, r := 49242, t := 82573, hrt := by decide, hc1 := Block26112.hc1303341, hpExp := Block26112.hpExp303341, ht := by decide },
  { original := ⟨26255, by norm_num⟩, p := 303361, hp := Block26112.hp303361, r := 215999, t := 56201, hrt := by decide, hc1 := Block26112.hc1303361, hpExp := Block26112.hpExp303361, ht := by decide },
  { original := ⟨26256, by norm_num⟩, p := 303371, hp := Block26112.hp303371, r := 27739, t := 243421, hrt := by decide, hc1 := Block26112.hc1303371, hpExp := Block26112.hpExp303371, ht := by decide },
  { original := ⟨26257, by norm_num⟩, p := 303371, hp := Block26112.hp303371, r := 244745, t := 69354, hrt := by decide, hc1 := Block26112.hc1303371, hpExp := Block26112.hpExp303371, ht := by decide },
  { original := ⟨26258, by norm_num⟩, p := 303371, hp := Block26112.hp303371, r := 299015, t := 293967, hrt := by decide, hc1 := Block26112.hc1303371, hpExp := Block26112.hpExp303371, ht := by decide },
  { original := ⟨26259, by norm_num⟩, p := 303377, hp := Block26112.hp303377, r := 28803, t := 181041, hrt := by decide, hc1 := Block26112.hc1303377, hpExp := Block26112.hpExp303377, ht := by decide },
  { original := ⟨26260, by norm_num⟩, p := 303379, hp := Block26112.hp303379, r := 191550, t := 163265, hrt := by decide, hc1 := Block26112.hc1303379, hpExp := Block26112.hpExp303379, ht := by decide },
  { original := ⟨26261, by norm_num⟩, p := 303389, hp := Block26112.hp303389, r := 71959, t := 249731, hrt := by decide, hc1 := Block26112.hc1303389, hpExp := Block26112.hpExp303389, ht := by decide },
  { original := ⟨26262, by norm_num⟩, p := 303389, hp := Block26112.hp303389, r := 117167, t := 178192, hrt := by decide, hc1 := Block26112.hc1303389, hpExp := Block26112.hpExp303389, ht := by decide },
  { original := ⟨26263, by norm_num⟩, p := 303389, hp := Block26112.hp303389, r := 119670, t := 178855, hrt := by decide, hc1 := Block26112.hc1303389, hpExp := Block26112.hpExp303389, ht := by decide },
  { original := ⟨26264, by norm_num⟩, p := 303409, hp := Block26112.hp303409, r := 159066, t := 81971, hrt := by decide, hc1 := Block26112.hc1303409, hpExp := Block26112.hpExp303409, ht := by decide },
  { original := ⟨26265, by norm_num⟩, p := 303421, hp := Block26112.hp303421, r := 104798, t := 97511, hrt := by decide, hc1 := Block26112.hc1303421, hpExp := Block26112.hpExp303421, ht := by decide },
  { original := ⟨26266, by norm_num⟩, p := 303431, hp := Block26112.hp303431, r := 139351, t := 133810, hrt := by decide, hc1 := Block26112.hc1303431, hpExp := Block26112.hpExp303431, ht := by decide },
  { original := ⟨26267, by norm_num⟩, p := 303431, hp := Block26112.hp303431, r := 169106, t := 298443, hrt := by decide, hc1 := Block26112.hc1303431, hpExp := Block26112.hpExp303431, ht := by decide },
  { original := ⟨26268, by norm_num⟩, p := 303431, hp := Block26112.hp303431, r := 300981, t := 174609, hrt := by decide, hc1 := Block26112.hc1303431, hpExp := Block26112.hpExp303431, ht := by decide },
  { original := ⟨26269, by norm_num⟩, p := 303463, hp := Block26112.hp303463, r := 192665, t := 23149, hrt := by decide, hc1 := Block26112.hc1303463, hpExp := Block26112.hpExp303463, ht := by decide },
  { original := ⟨26270, by norm_num⟩, p := 303469, hp := Block26112.hp303469, r := 150896, t := 35422, hrt := by decide, hc1 := Block26112.hc1303469, hpExp := Block26112.hpExp303469, ht := by decide },
  { original := ⟨26271, by norm_num⟩, p := 303473, hp := Block26112.hp303473, r := 217446, t := 42686, hrt := by decide, hc1 := Block26112.hc1303473, hpExp := Block26112.hpExp303473, ht := by decide },
  { original := ⟨26272, by norm_num⟩, p := 303473, hp := Block26112.hp303473, r := 283136, t := 9049, hrt := by decide, hc1 := Block26112.hc1303473, hpExp := Block26112.hpExp303473, ht := by decide },
  { original := ⟨26273, by norm_num⟩, p := 303473, hp := Block26112.hp303473, r := 284709, t := 251738, hrt := by decide, hc1 := Block26112.hc1303473, hpExp := Block26112.hpExp303473, ht := by decide },
  { original := ⟨26274, by norm_num⟩, p := 303493, hp := Block26112.hp303493, r := 105609, t := 233749, hrt := by decide, hc1 := Block26112.hc1303493, hpExp := Block26112.hpExp303493, ht := by decide },
  { original := ⟨26275, by norm_num⟩, p := 303497, hp := Block26112.hp303497, r := 117170, t := 52784, hrt := by decide, hc1 := Block26112.hc1303497, hpExp := Block26112.hpExp303497, ht := by decide },
  { original := ⟨26276, by norm_num⟩, p := 303529, hp := Block26112.hp303529, r := 10558, t := 163806, hrt := by decide, hc1 := Block26112.hc1303529, hpExp := Block26112.hpExp303529, ht := by decide },
  { original := ⟨26277, by norm_num⟩, p := 303539, hp := Block26112.hp303539, r := 261876, t := 58149, hrt := by decide, hc1 := Block26112.hc1303539, hpExp := Block26112.hpExp303539, ht := by decide },
  { original := ⟨26278, by norm_num⟩, p := 303547, hp := Block26112.hp303547, r := 246332, t := 13560, hrt := by decide, hc1 := Block26112.hc1303547, hpExp := Block26112.hpExp303547, ht := by decide },
  { original := ⟨26279, by norm_num⟩, p := 303551, hp := Block26112.hp303551, r := 279712, t := 157492, hrt := by decide, hc1 := Block26112.hc1303551, hpExp := Block26112.hpExp303551, ht := by decide },
  { original := ⟨26280, by norm_num⟩, p := 303553, hp := Block26112.hp303553, r := 2182, t := 5827, hrt := by decide, hc1 := Block26112.hc1303553, hpExp := Block26112.hpExp303553, ht := by decide },
  { original := ⟨26281, by norm_num⟩, p := 303553, hp := Block26112.hp303553, r := 26485, t := 176736, hrt := by decide, hc1 := Block26112.hc1303553, hpExp := Block26112.hpExp303553, ht := by decide },
  { original := ⟨26282, by norm_num⟩, p := 303553, hp := Block26112.hp303553, r := 31806, t := 120990, hrt := by decide, hc1 := Block26112.hc1303553, hpExp := Block26112.hpExp303553, ht := by decide },
  { original := ⟨26283, by norm_num⟩, p := 303571, hp := Block26112.hp303571, r := 139503, t := 32641, hrt := by decide, hc1 := Block26112.hc1303571, hpExp := Block26112.hpExp303571, ht := by decide },
  { original := ⟨26284, by norm_num⟩, p := 303587, hp := Block26112.hp303587, r := 37823, t := 37193, hrt := by decide, hc1 := Block26112.hc1303587, hpExp := Block26112.hpExp303587, ht := by decide },
  { original := ⟨26285, by norm_num⟩, p := 303587, hp := Block26112.hp303587, r := 176646, t := 93749, hrt := by decide, hc1 := Block26112.hc1303587, hpExp := Block26112.hpExp303587, ht := by decide },
  { original := ⟨26286, by norm_num⟩, p := 303587, hp := Block26112.hp303587, r := 241776, t := 172645, hrt := by decide, hc1 := Block26112.hc1303587, hpExp := Block26112.hpExp303587, ht := by decide },
  { original := ⟨26287, by norm_num⟩, p := 303593, hp := Block26112.hp303593, r := 35835, t := 214150, hrt := by decide, hc1 := Block26112.hc1303593, hpExp := Block26112.hpExp303593, ht := by decide },
  { original := ⟨26288, by norm_num⟩, p := 303593, hp := Block26112.hp303593, r := 51130, t := 179086, hrt := by decide, hc1 := Block26112.hc1303593, hpExp := Block26112.hpExp303593, ht := by decide },
  { original := ⟨26289, by norm_num⟩, p := 303593, hp := Block26112.hp303593, r := 134280, t := 213950, hrt := by decide, hc1 := Block26112.hc1303593, hpExp := Block26112.hpExp303593, ht := by decide },
  { original := ⟨26290, by norm_num⟩, p := 303613, hp := Block26112.hp303613, r := 32335, t := 73250, hrt := by decide, hc1 := Block26112.hc1303613, hpExp := Block26112.hpExp303613, ht := by decide },
  { original := ⟨26291, by norm_num⟩, p := 303647, hp := Block26112.hp303647, r := 156640, t := 161866, hrt := by decide, hc1 := Block26112.hc1303647, hpExp := Block26112.hpExp303647, ht := by decide },
  { original := ⟨26292, by norm_num⟩, p := 303649, hp := Block26112.hp303649, r := 192670, t := 210482, hrt := by decide, hc1 := Block26112.hc1303649, hpExp := Block26112.hpExp303649, ht := by decide },
  { original := ⟨26293, by norm_num⟩, p := 303679, hp := Block26112.hp303679, r := 71403, t := 209792, hrt := by decide, hc1 := Block26112.hc1303679, hpExp := Block26112.hpExp303679, ht := by decide },
  { original := ⟨26294, by norm_num⟩, p := 303691, hp := Block26112.hp303691, r := 180924, t := 248804, hrt := by decide, hc1 := Block26112.hc1303691, hpExp := Block26112.hpExp303691, ht := by decide },
  { original := ⟨26295, by norm_num⟩, p := 303703, hp := Block26112.hp303703, r := 184148, t := 132448, hrt := by decide, hc1 := Block26112.hc1303703, hpExp := Block26112.hpExp303703, ht := by decide },
  { original := ⟨26296, by norm_num⟩, p := 303727, hp := Block26112.hp303727, r := 101224, t := 114635, hrt := by decide, hc1 := Block26112.hc1303727, hpExp := Block26112.hpExp303727, ht := by decide },
  { original := ⟨26297, by norm_num⟩, p := 303727, hp := Block26112.hp303727, r := 166466, t := 269080, hrt := by decide, hc1 := Block26112.hc1303727, hpExp := Block26112.hpExp303727, ht := by decide },
  { original := ⟨26298, by norm_num⟩, p := 303727, hp := Block26112.hp303727, r := 272772, t := 223739, hrt := by decide, hc1 := Block26112.hc1303727, hpExp := Block26112.hpExp303727, ht := by decide },
  { original := ⟨26299, by norm_num⟩, p := 303731, hp := Block26112.hp303731, r := 188505, t := 294193, hrt := by decide, hc1 := Block26112.hc1303731, hpExp := Block26112.hpExp303731, ht := by decide },
  { original := ⟨26300, by norm_num⟩, p := 303781, hp := Block26112.hp303781, r := 81504, t := 28222, hrt := by decide, hc1 := Block26112.hc1303781, hpExp := Block26112.hpExp303781, ht := by decide },
  { original := ⟨26301, by norm_num⟩, p := 303839, hp := Block26112.hp303839, r := 31996, t := 221052, hrt := by decide, hc1 := Block26112.hc1303839, hpExp := Block26112.hpExp303839, ht := by decide },
  { original := ⟨26302, by norm_num⟩, p := 303859, hp := Block26112.hp303859, r := 167111, t := 231944, hrt := by decide, hc1 := Block26112.hc1303859, hpExp := Block26112.hpExp303859, ht := by decide },
  { original := ⟨26303, by norm_num⟩, p := 303859, hp := Block26112.hp303859, r := 170240, t := 189312, hrt := by decide, hc1 := Block26112.hc1303859, hpExp := Block26112.hpExp303859, ht := by decide },
  { original := ⟨26304, by norm_num⟩, p := 303859, hp := Block26112.hp303859, r := 197890, t := 186462, hrt := by decide, hc1 := Block26112.hc1303859, hpExp := Block26112.hpExp303859, ht := by decide },
  { original := ⟨26305, by norm_num⟩, p := 303889, hp := Block26112.hp303889, r := 158378, t := 44719, hrt := by decide, hc1 := Block26112.hc1303889, hpExp := Block26112.hpExp303889, ht := by decide },
  { original := ⟨26306, by norm_num⟩, p := 303917, hp := Block26112.hp303917, r := 3930, t := 172235, hrt := by decide, hc1 := Block26112.hc1303917, hpExp := Block26112.hpExp303917, ht := by decide },
  { original := ⟨26307, by norm_num⟩, p := 303931, hp := Block26112.hp303931, r := 234418, t := 296303, hrt := by decide, hc1 := Block26112.hc1303931, hpExp := Block26112.hpExp303931, ht := by decide },
  { original := ⟨26308, by norm_num⟩, p := 303959, hp := Block26112.hp303959, r := 107825, t := 74882, hrt := by decide, hc1 := Block26112.hc1303959, hpExp := Block26112.hpExp303959, ht := by decide },
  { original := ⟨26309, by norm_num⟩, p := 303959, hp := Block26112.hp303959, r := 183589, t := 176816, hrt := by decide, hc1 := Block26112.hc1303959, hpExp := Block26112.hpExp303959, ht := by decide },
  { original := ⟨26310, by norm_num⟩, p := 303959, hp := Block26112.hp303959, r := 187262, t := 52261, hrt := by decide, hc1 := Block26112.hc1303959, hpExp := Block26112.hpExp303959, ht := by decide },
  { original := ⟨26311, by norm_num⟩, p := 303983, hp := Block26112.hp303983, r := 294790, t := 239885, hrt := by decide, hc1 := Block26112.hc1303983, hpExp := Block26112.hpExp303983, ht := by decide },
  { original := ⟨26312, by norm_num⟩, p := 303997, hp := Block26112.hp303997, r := 135499, t := 253096, hrt := by decide, hc1 := Block26112.hc1303997, hpExp := Block26112.hpExp303997, ht := by decide },
  { original := ⟨26313, by norm_num⟩, p := 304009, hp := Block26112.hp304009, r := 39914, t := 168186, hrt := by decide, hc1 := Block26112.hc1304009, hpExp := Block26112.hpExp304009, ht := by decide },
  { original := ⟨26314, by norm_num⟩, p := 304013, hp := Block26112.hp304013, r := 26599, t := 300264, hrt := by decide, hc1 := Block26112.hc1304013, hpExp := Block26112.hpExp304013, ht := by decide },
  { original := ⟨26315, by norm_num⟩, p := 304021, hp := Block26112.hp304021, r := 15414, t := 138628, hrt := by decide, hc1 := Block26112.hc1304021, hpExp := Block26112.hpExp304021, ht := by decide },
  { original := ⟨26316, by norm_num⟩, p := 304021, hp := Block26112.hp304021, r := 190985, t := 146853, hrt := by decide, hc1 := Block26112.hc1304021, hpExp := Block26112.hpExp304021, ht := by decide },
  { original := ⟨26317, by norm_num⟩, p := 304021, hp := Block26112.hp304021, r := 299572, t := 18540, hrt := by decide, hc1 := Block26112.hc1304021, hpExp := Block26112.hpExp304021, ht := by decide },
  { original := ⟨26318, by norm_num⟩, p := 304033, hp := Block26112.hp304033, r := 256447, t := 208942, hrt := by decide, hc1 := Block26112.hc1304033, hpExp := Block26112.hpExp304033, ht := by decide },
  { original := ⟨26319, by norm_num⟩, p := 304039, hp := Block26112.hp304039, r := 203129, t := 48601, hrt := by decide, hc1 := Block26112.hc1304039, hpExp := Block26112.hpExp304039, ht := by decide },
  { original := ⟨26320, by norm_num⟩, p := 304049, hp := Block26112.hp304049, r := 47110, t := 221077, hrt := by decide, hc1 := Block26112.hc1304049, hpExp := Block26112.hpExp304049, ht := by decide },
  { original := ⟨26321, by norm_num⟩, p := 304049, hp := Block26112.hp304049, r := 243221, t := 303980, hrt := by decide, hc1 := Block26112.hc1304049, hpExp := Block26112.hpExp304049, ht := by decide },
  { original := ⟨26322, by norm_num⟩, p := 304049, hp := Block26112.hp304049, r := 246587, t := 83041, hrt := by decide, hc1 := Block26112.hc1304049, hpExp := Block26112.hpExp304049, ht := by decide },
  { original := ⟨26323, by norm_num⟩, p := 304067, hp := Block26112.hp304067, r := 225018, t := 172026, hrt := by decide, hc1 := Block26112.hc1304067, hpExp := Block26112.hpExp304067, ht := by decide },
  { original := ⟨26324, by norm_num⟩, p := 304081, hp := Block26112.hp304081, r := 79799, t := 232388, hrt := by decide, hc1 := Block26112.hc1304081, hpExp := Block26112.hpExp304081, ht := by decide },
  { original := ⟨26325, by norm_num⟩, p := 304081, hp := Block26112.hp304081, r := 110256, t := 239131, hrt := by decide, hc1 := Block26112.hc1304081, hpExp := Block26112.hpExp304081, ht := by decide },
  { original := ⟨26326, by norm_num⟩, p := 304081, hp := Block26112.hp304081, r := 222126, t := 136643, hrt := by decide, hc1 := Block26112.hc1304081, hpExp := Block26112.hpExp304081, ht := by decide },
  { original := ⟨26327, by norm_num⟩, p := 304091, hp := Block26112.hp304091, r := 224402, t := 100115, hrt := by decide, hc1 := Block26112.hc1304091, hpExp := Block26112.hpExp304091, ht := by decide },
  { original := ⟨26328, by norm_num⟩, p := 304099, hp := Block26112.hp304099, r := 5139, t := 7632, hrt := by decide, hc1 := Block26112.hc1304099, hpExp := Block26112.hpExp304099, ht := by decide },
  { original := ⟨26329, by norm_num⟩, p := 304127, hp := Block26112.hp304127, r := 150781, t := 138608, hrt := by decide, hc1 := Block26112.hc1304127, hpExp := Block26112.hpExp304127, ht := by decide },
  { original := ⟨26330, by norm_num⟩, p := 304151, hp := Block26112.hp304151, r := 148621, t := 184182, hrt := by decide, hc1 := Block26112.hc1304151, hpExp := Block26112.hpExp304151, ht := by decide },
  { original := ⟨26331, by norm_num⟩, p := 304153, hp := Block26112.hp304153, r := 239926, t := 211387, hrt := by decide, hc1 := Block26112.hc1304153, hpExp := Block26112.hpExp304153, ht := by decide },
  { original := ⟨26332, by norm_num⟩, p := 304163, hp := Block26112.hp304163, r := 33012, t := 212078, hrt := by decide, hc1 := Block26112.hc1304163, hpExp := Block26112.hpExp304163, ht := by decide },
  { original := ⟨26333, by norm_num⟩, p := 304169, hp := Block26112.hp304169, r := 287019, t := 219523, hrt := by decide, hc1 := Block26112.hc1304169, hpExp := Block26112.hpExp304169, ht := by decide },
  { original := ⟨26334, by norm_num⟩, p := 304193, hp := Block26112.hp304193, r := 34875, t := 53346, hrt := by decide, hc1 := Block26112.hc1304193, hpExp := Block26112.hpExp304193, ht := by decide },
  { original := ⟨26335, by norm_num⟩, p := 304211, hp := Block26112.hp304211, r := 81927, t := 220422, hrt := by decide, hc1 := Block26112.hc1304211, hpExp := Block26112.hpExp304211, ht := by decide },
  { original := ⟨26336, by norm_num⟩, p := 304217, hp := Block26112.hp304217, r := 243594, t := 56963, hrt := by decide, hc1 := Block26112.hc1304217, hpExp := Block26112.hpExp304217, ht := by decide },
  { original := ⟨26337, by norm_num⟩, p := 304223, hp := Block26112.hp304223, r := 69682, t := 7736, hrt := by decide, hc1 := Block26112.hc1304223, hpExp := Block26112.hpExp304223, ht := by decide },
  { original := ⟨26338, by norm_num⟩, p := 304253, hp := Block26112.hp304253, r := 205737, t := 155154, hrt := by decide, hc1 := Block26112.hc1304253, hpExp := Block26112.hpExp304253, ht := by decide },
  { original := ⟨26339, by norm_num⟩, p := 304301, hp := Block26112.hp304301, r := 110696, t := 263825, hrt := by decide, hc1 := Block26112.hc1304301, hpExp := Block26112.hpExp304301, ht := by decide },
  { original := ⟨26340, by norm_num⟩, p := 304331, hp := Block26112.hp304331, r := 24663, t := 234436, hrt := by decide, hc1 := Block26112.hc1304331, hpExp := Block26112.hpExp304331, ht := by decide },
  { original := ⟨26341, by norm_num⟩, p := 304331, hp := Block26112.hp304331, r := 52386, t := 194222, hrt := by decide, hc1 := Block26112.hc1304331, hpExp := Block26112.hpExp304331, ht := by decide },
  { original := ⟨26342, by norm_num⟩, p := 304331, hp := Block26112.hp304331, r := 219522, t := 180004, hrt := by decide, hc1 := Block26112.hc1304331, hpExp := Block26112.hpExp304331, ht := by decide },
  { original := ⟨26343, by norm_num⟩, p := 304349, hp := Block26112.hp304349, r := 101435, t := 183463, hrt := by decide, hc1 := Block26112.hc1304349, hpExp := Block26112.hpExp304349, ht := by decide },
  { original := ⟨26344, by norm_num⟩, p := 304357, hp := Block26112.hp304357, r := 75065, t := 216477, hrt := by decide, hc1 := Block26112.hc1304357, hpExp := Block26112.hpExp304357, ht := by decide },
  { original := ⟨26345, by norm_num⟩, p := 304357, hp := Block26112.hp304357, r := 91213, t := 231599, hrt := by decide, hc1 := Block26112.hc1304357, hpExp := Block26112.hpExp304357, ht := by decide },
  { original := ⟨26346, by norm_num⟩, p := 304357, hp := Block26112.hp304357, r := 209701, t := 160638, hrt := by decide, hc1 := Block26112.hc1304357, hpExp := Block26112.hpExp304357, ht := by decide },
  { original := ⟨26347, by norm_num⟩, p := 304391, hp := Block26112.hp304391, r := 37434, t := 272809, hrt := by decide, hc1 := Block26112.hc1304391, hpExp := Block26112.hpExp304391, ht := by decide },
  { original := ⟨26348, by norm_num⟩, p := 304393, hp := Block26112.hp304393, r := 262506, t := 163369, hrt := by decide, hc1 := Block26112.hc1304393, hpExp := Block26112.hpExp304393, ht := by decide },
  { original := ⟨26349, by norm_num⟩, p := 304411, hp := Block26112.hp304411, r := 117992, t := 134353, hrt := by decide, hc1 := Block26112.hc1304411, hpExp := Block26112.hpExp304411, ht := by decide },
  { original := ⟨26350, by norm_num⟩, p := 304411, hp := Block26112.hp304411, r := 190537, t := 6177, hrt := by decide, hc1 := Block26112.hc1304411, hpExp := Block26112.hpExp304411, ht := by decide },
  { original := ⟨26351, by norm_num⟩, p := 304411, hp := Block26112.hp304411, r := 221072, t := 163881, hrt := by decide, hc1 := Block26112.hc1304411, hpExp := Block26112.hpExp304411, ht := by decide },
  { original := ⟨26352, by norm_num⟩, p := 304417, hp := Block26112.hp304417, r := 200222, t := 6795, hrt := by decide, hc1 := Block26112.hc1304417, hpExp := Block26112.hpExp304417, ht := by decide },
  { original := ⟨26353, by norm_num⟩, p := 304429, hp := Block26112.hp304429, r := 67106, t := 11419, hrt := by decide, hc1 := Block26112.hc1304429, hpExp := Block26112.hpExp304429, ht := by decide },
  { original := ⟨26354, by norm_num⟩, p := 304429, hp := Block26112.hp304429, r := 132002, t := 185422, hrt := by decide, hc1 := Block26112.hc1304429, hpExp := Block26112.hpExp304429, ht := by decide },
  { original := ⟨26355, by norm_num⟩, p := 304429, hp := Block26112.hp304429, r := 259090, t := 107588, hrt := by decide, hc1 := Block26112.hc1304429, hpExp := Block26112.hpExp304429, ht := by decide },
  { original := ⟨26356, by norm_num⟩, p := 304433, hp := Block26112.hp304433, r := 116787, t := 234823, hrt := by decide, hc1 := Block26112.hc1304433, hpExp := Block26112.hpExp304433, ht := by decide },
  { original := ⟨26357, by norm_num⟩, p := 304501, hp := Block26112.hp304501, r := 51127, t := 238485, hrt := by decide, hc1 := Block26112.hc1304501, hpExp := Block26112.hpExp304501, ht := by decide },
  { original := ⟨26358, by norm_num⟩, p := 304501, hp := Block26112.hp304501, r := 250302, t := 249321, hrt := by decide, hc1 := Block26112.hc1304501, hpExp := Block26112.hpExp304501, ht := by decide },
  { original := ⟨26359, by norm_num⟩, p := 304501, hp := Block26112.hp304501, r := 298862, t := 121196, hrt := by decide, hc1 := Block26112.hc1304501, hpExp := Block26112.hpExp304501, ht := by decide },
  { original := ⟨26360, by norm_num⟩, p := 304517, hp := Block26112.hp304517, r := 241124, t := 58799, hrt := by decide, hc1 := Block26112.hc1304517, hpExp := Block26112.hpExp304517, ht := by decide },
  { original := ⟨26361, by norm_num⟩, p := 304523, hp := Block26112.hp304523, r := 207604, t := 280206, hrt := by decide, hc1 := Block26112.hc1304523, hpExp := Block26112.hpExp304523, ht := by decide },
  { original := ⟨26362, by norm_num⟩, p := 304541, hp := Block26112.hp304541, r := 168655, t := 65278, hrt := by decide, hc1 := Block26112.hc1304541, hpExp := Block26112.hpExp304541, ht := by decide },
  { original := ⟨26363, by norm_num⟩, p := 304541, hp := Block26112.hp304541, r := 251964, t := 23005, hrt := by decide, hc1 := Block26112.hc1304541, hpExp := Block26112.hpExp304541, ht := by decide },
  { original := ⟨26364, by norm_num⟩, p := 304541, hp := Block26112.hp304541, r := 257947, t := 216258, hrt := by decide, hc1 := Block26112.hc1304541, hpExp := Block26112.hpExp304541, ht := by decide },
  { original := ⟨26365, by norm_num⟩, p := 304553, hp := Block26112.hp304553, r := 105187, t := 105418, hrt := by decide, hc1 := Block26112.hc1304553, hpExp := Block26112.hpExp304553, ht := by decide },
  { original := ⟨26366, by norm_num⟩, p := 304559, hp := Block26112.hp304559, r := 56371, t := 181118, hrt := by decide, hc1 := Block26112.hc1304559, hpExp := Block26112.hpExp304559, ht := by decide },
  { original := ⟨26367, by norm_num⟩, p := 304561, hp := Block26112.hp304561, r := 105852, t := 262021, hrt := by decide, hc1 := Block26112.hc1304561, hpExp := Block26112.hpExp304561, ht := by decide },
  { original := ⟨26368, by norm_num⟩, p := 304631, hp := Block26112.hp304631, r := 201712, t := 181881, hrt := by decide, hc1 := Block26112.hc1304631, hpExp := Block26112.hpExp304631, ht := by decide },
  { original := ⟨26369, by norm_num⟩, p := 304651, hp := Block26112.hp304651, r := 143624, t := 303110, hrt := by decide, hc1 := Block26112.hc1304651, hpExp := Block26112.hpExp304651, ht := by decide },
  { original := ⟨26370, by norm_num⟩, p := 304651, hp := Block26112.hp304651, r := 155224, t := 96683, hrt := by decide, hc1 := Block26112.hc1304651, hpExp := Block26112.hpExp304651, ht := by decide },
  { original := ⟨26371, by norm_num⟩, p := 304651, hp := Block26112.hp304651, r := 221350, t := 209509, hrt := by decide, hc1 := Block26112.hc1304651, hpExp := Block26112.hpExp304651, ht := by decide },
  { original := ⟨26372, by norm_num⟩, p := 304663, hp := Block26112.hp304663, r := 86962, t := 52930, hrt := by decide, hc1 := Block26112.hc1304663, hpExp := Block26112.hpExp304663, ht := by decide },
  { original := ⟨26373, by norm_num⟩, p := 304663, hp := Block26112.hp304663, r := 162066, t := 209280, hrt := by decide, hc1 := Block26112.hc1304663, hpExp := Block26112.hpExp304663, ht := by decide },
  { original := ⟨26374, by norm_num⟩, p := 304663, hp := Block26112.hp304663, r := 169355, t := 42453, hrt := by decide, hc1 := Block26112.hc1304663, hpExp := Block26112.hpExp304663, ht := by decide },
  { original := ⟨26375, by norm_num⟩, p := 304709, hp := Block26112.hp304709, r := 284928, t := 232001, hrt := by decide, hc1 := Block26112.hc1304709, hpExp := Block26112.hpExp304709, ht := by decide },
  { original := ⟨26376, by norm_num⟩, p := 304729, hp := Block26112.hp304729, r := 39774, t := 22502, hrt := by decide, hc1 := Block26112.hc1304729, hpExp := Block26112.hpExp304729, ht := by decide },
  { original := ⟨26377, by norm_num⟩, p := 304739, hp := Block26112.hp304739, r := 261839, t := 138389, hrt := by decide, hc1 := Block26112.hc1304739, hpExp := Block26112.hpExp304739, ht := by decide },
  { original := ⟨26378, by norm_num⟩, p := 304751, hp := Block26112.hp304751, r := 8740, t := 97098, hrt := by decide, hc1 := Block26112.hc1304751, hpExp := Block26112.hpExp304751, ht := by decide },
  { original := ⟨26379, by norm_num⟩, p := 304757, hp := Block26112.hp304757, r := 252829, t := 24664, hrt := by decide, hc1 := Block26112.hc1304757, hpExp := Block26112.hpExp304757, ht := by decide },
  { original := ⟨26380, by norm_num⟩, p := 304763, hp := Block26112.hp304763, r := 274598, t := 105465, hrt := by decide, hc1 := Block26112.hc1304763, hpExp := Block26112.hpExp304763, ht := by decide },
  { original := ⟨26381, by norm_num⟩, p := 304771, hp := Block26112.hp304771, r := 297171, t := 78003, hrt := by decide, hc1 := Block26112.hc1304771, hpExp := Block26112.hpExp304771, ht := by decide },
  { original := ⟨26382, by norm_num⟩, p := 304781, hp := Block26112.hp304781, r := 76615, t := 59024, hrt := by decide, hc1 := Block26112.hc1304781, hpExp := Block26112.hpExp304781, ht := by decide },
  { original := ⟨26383, by norm_num⟩, p := 304781, hp := Block26112.hp304781, r := 124744, t := 203993, hrt := by decide, hc1 := Block26112.hc1304781, hpExp := Block26112.hpExp304781, ht := by decide },
  { original := ⟨26384, by norm_num⟩, p := 304781, hp := Block26112.hp304781, r := 233742, t := 41764, hrt := by decide, hc1 := Block26112.hc1304781, hpExp := Block26112.hpExp304781, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime26112 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert26112 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert26112_original : CertSeq 26112 cert26112 := by intro i; fin_cases i <;> rfl

theorem cert26112_rawRoot (i : Fin 256) : rawEval (cert26112 i).p (cert26112 i).r = 0 := by
  exact cert_rawRoot (cert26112 i)

@[simp] theorem prime26112_absNorm (i : Fin 256) :
    (prime26112 i).asIdeal.absNorm = (cert26112 i).p := by
  simp [prime26112]

@[simp] theorem prime26112_inertiaDeg (i : Fin 256) :
    (prime26112 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime26112]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert26112_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert26112_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26112_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26112_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
