import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block26368
theorem hp304867 : Nat.Prime 304867 := by norm_num
theorem hc1304867 : (K28Cubic.c1 : ZMod 304867) ≠ 0 := by decide
theorem hpExp304867 : ¬ 304867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304879 : Nat.Prime 304879 := by norm_num
theorem hc1304879 : (K28Cubic.c1 : ZMod 304879) ≠ 0 := by decide
theorem hpExp304879 : ¬ 304879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304903 : Nat.Prime 304903 := by norm_num
theorem hc1304903 : (K28Cubic.c1 : ZMod 304903) ≠ 0 := by decide
theorem hpExp304903 : ¬ 304903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304907 : Nat.Prime 304907 := by norm_num
theorem hc1304907 : (K28Cubic.c1 : ZMod 304907) ≠ 0 := by decide
theorem hpExp304907 : ¬ 304907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304933 : Nat.Prime 304933 := by norm_num
theorem hc1304933 : (K28Cubic.c1 : ZMod 304933) ≠ 0 := by decide
theorem hpExp304933 : ¬ 304933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304937 : Nat.Prime 304937 := by norm_num
theorem hc1304937 : (K28Cubic.c1 : ZMod 304937) ≠ 0 := by decide
theorem hpExp304937 : ¬ 304937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304943 : Nat.Prime 304943 := by norm_num
theorem hc1304943 : (K28Cubic.c1 : ZMod 304943) ≠ 0 := by decide
theorem hpExp304943 : ¬ 304943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304949 : Nat.Prime 304949 := by norm_num
theorem hc1304949 : (K28Cubic.c1 : ZMod 304949) ≠ 0 := by decide
theorem hpExp304949 : ¬ 304949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304961 : Nat.Prime 304961 := by norm_num
theorem hc1304961 : (K28Cubic.c1 : ZMod 304961) ≠ 0 := by decide
theorem hpExp304961 : ¬ 304961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304979 : Nat.Prime 304979 := by norm_num
theorem hc1304979 : (K28Cubic.c1 : ZMod 304979) ≠ 0 := by decide
theorem hpExp304979 : ¬ 304979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp304981 : Nat.Prime 304981 := by norm_num
theorem hc1304981 : (K28Cubic.c1 : ZMod 304981) ≠ 0 := by decide
theorem hpExp304981 : ¬ 304981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 304981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305017 : Nat.Prime 305017 := by norm_num
theorem hc1305017 : (K28Cubic.c1 : ZMod 305017) ≠ 0 := by decide
theorem hpExp305017 : ¬ 305017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305021 : Nat.Prime 305021 := by norm_num
theorem hc1305021 : (K28Cubic.c1 : ZMod 305021) ≠ 0 := by decide
theorem hpExp305021 : ¬ 305021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305069 : Nat.Prime 305069 := by norm_num
theorem hc1305069 : (K28Cubic.c1 : ZMod 305069) ≠ 0 := by decide
theorem hpExp305069 : ¬ 305069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305101 : Nat.Prime 305101 := by norm_num
theorem hc1305101 : (K28Cubic.c1 : ZMod 305101) ≠ 0 := by decide
theorem hpExp305101 : ¬ 305101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305111 : Nat.Prime 305111 := by norm_num
theorem hc1305111 : (K28Cubic.c1 : ZMod 305111) ≠ 0 := by decide
theorem hpExp305111 : ¬ 305111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305113 : Nat.Prime 305113 := by norm_num
theorem hc1305113 : (K28Cubic.c1 : ZMod 305113) ≠ 0 := by decide
theorem hpExp305113 : ¬ 305113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305119 : Nat.Prime 305119 := by norm_num
theorem hc1305119 : (K28Cubic.c1 : ZMod 305119) ≠ 0 := by decide
theorem hpExp305119 : ¬ 305119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305143 : Nat.Prime 305143 := by norm_num
theorem hc1305143 : (K28Cubic.c1 : ZMod 305143) ≠ 0 := by decide
theorem hpExp305143 : ¬ 305143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305147 : Nat.Prime 305147 := by norm_num
theorem hc1305147 : (K28Cubic.c1 : ZMod 305147) ≠ 0 := by decide
theorem hpExp305147 : ¬ 305147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305209 : Nat.Prime 305209 := by norm_num
theorem hc1305209 : (K28Cubic.c1 : ZMod 305209) ≠ 0 := by decide
theorem hpExp305209 : ¬ 305209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305219 : Nat.Prime 305219 := by norm_num
theorem hc1305219 : (K28Cubic.c1 : ZMod 305219) ≠ 0 := by decide
theorem hpExp305219 : ¬ 305219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305231 : Nat.Prime 305231 := by norm_num
theorem hc1305231 : (K28Cubic.c1 : ZMod 305231) ≠ 0 := by decide
theorem hpExp305231 : ¬ 305231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305243 : Nat.Prime 305243 := by norm_num
theorem hc1305243 : (K28Cubic.c1 : ZMod 305243) ≠ 0 := by decide
theorem hpExp305243 : ¬ 305243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305281 : Nat.Prime 305281 := by norm_num
theorem hc1305281 : (K28Cubic.c1 : ZMod 305281) ≠ 0 := by decide
theorem hpExp305281 : ¬ 305281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305297 : Nat.Prime 305297 := by norm_num
theorem hc1305297 : (K28Cubic.c1 : ZMod 305297) ≠ 0 := by decide
theorem hpExp305297 : ¬ 305297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305329 : Nat.Prime 305329 := by norm_num
theorem hc1305329 : (K28Cubic.c1 : ZMod 305329) ≠ 0 := by decide
theorem hpExp305329 : ¬ 305329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305351 : Nat.Prime 305351 := by norm_num
theorem hc1305351 : (K28Cubic.c1 : ZMod 305351) ≠ 0 := by decide
theorem hpExp305351 : ¬ 305351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305353 : Nat.Prime 305353 := by norm_num
theorem hc1305353 : (K28Cubic.c1 : ZMod 305353) ≠ 0 := by decide
theorem hpExp305353 : ¬ 305353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305363 : Nat.Prime 305363 := by norm_num
theorem hc1305363 : (K28Cubic.c1 : ZMod 305363) ≠ 0 := by decide
theorem hpExp305363 : ¬ 305363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305407 : Nat.Prime 305407 := by norm_num
theorem hc1305407 : (K28Cubic.c1 : ZMod 305407) ≠ 0 := by decide
theorem hpExp305407 : ¬ 305407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305411 : Nat.Prime 305411 := by norm_num
theorem hc1305411 : (K28Cubic.c1 : ZMod 305411) ≠ 0 := by decide
theorem hpExp305411 : ¬ 305411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305413 : Nat.Prime 305413 := by norm_num
theorem hc1305413 : (K28Cubic.c1 : ZMod 305413) ≠ 0 := by decide
theorem hpExp305413 : ¬ 305413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305419 : Nat.Prime 305419 := by norm_num
theorem hc1305419 : (K28Cubic.c1 : ZMod 305419) ≠ 0 := by decide
theorem hpExp305419 : ¬ 305419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305423 : Nat.Prime 305423 := by norm_num
theorem hc1305423 : (K28Cubic.c1 : ZMod 305423) ≠ 0 := by decide
theorem hpExp305423 : ¬ 305423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305441 : Nat.Prime 305441 := by norm_num
theorem hc1305441 : (K28Cubic.c1 : ZMod 305441) ≠ 0 := by decide
theorem hpExp305441 : ¬ 305441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305477 : Nat.Prime 305477 := by norm_num
theorem hc1305477 : (K28Cubic.c1 : ZMod 305477) ≠ 0 := by decide
theorem hpExp305477 : ¬ 305477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305483 : Nat.Prime 305483 := by norm_num
theorem hc1305483 : (K28Cubic.c1 : ZMod 305483) ≠ 0 := by decide
theorem hpExp305483 : ¬ 305483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305489 : Nat.Prime 305489 := by norm_num
theorem hc1305489 : (K28Cubic.c1 : ZMod 305489) ≠ 0 := by decide
theorem hpExp305489 : ¬ 305489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305497 : Nat.Prime 305497 := by norm_num
theorem hc1305497 : (K28Cubic.c1 : ZMod 305497) ≠ 0 := by decide
theorem hpExp305497 : ¬ 305497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305533 : Nat.Prime 305533 := by norm_num
theorem hc1305533 : (K28Cubic.c1 : ZMod 305533) ≠ 0 := by decide
theorem hpExp305533 : ¬ 305533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305563 : Nat.Prime 305563 := by norm_num
theorem hc1305563 : (K28Cubic.c1 : ZMod 305563) ≠ 0 := by decide
theorem hpExp305563 : ¬ 305563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305581 : Nat.Prime 305581 := by norm_num
theorem hc1305581 : (K28Cubic.c1 : ZMod 305581) ≠ 0 := by decide
theorem hpExp305581 : ¬ 305581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305611 : Nat.Prime 305611 := by norm_num
theorem hc1305611 : (K28Cubic.c1 : ZMod 305611) ≠ 0 := by decide
theorem hpExp305611 : ¬ 305611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305633 : Nat.Prime 305633 := by norm_num
theorem hc1305633 : (K28Cubic.c1 : ZMod 305633) ≠ 0 := by decide
theorem hpExp305633 : ¬ 305633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305717 : Nat.Prime 305717 := by norm_num
theorem hc1305717 : (K28Cubic.c1 : ZMod 305717) ≠ 0 := by decide
theorem hpExp305717 : ¬ 305717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305719 : Nat.Prime 305719 := by norm_num
theorem hc1305719 : (K28Cubic.c1 : ZMod 305719) ≠ 0 := by decide
theorem hpExp305719 : ¬ 305719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305743 : Nat.Prime 305743 := by norm_num
theorem hc1305743 : (K28Cubic.c1 : ZMod 305743) ≠ 0 := by decide
theorem hpExp305743 : ¬ 305743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305749 : Nat.Prime 305749 := by norm_num
theorem hc1305749 : (K28Cubic.c1 : ZMod 305749) ≠ 0 := by decide
theorem hpExp305749 : ¬ 305749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305771 : Nat.Prime 305771 := by norm_num
theorem hc1305771 : (K28Cubic.c1 : ZMod 305771) ≠ 0 := by decide
theorem hpExp305771 : ¬ 305771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305783 : Nat.Prime 305783 := by norm_num
theorem hc1305783 : (K28Cubic.c1 : ZMod 305783) ≠ 0 := by decide
theorem hpExp305783 : ¬ 305783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305857 : Nat.Prime 305857 := by norm_num
theorem hc1305857 : (K28Cubic.c1 : ZMod 305857) ≠ 0 := by decide
theorem hpExp305857 : ¬ 305857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305861 : Nat.Prime 305861 := by norm_num
theorem hc1305861 : (K28Cubic.c1 : ZMod 305861) ≠ 0 := by decide
theorem hpExp305861 : ¬ 305861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp305999 : Nat.Prime 305999 := by norm_num
theorem hc1305999 : (K28Cubic.c1 : ZMod 305999) ≠ 0 := by decide
theorem hpExp305999 : ¬ 305999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 305999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306011 : Nat.Prime 306011 := by norm_num
theorem hc1306011 : (K28Cubic.c1 : ZMod 306011) ≠ 0 := by decide
theorem hpExp306011 : ¬ 306011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306029 : Nat.Prime 306029 := by norm_num
theorem hc1306029 : (K28Cubic.c1 : ZMod 306029) ≠ 0 := by decide
theorem hpExp306029 : ¬ 306029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306041 : Nat.Prime 306041 := by norm_num
theorem hc1306041 : (K28Cubic.c1 : ZMod 306041) ≠ 0 := by decide
theorem hpExp306041 : ¬ 306041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306083 : Nat.Prime 306083 := by norm_num
theorem hc1306083 : (K28Cubic.c1 : ZMod 306083) ≠ 0 := by decide
theorem hpExp306083 : ¬ 306083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306133 : Nat.Prime 306133 := by norm_num
theorem hc1306133 : (K28Cubic.c1 : ZMod 306133) ≠ 0 := by decide
theorem hpExp306133 : ¬ 306133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306149 : Nat.Prime 306149 := by norm_num
theorem hc1306149 : (K28Cubic.c1 : ZMod 306149) ≠ 0 := by decide
theorem hpExp306149 : ¬ 306149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306157 : Nat.Prime 306157 := by norm_num
theorem hc1306157 : (K28Cubic.c1 : ZMod 306157) ≠ 0 := by decide
theorem hpExp306157 : ¬ 306157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306169 : Nat.Prime 306169 := by norm_num
theorem hc1306169 : (K28Cubic.c1 : ZMod 306169) ≠ 0 := by decide
theorem hpExp306169 : ¬ 306169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306191 : Nat.Prime 306191 := by norm_num
theorem hc1306191 : (K28Cubic.c1 : ZMod 306191) ≠ 0 := by decide
theorem hpExp306191 : ¬ 306191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306193 : Nat.Prime 306193 := by norm_num
theorem hc1306193 : (K28Cubic.c1 : ZMod 306193) ≠ 0 := by decide
theorem hpExp306193 : ¬ 306193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306239 : Nat.Prime 306239 := by norm_num
theorem hc1306239 : (K28Cubic.c1 : ZMod 306239) ≠ 0 := by decide
theorem hpExp306239 : ¬ 306239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306247 : Nat.Prime 306247 := by norm_num
theorem hc1306247 : (K28Cubic.c1 : ZMod 306247) ≠ 0 := by decide
theorem hpExp306247 : ¬ 306247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306253 : Nat.Prime 306253 := by norm_num
theorem hc1306253 : (K28Cubic.c1 : ZMod 306253) ≠ 0 := by decide
theorem hpExp306253 : ¬ 306253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306259 : Nat.Prime 306259 := by norm_num
theorem hc1306259 : (K28Cubic.c1 : ZMod 306259) ≠ 0 := by decide
theorem hpExp306259 : ¬ 306259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306329 : Nat.Prime 306329 := by norm_num
theorem hc1306329 : (K28Cubic.c1 : ZMod 306329) ≠ 0 := by decide
theorem hpExp306329 : ¬ 306329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306331 : Nat.Prime 306331 := by norm_num
theorem hc1306331 : (K28Cubic.c1 : ZMod 306331) ≠ 0 := by decide
theorem hpExp306331 : ¬ 306331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306347 : Nat.Prime 306347 := by norm_num
theorem hc1306347 : (K28Cubic.c1 : ZMod 306347) ≠ 0 := by decide
theorem hpExp306347 : ¬ 306347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306349 : Nat.Prime 306349 := by norm_num
theorem hc1306349 : (K28Cubic.c1 : ZMod 306349) ≠ 0 := by decide
theorem hpExp306349 : ¬ 306349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306359 : Nat.Prime 306359 := by norm_num
theorem hc1306359 : (K28Cubic.c1 : ZMod 306359) ≠ 0 := by decide
theorem hpExp306359 : ¬ 306359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306367 : Nat.Prime 306367 := by norm_num
theorem hc1306367 : (K28Cubic.c1 : ZMod 306367) ≠ 0 := by decide
theorem hpExp306367 : ¬ 306367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306377 : Nat.Prime 306377 := by norm_num
theorem hc1306377 : (K28Cubic.c1 : ZMod 306377) ≠ 0 := by decide
theorem hpExp306377 : ¬ 306377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306389 : Nat.Prime 306389 := by norm_num
theorem hc1306389 : (K28Cubic.c1 : ZMod 306389) ≠ 0 := by decide
theorem hpExp306389 : ¬ 306389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306407 : Nat.Prime 306407 := by norm_num
theorem hc1306407 : (K28Cubic.c1 : ZMod 306407) ≠ 0 := by decide
theorem hpExp306407 : ¬ 306407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306419 : Nat.Prime 306419 := by norm_num
theorem hc1306419 : (K28Cubic.c1 : ZMod 306419) ≠ 0 := by decide
theorem hpExp306419 : ¬ 306419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306421 : Nat.Prime 306421 := by norm_num
theorem hc1306421 : (K28Cubic.c1 : ZMod 306421) ≠ 0 := by decide
theorem hpExp306421 : ¬ 306421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306457 : Nat.Prime 306457 := by norm_num
theorem hc1306457 : (K28Cubic.c1 : ZMod 306457) ≠ 0 := by decide
theorem hpExp306457 : ¬ 306457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306491 : Nat.Prime 306491 := by norm_num
theorem hc1306491 : (K28Cubic.c1 : ZMod 306491) ≠ 0 := by decide
theorem hpExp306491 : ¬ 306491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306503 : Nat.Prime 306503 := by norm_num
theorem hc1306503 : (K28Cubic.c1 : ZMod 306503) ≠ 0 := by decide
theorem hpExp306503 : ¬ 306503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306511 : Nat.Prime 306511 := by norm_num
theorem hc1306511 : (K28Cubic.c1 : ZMod 306511) ≠ 0 := by decide
theorem hpExp306511 : ¬ 306511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306517 : Nat.Prime 306517 := by norm_num
theorem hc1306517 : (K28Cubic.c1 : ZMod 306517) ≠ 0 := by decide
theorem hpExp306517 : ¬ 306517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306563 : Nat.Prime 306563 := by norm_num
theorem hc1306563 : (K28Cubic.c1 : ZMod 306563) ≠ 0 := by decide
theorem hpExp306563 : ¬ 306563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306589 : Nat.Prime 306589 := by norm_num
theorem hc1306589 : (K28Cubic.c1 : ZMod 306589) ≠ 0 := by decide
theorem hpExp306589 : ¬ 306589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306643 : Nat.Prime 306643 := by norm_num
theorem hc1306643 : (K28Cubic.c1 : ZMod 306643) ≠ 0 := by decide
theorem hpExp306643 : ¬ 306643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306689 : Nat.Prime 306689 := by norm_num
theorem hc1306689 : (K28Cubic.c1 : ZMod 306689) ≠ 0 := by decide
theorem hpExp306689 : ¬ 306689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306701 : Nat.Prime 306701 := by norm_num
theorem hc1306701 : (K28Cubic.c1 : ZMod 306701) ≠ 0 := by decide
theorem hpExp306701 : ¬ 306701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306707 : Nat.Prime 306707 := by norm_num
theorem hc1306707 : (K28Cubic.c1 : ZMod 306707) ≠ 0 := by decide
theorem hpExp306707 : ¬ 306707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306749 : Nat.Prime 306749 := by norm_num
theorem hc1306749 : (K28Cubic.c1 : ZMod 306749) ≠ 0 := by decide
theorem hpExp306749 : ¬ 306749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306763 : Nat.Prime 306763 := by norm_num
theorem hc1306763 : (K28Cubic.c1 : ZMod 306763) ≠ 0 := by decide
theorem hpExp306763 : ¬ 306763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306781 : Nat.Prime 306781 := by norm_num
theorem hc1306781 : (K28Cubic.c1 : ZMod 306781) ≠ 0 := by decide
theorem hpExp306781 : ¬ 306781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306809 : Nat.Prime 306809 := by norm_num
theorem hc1306809 : (K28Cubic.c1 : ZMod 306809) ≠ 0 := by decide
theorem hpExp306809 : ¬ 306809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306821 : Nat.Prime 306821 := by norm_num
theorem hc1306821 : (K28Cubic.c1 : ZMod 306821) ≠ 0 := by decide
theorem hpExp306821 : ¬ 306821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306827 : Nat.Prime 306827 := by norm_num
theorem hc1306827 : (K28Cubic.c1 : ZMod 306827) ≠ 0 := by decide
theorem hpExp306827 : ¬ 306827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306847 : Nat.Prime 306847 := by norm_num
theorem hc1306847 : (K28Cubic.c1 : ZMod 306847) ≠ 0 := by decide
theorem hpExp306847 : ¬ 306847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306853 : Nat.Prime 306853 := by norm_num
theorem hc1306853 : (K28Cubic.c1 : ZMod 306853) ≠ 0 := by decide
theorem hpExp306853 : ¬ 306853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306871 : Nat.Prime 306871 := by norm_num
theorem hc1306871 : (K28Cubic.c1 : ZMod 306871) ≠ 0 := by decide
theorem hpExp306871 : ¬ 306871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306877 : Nat.Prime 306877 := by norm_num
theorem hc1306877 : (K28Cubic.c1 : ZMod 306877) ≠ 0 := by decide
theorem hpExp306877 : ¬ 306877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306893 : Nat.Prime 306893 := by norm_num
theorem hc1306893 : (K28Cubic.c1 : ZMod 306893) ≠ 0 := by decide
theorem hpExp306893 : ¬ 306893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306899 : Nat.Prime 306899 := by norm_num
theorem hc1306899 : (K28Cubic.c1 : ZMod 306899) ≠ 0 := by decide
theorem hpExp306899 : ¬ 306899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306913 : Nat.Prime 306913 := by norm_num
theorem hc1306913 : (K28Cubic.c1 : ZMod 306913) ≠ 0 := by decide
theorem hpExp306913 : ¬ 306913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306919 : Nat.Prime 306919 := by norm_num
theorem hc1306919 : (K28Cubic.c1 : ZMod 306919) ≠ 0 := by decide
theorem hpExp306919 : ¬ 306919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306941 : Nat.Prime 306941 := by norm_num
theorem hc1306941 : (K28Cubic.c1 : ZMod 306941) ≠ 0 := by decide
theorem hpExp306941 : ¬ 306941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306947 : Nat.Prime 306947 := by norm_num
theorem hc1306947 : (K28Cubic.c1 : ZMod 306947) ≠ 0 := by decide
theorem hpExp306947 : ¬ 306947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306949 : Nat.Prime 306949 := by norm_num
theorem hc1306949 : (K28Cubic.c1 : ZMod 306949) ≠ 0 := by decide
theorem hpExp306949 : ¬ 306949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306953 : Nat.Prime 306953 := by norm_num
theorem hc1306953 : (K28Cubic.c1 : ZMod 306953) ≠ 0 := by decide
theorem hpExp306953 : ¬ 306953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp306991 : Nat.Prime 306991 := by norm_num
theorem hc1306991 : (K28Cubic.c1 : ZMod 306991) ≠ 0 := by decide
theorem hpExp306991 : ¬ 306991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 306991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307019 : Nat.Prime 307019 := by norm_num
theorem hc1307019 : (K28Cubic.c1 : ZMod 307019) ≠ 0 := by decide
theorem hpExp307019 : ¬ 307019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307031 : Nat.Prime 307031 := by norm_num
theorem hc1307031 : (K28Cubic.c1 : ZMod 307031) ≠ 0 := by decide
theorem hpExp307031 : ¬ 307031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307033 : Nat.Prime 307033 := by norm_num
theorem hc1307033 : (K28Cubic.c1 : ZMod 307033) ≠ 0 := by decide
theorem hpExp307033 : ¬ 307033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307067 : Nat.Prime 307067 := by norm_num
theorem hc1307067 : (K28Cubic.c1 : ZMod 307067) ≠ 0 := by decide
theorem hpExp307067 : ¬ 307067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307091 : Nat.Prime 307091 := by norm_num
theorem hc1307091 : (K28Cubic.c1 : ZMod 307091) ≠ 0 := by decide
theorem hpExp307091 : ¬ 307091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307093 : Nat.Prime 307093 := by norm_num
theorem hc1307093 : (K28Cubic.c1 : ZMod 307093) ≠ 0 := by decide
theorem hpExp307093 : ¬ 307093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307121 : Nat.Prime 307121 := by norm_num
theorem hc1307121 : (K28Cubic.c1 : ZMod 307121) ≠ 0 := by decide
theorem hpExp307121 : ¬ 307121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307129 : Nat.Prime 307129 := by norm_num
theorem hc1307129 : (K28Cubic.c1 : ZMod 307129) ≠ 0 := by decide
theorem hpExp307129 : ¬ 307129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307147 : Nat.Prime 307147 := by norm_num
theorem hc1307147 : (K28Cubic.c1 : ZMod 307147) ≠ 0 := by decide
theorem hpExp307147 : ¬ 307147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307169 : Nat.Prime 307169 := by norm_num
theorem hc1307169 : (K28Cubic.c1 : ZMod 307169) ≠ 0 := by decide
theorem hpExp307169 : ¬ 307169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307171 : Nat.Prime 307171 := by norm_num
theorem hc1307171 : (K28Cubic.c1 : ZMod 307171) ≠ 0 := by decide
theorem hpExp307171 : ¬ 307171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307187 : Nat.Prime 307187 := by norm_num
theorem hc1307187 : (K28Cubic.c1 : ZMod 307187) ≠ 0 := by decide
theorem hpExp307187 : ¬ 307187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307189 : Nat.Prime 307189 := by norm_num
theorem hc1307189 : (K28Cubic.c1 : ZMod 307189) ≠ 0 := by decide
theorem hpExp307189 : ¬ 307189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307201 : Nat.Prime 307201 := by norm_num
theorem hc1307201 : (K28Cubic.c1 : ZMod 307201) ≠ 0 := by decide
theorem hpExp307201 : ¬ 307201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307243 : Nat.Prime 307243 := by norm_num
theorem hc1307243 : (K28Cubic.c1 : ZMod 307243) ≠ 0 := by decide
theorem hpExp307243 : ¬ 307243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307261 : Nat.Prime 307261 := by norm_num
theorem hc1307261 : (K28Cubic.c1 : ZMod 307261) ≠ 0 := by decide
theorem hpExp307261 : ¬ 307261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307273 : Nat.Prime 307273 := by norm_num
theorem hc1307273 : (K28Cubic.c1 : ZMod 307273) ≠ 0 := by decide
theorem hpExp307273 : ¬ 307273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307277 : Nat.Prime 307277 := by norm_num
theorem hc1307277 : (K28Cubic.c1 : ZMod 307277) ≠ 0 := by decide
theorem hpExp307277 : ¬ 307277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307289 : Nat.Prime 307289 := by norm_num
theorem hc1307289 : (K28Cubic.c1 : ZMod 307289) ≠ 0 := by decide
theorem hpExp307289 : ¬ 307289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307337 : Nat.Prime 307337 := by norm_num
theorem hc1307337 : (K28Cubic.c1 : ZMod 307337) ≠ 0 := by decide
theorem hpExp307337 : ¬ 307337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307361 : Nat.Prime 307361 := by norm_num
theorem hc1307361 : (K28Cubic.c1 : ZMod 307361) ≠ 0 := by decide
theorem hpExp307361 : ¬ 307361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307367 : Nat.Prime 307367 := by norm_num
theorem hc1307367 : (K28Cubic.c1 : ZMod 307367) ≠ 0 := by decide
theorem hpExp307367 : ¬ 307367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307381 : Nat.Prime 307381 := by norm_num
theorem hc1307381 : (K28Cubic.c1 : ZMod 307381) ≠ 0 := by decide
theorem hpExp307381 : ¬ 307381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307399 : Nat.Prime 307399 := by norm_num
theorem hc1307399 : (K28Cubic.c1 : ZMod 307399) ≠ 0 := by decide
theorem hpExp307399 : ¬ 307399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307409 : Nat.Prime 307409 := by norm_num
theorem hc1307409 : (K28Cubic.c1 : ZMod 307409) ≠ 0 := by decide
theorem hpExp307409 : ¬ 307409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307423 : Nat.Prime 307423 := by norm_num
theorem hc1307423 : (K28Cubic.c1 : ZMod 307423) ≠ 0 := by decide
theorem hpExp307423 : ¬ 307423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307451 : Nat.Prime 307451 := by norm_num
theorem hc1307451 : (K28Cubic.c1 : ZMod 307451) ≠ 0 := by decide
theorem hpExp307451 : ¬ 307451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307481 : Nat.Prime 307481 := by norm_num
theorem hc1307481 : (K28Cubic.c1 : ZMod 307481) ≠ 0 := by decide
theorem hpExp307481 : ¬ 307481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307523 : Nat.Prime 307523 := by norm_num
theorem hc1307523 : (K28Cubic.c1 : ZMod 307523) ≠ 0 := by decide
theorem hpExp307523 : ¬ 307523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307529 : Nat.Prime 307529 := by norm_num
theorem hc1307529 : (K28Cubic.c1 : ZMod 307529) ≠ 0 := by decide
theorem hpExp307529 : ¬ 307529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307537 : Nat.Prime 307537 := by norm_num
theorem hc1307537 : (K28Cubic.c1 : ZMod 307537) ≠ 0 := by decide
theorem hpExp307537 : ¬ 307537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307577 : Nat.Prime 307577 := by norm_num
theorem hc1307577 : (K28Cubic.c1 : ZMod 307577) ≠ 0 := by decide
theorem hpExp307577 : ¬ 307577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307583 : Nat.Prime 307583 := by norm_num
theorem hc1307583 : (K28Cubic.c1 : ZMod 307583) ≠ 0 := by decide
theorem hpExp307583 : ¬ 307583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307589 : Nat.Prime 307589 := by norm_num
theorem hc1307589 : (K28Cubic.c1 : ZMod 307589) ≠ 0 := by decide
theorem hpExp307589 : ¬ 307589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307633 : Nat.Prime 307633 := by norm_num
theorem hc1307633 : (K28Cubic.c1 : ZMod 307633) ≠ 0 := by decide
theorem hpExp307633 : ¬ 307633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307651 : Nat.Prime 307651 := by norm_num
theorem hc1307651 : (K28Cubic.c1 : ZMod 307651) ≠ 0 := by decide
theorem hpExp307651 : ¬ 307651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307687 : Nat.Prime 307687 := by norm_num
theorem hc1307687 : (K28Cubic.c1 : ZMod 307687) ≠ 0 := by decide
theorem hpExp307687 : ¬ 307687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307691 : Nat.Prime 307691 := by norm_num
theorem hc1307691 : (K28Cubic.c1 : ZMod 307691) ≠ 0 := by decide
theorem hpExp307691 : ¬ 307691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307711 : Nat.Prime 307711 := by norm_num
theorem hc1307711 : (K28Cubic.c1 : ZMod 307711) ≠ 0 := by decide
theorem hpExp307711 : ¬ 307711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307759 : Nat.Prime 307759 := by norm_num
theorem hc1307759 : (K28Cubic.c1 : ZMod 307759) ≠ 0 := by decide
theorem hpExp307759 : ¬ 307759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307817 : Nat.Prime 307817 := by norm_num
theorem hc1307817 : (K28Cubic.c1 : ZMod 307817) ≠ 0 := by decide
theorem hpExp307817 : ¬ 307817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307823 : Nat.Prime 307823 := by norm_num
theorem hc1307823 : (K28Cubic.c1 : ZMod 307823) ≠ 0 := by decide
theorem hpExp307823 : ¬ 307823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307831 : Nat.Prime 307831 := by norm_num
theorem hc1307831 : (K28Cubic.c1 : ZMod 307831) ≠ 0 := by decide
theorem hpExp307831 : ¬ 307831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307859 : Nat.Prime 307859 := by norm_num
theorem hc1307859 : (K28Cubic.c1 : ZMod 307859) ≠ 0 := by decide
theorem hpExp307859 : ¬ 307859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307871 : Nat.Prime 307871 := by norm_num
theorem hc1307871 : (K28Cubic.c1 : ZMod 307871) ≠ 0 := by decide
theorem hpExp307871 : ¬ 307871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307873 : Nat.Prime 307873 := by norm_num
theorem hc1307873 : (K28Cubic.c1 : ZMod 307873) ≠ 0 := by decide
theorem hpExp307873 : ¬ 307873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307891 : Nat.Prime 307891 := by norm_num
theorem hc1307891 : (K28Cubic.c1 : ZMod 307891) ≠ 0 := by decide
theorem hpExp307891 : ¬ 307891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307919 : Nat.Prime 307919 := by norm_num
theorem hc1307919 : (K28Cubic.c1 : ZMod 307919) ≠ 0 := by decide
theorem hpExp307919 : ¬ 307919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp307969 : Nat.Prime 307969 := by norm_num
theorem hc1307969 : (K28Cubic.c1 : ZMod 307969) ≠ 0 := by decide
theorem hpExp307969 : ¬ 307969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308003 : Nat.Prime 308003 := by norm_num
theorem hc1308003 : (K28Cubic.c1 : ZMod 308003) ≠ 0 := by decide
theorem hpExp308003 : ¬ 308003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308017 : Nat.Prime 308017 := by norm_num
theorem hc1308017 : (K28Cubic.c1 : ZMod 308017) ≠ 0 := by decide
theorem hpExp308017 : ¬ 308017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308027 : Nat.Prime 308027 := by norm_num
theorem hc1308027 : (K28Cubic.c1 : ZMod 308027) ≠ 0 := by decide
theorem hpExp308027 : ¬ 308027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308051 : Nat.Prime 308051 := by norm_num
theorem hc1308051 : (K28Cubic.c1 : ZMod 308051) ≠ 0 := by decide
theorem hpExp308051 : ¬ 308051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308081 : Nat.Prime 308081 := by norm_num
theorem hc1308081 : (K28Cubic.c1 : ZMod 308081) ≠ 0 := by decide
theorem hpExp308081 : ¬ 308081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308093 : Nat.Prime 308093 := by norm_num
theorem hc1308093 : (K28Cubic.c1 : ZMod 308093) ≠ 0 := by decide
theorem hpExp308093 : ¬ 308093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308101 : Nat.Prime 308101 := by norm_num
theorem hc1308101 : (K28Cubic.c1 : ZMod 308101) ≠ 0 := by decide
theorem hpExp308101 : ¬ 308101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308129 : Nat.Prime 308129 := by norm_num
theorem hc1308129 : (K28Cubic.c1 : ZMod 308129) ≠ 0 := by decide
theorem hpExp308129 : ¬ 308129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308137 : Nat.Prime 308137 := by norm_num
theorem hc1308137 : (K28Cubic.c1 : ZMod 308137) ≠ 0 := by decide
theorem hpExp308137 : ¬ 308137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308149 : Nat.Prime 308149 := by norm_num
theorem hc1308149 : (K28Cubic.c1 : ZMod 308149) ≠ 0 := by decide
theorem hpExp308149 : ¬ 308149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308153 : Nat.Prime 308153 := by norm_num
theorem hc1308153 : (K28Cubic.c1 : ZMod 308153) ≠ 0 := by decide
theorem hpExp308153 : ¬ 308153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308219 : Nat.Prime 308219 := by norm_num
theorem hc1308219 : (K28Cubic.c1 : ZMod 308219) ≠ 0 := by decide
theorem hpExp308219 : ¬ 308219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block26368

/-- Raw-root certificates 26368 through 26623; original columns are stored explicitly. -/
def cert26368 : Fin 256 → RootCert := ![
  { original := ⟨26385, by norm_num⟩, p := 304867, hp := Block26368.hp304867, r := 152314, t := 149098, hrt := by decide, hc1 := Block26368.hc1304867, hpExp := Block26368.hpExp304867, ht := by decide },
  { original := ⟨26386, by norm_num⟩, p := 304879, hp := Block26368.hp304879, r := 172029, t := 237488, hrt := by decide, hc1 := Block26368.hc1304879, hpExp := Block26368.hpExp304879, ht := by decide },
  { original := ⟨26387, by norm_num⟩, p := 304903, hp := Block26368.hp304903, r := 49843, t := 174994, hrt := by decide, hc1 := Block26368.hc1304903, hpExp := Block26368.hpExp304903, ht := by decide },
  { original := ⟨26388, by norm_num⟩, p := 304907, hp := Block26368.hp304907, r := 108516, t := 215355, hrt := by decide, hc1 := Block26368.hc1304907, hpExp := Block26368.hpExp304907, ht := by decide },
  { original := ⟨26389, by norm_num⟩, p := 304907, hp := Block26368.hp304907, r := 134104, t := 122439, hrt := by decide, hc1 := Block26368.hc1304907, hpExp := Block26368.hpExp304907, ht := by decide },
  { original := ⟨26390, by norm_num⟩, p := 304907, hp := Block26368.hp304907, r := 192801, t := 272020, hrt := by decide, hc1 := Block26368.hc1304907, hpExp := Block26368.hpExp304907, ht := by decide },
  { original := ⟨26391, by norm_num⟩, p := 304933, hp := Block26368.hp304933, r := 254242, t := 30451, hrt := by decide, hc1 := Block26368.hc1304933, hpExp := Block26368.hpExp304933, ht := by decide },
  { original := ⟨26392, by norm_num⟩, p := 304937, hp := Block26368.hp304937, r := 60678, t := 41768, hrt := by decide, hc1 := Block26368.hc1304937, hpExp := Block26368.hpExp304937, ht := by decide },
  { original := ⟨26393, by norm_num⟩, p := 304943, hp := Block26368.hp304943, r := 138707, t := 4345, hrt := by decide, hc1 := Block26368.hc1304943, hpExp := Block26368.hpExp304943, ht := by decide },
  { original := ⟨26394, by norm_num⟩, p := 304943, hp := Block26368.hp304943, r := 194014, t := 110799, hrt := by decide, hc1 := Block26368.hc1304943, hpExp := Block26368.hpExp304943, ht := by decide },
  { original := ⟨26395, by norm_num⟩, p := 304943, hp := Block26368.hp304943, r := 270515, t := 189799, hrt := by decide, hc1 := Block26368.hc1304943, hpExp := Block26368.hpExp304943, ht := by decide },
  { original := ⟨26396, by norm_num⟩, p := 304949, hp := Block26368.hp304949, r := 138821, t := 114862, hrt := by decide, hc1 := Block26368.hc1304949, hpExp := Block26368.hpExp304949, ht := by decide },
  { original := ⟨26397, by norm_num⟩, p := 304961, hp := Block26368.hp304961, r := 125248, t := 173824, hrt := by decide, hc1 := Block26368.hc1304961, hpExp := Block26368.hpExp304961, ht := by decide },
  { original := ⟨26398, by norm_num⟩, p := 304961, hp := Block26368.hp304961, r := 128650, t := 112868, hrt := by decide, hc1 := Block26368.hc1304961, hpExp := Block26368.hpExp304961, ht := by decide },
  { original := ⟨26399, by norm_num⟩, p := 304961, hp := Block26368.hp304961, r := 267639, t := 18269, hrt := by decide, hc1 := Block26368.hc1304961, hpExp := Block26368.hpExp304961, ht := by decide },
  { original := ⟨26400, by norm_num⟩, p := 304979, hp := Block26368.hp304979, r := 262878, t := 86242, hrt := by decide, hc1 := Block26368.hc1304979, hpExp := Block26368.hpExp304979, ht := by decide },
  { original := ⟨26401, by norm_num⟩, p := 304981, hp := Block26368.hp304981, r := 90995, t := 223741, hrt := by decide, hc1 := Block26368.hc1304981, hpExp := Block26368.hpExp304981, ht := by decide },
  { original := ⟨26402, by norm_num⟩, p := 305017, hp := Block26368.hp305017, r := 147733, t := 1709, hrt := by decide, hc1 := Block26368.hc1305017, hpExp := Block26368.hpExp305017, ht := by decide },
  { original := ⟨26403, by norm_num⟩, p := 305017, hp := Block26368.hp305017, r := 150626, t := 204608, hrt := by decide, hc1 := Block26368.hc1305017, hpExp := Block26368.hpExp305017, ht := by decide },
  { original := ⟨26404, by norm_num⟩, p := 305017, hp := Block26368.hp305017, r := 207779, t := 98700, hrt := by decide, hc1 := Block26368.hc1305017, hpExp := Block26368.hpExp305017, ht := by decide },
  { original := ⟨26405, by norm_num⟩, p := 305021, hp := Block26368.hp305021, r := 13545, t := 290168, hrt := by decide, hc1 := Block26368.hc1305021, hpExp := Block26368.hpExp305021, ht := by decide },
  { original := ⟨26406, by norm_num⟩, p := 305069, hp := Block26368.hp305069, r := 17831, t := 295862, hrt := by decide, hc1 := Block26368.hc1305069, hpExp := Block26368.hpExp305069, ht := by decide },
  { original := ⟨26407, by norm_num⟩, p := 305069, hp := Block26368.hp305069, r := 233648, t := 141156, hrt := by decide, hc1 := Block26368.hc1305069, hpExp := Block26368.hpExp305069, ht := by decide },
  { original := ⟨26408, by norm_num⟩, p := 305069, hp := Block26368.hp305069, r := 303891, t := 173120, hrt := by decide, hc1 := Block26368.hc1305069, hpExp := Block26368.hpExp305069, ht := by decide },
  { original := ⟨26409, by norm_num⟩, p := 305101, hp := Block26368.hp305101, r := 133954, t := 38989, hrt := by decide, hc1 := Block26368.hc1305101, hpExp := Block26368.hpExp305101, ht := by decide },
  { original := ⟨26410, by norm_num⟩, p := 305101, hp := Block26368.hp305101, r := 264877, t := 110635, hrt := by decide, hc1 := Block26368.hc1305101, hpExp := Block26368.hpExp305101, ht := by decide },
  { original := ⟨26411, by norm_num⟩, p := 305101, hp := Block26368.hp305101, r := 268992, t := 155477, hrt := by decide, hc1 := Block26368.hc1305101, hpExp := Block26368.hpExp305101, ht := by decide },
  { original := ⟨26412, by norm_num⟩, p := 305111, hp := Block26368.hp305111, r := 299677, t := 38722, hrt := by decide, hc1 := Block26368.hc1305111, hpExp := Block26368.hpExp305111, ht := by decide },
  { original := ⟨26413, by norm_num⟩, p := 305113, hp := Block26368.hp305113, r := 188614, t := 27819, hrt := by decide, hc1 := Block26368.hc1305113, hpExp := Block26368.hpExp305113, ht := by decide },
  { original := ⟨26414, by norm_num⟩, p := 305119, hp := Block26368.hp305119, r := 87284, t := 25442, hrt := by decide, hc1 := Block26368.hc1305119, hpExp := Block26368.hpExp305119, ht := by decide },
  { original := ⟨26415, by norm_num⟩, p := 305143, hp := Block26368.hp305143, r := 294494, t := 264280, hrt := by decide, hc1 := Block26368.hc1305143, hpExp := Block26368.hpExp305143, ht := by decide },
  { original := ⟨26416, by norm_num⟩, p := 305147, hp := Block26368.hp305147, r := 129907, t := 265837, hrt := by decide, hc1 := Block26368.hc1305147, hpExp := Block26368.hpExp305147, ht := by decide },
  { original := ⟨26417, by norm_num⟩, p := 305147, hp := Block26368.hp305147, r := 203553, t := 6222, hrt := by decide, hc1 := Block26368.hc1305147, hpExp := Block26368.hpExp305147, ht := by decide },
  { original := ⟨26418, by norm_num⟩, p := 305147, hp := Block26368.hp305147, r := 267810, t := 33088, hrt := by decide, hc1 := Block26368.hc1305147, hpExp := Block26368.hpExp305147, ht := by decide },
  { original := ⟨26419, by norm_num⟩, p := 305209, hp := Block26368.hp305209, r := 293704, t := 148033, hrt := by decide, hc1 := Block26368.hc1305209, hpExp := Block26368.hpExp305209, ht := by decide },
  { original := ⟨26420, by norm_num⟩, p := 305219, hp := Block26368.hp305219, r := 162460, t := 62245, hrt := by decide, hc1 := Block26368.hc1305219, hpExp := Block26368.hpExp305219, ht := by decide },
  { original := ⟨26421, by norm_num⟩, p := 305231, hp := Block26368.hp305231, r := 142119, t := 272014, hrt := by decide, hc1 := Block26368.hc1305231, hpExp := Block26368.hpExp305231, ht := by decide },
  { original := ⟨26422, by norm_num⟩, p := 305243, hp := Block26368.hp305243, r := 130832, t := 71226, hrt := by decide, hc1 := Block26368.hc1305243, hpExp := Block26368.hpExp305243, ht := by decide },
  { original := ⟨26423, by norm_num⟩, p := 305281, hp := Block26368.hp305281, r := 290926, t := 18213, hrt := by decide, hc1 := Block26368.hc1305281, hpExp := Block26368.hpExp305281, ht := by decide },
  { original := ⟨26424, by norm_num⟩, p := 305297, hp := Block26368.hp305297, r := 142434, t := 74006, hrt := by decide, hc1 := Block26368.hc1305297, hpExp := Block26368.hpExp305297, ht := by decide },
  { original := ⟨26425, by norm_num⟩, p := 305329, hp := Block26368.hp305329, r := 21259, t := 276060, hrt := by decide, hc1 := Block26368.hc1305329, hpExp := Block26368.hpExp305329, ht := by decide },
  { original := ⟨26426, by norm_num⟩, p := 305329, hp := Block26368.hp305329, r := 47107, t := 290103, hrt := by decide, hc1 := Block26368.hc1305329, hpExp := Block26368.hpExp305329, ht := by decide },
  { original := ⟨26427, by norm_num⟩, p := 305329, hp := Block26368.hp305329, r := 66235, t := 44495, hrt := by decide, hc1 := Block26368.hc1305329, hpExp := Block26368.hpExp305329, ht := by decide },
  { original := ⟨26428, by norm_num⟩, p := 305351, hp := Block26368.hp305351, r := 296057, t := 88259, hrt := by decide, hc1 := Block26368.hc1305351, hpExp := Block26368.hpExp305351, ht := by decide },
  { original := ⟨26429, by norm_num⟩, p := 305353, hp := Block26368.hp305353, r := 60811, t := 111124, hrt := by decide, hc1 := Block26368.hc1305353, hpExp := Block26368.hpExp305353, ht := by decide },
  { original := ⟨26430, by norm_num⟩, p := 305353, hp := Block26368.hp305353, r := 282645, t := 183440, hrt := by decide, hc1 := Block26368.hc1305353, hpExp := Block26368.hpExp305353, ht := by decide },
  { original := ⟨26431, by norm_num⟩, p := 305353, hp := Block26368.hp305353, r := 287534, t := 10789, hrt := by decide, hc1 := Block26368.hc1305353, hpExp := Block26368.hpExp305353, ht := by decide },
  { original := ⟨26432, by norm_num⟩, p := 305363, hp := Block26368.hp305363, r := 61037, t := 83698, hrt := by decide, hc1 := Block26368.hc1305363, hpExp := Block26368.hpExp305363, ht := by decide },
  { original := ⟨26433, by norm_num⟩, p := 305363, hp := Block26368.hp305363, r := 248879, t := 96234, hrt := by decide, hc1 := Block26368.hc1305363, hpExp := Block26368.hpExp305363, ht := by decide },
  { original := ⟨26434, by norm_num⟩, p := 305363, hp := Block26368.hp305363, r := 303305, t := 125431, hrt := by decide, hc1 := Block26368.hc1305363, hpExp := Block26368.hpExp305363, ht := by decide },
  { original := ⟨26435, by norm_num⟩, p := 305407, hp := Block26368.hp305407, r := 63839, t := 165418, hrt := by decide, hc1 := Block26368.hc1305407, hpExp := Block26368.hpExp305407, ht := by decide },
  { original := ⟨26436, by norm_num⟩, p := 305411, hp := Block26368.hp305411, r := 2637, t := 235325, hrt := by decide, hc1 := Block26368.hc1305411, hpExp := Block26368.hpExp305411, ht := by decide },
  { original := ⟨26437, by norm_num⟩, p := 305411, hp := Block26368.hp305411, r := 67693, t := 258653, hrt := by decide, hc1 := Block26368.hc1305411, hpExp := Block26368.hpExp305411, ht := by decide },
  { original := ⟨26438, by norm_num⟩, p := 305411, hp := Block26368.hp305411, r := 305249, t := 116844, hrt := by decide, hc1 := Block26368.hc1305411, hpExp := Block26368.hpExp305411, ht := by decide },
  { original := ⟨26439, by norm_num⟩, p := 305413, hp := Block26368.hp305413, r := 169311, t := 273858, hrt := by decide, hc1 := Block26368.hc1305413, hpExp := Block26368.hpExp305413, ht := by decide },
  { original := ⟨26440, by norm_num⟩, p := 305419, hp := Block26368.hp305419, r := 17647, t := 263724, hrt := by decide, hc1 := Block26368.hc1305419, hpExp := Block26368.hpExp305419, ht := by decide },
  { original := ⟨26441, by norm_num⟩, p := 305419, hp := Block26368.hp305419, r := 76797, t := 187090, hrt := by decide, hc1 := Block26368.hc1305419, hpExp := Block26368.hpExp305419, ht := by decide },
  { original := ⟨26442, by norm_num⟩, p := 305419, hp := Block26368.hp305419, r := 139224, t := 160024, hrt := by decide, hc1 := Block26368.hc1305419, hpExp := Block26368.hpExp305419, ht := by decide },
  { original := ⟨26443, by norm_num⟩, p := 305423, hp := Block26368.hp305423, r := 251336, t := 229348, hrt := by decide, hc1 := Block26368.hc1305423, hpExp := Block26368.hpExp305423, ht := by decide },
  { original := ⟨26444, by norm_num⟩, p := 305441, hp := Block26368.hp305441, r := 117431, t := 157758, hrt := by decide, hc1 := Block26368.hc1305441, hpExp := Block26368.hpExp305441, ht := by decide },
  { original := ⟨26445, by norm_num⟩, p := 305477, hp := Block26368.hp305477, r := 258223, t := 27291, hrt := by decide, hc1 := Block26368.hc1305477, hpExp := Block26368.hpExp305477, ht := by decide },
  { original := ⟨26446, by norm_num⟩, p := 305483, hp := Block26368.hp305483, r := 68121, t := 169943, hrt := by decide, hc1 := Block26368.hc1305483, hpExp := Block26368.hpExp305483, ht := by decide },
  { original := ⟨26447, by norm_num⟩, p := 305483, hp := Block26368.hp305483, r := 153699, t := 194595, hrt := by decide, hc1 := Block26368.hc1305483, hpExp := Block26368.hpExp305483, ht := by decide },
  { original := ⟨26448, by norm_num⟩, p := 305483, hp := Block26368.hp305483, r := 300449, t := 246428, hrt := by decide, hc1 := Block26368.hc1305483, hpExp := Block26368.hpExp305483, ht := by decide },
  { original := ⟨26449, by norm_num⟩, p := 305489, hp := Block26368.hp305489, r := 63655, t := 172943, hrt := by decide, hc1 := Block26368.hc1305489, hpExp := Block26368.hpExp305489, ht := by decide },
  { original := ⟨26450, by norm_num⟩, p := 305497, hp := Block26368.hp305497, r := 21105, t := 193796, hrt := by decide, hc1 := Block26368.hc1305497, hpExp := Block26368.hpExp305497, ht := by decide },
  { original := ⟨26451, by norm_num⟩, p := 305533, hp := Block26368.hp305533, r := 68181, t := 285092, hrt := by decide, hc1 := Block26368.hc1305533, hpExp := Block26368.hpExp305533, ht := by decide },
  { original := ⟨26452, by norm_num⟩, p := 305533, hp := Block26368.hp305533, r := 109973, t := 195565, hrt := by decide, hc1 := Block26368.hc1305533, hpExp := Block26368.hpExp305533, ht := by decide },
  { original := ⟨26453, by norm_num⟩, p := 305533, hp := Block26368.hp305533, r := 180280, t := 130409, hrt := by decide, hc1 := Block26368.hc1305533, hpExp := Block26368.hpExp305533, ht := by decide },
  { original := ⟨26454, by norm_num⟩, p := 305563, hp := Block26368.hp305563, r := 269890, t := 98114, hrt := by decide, hc1 := Block26368.hc1305563, hpExp := Block26368.hpExp305563, ht := by decide },
  { original := ⟨26455, by norm_num⟩, p := 305581, hp := Block26368.hp305581, r := 267700, t := 6732, hrt := by decide, hc1 := Block26368.hc1305581, hpExp := Block26368.hpExp305581, ht := by decide },
  { original := ⟨26456, by norm_num⟩, p := 305611, hp := Block26368.hp305611, r := 49213, t := 104576, hrt := by decide, hc1 := Block26368.hc1305611, hpExp := Block26368.hpExp305611, ht := by decide },
  { original := ⟨26457, by norm_num⟩, p := 305633, hp := Block26368.hp305633, r := 43351, t := 238836, hrt := by decide, hc1 := Block26368.hc1305633, hpExp := Block26368.hpExp305633, ht := by decide },
  { original := ⟨26458, by norm_num⟩, p := 305717, hp := Block26368.hp305717, r := 132637, t := 248462, hrt := by decide, hc1 := Block26368.hc1305717, hpExp := Block26368.hpExp305717, ht := by decide },
  { original := ⟨26459, by norm_num⟩, p := 305719, hp := Block26368.hp305719, r := 269109, t := 215447, hrt := by decide, hc1 := Block26368.hc1305719, hpExp := Block26368.hpExp305719, ht := by decide },
  { original := ⟨26460, by norm_num⟩, p := 305743, hp := Block26368.hp305743, r := 233180, t := 172907, hrt := by decide, hc1 := Block26368.hc1305743, hpExp := Block26368.hpExp305743, ht := by decide },
  { original := ⟨26461, by norm_num⟩, p := 305749, hp := Block26368.hp305749, r := 137742, t := 290344, hrt := by decide, hc1 := Block26368.hc1305749, hpExp := Block26368.hpExp305749, ht := by decide },
  { original := ⟨26462, by norm_num⟩, p := 305749, hp := Block26368.hp305749, r := 202963, t := 261946, hrt := by decide, hc1 := Block26368.hc1305749, hpExp := Block26368.hpExp305749, ht := by decide },
  { original := ⟨26463, by norm_num⟩, p := 305749, hp := Block26368.hp305749, r := 296903, t := 59208, hrt := by decide, hc1 := Block26368.hc1305749, hpExp := Block26368.hpExp305749, ht := by decide },
  { original := ⟨26464, by norm_num⟩, p := 305771, hp := Block26368.hp305771, r := 270523, t := 214949, hrt := by decide, hc1 := Block26368.hc1305771, hpExp := Block26368.hpExp305771, ht := by decide },
  { original := ⟨26465, by norm_num⟩, p := 305783, hp := Block26368.hp305783, r := 71952, t := 15124, hrt := by decide, hc1 := Block26368.hc1305783, hpExp := Block26368.hpExp305783, ht := by decide },
  { original := ⟨26466, by norm_num⟩, p := 305857, hp := Block26368.hp305857, r := 46336, t := 119365, hrt := by decide, hc1 := Block26368.hc1305857, hpExp := Block26368.hpExp305857, ht := by decide },
  { original := ⟨26467, by norm_num⟩, p := 305857, hp := Block26368.hp305857, r := 216010, t := 237019, hrt := by decide, hc1 := Block26368.hc1305857, hpExp := Block26368.hpExp305857, ht := by decide },
  { original := ⟨26468, by norm_num⟩, p := 305857, hp := Block26368.hp305857, r := 216322, t := 255330, hrt := by decide, hc1 := Block26368.hc1305857, hpExp := Block26368.hpExp305857, ht := by decide },
  { original := ⟨26469, by norm_num⟩, p := 305861, hp := Block26368.hp305861, r := 2812, t := 75643, hrt := by decide, hc1 := Block26368.hc1305861, hpExp := Block26368.hpExp305861, ht := by decide },
  { original := ⟨26470, by norm_num⟩, p := 305999, hp := Block26368.hp305999, r := 158255, t := 56044, hrt := by decide, hc1 := Block26368.hc1305999, hpExp := Block26368.hpExp305999, ht := by decide },
  { original := ⟨26471, by norm_num⟩, p := 306011, hp := Block26368.hp306011, r := 23903, t := 29479, hrt := by decide, hc1 := Block26368.hc1306011, hpExp := Block26368.hpExp306011, ht := by decide },
  { original := ⟨26472, by norm_num⟩, p := 306029, hp := Block26368.hp306029, r := 66664, t := 287302, hrt := by decide, hc1 := Block26368.hc1306029, hpExp := Block26368.hpExp306029, ht := by decide },
  { original := ⟨26473, by norm_num⟩, p := 306041, hp := Block26368.hp306041, r := 183562, t := 43747, hrt := by decide, hc1 := Block26368.hc1306041, hpExp := Block26368.hpExp306041, ht := by decide },
  { original := ⟨26474, by norm_num⟩, p := 306083, hp := Block26368.hp306083, r := 5618, t := 79703, hrt := by decide, hc1 := Block26368.hc1306083, hpExp := Block26368.hpExp306083, ht := by decide },
  { original := ⟨26475, by norm_num⟩, p := 306133, hp := Block26368.hp306133, r := 106621, t := 50712, hrt := by decide, hc1 := Block26368.hc1306133, hpExp := Block26368.hpExp306133, ht := by decide },
  { original := ⟨26476, by norm_num⟩, p := 306133, hp := Block26368.hp306133, r := 174144, t := 67140, hrt := by decide, hc1 := Block26368.hc1306133, hpExp := Block26368.hpExp306133, ht := by decide },
  { original := ⟨26477, by norm_num⟩, p := 306133, hp := Block26368.hp306133, r := 228423, t := 188281, hrt := by decide, hc1 := Block26368.hc1306133, hpExp := Block26368.hpExp306133, ht := by decide },
  { original := ⟨26478, by norm_num⟩, p := 306149, hp := Block26368.hp306149, r := 288782, t := 204269, hrt := by decide, hc1 := Block26368.hc1306149, hpExp := Block26368.hpExp306149, ht := by decide },
  { original := ⟨26479, by norm_num⟩, p := 306157, hp := Block26368.hp306157, r := 21224, t := 223038, hrt := by decide, hc1 := Block26368.hc1306157, hpExp := Block26368.hpExp306157, ht := by decide },
  { original := ⟨26480, by norm_num⟩, p := 306169, hp := Block26368.hp306169, r := 107971, t := 116637, hrt := by decide, hc1 := Block26368.hc1306169, hpExp := Block26368.hpExp306169, ht := by decide },
  { original := ⟨26481, by norm_num⟩, p := 306191, hp := Block26368.hp306191, r := 173078, t := 286087, hrt := by decide, hc1 := Block26368.hc1306191, hpExp := Block26368.hpExp306191, ht := by decide },
  { original := ⟨26482, by norm_num⟩, p := 306191, hp := Block26368.hp306191, r := 181184, t := 134846, hrt := by decide, hc1 := Block26368.hc1306191, hpExp := Block26368.hpExp306191, ht := by decide },
  { original := ⟨26483, by norm_num⟩, p := 306191, hp := Block26368.hp306191, r := 194721, t := 191449, hrt := by decide, hc1 := Block26368.hc1306191, hpExp := Block26368.hpExp306191, ht := by decide },
  { original := ⟨26484, by norm_num⟩, p := 306193, hp := Block26368.hp306193, r := 113034, t := 213647, hrt := by decide, hc1 := Block26368.hc1306193, hpExp := Block26368.hpExp306193, ht := by decide },
  { original := ⟨26485, by norm_num⟩, p := 306239, hp := Block26368.hp306239, r := 59362, t := 91147, hrt := by decide, hc1 := Block26368.hc1306239, hpExp := Block26368.hpExp306239, ht := by decide },
  { original := ⟨26486, by norm_num⟩, p := 306247, hp := Block26368.hp306247, r := 69564, t := 183880, hrt := by decide, hc1 := Block26368.hc1306247, hpExp := Block26368.hpExp306247, ht := by decide },
  { original := ⟨26487, by norm_num⟩, p := 306253, hp := Block26368.hp306253, r := 46419, t := 1362, hrt := by decide, hc1 := Block26368.hc1306253, hpExp := Block26368.hpExp306253, ht := by decide },
  { original := ⟨26488, by norm_num⟩, p := 306259, hp := Block26368.hp306259, r := 103282, t := 61835, hrt := by decide, hc1 := Block26368.hc1306259, hpExp := Block26368.hpExp306259, ht := by decide },
  { original := ⟨26489, by norm_num⟩, p := 306259, hp := Block26368.hp306259, r := 177725, t := 86462, hrt := by decide, hc1 := Block26368.hc1306259, hpExp := Block26368.hpExp306259, ht := by decide },
  { original := ⟨26490, by norm_num⟩, p := 306259, hp := Block26368.hp306259, r := 245173, t := 157962, hrt := by decide, hc1 := Block26368.hc1306259, hpExp := Block26368.hpExp306259, ht := by decide },
  { original := ⟨26491, by norm_num⟩, p := 306329, hp := Block26368.hp306329, r := 122108, t := 143144, hrt := by decide, hc1 := Block26368.hc1306329, hpExp := Block26368.hpExp306329, ht := by decide },
  { original := ⟨26492, by norm_num⟩, p := 306331, hp := Block26368.hp306331, r := 4368, t := 141754, hrt := by decide, hc1 := Block26368.hc1306331, hpExp := Block26368.hpExp306331, ht := by decide },
  { original := ⟨26493, by norm_num⟩, p := 306347, hp := Block26368.hp306347, r := 120565, t := 98456, hrt := by decide, hc1 := Block26368.hc1306347, hpExp := Block26368.hpExp306347, ht := by decide },
  { original := ⟨26494, by norm_num⟩, p := 306349, hp := Block26368.hp306349, r := 26268, t := 242978, hrt := by decide, hc1 := Block26368.hc1306349, hpExp := Block26368.hpExp306349, ht := by decide },
  { original := ⟨26495, by norm_num⟩, p := 306359, hp := Block26368.hp306359, r := 120135, t := 289552, hrt := by decide, hc1 := Block26368.hc1306359, hpExp := Block26368.hpExp306359, ht := by decide },
  { original := ⟨26496, by norm_num⟩, p := 306367, hp := Block26368.hp306367, r := 297796, t := 89804, hrt := by decide, hc1 := Block26368.hc1306367, hpExp := Block26368.hpExp306367, ht := by decide },
  { original := ⟨26497, by norm_num⟩, p := 306377, hp := Block26368.hp306377, r := 164689, t := 273792, hrt := by decide, hc1 := Block26368.hc1306377, hpExp := Block26368.hpExp306377, ht := by decide },
  { original := ⟨26498, by norm_num⟩, p := 306389, hp := Block26368.hp306389, r := 12216, t := 113989, hrt := by decide, hc1 := Block26368.hc1306389, hpExp := Block26368.hpExp306389, ht := by decide },
  { original := ⟨26499, by norm_num⟩, p := 306407, hp := Block26368.hp306407, r := 3781, t := 278060, hrt := by decide, hc1 := Block26368.hc1306407, hpExp := Block26368.hpExp306407, ht := by decide },
  { original := ⟨26500, by norm_num⟩, p := 306419, hp := Block26368.hp306419, r := 87042, t := 76133, hrt := by decide, hc1 := Block26368.hc1306419, hpExp := Block26368.hpExp306419, ht := by decide },
  { original := ⟨26501, by norm_num⟩, p := 306419, hp := Block26368.hp306419, r := 98259, t := 277415, hrt := by decide, hc1 := Block26368.hc1306419, hpExp := Block26368.hpExp306419, ht := by decide },
  { original := ⟨26502, by norm_num⟩, p := 306419, hp := Block26368.hp306419, r := 223440, t := 259290, hrt := by decide, hc1 := Block26368.hc1306419, hpExp := Block26368.hpExp306419, ht := by decide },
  { original := ⟨26503, by norm_num⟩, p := 306421, hp := Block26368.hp306421, r := 49198, t := 281408, hrt := by decide, hc1 := Block26368.hc1306421, hpExp := Block26368.hpExp306421, ht := by decide },
  { original := ⟨26504, by norm_num⟩, p := 306457, hp := Block26368.hp306457, r := 63692, t := 247136, hrt := by decide, hc1 := Block26368.hc1306457, hpExp := Block26368.hpExp306457, ht := by decide },
  { original := ⟨26505, by norm_num⟩, p := 306491, hp := Block26368.hp306491, r := 170728, t := 214993, hrt := by decide, hc1 := Block26368.hc1306491, hpExp := Block26368.hpExp306491, ht := by decide },
  { original := ⟨26506, by norm_num⟩, p := 306503, hp := Block26368.hp306503, r := 50677, t := 305324, hrt := by decide, hc1 := Block26368.hc1306503, hpExp := Block26368.hpExp306503, ht := by decide },
  { original := ⟨26507, by norm_num⟩, p := 306503, hp := Block26368.hp306503, r := 157095, t := 6496, hrt := by decide, hc1 := Block26368.hc1306503, hpExp := Block26368.hpExp306503, ht := by decide },
  { original := ⟨26508, by norm_num⟩, p := 306503, hp := Block26368.hp306503, r := 163146, t := 301186, hrt := by decide, hc1 := Block26368.hc1306503, hpExp := Block26368.hpExp306503, ht := by decide },
  { original := ⟨26509, by norm_num⟩, p := 306511, hp := Block26368.hp306511, r := 217520, t := 262064, hrt := by decide, hc1 := Block26368.hc1306511, hpExp := Block26368.hpExp306511, ht := by decide },
  { original := ⟨26510, by norm_num⟩, p := 306517, hp := Block26368.hp306517, r := 163472, t := 272398, hrt := by decide, hc1 := Block26368.hc1306517, hpExp := Block26368.hpExp306517, ht := by decide },
  { original := ⟨26511, by norm_num⟩, p := 306563, hp := Block26368.hp306563, r := 294285, t := 140192, hrt := by decide, hc1 := Block26368.hc1306563, hpExp := Block26368.hpExp306563, ht := by decide },
  { original := ⟨26512, by norm_num⟩, p := 306589, hp := Block26368.hp306589, r := 233258, t := 212944, hrt := by decide, hc1 := Block26368.hc1306589, hpExp := Block26368.hpExp306589, ht := by decide },
  { original := ⟨26513, by norm_num⟩, p := 306643, hp := Block26368.hp306643, r := 285757, t := 126498, hrt := by decide, hc1 := Block26368.hc1306643, hpExp := Block26368.hpExp306643, ht := by decide },
  { original := ⟨26514, by norm_num⟩, p := 306689, hp := Block26368.hp306689, r := 37751, t := 7150, hrt := by decide, hc1 := Block26368.hc1306689, hpExp := Block26368.hpExp306689, ht := by decide },
  { original := ⟨26515, by norm_num⟩, p := 306701, hp := Block26368.hp306701, r := 75686, t := 1307, hrt := by decide, hc1 := Block26368.hc1306701, hpExp := Block26368.hpExp306701, ht := by decide },
  { original := ⟨26516, by norm_num⟩, p := 306707, hp := Block26368.hp306707, r := 58511, t := 287029, hrt := by decide, hc1 := Block26368.hc1306707, hpExp := Block26368.hpExp306707, ht := by decide },
  { original := ⟨26517, by norm_num⟩, p := 306749, hp := Block26368.hp306749, r := 201719, t := 267525, hrt := by decide, hc1 := Block26368.hc1306749, hpExp := Block26368.hpExp306749, ht := by decide },
  { original := ⟨26518, by norm_num⟩, p := 306763, hp := Block26368.hp306763, r := 7671, t := 122853, hrt := by decide, hc1 := Block26368.hc1306763, hpExp := Block26368.hpExp306763, ht := by decide },
  { original := ⟨26519, by norm_num⟩, p := 306763, hp := Block26368.hp306763, r := 158890, t := 117344, hrt := by decide, hc1 := Block26368.hc1306763, hpExp := Block26368.hpExp306763, ht := by decide },
  { original := ⟨26520, by norm_num⟩, p := 306763, hp := Block26368.hp306763, r := 261351, t := 66566, hrt := by decide, hc1 := Block26368.hc1306763, hpExp := Block26368.hpExp306763, ht := by decide },
  { original := ⟨26521, by norm_num⟩, p := 306781, hp := Block26368.hp306781, r := 13672, t := 1093, hrt := by decide, hc1 := Block26368.hc1306781, hpExp := Block26368.hpExp306781, ht := by decide },
  { original := ⟨26522, by norm_num⟩, p := 306809, hp := Block26368.hp306809, r := 238459, t := 225158, hrt := by decide, hc1 := Block26368.hc1306809, hpExp := Block26368.hpExp306809, ht := by decide },
  { original := ⟨26523, by norm_num⟩, p := 306821, hp := Block26368.hp306821, r := 112301, t := 292416, hrt := by decide, hc1 := Block26368.hc1306821, hpExp := Block26368.hpExp306821, ht := by decide },
  { original := ⟨26524, by norm_num⟩, p := 306827, hp := Block26368.hp306827, r := 170229, t := 285514, hrt := by decide, hc1 := Block26368.hc1306827, hpExp := Block26368.hpExp306827, ht := by decide },
  { original := ⟨26525, by norm_num⟩, p := 306847, hp := Block26368.hp306847, r := 118176, t := 157965, hrt := by decide, hc1 := Block26368.hc1306847, hpExp := Block26368.hpExp306847, ht := by decide },
  { original := ⟨26526, by norm_num⟩, p := 306847, hp := Block26368.hp306847, r := 125193, t := 62430, hrt := by decide, hc1 := Block26368.hc1306847, hpExp := Block26368.hpExp306847, ht := by decide },
  { original := ⟨26527, by norm_num⟩, p := 306847, hp := Block26368.hp306847, r := 165334, t := 86452, hrt := by decide, hc1 := Block26368.hc1306847, hpExp := Block26368.hpExp306847, ht := by decide },
  { original := ⟨26528, by norm_num⟩, p := 306853, hp := Block26368.hp306853, r := 236734, t := 116186, hrt := by decide, hc1 := Block26368.hc1306853, hpExp := Block26368.hpExp306853, ht := by decide },
  { original := ⟨26529, by norm_num⟩, p := 306871, hp := Block26368.hp306871, r := 221650, t := 71782, hrt := by decide, hc1 := Block26368.hc1306871, hpExp := Block26368.hpExp306871, ht := by decide },
  { original := ⟨26530, by norm_num⟩, p := 306877, hp := Block26368.hp306877, r := 119547, t := 209129, hrt := by decide, hc1 := Block26368.hc1306877, hpExp := Block26368.hpExp306877, ht := by decide },
  { original := ⟨26531, by norm_num⟩, p := 306893, hp := Block26368.hp306893, r := 225703, t := 305730, hrt := by decide, hc1 := Block26368.hc1306893, hpExp := Block26368.hpExp306893, ht := by decide },
  { original := ⟨26532, by norm_num⟩, p := 306899, hp := Block26368.hp306899, r := 197498, t := 255964, hrt := by decide, hc1 := Block26368.hc1306899, hpExp := Block26368.hpExp306899, ht := by decide },
  { original := ⟨26533, by norm_num⟩, p := 306913, hp := Block26368.hp306913, r := 27552, t := 209731, hrt := by decide, hc1 := Block26368.hc1306913, hpExp := Block26368.hpExp306913, ht := by decide },
  { original := ⟨26534, by norm_num⟩, p := 306919, hp := Block26368.hp306919, r := 15307, t := 222750, hrt := by decide, hc1 := Block26368.hc1306919, hpExp := Block26368.hpExp306919, ht := by decide },
  { original := ⟨26535, by norm_num⟩, p := 306919, hp := Block26368.hp306919, r := 55861, t := 292859, hrt := by decide, hc1 := Block26368.hc1306919, hpExp := Block26368.hpExp306919, ht := by decide },
  { original := ⟨26536, by norm_num⟩, p := 306919, hp := Block26368.hp306919, r := 237927, t := 98229, hrt := by decide, hc1 := Block26368.hc1306919, hpExp := Block26368.hpExp306919, ht := by decide },
  { original := ⟨26537, by norm_num⟩, p := 306941, hp := Block26368.hp306941, r := 71588, t := 66676, hrt := by decide, hc1 := Block26368.hc1306941, hpExp := Block26368.hpExp306941, ht := by decide },
  { original := ⟨26538, by norm_num⟩, p := 306947, hp := Block26368.hp306947, r := 138045, t := 61694, hrt := by decide, hc1 := Block26368.hc1306947, hpExp := Block26368.hpExp306947, ht := by decide },
  { original := ⟨26539, by norm_num⟩, p := 306949, hp := Block26368.hp306949, r := 42430, t := 108108, hrt := by decide, hc1 := Block26368.hc1306949, hpExp := Block26368.hpExp306949, ht := by decide },
  { original := ⟨26540, by norm_num⟩, p := 306953, hp := Block26368.hp306953, r := 14094, t := 74218, hrt := by decide, hc1 := Block26368.hc1306953, hpExp := Block26368.hpExp306953, ht := by decide },
  { original := ⟨26541, by norm_num⟩, p := 306953, hp := Block26368.hp306953, r := 75230, t := 219966, hrt := by decide, hc1 := Block26368.hc1306953, hpExp := Block26368.hpExp306953, ht := by decide },
  { original := ⟨26542, by norm_num⟩, p := 306953, hp := Block26368.hp306953, r := 173432, t := 12769, hrt := by decide, hc1 := Block26368.hc1306953, hpExp := Block26368.hpExp306953, ht := by decide },
  { original := ⟨26543, by norm_num⟩, p := 306991, hp := Block26368.hp306991, r := 4187, t := 283068, hrt := by decide, hc1 := Block26368.hc1306991, hpExp := Block26368.hpExp306991, ht := by decide },
  { original := ⟨26544, by norm_num⟩, p := 307019, hp := Block26368.hp307019, r := 231091, t := 93865, hrt := by decide, hc1 := Block26368.hc1307019, hpExp := Block26368.hpExp307019, ht := by decide },
  { original := ⟨26545, by norm_num⟩, p := 307031, hp := Block26368.hp307031, r := 44738, t := 304602, hrt := by decide, hc1 := Block26368.hc1307031, hpExp := Block26368.hpExp307031, ht := by decide },
  { original := ⟨26546, by norm_num⟩, p := 307033, hp := Block26368.hp307033, r := 206378, t := 117652, hrt := by decide, hc1 := Block26368.hc1307033, hpExp := Block26368.hpExp307033, ht := by decide },
  { original := ⟨26547, by norm_num⟩, p := 307033, hp := Block26368.hp307033, r := 266204, t := 292791, hrt := by decide, hc1 := Block26368.hc1307033, hpExp := Block26368.hpExp307033, ht := by decide },
  { original := ⟨26548, by norm_num⟩, p := 307033, hp := Block26368.hp307033, r := 284116, t := 203623, hrt := by decide, hc1 := Block26368.hc1307033, hpExp := Block26368.hpExp307033, ht := by decide },
  { original := ⟨26549, by norm_num⟩, p := 307067, hp := Block26368.hp307067, r := 143902, t := 247737, hrt := by decide, hc1 := Block26368.hc1307067, hpExp := Block26368.hpExp307067, ht := by decide },
  { original := ⟨26550, by norm_num⟩, p := 307067, hp := Block26368.hp307067, r := 210385, t := 64198, hrt := by decide, hc1 := Block26368.hc1307067, hpExp := Block26368.hpExp307067, ht := by decide },
  { original := ⟨26551, by norm_num⟩, p := 307067, hp := Block26368.hp307067, r := 274381, t := 302199, hrt := by decide, hc1 := Block26368.hc1307067, hpExp := Block26368.hpExp307067, ht := by decide },
  { original := ⟨26552, by norm_num⟩, p := 307091, hp := Block26368.hp307091, r := 38001, t := 281395, hrt := by decide, hc1 := Block26368.hc1307091, hpExp := Block26368.hpExp307091, ht := by decide },
  { original := ⟨26553, by norm_num⟩, p := 307091, hp := Block26368.hp307091, r := 155441, t := 69429, hrt := by decide, hc1 := Block26368.hc1307091, hpExp := Block26368.hpExp307091, ht := by decide },
  { original := ⟨26554, by norm_num⟩, p := 307091, hp := Block26368.hp307091, r := 222198, t := 263358, hrt := by decide, hc1 := Block26368.hc1307091, hpExp := Block26368.hpExp307091, ht := by decide },
  { original := ⟨26555, by norm_num⟩, p := 307093, hp := Block26368.hp307093, r := 70955, t := 154038, hrt := by decide, hc1 := Block26368.hc1307093, hpExp := Block26368.hpExp307093, ht := by decide },
  { original := ⟨26556, by norm_num⟩, p := 307093, hp := Block26368.hp307093, r := 115461, t := 273623, hrt := by decide, hc1 := Block26368.hc1307093, hpExp := Block26368.hpExp307093, ht := by decide },
  { original := ⟨26557, by norm_num⟩, p := 307093, hp := Block26368.hp307093, r := 166662, t := 186525, hrt := by decide, hc1 := Block26368.hc1307093, hpExp := Block26368.hpExp307093, ht := by decide },
  { original := ⟨26558, by norm_num⟩, p := 307121, hp := Block26368.hp307121, r := 4303, t := 299274, hrt := by decide, hc1 := Block26368.hc1307121, hpExp := Block26368.hpExp307121, ht := by decide },
  { original := ⟨26559, by norm_num⟩, p := 307121, hp := Block26368.hp307121, r := 140528, t := 240702, hrt := by decide, hc1 := Block26368.hc1307121, hpExp := Block26368.hpExp307121, ht := by decide },
  { original := ⟨26560, by norm_num⟩, p := 307121, hp := Block26368.hp307121, r := 301584, t := 74266, hrt := by decide, hc1 := Block26368.hc1307121, hpExp := Block26368.hpExp307121, ht := by decide },
  { original := ⟨26561, by norm_num⟩, p := 307129, hp := Block26368.hp307129, r := 73849, t := 161135, hrt := by decide, hc1 := Block26368.hc1307129, hpExp := Block26368.hpExp307129, ht := by decide },
  { original := ⟨26562, by norm_num⟩, p := 307129, hp := Block26368.hp307129, r := 106999, t := 281190, hrt := by decide, hc1 := Block26368.hc1307129, hpExp := Block26368.hpExp307129, ht := by decide },
  { original := ⟨26563, by norm_num⟩, p := 307129, hp := Block26368.hp307129, r := 142347, t := 171933, hrt := by decide, hc1 := Block26368.hc1307129, hpExp := Block26368.hpExp307129, ht := by decide },
  { original := ⟨26564, by norm_num⟩, p := 307147, hp := Block26368.hp307147, r := 239063, t := 249982, hrt := by decide, hc1 := Block26368.hc1307147, hpExp := Block26368.hpExp307147, ht := by decide },
  { original := ⟨26565, by norm_num⟩, p := 307169, hp := Block26368.hp307169, r := 172060, t := 65609, hrt := by decide, hc1 := Block26368.hc1307169, hpExp := Block26368.hpExp307169, ht := by decide },
  { original := ⟨26566, by norm_num⟩, p := 307171, hp := Block26368.hp307171, r := 119975, t := 179607, hrt := by decide, hc1 := Block26368.hc1307171, hpExp := Block26368.hpExp307171, ht := by decide },
  { original := ⟨26567, by norm_num⟩, p := 307187, hp := Block26368.hp307187, r := 21450, t := 267096, hrt := by decide, hc1 := Block26368.hc1307187, hpExp := Block26368.hpExp307187, ht := by decide },
  { original := ⟨26568, by norm_num⟩, p := 307187, hp := Block26368.hp307187, r := 102282, t := 2234, hrt := by decide, hc1 := Block26368.hc1307187, hpExp := Block26368.hpExp307187, ht := by decide },
  { original := ⟨26569, by norm_num⟩, p := 307187, hp := Block26368.hp307187, r := 299119, t := 37857, hrt := by decide, hc1 := Block26368.hc1307187, hpExp := Block26368.hpExp307187, ht := by decide },
  { original := ⟨26570, by norm_num⟩, p := 307189, hp := Block26368.hp307189, r := 3377, t := 59598, hrt := by decide, hc1 := Block26368.hc1307189, hpExp := Block26368.hpExp307189, ht := by decide },
  { original := ⟨26571, by norm_num⟩, p := 307201, hp := Block26368.hp307201, r := 225905, t := 64770, hrt := by decide, hc1 := Block26368.hc1307201, hpExp := Block26368.hpExp307201, ht := by decide },
  { original := ⟨26572, by norm_num⟩, p := 307243, hp := Block26368.hp307243, r := 123403, t := 303720, hrt := by decide, hc1 := Block26368.hc1307243, hpExp := Block26368.hpExp307243, ht := by decide },
  { original := ⟨26573, by norm_num⟩, p := 307261, hp := Block26368.hp307261, r := 228552, t := 56883, hrt := by decide, hc1 := Block26368.hc1307261, hpExp := Block26368.hpExp307261, ht := by decide },
  { original := ⟨26574, by norm_num⟩, p := 307273, hp := Block26368.hp307273, r := 128791, t := 26267, hrt := by decide, hc1 := Block26368.hc1307273, hpExp := Block26368.hpExp307273, ht := by decide },
  { original := ⟨26575, by norm_num⟩, p := 307277, hp := Block26368.hp307277, r := 75705, t := 296079, hrt := by decide, hc1 := Block26368.hc1307277, hpExp := Block26368.hpExp307277, ht := by decide },
  { original := ⟨26576, by norm_num⟩, p := 307289, hp := Block26368.hp307289, r := 240052, t := 166453, hrt := by decide, hc1 := Block26368.hc1307289, hpExp := Block26368.hpExp307289, ht := by decide },
  { original := ⟨26577, by norm_num⟩, p := 307337, hp := Block26368.hp307337, r := 274228, t := 60893, hrt := by decide, hc1 := Block26368.hc1307337, hpExp := Block26368.hpExp307337, ht := by decide },
  { original := ⟨26578, by norm_num⟩, p := 307361, hp := Block26368.hp307361, r := 286820, t := 94067, hrt := by decide, hc1 := Block26368.hc1307361, hpExp := Block26368.hpExp307361, ht := by decide },
  { original := ⟨26579, by norm_num⟩, p := 307367, hp := Block26368.hp307367, r := 21672, t := 12277, hrt := by decide, hc1 := Block26368.hc1307367, hpExp := Block26368.hpExp307367, ht := by decide },
  { original := ⟨26580, by norm_num⟩, p := 307367, hp := Block26368.hp307367, r := 110697, t := 155886, hrt := by decide, hc1 := Block26368.hc1307367, hpExp := Block26368.hpExp307367, ht := by decide },
  { original := ⟨26581, by norm_num⟩, p := 307367, hp := Block26368.hp307367, r := 201256, t := 139204, hrt := by decide, hc1 := Block26368.hc1307367, hpExp := Block26368.hpExp307367, ht := by decide },
  { original := ⟨26582, by norm_num⟩, p := 307381, hp := Block26368.hp307381, r := 39190, t := 200808, hrt := by decide, hc1 := Block26368.hc1307381, hpExp := Block26368.hpExp307381, ht := by decide },
  { original := ⟨26583, by norm_num⟩, p := 307399, hp := Block26368.hp307399, r := 203600, t := 263309, hrt := by decide, hc1 := Block26368.hc1307399, hpExp := Block26368.hpExp307399, ht := by decide },
  { original := ⟨26584, by norm_num⟩, p := 307409, hp := Block26368.hp307409, r := 192766, t := 273809, hrt := by decide, hc1 := Block26368.hc1307409, hpExp := Block26368.hpExp307409, ht := by decide },
  { original := ⟨26585, by norm_num⟩, p := 307423, hp := Block26368.hp307423, r := 205618, t := 111171, hrt := by decide, hc1 := Block26368.hc1307423, hpExp := Block26368.hpExp307423, ht := by decide },
  { original := ⟨26586, by norm_num⟩, p := 307451, hp := Block26368.hp307451, r := 27133, t := 224041, hrt := by decide, hc1 := Block26368.hc1307451, hpExp := Block26368.hpExp307451, ht := by decide },
  { original := ⟨26587, by norm_num⟩, p := 307481, hp := Block26368.hp307481, r := 123830, t := 140525, hrt := by decide, hc1 := Block26368.hc1307481, hpExp := Block26368.hpExp307481, ht := by decide },
  { original := ⟨26588, by norm_num⟩, p := 307523, hp := Block26368.hp307523, r := 31316, t := 184398, hrt := by decide, hc1 := Block26368.hc1307523, hpExp := Block26368.hpExp307523, ht := by decide },
  { original := ⟨26589, by norm_num⟩, p := 307529, hp := Block26368.hp307529, r := 29020, t := 221254, hrt := by decide, hc1 := Block26368.hc1307529, hpExp := Block26368.hpExp307529, ht := by decide },
  { original := ⟨26590, by norm_num⟩, p := 307537, hp := Block26368.hp307537, r := 81134, t := 40242, hrt := by decide, hc1 := Block26368.hc1307537, hpExp := Block26368.hpExp307537, ht := by decide },
  { original := ⟨26591, by norm_num⟩, p := 307537, hp := Block26368.hp307537, r := 235404, t := 23742, hrt := by decide, hc1 := Block26368.hc1307537, hpExp := Block26368.hpExp307537, ht := by decide },
  { original := ⟨26592, by norm_num⟩, p := 307537, hp := Block26368.hp307537, r := 254901, t := 243553, hrt := by decide, hc1 := Block26368.hc1307537, hpExp := Block26368.hpExp307537, ht := by decide },
  { original := ⟨26593, by norm_num⟩, p := 307577, hp := Block26368.hp307577, r := 175641, t := 161016, hrt := by decide, hc1 := Block26368.hc1307577, hpExp := Block26368.hpExp307577, ht := by decide },
  { original := ⟨26594, by norm_num⟩, p := 307583, hp := Block26368.hp307583, r := 82252, t := 58644, hrt := by decide, hc1 := Block26368.hc1307583, hpExp := Block26368.hpExp307583, ht := by decide },
  { original := ⟨26595, by norm_num⟩, p := 307589, hp := Block26368.hp307589, r := 184324, t := 269059, hrt := by decide, hc1 := Block26368.hc1307589, hpExp := Block26368.hpExp307589, ht := by decide },
  { original := ⟨26596, by norm_num⟩, p := 307589, hp := Block26368.hp307589, r := 230866, t := 105806, hrt := by decide, hc1 := Block26368.hc1307589, hpExp := Block26368.hpExp307589, ht := by decide },
  { original := ⟨26597, by norm_num⟩, p := 307589, hp := Block26368.hp307589, r := 269904, t := 240313, hrt := by decide, hc1 := Block26368.hc1307589, hpExp := Block26368.hpExp307589, ht := by decide },
  { original := ⟨26598, by norm_num⟩, p := 307633, hp := Block26368.hp307633, r := 1349, t := 275197, hrt := by decide, hc1 := Block26368.hc1307633, hpExp := Block26368.hpExp307633, ht := by decide },
  { original := ⟨26599, by norm_num⟩, p := 307633, hp := Block26368.hp307633, r := 22220, t := 264820, hrt := by decide, hc1 := Block26368.hc1307633, hpExp := Block26368.hpExp307633, ht := by decide },
  { original := ⟨26600, by norm_num⟩, p := 307633, hp := Block26368.hp307633, r := 291172, t := 75249, hrt := by decide, hc1 := Block26368.hc1307633, hpExp := Block26368.hpExp307633, ht := by decide },
  { original := ⟨26601, by norm_num⟩, p := 307651, hp := Block26368.hp307651, r := 223243, t := 45379, hrt := by decide, hc1 := Block26368.hc1307651, hpExp := Block26368.hpExp307651, ht := by decide },
  { original := ⟨26602, by norm_num⟩, p := 307687, hp := Block26368.hp307687, r := 37908, t := 183192, hrt := by decide, hc1 := Block26368.hc1307687, hpExp := Block26368.hpExp307687, ht := by decide },
  { original := ⟨26603, by norm_num⟩, p := 307691, hp := Block26368.hp307691, r := 260908, t := 135381, hrt := by decide, hc1 := Block26368.hc1307691, hpExp := Block26368.hpExp307691, ht := by decide },
  { original := ⟨26604, by norm_num⟩, p := 307711, hp := Block26368.hp307711, r := 91488, t := 76229, hrt := by decide, hc1 := Block26368.hc1307711, hpExp := Block26368.hpExp307711, ht := by decide },
  { original := ⟨26605, by norm_num⟩, p := 307711, hp := Block26368.hp307711, r := 220428, t := 40052, hrt := by decide, hc1 := Block26368.hc1307711, hpExp := Block26368.hpExp307711, ht := by decide },
  { original := ⟨26606, by norm_num⟩, p := 307711, hp := Block26368.hp307711, r := 234974, t := 191430, hrt := by decide, hc1 := Block26368.hc1307711, hpExp := Block26368.hpExp307711, ht := by decide },
  { original := ⟨26607, by norm_num⟩, p := 307759, hp := Block26368.hp307759, r := 302252, t := 295645, hrt := by decide, hc1 := Block26368.hc1307759, hpExp := Block26368.hpExp307759, ht := by decide },
  { original := ⟨26608, by norm_num⟩, p := 307817, hp := Block26368.hp307817, r := 14710, t := 51148, hrt := by decide, hc1 := Block26368.hc1307817, hpExp := Block26368.hpExp307817, ht := by decide },
  { original := ⟨26609, by norm_num⟩, p := 307817, hp := Block26368.hp307817, r := 101137, t := 190031, hrt := by decide, hc1 := Block26368.hc1307817, hpExp := Block26368.hpExp307817, ht := by decide },
  { original := ⟨26610, by norm_num⟩, p := 307817, hp := Block26368.hp307817, r := 122249, t := 66638, hrt := by decide, hc1 := Block26368.hc1307817, hpExp := Block26368.hpExp307817, ht := by decide },
  { original := ⟨26611, by norm_num⟩, p := 307823, hp := Block26368.hp307823, r := 1755, t := 60181, hrt := by decide, hc1 := Block26368.hc1307823, hpExp := Block26368.hpExp307823, ht := by decide },
  { original := ⟨26612, by norm_num⟩, p := 307831, hp := Block26368.hp307831, r := 112622, t := 131663, hrt := by decide, hc1 := Block26368.hc1307831, hpExp := Block26368.hpExp307831, ht := by decide },
  { original := ⟨26613, by norm_num⟩, p := 307859, hp := Block26368.hp307859, r := 301506, t := 123684, hrt := by decide, hc1 := Block26368.hc1307859, hpExp := Block26368.hpExp307859, ht := by decide },
  { original := ⟨26614, by norm_num⟩, p := 307871, hp := Block26368.hp307871, r := 145043, t := 205592, hrt := by decide, hc1 := Block26368.hc1307871, hpExp := Block26368.hpExp307871, ht := by decide },
  { original := ⟨26615, by norm_num⟩, p := 307871, hp := Block26368.hp307871, r := 189133, t := 188232, hrt := by decide, hc1 := Block26368.hc1307871, hpExp := Block26368.hpExp307871, ht := by decide },
  { original := ⟨26616, by norm_num⟩, p := 307871, hp := Block26368.hp307871, r := 303979, t := 221918, hrt := by decide, hc1 := Block26368.hc1307871, hpExp := Block26368.hpExp307871, ht := by decide },
  { original := ⟨26617, by norm_num⟩, p := 307873, hp := Block26368.hp307873, r := 164027, t := 31639, hrt := by decide, hc1 := Block26368.hc1307873, hpExp := Block26368.hpExp307873, ht := by decide },
  { original := ⟨26618, by norm_num⟩, p := 307891, hp := Block26368.hp307891, r := 79017, t := 177309, hrt := by decide, hc1 := Block26368.hc1307891, hpExp := Block26368.hpExp307891, ht := by decide },
  { original := ⟨26619, by norm_num⟩, p := 307891, hp := Block26368.hp307891, r := 88600, t := 47150, hrt := by decide, hc1 := Block26368.hc1307891, hpExp := Block26368.hpExp307891, ht := by decide },
  { original := ⟨26620, by norm_num⟩, p := 307891, hp := Block26368.hp307891, r := 200452, t := 83432, hrt := by decide, hc1 := Block26368.hc1307891, hpExp := Block26368.hpExp307891, ht := by decide },
  { original := ⟨26621, by norm_num⟩, p := 307919, hp := Block26368.hp307919, r := 78768, t := 151441, hrt := by decide, hc1 := Block26368.hc1307919, hpExp := Block26368.hpExp307919, ht := by decide },
  { original := ⟨26622, by norm_num⟩, p := 307919, hp := Block26368.hp307919, r := 264510, t := 188603, hrt := by decide, hc1 := Block26368.hc1307919, hpExp := Block26368.hpExp307919, ht := by decide },
  { original := ⟨26623, by norm_num⟩, p := 307919, hp := Block26368.hp307919, r := 307589, t := 275794, hrt := by decide, hc1 := Block26368.hc1307919, hpExp := Block26368.hpExp307919, ht := by decide },
  { original := ⟨26624, by norm_num⟩, p := 307969, hp := Block26368.hp307969, r := 60924, t := 48014, hrt := by decide, hc1 := Block26368.hc1307969, hpExp := Block26368.hpExp307969, ht := by decide },
  { original := ⟨26625, by norm_num⟩, p := 307969, hp := Block26368.hp307969, r := 247005, t := 138613, hrt := by decide, hc1 := Block26368.hc1307969, hpExp := Block26368.hpExp307969, ht := by decide },
  { original := ⟨26626, by norm_num⟩, p := 307969, hp := Block26368.hp307969, r := 255940, t := 121342, hrt := by decide, hc1 := Block26368.hc1307969, hpExp := Block26368.hpExp307969, ht := by decide },
  { original := ⟨26627, by norm_num⟩, p := 308003, hp := Block26368.hp308003, r := 117464, t := 264585, hrt := by decide, hc1 := Block26368.hc1308003, hpExp := Block26368.hpExp308003, ht := by decide },
  { original := ⟨26628, by norm_num⟩, p := 308017, hp := Block26368.hp308017, r := 195902, t := 63843, hrt := by decide, hc1 := Block26368.hc1308017, hpExp := Block26368.hpExp308017, ht := by decide },
  { original := ⟨26629, by norm_num⟩, p := 308027, hp := Block26368.hp308027, r := 187548, t := 262116, hrt := by decide, hc1 := Block26368.hc1308027, hpExp := Block26368.hpExp308027, ht := by decide },
  { original := ⟨26630, by norm_num⟩, p := 308051, hp := Block26368.hp308051, r := 204397, t := 200116, hrt := by decide, hc1 := Block26368.hc1308051, hpExp := Block26368.hpExp308051, ht := by decide },
  { original := ⟨26631, by norm_num⟩, p := 308081, hp := Block26368.hp308081, r := 266151, t := 196621, hrt := by decide, hc1 := Block26368.hc1308081, hpExp := Block26368.hpExp308081, ht := by decide },
  { original := ⟨26632, by norm_num⟩, p := 308093, hp := Block26368.hp308093, r := 145800, t := 28320, hrt := by decide, hc1 := Block26368.hc1308093, hpExp := Block26368.hpExp308093, ht := by decide },
  { original := ⟨26633, by norm_num⟩, p := 308101, hp := Block26368.hp308101, r := 50122, t := 155459, hrt := by decide, hc1 := Block26368.hc1308101, hpExp := Block26368.hpExp308101, ht := by decide },
  { original := ⟨26634, by norm_num⟩, p := 308129, hp := Block26368.hp308129, r := 106895, t := 197507, hrt := by decide, hc1 := Block26368.hc1308129, hpExp := Block26368.hpExp308129, ht := by decide },
  { original := ⟨26635, by norm_num⟩, p := 308137, hp := Block26368.hp308137, r := 190409, t := 100613, hrt := by decide, hc1 := Block26368.hc1308137, hpExp := Block26368.hpExp308137, ht := by decide },
  { original := ⟨26636, by norm_num⟩, p := 308149, hp := Block26368.hp308149, r := 38528, t := 226605, hrt := by decide, hc1 := Block26368.hc1308149, hpExp := Block26368.hpExp308149, ht := by decide },
  { original := ⟨26637, by norm_num⟩, p := 308153, hp := Block26368.hp308153, r := 142562, t := 252509, hrt := by decide, hc1 := Block26368.hc1308153, hpExp := Block26368.hpExp308153, ht := by decide },
  { original := ⟨26638, by norm_num⟩, p := 308219, hp := Block26368.hp308219, r := 52263, t := 248298, hrt := by decide, hc1 := Block26368.hc1308219, hpExp := Block26368.hpExp308219, ht := by decide },
  { original := ⟨26639, by norm_num⟩, p := 308219, hp := Block26368.hp308219, r := 195183, t := 76472, hrt := by decide, hc1 := Block26368.hc1308219, hpExp := Block26368.hpExp308219, ht := by decide },
  { original := ⟨26640, by norm_num⟩, p := 308219, hp := Block26368.hp308219, r := 284073, t := 291668, hrt := by decide, hc1 := Block26368.hc1308219, hpExp := Block26368.hpExp308219, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime26368 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert26368 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert26368_original : CertSeq 26368 cert26368 := by intro i; fin_cases i <;> rfl

theorem cert26368_rawRoot (i : Fin 256) : rawEval (cert26368 i).p (cert26368 i).r = 0 := by
  exact cert_rawRoot (cert26368 i)

@[simp] theorem prime26368_absNorm (i : Fin 256) :
    (prime26368 i).asIdeal.absNorm = (cert26368 i).p := by
  simp [prime26368]

@[simp] theorem prime26368_inertiaDeg (i : Fin 256) :
    (prime26368 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime26368]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert26368_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert26368_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26368_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26368_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
