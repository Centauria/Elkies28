import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block16640
theorem hp183091 : Nat.Prime 183091 := by norm_num
theorem hc1183091 : (K28Cubic.c1 : ZMod 183091) ≠ 0 := by decide
theorem hpExp183091 : ¬ 183091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183119 : Nat.Prime 183119 := by norm_num
theorem hc1183119 : (K28Cubic.c1 : ZMod 183119) ≠ 0 := by decide
theorem hpExp183119 : ¬ 183119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183203 : Nat.Prime 183203 := by norm_num
theorem hc1183203 : (K28Cubic.c1 : ZMod 183203) ≠ 0 := by decide
theorem hpExp183203 : ¬ 183203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183259 : Nat.Prime 183259 := by norm_num
theorem hc1183259 : (K28Cubic.c1 : ZMod 183259) ≠ 0 := by decide
theorem hpExp183259 : ¬ 183259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183263 : Nat.Prime 183263 := by norm_num
theorem hc1183263 : (K28Cubic.c1 : ZMod 183263) ≠ 0 := by decide
theorem hpExp183263 : ¬ 183263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183289 : Nat.Prime 183289 := by norm_num
theorem hc1183289 : (K28Cubic.c1 : ZMod 183289) ≠ 0 := by decide
theorem hpExp183289 : ¬ 183289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183299 : Nat.Prime 183299 := by norm_num
theorem hc1183299 : (K28Cubic.c1 : ZMod 183299) ≠ 0 := by decide
theorem hpExp183299 : ¬ 183299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183301 : Nat.Prime 183301 := by norm_num
theorem hc1183301 : (K28Cubic.c1 : ZMod 183301) ≠ 0 := by decide
theorem hpExp183301 : ¬ 183301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183307 : Nat.Prime 183307 := by norm_num
theorem hc1183307 : (K28Cubic.c1 : ZMod 183307) ≠ 0 := by decide
theorem hpExp183307 : ¬ 183307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183317 : Nat.Prime 183317 := by norm_num
theorem hc1183317 : (K28Cubic.c1 : ZMod 183317) ≠ 0 := by decide
theorem hpExp183317 : ¬ 183317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183319 : Nat.Prime 183319 := by norm_num
theorem hc1183319 : (K28Cubic.c1 : ZMod 183319) ≠ 0 := by decide
theorem hpExp183319 : ¬ 183319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183349 : Nat.Prime 183349 := by norm_num
theorem hc1183349 : (K28Cubic.c1 : ZMod 183349) ≠ 0 := by decide
theorem hpExp183349 : ¬ 183349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183361 : Nat.Prime 183361 := by norm_num
theorem hc1183361 : (K28Cubic.c1 : ZMod 183361) ≠ 0 := by decide
theorem hpExp183361 : ¬ 183361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183373 : Nat.Prime 183373 := by norm_num
theorem hc1183373 : (K28Cubic.c1 : ZMod 183373) ≠ 0 := by decide
theorem hpExp183373 : ¬ 183373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183377 : Nat.Prime 183377 := by norm_num
theorem hc1183377 : (K28Cubic.c1 : ZMod 183377) ≠ 0 := by decide
theorem hpExp183377 : ¬ 183377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183383 : Nat.Prime 183383 := by norm_num
theorem hc1183383 : (K28Cubic.c1 : ZMod 183383) ≠ 0 := by decide
theorem hpExp183383 : ¬ 183383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183389 : Nat.Prime 183389 := by norm_num
theorem hc1183389 : (K28Cubic.c1 : ZMod 183389) ≠ 0 := by decide
theorem hpExp183389 : ¬ 183389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183437 : Nat.Prime 183437 := by norm_num
theorem hc1183437 : (K28Cubic.c1 : ZMod 183437) ≠ 0 := by decide
theorem hpExp183437 : ¬ 183437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183451 : Nat.Prime 183451 := by norm_num
theorem hc1183451 : (K28Cubic.c1 : ZMod 183451) ≠ 0 := by decide
theorem hpExp183451 : ¬ 183451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183461 : Nat.Prime 183461 := by norm_num
theorem hc1183461 : (K28Cubic.c1 : ZMod 183461) ≠ 0 := by decide
theorem hpExp183461 : ¬ 183461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183479 : Nat.Prime 183479 := by norm_num
theorem hc1183479 : (K28Cubic.c1 : ZMod 183479) ≠ 0 := by decide
theorem hpExp183479 : ¬ 183479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183487 : Nat.Prime 183487 := by norm_num
theorem hc1183487 : (K28Cubic.c1 : ZMod 183487) ≠ 0 := by decide
theorem hpExp183487 : ¬ 183487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183499 : Nat.Prime 183499 := by norm_num
theorem hc1183499 : (K28Cubic.c1 : ZMod 183499) ≠ 0 := by decide
theorem hpExp183499 : ¬ 183499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183503 : Nat.Prime 183503 := by norm_num
theorem hc1183503 : (K28Cubic.c1 : ZMod 183503) ≠ 0 := by decide
theorem hpExp183503 : ¬ 183503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183509 : Nat.Prime 183509 := by norm_num
theorem hc1183509 : (K28Cubic.c1 : ZMod 183509) ≠ 0 := by decide
theorem hpExp183509 : ¬ 183509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183511 : Nat.Prime 183511 := by norm_num
theorem hc1183511 : (K28Cubic.c1 : ZMod 183511) ≠ 0 := by decide
theorem hpExp183511 : ¬ 183511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183523 : Nat.Prime 183523 := by norm_num
theorem hc1183523 : (K28Cubic.c1 : ZMod 183523) ≠ 0 := by decide
theorem hpExp183523 : ¬ 183523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183569 : Nat.Prime 183569 := by norm_num
theorem hc1183569 : (K28Cubic.c1 : ZMod 183569) ≠ 0 := by decide
theorem hpExp183569 : ¬ 183569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183571 : Nat.Prime 183571 := by norm_num
theorem hc1183571 : (K28Cubic.c1 : ZMod 183571) ≠ 0 := by decide
theorem hpExp183571 : ¬ 183571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183587 : Nat.Prime 183587 := by norm_num
theorem hc1183587 : (K28Cubic.c1 : ZMod 183587) ≠ 0 := by decide
theorem hpExp183587 : ¬ 183587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183611 : Nat.Prime 183611 := by norm_num
theorem hc1183611 : (K28Cubic.c1 : ZMod 183611) ≠ 0 := by decide
theorem hpExp183611 : ¬ 183611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183637 : Nat.Prime 183637 := by norm_num
theorem hc1183637 : (K28Cubic.c1 : ZMod 183637) ≠ 0 := by decide
theorem hpExp183637 : ¬ 183637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183661 : Nat.Prime 183661 := by norm_num
theorem hc1183661 : (K28Cubic.c1 : ZMod 183661) ≠ 0 := by decide
theorem hpExp183661 : ¬ 183661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183691 : Nat.Prime 183691 := by norm_num
theorem hc1183691 : (K28Cubic.c1 : ZMod 183691) ≠ 0 := by decide
theorem hpExp183691 : ¬ 183691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183697 : Nat.Prime 183697 := by norm_num
theorem hc1183697 : (K28Cubic.c1 : ZMod 183697) ≠ 0 := by decide
theorem hpExp183697 : ¬ 183697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183707 : Nat.Prime 183707 := by norm_num
theorem hc1183707 : (K28Cubic.c1 : ZMod 183707) ≠ 0 := by decide
theorem hpExp183707 : ¬ 183707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183709 : Nat.Prime 183709 := by norm_num
theorem hc1183709 : (K28Cubic.c1 : ZMod 183709) ≠ 0 := by decide
theorem hpExp183709 : ¬ 183709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183761 : Nat.Prime 183761 := by norm_num
theorem hc1183761 : (K28Cubic.c1 : ZMod 183761) ≠ 0 := by decide
theorem hpExp183761 : ¬ 183761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183763 : Nat.Prime 183763 := by norm_num
theorem hc1183763 : (K28Cubic.c1 : ZMod 183763) ≠ 0 := by decide
theorem hpExp183763 : ¬ 183763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183797 : Nat.Prime 183797 := by norm_num
theorem hc1183797 : (K28Cubic.c1 : ZMod 183797) ≠ 0 := by decide
theorem hpExp183797 : ¬ 183797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183809 : Nat.Prime 183809 := by norm_num
theorem hc1183809 : (K28Cubic.c1 : ZMod 183809) ≠ 0 := by decide
theorem hpExp183809 : ¬ 183809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183823 : Nat.Prime 183823 := by norm_num
theorem hc1183823 : (K28Cubic.c1 : ZMod 183823) ≠ 0 := by decide
theorem hpExp183823 : ¬ 183823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183829 : Nat.Prime 183829 := by norm_num
theorem hc1183829 : (K28Cubic.c1 : ZMod 183829) ≠ 0 := by decide
theorem hpExp183829 : ¬ 183829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183871 : Nat.Prime 183871 := by norm_num
theorem hc1183871 : (K28Cubic.c1 : ZMod 183871) ≠ 0 := by decide
theorem hpExp183871 : ¬ 183871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183881 : Nat.Prime 183881 := by norm_num
theorem hc1183881 : (K28Cubic.c1 : ZMod 183881) ≠ 0 := by decide
theorem hpExp183881 : ¬ 183881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183907 : Nat.Prime 183907 := by norm_num
theorem hc1183907 : (K28Cubic.c1 : ZMod 183907) ≠ 0 := by decide
theorem hpExp183907 : ¬ 183907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183917 : Nat.Prime 183917 := by norm_num
theorem hc1183917 : (K28Cubic.c1 : ZMod 183917) ≠ 0 := by decide
theorem hpExp183917 : ¬ 183917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183919 : Nat.Prime 183919 := by norm_num
theorem hc1183919 : (K28Cubic.c1 : ZMod 183919) ≠ 0 := by decide
theorem hpExp183919 : ¬ 183919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183959 : Nat.Prime 183959 := by norm_num
theorem hc1183959 : (K28Cubic.c1 : ZMod 183959) ≠ 0 := by decide
theorem hpExp183959 : ¬ 183959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183971 : Nat.Prime 183971 := by norm_num
theorem hc1183971 : (K28Cubic.c1 : ZMod 183971) ≠ 0 := by decide
theorem hpExp183971 : ¬ 183971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp183979 : Nat.Prime 183979 := by norm_num
theorem hc1183979 : (K28Cubic.c1 : ZMod 183979) ≠ 0 := by decide
theorem hpExp183979 : ¬ 183979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 183979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184003 : Nat.Prime 184003 := by norm_num
theorem hc1184003 : (K28Cubic.c1 : ZMod 184003) ≠ 0 := by decide
theorem hpExp184003 : ¬ 184003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184007 : Nat.Prime 184007 := by norm_num
theorem hc1184007 : (K28Cubic.c1 : ZMod 184007) ≠ 0 := by decide
theorem hpExp184007 : ¬ 184007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184031 : Nat.Prime 184031 := by norm_num
theorem hc1184031 : (K28Cubic.c1 : ZMod 184031) ≠ 0 := by decide
theorem hpExp184031 : ¬ 184031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184039 : Nat.Prime 184039 := by norm_num
theorem hc1184039 : (K28Cubic.c1 : ZMod 184039) ≠ 0 := by decide
theorem hpExp184039 : ¬ 184039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184043 : Nat.Prime 184043 := by norm_num
theorem hc1184043 : (K28Cubic.c1 : ZMod 184043) ≠ 0 := by decide
theorem hpExp184043 : ¬ 184043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184057 : Nat.Prime 184057 := by norm_num
theorem hc1184057 : (K28Cubic.c1 : ZMod 184057) ≠ 0 := by decide
theorem hpExp184057 : ¬ 184057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184081 : Nat.Prime 184081 := by norm_num
theorem hc1184081 : (K28Cubic.c1 : ZMod 184081) ≠ 0 := by decide
theorem hpExp184081 : ¬ 184081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184111 : Nat.Prime 184111 := by norm_num
theorem hc1184111 : (K28Cubic.c1 : ZMod 184111) ≠ 0 := by decide
theorem hpExp184111 : ¬ 184111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184153 : Nat.Prime 184153 := by norm_num
theorem hc1184153 : (K28Cubic.c1 : ZMod 184153) ≠ 0 := by decide
theorem hpExp184153 : ¬ 184153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184157 : Nat.Prime 184157 := by norm_num
theorem hc1184157 : (K28Cubic.c1 : ZMod 184157) ≠ 0 := by decide
theorem hpExp184157 : ¬ 184157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184187 : Nat.Prime 184187 := by norm_num
theorem hc1184187 : (K28Cubic.c1 : ZMod 184187) ≠ 0 := by decide
theorem hpExp184187 : ¬ 184187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184211 : Nat.Prime 184211 := by norm_num
theorem hc1184211 : (K28Cubic.c1 : ZMod 184211) ≠ 0 := by decide
theorem hpExp184211 : ¬ 184211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184273 : Nat.Prime 184273 := by norm_num
theorem hc1184273 : (K28Cubic.c1 : ZMod 184273) ≠ 0 := by decide
theorem hpExp184273 : ¬ 184273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184279 : Nat.Prime 184279 := by norm_num
theorem hc1184279 : (K28Cubic.c1 : ZMod 184279) ≠ 0 := by decide
theorem hpExp184279 : ¬ 184279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184291 : Nat.Prime 184291 := by norm_num
theorem hc1184291 : (K28Cubic.c1 : ZMod 184291) ≠ 0 := by decide
theorem hpExp184291 : ¬ 184291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184309 : Nat.Prime 184309 := by norm_num
theorem hc1184309 : (K28Cubic.c1 : ZMod 184309) ≠ 0 := by decide
theorem hpExp184309 : ¬ 184309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184351 : Nat.Prime 184351 := by norm_num
theorem hc1184351 : (K28Cubic.c1 : ZMod 184351) ≠ 0 := by decide
theorem hpExp184351 : ¬ 184351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184417 : Nat.Prime 184417 := by norm_num
theorem hc1184417 : (K28Cubic.c1 : ZMod 184417) ≠ 0 := by decide
theorem hpExp184417 : ¬ 184417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184441 : Nat.Prime 184441 := by norm_num
theorem hc1184441 : (K28Cubic.c1 : ZMod 184441) ≠ 0 := by decide
theorem hpExp184441 : ¬ 184441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184447 : Nat.Prime 184447 := by norm_num
theorem hc1184447 : (K28Cubic.c1 : ZMod 184447) ≠ 0 := by decide
theorem hpExp184447 : ¬ 184447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184463 : Nat.Prime 184463 := by norm_num
theorem hc1184463 : (K28Cubic.c1 : ZMod 184463) ≠ 0 := by decide
theorem hpExp184463 : ¬ 184463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184477 : Nat.Prime 184477 := by norm_num
theorem hc1184477 : (K28Cubic.c1 : ZMod 184477) ≠ 0 := by decide
theorem hpExp184477 : ¬ 184477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184487 : Nat.Prime 184487 := by norm_num
theorem hc1184487 : (K28Cubic.c1 : ZMod 184487) ≠ 0 := by decide
theorem hpExp184487 : ¬ 184487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184517 : Nat.Prime 184517 := by norm_num
theorem hc1184517 : (K28Cubic.c1 : ZMod 184517) ≠ 0 := by decide
theorem hpExp184517 : ¬ 184517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184523 : Nat.Prime 184523 := by norm_num
theorem hc1184523 : (K28Cubic.c1 : ZMod 184523) ≠ 0 := by decide
theorem hpExp184523 : ¬ 184523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184553 : Nat.Prime 184553 := by norm_num
theorem hc1184553 : (K28Cubic.c1 : ZMod 184553) ≠ 0 := by decide
theorem hpExp184553 : ¬ 184553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184567 : Nat.Prime 184567 := by norm_num
theorem hc1184567 : (K28Cubic.c1 : ZMod 184567) ≠ 0 := by decide
theorem hpExp184567 : ¬ 184567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184571 : Nat.Prime 184571 := by norm_num
theorem hc1184571 : (K28Cubic.c1 : ZMod 184571) ≠ 0 := by decide
theorem hpExp184571 : ¬ 184571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184577 : Nat.Prime 184577 := by norm_num
theorem hc1184577 : (K28Cubic.c1 : ZMod 184577) ≠ 0 := by decide
theorem hpExp184577 : ¬ 184577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184607 : Nat.Prime 184607 := by norm_num
theorem hc1184607 : (K28Cubic.c1 : ZMod 184607) ≠ 0 := by decide
theorem hpExp184607 : ¬ 184607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184609 : Nat.Prime 184609 := by norm_num
theorem hc1184609 : (K28Cubic.c1 : ZMod 184609) ≠ 0 := by decide
theorem hpExp184609 : ¬ 184609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184627 : Nat.Prime 184627 := by norm_num
theorem hc1184627 : (K28Cubic.c1 : ZMod 184627) ≠ 0 := by decide
theorem hpExp184627 : ¬ 184627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184631 : Nat.Prime 184631 := by norm_num
theorem hc1184631 : (K28Cubic.c1 : ZMod 184631) ≠ 0 := by decide
theorem hpExp184631 : ¬ 184631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184633 : Nat.Prime 184633 := by norm_num
theorem hc1184633 : (K28Cubic.c1 : ZMod 184633) ≠ 0 := by decide
theorem hpExp184633 : ¬ 184633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184649 : Nat.Prime 184649 := by norm_num
theorem hc1184649 : (K28Cubic.c1 : ZMod 184649) ≠ 0 := by decide
theorem hpExp184649 : ¬ 184649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184687 : Nat.Prime 184687 := by norm_num
theorem hc1184687 : (K28Cubic.c1 : ZMod 184687) ≠ 0 := by decide
theorem hpExp184687 : ¬ 184687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184703 : Nat.Prime 184703 := by norm_num
theorem hc1184703 : (K28Cubic.c1 : ZMod 184703) ≠ 0 := by decide
theorem hpExp184703 : ¬ 184703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184711 : Nat.Prime 184711 := by norm_num
theorem hc1184711 : (K28Cubic.c1 : ZMod 184711) ≠ 0 := by decide
theorem hpExp184711 : ¬ 184711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184721 : Nat.Prime 184721 := by norm_num
theorem hc1184721 : (K28Cubic.c1 : ZMod 184721) ≠ 0 := by decide
theorem hpExp184721 : ¬ 184721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184727 : Nat.Prime 184727 := by norm_num
theorem hc1184727 : (K28Cubic.c1 : ZMod 184727) ≠ 0 := by decide
theorem hpExp184727 : ¬ 184727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184733 : Nat.Prime 184733 := by norm_num
theorem hc1184733 : (K28Cubic.c1 : ZMod 184733) ≠ 0 := by decide
theorem hpExp184733 : ¬ 184733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184753 : Nat.Prime 184753 := by norm_num
theorem hc1184753 : (K28Cubic.c1 : ZMod 184753) ≠ 0 := by decide
theorem hpExp184753 : ¬ 184753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184777 : Nat.Prime 184777 := by norm_num
theorem hc1184777 : (K28Cubic.c1 : ZMod 184777) ≠ 0 := by decide
theorem hpExp184777 : ¬ 184777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184823 : Nat.Prime 184823 := by norm_num
theorem hc1184823 : (K28Cubic.c1 : ZMod 184823) ≠ 0 := by decide
theorem hpExp184823 : ¬ 184823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184829 : Nat.Prime 184829 := by norm_num
theorem hc1184829 : (K28Cubic.c1 : ZMod 184829) ≠ 0 := by decide
theorem hpExp184829 : ¬ 184829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184837 : Nat.Prime 184837 := by norm_num
theorem hc1184837 : (K28Cubic.c1 : ZMod 184837) ≠ 0 := by decide
theorem hpExp184837 : ¬ 184837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184843 : Nat.Prime 184843 := by norm_num
theorem hc1184843 : (K28Cubic.c1 : ZMod 184843) ≠ 0 := by decide
theorem hpExp184843 : ¬ 184843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184879 : Nat.Prime 184879 := by norm_num
theorem hc1184879 : (K28Cubic.c1 : ZMod 184879) ≠ 0 := by decide
theorem hpExp184879 : ¬ 184879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184901 : Nat.Prime 184901 := by norm_num
theorem hc1184901 : (K28Cubic.c1 : ZMod 184901) ≠ 0 := by decide
theorem hpExp184901 : ¬ 184901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184903 : Nat.Prime 184903 := by norm_num
theorem hc1184903 : (K28Cubic.c1 : ZMod 184903) ≠ 0 := by decide
theorem hpExp184903 : ¬ 184903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184913 : Nat.Prime 184913 := by norm_num
theorem hc1184913 : (K28Cubic.c1 : ZMod 184913) ≠ 0 := by decide
theorem hpExp184913 : ¬ 184913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184949 : Nat.Prime 184949 := by norm_num
theorem hc1184949 : (K28Cubic.c1 : ZMod 184949) ≠ 0 := by decide
theorem hpExp184949 : ¬ 184949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184967 : Nat.Prime 184967 := by norm_num
theorem hc1184967 : (K28Cubic.c1 : ZMod 184967) ≠ 0 := by decide
theorem hpExp184967 : ¬ 184967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184993 : Nat.Prime 184993 := by norm_num
theorem hc1184993 : (K28Cubic.c1 : ZMod 184993) ≠ 0 := by decide
theorem hpExp184993 : ¬ 184993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184997 : Nat.Prime 184997 := by norm_num
theorem hc1184997 : (K28Cubic.c1 : ZMod 184997) ≠ 0 := by decide
theorem hpExp184997 : ¬ 184997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp184999 : Nat.Prime 184999 := by norm_num
theorem hc1184999 : (K28Cubic.c1 : ZMod 184999) ≠ 0 := by decide
theorem hpExp184999 : ¬ 184999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 184999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185051 : Nat.Prime 185051 := by norm_num
theorem hc1185051 : (K28Cubic.c1 : ZMod 185051) ≠ 0 := by decide
theorem hpExp185051 : ¬ 185051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185057 : Nat.Prime 185057 := by norm_num
theorem hc1185057 : (K28Cubic.c1 : ZMod 185057) ≠ 0 := by decide
theorem hpExp185057 : ¬ 185057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185069 : Nat.Prime 185069 := by norm_num
theorem hc1185069 : (K28Cubic.c1 : ZMod 185069) ≠ 0 := by decide
theorem hpExp185069 : ¬ 185069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185071 : Nat.Prime 185071 := by norm_num
theorem hc1185071 : (K28Cubic.c1 : ZMod 185071) ≠ 0 := by decide
theorem hpExp185071 : ¬ 185071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185089 : Nat.Prime 185089 := by norm_num
theorem hc1185089 : (K28Cubic.c1 : ZMod 185089) ≠ 0 := by decide
theorem hpExp185089 : ¬ 185089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185099 : Nat.Prime 185099 := by norm_num
theorem hc1185099 : (K28Cubic.c1 : ZMod 185099) ≠ 0 := by decide
theorem hpExp185099 : ¬ 185099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185149 : Nat.Prime 185149 := by norm_num
theorem hc1185149 : (K28Cubic.c1 : ZMod 185149) ≠ 0 := by decide
theorem hpExp185149 : ¬ 185149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185153 : Nat.Prime 185153 := by norm_num
theorem hc1185153 : (K28Cubic.c1 : ZMod 185153) ≠ 0 := by decide
theorem hpExp185153 : ¬ 185153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185161 : Nat.Prime 185161 := by norm_num
theorem hc1185161 : (K28Cubic.c1 : ZMod 185161) ≠ 0 := by decide
theorem hpExp185161 : ¬ 185161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185167 : Nat.Prime 185167 := by norm_num
theorem hc1185167 : (K28Cubic.c1 : ZMod 185167) ≠ 0 := by decide
theorem hpExp185167 : ¬ 185167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185183 : Nat.Prime 185183 := by norm_num
theorem hc1185183 : (K28Cubic.c1 : ZMod 185183) ≠ 0 := by decide
theorem hpExp185183 : ¬ 185183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185189 : Nat.Prime 185189 := by norm_num
theorem hc1185189 : (K28Cubic.c1 : ZMod 185189) ≠ 0 := by decide
theorem hpExp185189 : ¬ 185189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185221 : Nat.Prime 185221 := by norm_num
theorem hc1185221 : (K28Cubic.c1 : ZMod 185221) ≠ 0 := by decide
theorem hpExp185221 : ¬ 185221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185243 : Nat.Prime 185243 := by norm_num
theorem hc1185243 : (K28Cubic.c1 : ZMod 185243) ≠ 0 := by decide
theorem hpExp185243 : ¬ 185243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185299 : Nat.Prime 185299 := by norm_num
theorem hc1185299 : (K28Cubic.c1 : ZMod 185299) ≠ 0 := by decide
theorem hpExp185299 : ¬ 185299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185309 : Nat.Prime 185309 := by norm_num
theorem hc1185309 : (K28Cubic.c1 : ZMod 185309) ≠ 0 := by decide
theorem hpExp185309 : ¬ 185309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185323 : Nat.Prime 185323 := by norm_num
theorem hc1185323 : (K28Cubic.c1 : ZMod 185323) ≠ 0 := by decide
theorem hpExp185323 : ¬ 185323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185327 : Nat.Prime 185327 := by norm_num
theorem hc1185327 : (K28Cubic.c1 : ZMod 185327) ≠ 0 := by decide
theorem hpExp185327 : ¬ 185327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185359 : Nat.Prime 185359 := by norm_num
theorem hc1185359 : (K28Cubic.c1 : ZMod 185359) ≠ 0 := by decide
theorem hpExp185359 : ¬ 185359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185363 : Nat.Prime 185363 := by norm_num
theorem hc1185363 : (K28Cubic.c1 : ZMod 185363) ≠ 0 := by decide
theorem hpExp185363 : ¬ 185363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185371 : Nat.Prime 185371 := by norm_num
theorem hc1185371 : (K28Cubic.c1 : ZMod 185371) ≠ 0 := by decide
theorem hpExp185371 : ¬ 185371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185401 : Nat.Prime 185401 := by norm_num
theorem hc1185401 : (K28Cubic.c1 : ZMod 185401) ≠ 0 := by decide
theorem hpExp185401 : ¬ 185401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185429 : Nat.Prime 185429 := by norm_num
theorem hc1185429 : (K28Cubic.c1 : ZMod 185429) ≠ 0 := by decide
theorem hpExp185429 : ¬ 185429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185467 : Nat.Prime 185467 := by norm_num
theorem hc1185467 : (K28Cubic.c1 : ZMod 185467) ≠ 0 := by decide
theorem hpExp185467 : ¬ 185467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185477 : Nat.Prime 185477 := by norm_num
theorem hc1185477 : (K28Cubic.c1 : ZMod 185477) ≠ 0 := by decide
theorem hpExp185477 : ¬ 185477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185483 : Nat.Prime 185483 := by norm_num
theorem hc1185483 : (K28Cubic.c1 : ZMod 185483) ≠ 0 := by decide
theorem hpExp185483 : ¬ 185483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185491 : Nat.Prime 185491 := by norm_num
theorem hc1185491 : (K28Cubic.c1 : ZMod 185491) ≠ 0 := by decide
theorem hpExp185491 : ¬ 185491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185519 : Nat.Prime 185519 := by norm_num
theorem hc1185519 : (K28Cubic.c1 : ZMod 185519) ≠ 0 := by decide
theorem hpExp185519 : ¬ 185519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185531 : Nat.Prime 185531 := by norm_num
theorem hc1185531 : (K28Cubic.c1 : ZMod 185531) ≠ 0 := by decide
theorem hpExp185531 : ¬ 185531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185539 : Nat.Prime 185539 := by norm_num
theorem hc1185539 : (K28Cubic.c1 : ZMod 185539) ≠ 0 := by decide
theorem hpExp185539 : ¬ 185539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185543 : Nat.Prime 185543 := by norm_num
theorem hc1185543 : (K28Cubic.c1 : ZMod 185543) ≠ 0 := by decide
theorem hpExp185543 : ¬ 185543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185551 : Nat.Prime 185551 := by norm_num
theorem hc1185551 : (K28Cubic.c1 : ZMod 185551) ≠ 0 := by decide
theorem hpExp185551 : ¬ 185551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185567 : Nat.Prime 185567 := by norm_num
theorem hc1185567 : (K28Cubic.c1 : ZMod 185567) ≠ 0 := by decide
theorem hpExp185567 : ¬ 185567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185569 : Nat.Prime 185569 := by norm_num
theorem hc1185569 : (K28Cubic.c1 : ZMod 185569) ≠ 0 := by decide
theorem hpExp185569 : ¬ 185569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185593 : Nat.Prime 185593 := by norm_num
theorem hc1185593 : (K28Cubic.c1 : ZMod 185593) ≠ 0 := by decide
theorem hpExp185593 : ¬ 185593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185621 : Nat.Prime 185621 := by norm_num
theorem hc1185621 : (K28Cubic.c1 : ZMod 185621) ≠ 0 := by decide
theorem hpExp185621 : ¬ 185621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185651 : Nat.Prime 185651 := by norm_num
theorem hc1185651 : (K28Cubic.c1 : ZMod 185651) ≠ 0 := by decide
theorem hpExp185651 : ¬ 185651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185677 : Nat.Prime 185677 := by norm_num
theorem hc1185677 : (K28Cubic.c1 : ZMod 185677) ≠ 0 := by decide
theorem hpExp185677 : ¬ 185677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185681 : Nat.Prime 185681 := by norm_num
theorem hc1185681 : (K28Cubic.c1 : ZMod 185681) ≠ 0 := by decide
theorem hpExp185681 : ¬ 185681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185683 : Nat.Prime 185683 := by norm_num
theorem hc1185683 : (K28Cubic.c1 : ZMod 185683) ≠ 0 := by decide
theorem hpExp185683 : ¬ 185683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185699 : Nat.Prime 185699 := by norm_num
theorem hc1185699 : (K28Cubic.c1 : ZMod 185699) ≠ 0 := by decide
theorem hpExp185699 : ¬ 185699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185707 : Nat.Prime 185707 := by norm_num
theorem hc1185707 : (K28Cubic.c1 : ZMod 185707) ≠ 0 := by decide
theorem hpExp185707 : ¬ 185707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185723 : Nat.Prime 185723 := by norm_num
theorem hc1185723 : (K28Cubic.c1 : ZMod 185723) ≠ 0 := by decide
theorem hpExp185723 : ¬ 185723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185737 : Nat.Prime 185737 := by norm_num
theorem hc1185737 : (K28Cubic.c1 : ZMod 185737) ≠ 0 := by decide
theorem hpExp185737 : ¬ 185737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185747 : Nat.Prime 185747 := by norm_num
theorem hc1185747 : (K28Cubic.c1 : ZMod 185747) ≠ 0 := by decide
theorem hpExp185747 : ¬ 185747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185749 : Nat.Prime 185749 := by norm_num
theorem hc1185749 : (K28Cubic.c1 : ZMod 185749) ≠ 0 := by decide
theorem hpExp185749 : ¬ 185749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185767 : Nat.Prime 185767 := by norm_num
theorem hc1185767 : (K28Cubic.c1 : ZMod 185767) ≠ 0 := by decide
theorem hpExp185767 : ¬ 185767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185797 : Nat.Prime 185797 := by norm_num
theorem hc1185797 : (K28Cubic.c1 : ZMod 185797) ≠ 0 := by decide
theorem hpExp185797 : ¬ 185797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185813 : Nat.Prime 185813 := by norm_num
theorem hc1185813 : (K28Cubic.c1 : ZMod 185813) ≠ 0 := by decide
theorem hpExp185813 : ¬ 185813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185819 : Nat.Prime 185819 := by norm_num
theorem hc1185819 : (K28Cubic.c1 : ZMod 185819) ≠ 0 := by decide
theorem hpExp185819 : ¬ 185819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185831 : Nat.Prime 185831 := by norm_num
theorem hc1185831 : (K28Cubic.c1 : ZMod 185831) ≠ 0 := by decide
theorem hpExp185831 : ¬ 185831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185833 : Nat.Prime 185833 := by norm_num
theorem hc1185833 : (K28Cubic.c1 : ZMod 185833) ≠ 0 := by decide
theorem hpExp185833 : ¬ 185833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185873 : Nat.Prime 185873 := by norm_num
theorem hc1185873 : (K28Cubic.c1 : ZMod 185873) ≠ 0 := by decide
theorem hpExp185873 : ¬ 185873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185897 : Nat.Prime 185897 := by norm_num
theorem hc1185897 : (K28Cubic.c1 : ZMod 185897) ≠ 0 := by decide
theorem hpExp185897 : ¬ 185897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185903 : Nat.Prime 185903 := by norm_num
theorem hc1185903 : (K28Cubic.c1 : ZMod 185903) ≠ 0 := by decide
theorem hpExp185903 : ¬ 185903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185917 : Nat.Prime 185917 := by norm_num
theorem hc1185917 : (K28Cubic.c1 : ZMod 185917) ≠ 0 := by decide
theorem hpExp185917 : ¬ 185917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185923 : Nat.Prime 185923 := by norm_num
theorem hc1185923 : (K28Cubic.c1 : ZMod 185923) ≠ 0 := by decide
theorem hpExp185923 : ¬ 185923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185947 : Nat.Prime 185947 := by norm_num
theorem hc1185947 : (K28Cubic.c1 : ZMod 185947) ≠ 0 := by decide
theorem hpExp185947 : ¬ 185947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185951 : Nat.Prime 185951 := by norm_num
theorem hc1185951 : (K28Cubic.c1 : ZMod 185951) ≠ 0 := by decide
theorem hpExp185951 : ¬ 185951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp185987 : Nat.Prime 185987 := by norm_num
theorem hc1185987 : (K28Cubic.c1 : ZMod 185987) ≠ 0 := by decide
theorem hpExp185987 : ¬ 185987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 185987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186007 : Nat.Prime 186007 := by norm_num
theorem hc1186007 : (K28Cubic.c1 : ZMod 186007) ≠ 0 := by decide
theorem hpExp186007 : ¬ 186007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186013 : Nat.Prime 186013 := by norm_num
theorem hc1186013 : (K28Cubic.c1 : ZMod 186013) ≠ 0 := by decide
theorem hpExp186013 : ¬ 186013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp186019 : Nat.Prime 186019 := by norm_num
theorem hc1186019 : (K28Cubic.c1 : ZMod 186019) ≠ 0 := by decide
theorem hpExp186019 : ¬ 186019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 186019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block16640

/-- Raw-root certificates 16640 through 16895; original columns are stored explicitly. -/
def cert16640 : Fin 256 → RootCert := ![
  { original := ⟨16657, by norm_num⟩, p := 183091, hp := Block16640.hp183091, r := 4236, t := 103722, hrt := by decide, hc1 := Block16640.hc1183091, hpExp := Block16640.hpExp183091, ht := by decide },
  { original := ⟨16658, by norm_num⟩, p := 183091, hp := Block16640.hp183091, r := 6167, t := 118066, hrt := by decide, hc1 := Block16640.hc1183091, hpExp := Block16640.hpExp183091, ht := by decide },
  { original := ⟨16659, by norm_num⟩, p := 183091, hp := Block16640.hp183091, r := 172890, t := 144394, hrt := by decide, hc1 := Block16640.hc1183091, hpExp := Block16640.hpExp183091, ht := by decide },
  { original := ⟨16660, by norm_num⟩, p := 183119, hp := Block16640.hp183119, r := 16132, t := 112752, hrt := by decide, hc1 := Block16640.hc1183119, hpExp := Block16640.hpExp183119, ht := by decide },
  { original := ⟨16661, by norm_num⟩, p := 183119, hp := Block16640.hp183119, r := 25167, t := 57219, hrt := by decide, hc1 := Block16640.hc1183119, hpExp := Block16640.hpExp183119, ht := by decide },
  { original := ⟨16662, by norm_num⟩, p := 183119, hp := Block16640.hp183119, r := 42256, t := 13148, hrt := by decide, hc1 := Block16640.hc1183119, hpExp := Block16640.hpExp183119, ht := by decide },
  { original := ⟨16663, by norm_num⟩, p := 183203, hp := Block16640.hp183203, r := 147616, t := 77879, hrt := by decide, hc1 := Block16640.hc1183203, hpExp := Block16640.hpExp183203, ht := by decide },
  { original := ⟨16664, by norm_num⟩, p := 183259, hp := Block16640.hp183259, r := 58946, t := 106615, hrt := by decide, hc1 := Block16640.hc1183259, hpExp := Block16640.hpExp183259, ht := by decide },
  { original := ⟨16665, by norm_num⟩, p := 183263, hp := Block16640.hp183263, r := 65859, t := 134683, hrt := by decide, hc1 := Block16640.hc1183263, hpExp := Block16640.hpExp183263, ht := by decide },
  { original := ⟨16666, by norm_num⟩, p := 183263, hp := Block16640.hp183263, r := 163486, t := 51238, hrt := by decide, hc1 := Block16640.hc1183263, hpExp := Block16640.hpExp183263, ht := by decide },
  { original := ⟨16667, by norm_num⟩, p := 183263, hp := Block16640.hp183263, r := 175021, t := 180605, hrt := by decide, hc1 := Block16640.hc1183263, hpExp := Block16640.hpExp183263, ht := by decide },
  { original := ⟨16668, by norm_num⟩, p := 183289, hp := Block16640.hp183289, r := 146829, t := 144477, hrt := by decide, hc1 := Block16640.hc1183289, hpExp := Block16640.hpExp183289, ht := by decide },
  { original := ⟨16669, by norm_num⟩, p := 183299, hp := Block16640.hp183299, r := 85952, t := 159904, hrt := by decide, hc1 := Block16640.hc1183299, hpExp := Block16640.hpExp183299, ht := by decide },
  { original := ⟨16670, by norm_num⟩, p := 183301, hp := Block16640.hp183301, r := 98478, t := 85159, hrt := by decide, hc1 := Block16640.hc1183301, hpExp := Block16640.hpExp183301, ht := by decide },
  { original := ⟨16671, by norm_num⟩, p := 183307, hp := Block16640.hp183307, r := 162047, t := 129409, hrt := by decide, hc1 := Block16640.hc1183307, hpExp := Block16640.hpExp183307, ht := by decide },
  { original := ⟨16672, by norm_num⟩, p := 183317, hp := Block16640.hp183317, r := 115905, t := 117265, hrt := by decide, hc1 := Block16640.hc1183317, hpExp := Block16640.hpExp183317, ht := by decide },
  { original := ⟨16673, by norm_num⟩, p := 183319, hp := Block16640.hp183319, r := 82953, t := 95029, hrt := by decide, hc1 := Block16640.hc1183319, hpExp := Block16640.hpExp183319, ht := by decide },
  { original := ⟨16674, by norm_num⟩, p := 183349, hp := Block16640.hp183349, r := 114050, t := 54687, hrt := by decide, hc1 := Block16640.hc1183349, hpExp := Block16640.hpExp183349, ht := by decide },
  { original := ⟨16675, by norm_num⟩, p := 183361, hp := Block16640.hp183361, r := 10194, t := 164157, hrt := by decide, hc1 := Block16640.hc1183361, hpExp := Block16640.hpExp183361, ht := by decide },
  { original := ⟨16676, by norm_num⟩, p := 183373, hp := Block16640.hp183373, r := 137030, t := 80183, hrt := by decide, hc1 := Block16640.hc1183373, hpExp := Block16640.hpExp183373, ht := by decide },
  { original := ⟨16677, by norm_num⟩, p := 183377, hp := Block16640.hp183377, r := 12358, t := 3183, hrt := by decide, hc1 := Block16640.hc1183377, hpExp := Block16640.hpExp183377, ht := by decide },
  { original := ⟨16678, by norm_num⟩, p := 183383, hp := Block16640.hp183383, r := 180779, t := 174654, hrt := by decide, hc1 := Block16640.hc1183383, hpExp := Block16640.hpExp183383, ht := by decide },
  { original := ⟨16679, by norm_num⟩, p := 183389, hp := Block16640.hp183389, r := 79055, t := 2166, hrt := by decide, hc1 := Block16640.hc1183389, hpExp := Block16640.hpExp183389, ht := by decide },
  { original := ⟨16680, by norm_num⟩, p := 183437, hp := Block16640.hp183437, r := 17319, t := 36101, hrt := by decide, hc1 := Block16640.hc1183437, hpExp := Block16640.hpExp183437, ht := by decide },
  { original := ⟨16681, by norm_num⟩, p := 183437, hp := Block16640.hp183437, r := 57651, t := 112555, hrt := by decide, hc1 := Block16640.hc1183437, hpExp := Block16640.hpExp183437, ht := by decide },
  { original := ⟨16682, by norm_num⟩, p := 183437, hp := Block16640.hp183437, r := 82383, t := 34781, hrt := by decide, hc1 := Block16640.hc1183437, hpExp := Block16640.hpExp183437, ht := by decide },
  { original := ⟨16683, by norm_num⟩, p := 183451, hp := Block16640.hp183451, r := 6658, t := 84161, hrt := by decide, hc1 := Block16640.hc1183451, hpExp := Block16640.hpExp183451, ht := by decide },
  { original := ⟨16684, by norm_num⟩, p := 183461, hp := Block16640.hp183461, r := 175962, t := 128031, hrt := by decide, hc1 := Block16640.hc1183461, hpExp := Block16640.hpExp183461, ht := by decide },
  { original := ⟨16685, by norm_num⟩, p := 183479, hp := Block16640.hp183479, r := 33844, t := 51682, hrt := by decide, hc1 := Block16640.hc1183479, hpExp := Block16640.hpExp183479, ht := by decide },
  { original := ⟨16686, by norm_num⟩, p := 183487, hp := Block16640.hp183487, r := 138899, t := 47020, hrt := by decide, hc1 := Block16640.hc1183487, hpExp := Block16640.hpExp183487, ht := by decide },
  { original := ⟨16687, by norm_num⟩, p := 183499, hp := Block16640.hp183499, r := 59427, t := 68655, hrt := by decide, hc1 := Block16640.hc1183499, hpExp := Block16640.hpExp183499, ht := by decide },
  { original := ⟨16688, by norm_num⟩, p := 183503, hp := Block16640.hp183503, r := 166274, t := 12309, hrt := by decide, hc1 := Block16640.hc1183503, hpExp := Block16640.hpExp183503, ht := by decide },
  { original := ⟨16689, by norm_num⟩, p := 183509, hp := Block16640.hp183509, r := 21708, t := 99346, hrt := by decide, hc1 := Block16640.hc1183509, hpExp := Block16640.hpExp183509, ht := by decide },
  { original := ⟨16690, by norm_num⟩, p := 183509, hp := Block16640.hp183509, r := 100931, t := 67351, hrt := by decide, hc1 := Block16640.hc1183509, hpExp := Block16640.hpExp183509, ht := by decide },
  { original := ⟨16691, by norm_num⟩, p := 183509, hp := Block16640.hp183509, r := 178592, t := 16812, hrt := by decide, hc1 := Block16640.hc1183509, hpExp := Block16640.hpExp183509, ht := by decide },
  { original := ⟨16692, by norm_num⟩, p := 183511, hp := Block16640.hp183511, r := 126334, t := 64930, hrt := by decide, hc1 := Block16640.hc1183511, hpExp := Block16640.hpExp183511, ht := by decide },
  { original := ⟨16693, by norm_num⟩, p := 183511, hp := Block16640.hp183511, r := 163011, t := 177312, hrt := by decide, hc1 := Block16640.hc1183511, hpExp := Block16640.hpExp183511, ht := by decide },
  { original := ⟨16694, by norm_num⟩, p := 183511, hp := Block16640.hp183511, r := 175158, t := 124780, hrt := by decide, hc1 := Block16640.hc1183511, hpExp := Block16640.hpExp183511, ht := by decide },
  { original := ⟨16695, by norm_num⟩, p := 183523, hp := Block16640.hp183523, r := 62751, t := 156014, hrt := by decide, hc1 := Block16640.hc1183523, hpExp := Block16640.hpExp183523, ht := by decide },
  { original := ⟨16696, by norm_num⟩, p := 183523, hp := Block16640.hp183523, r := 151152, t := 124690, hrt := by decide, hc1 := Block16640.hc1183523, hpExp := Block16640.hpExp183523, ht := by decide },
  { original := ⟨16697, by norm_num⟩, p := 183523, hp := Block16640.hp183523, r := 173977, t := 86342, hrt := by decide, hc1 := Block16640.hc1183523, hpExp := Block16640.hpExp183523, ht := by decide },
  { original := ⟨16698, by norm_num⟩, p := 183569, hp := Block16640.hp183569, r := 64992, t := 109635, hrt := by decide, hc1 := Block16640.hc1183569, hpExp := Block16640.hpExp183569, ht := by decide },
  { original := ⟨16699, by norm_num⟩, p := 183571, hp := Block16640.hp183571, r := 142860, t := 126277, hrt := by decide, hc1 := Block16640.hc1183571, hpExp := Block16640.hpExp183571, ht := by decide },
  { original := ⟨16700, by norm_num⟩, p := 183571, hp := Block16640.hp183571, r := 158386, t := 177414, hrt := by decide, hc1 := Block16640.hc1183571, hpExp := Block16640.hpExp183571, ht := by decide },
  { original := ⟨16701, by norm_num⟩, p := 183571, hp := Block16640.hp183571, r := 172520, t := 63451, hrt := by decide, hc1 := Block16640.hc1183571, hpExp := Block16640.hpExp183571, ht := by decide },
  { original := ⟨16702, by norm_num⟩, p := 183587, hp := Block16640.hp183587, r := 179885, t := 148024, hrt := by decide, hc1 := Block16640.hc1183587, hpExp := Block16640.hpExp183587, ht := by decide },
  { original := ⟨16703, by norm_num⟩, p := 183611, hp := Block16640.hp183611, r := 72362, t := 115207, hrt := by decide, hc1 := Block16640.hc1183611, hpExp := Block16640.hpExp183611, ht := by decide },
  { original := ⟨16704, by norm_num⟩, p := 183637, hp := Block16640.hp183637, r := 17665, t := 65202, hrt := by decide, hc1 := Block16640.hc1183637, hpExp := Block16640.hpExp183637, ht := by decide },
  { original := ⟨16705, by norm_num⟩, p := 183637, hp := Block16640.hp183637, r := 19878, t := 94448, hrt := by decide, hc1 := Block16640.hc1183637, hpExp := Block16640.hpExp183637, ht := by decide },
  { original := ⟨16706, by norm_num⟩, p := 183637, hp := Block16640.hp183637, r := 128128, t := 23987, hrt := by decide, hc1 := Block16640.hc1183637, hpExp := Block16640.hpExp183637, ht := by decide },
  { original := ⟨16707, by norm_num⟩, p := 183661, hp := Block16640.hp183661, r := 50237, t := 115142, hrt := by decide, hc1 := Block16640.hc1183661, hpExp := Block16640.hpExp183661, ht := by decide },
  { original := ⟨16708, by norm_num⟩, p := 183661, hp := Block16640.hp183661, r := 100247, t := 74488, hrt := by decide, hc1 := Block16640.hc1183661, hpExp := Block16640.hpExp183661, ht := by decide },
  { original := ⟨16709, by norm_num⟩, p := 183661, hp := Block16640.hp183661, r := 154161, t := 177692, hrt := by decide, hc1 := Block16640.hc1183661, hpExp := Block16640.hpExp183661, ht := by decide },
  { original := ⟨16710, by norm_num⟩, p := 183691, hp := Block16640.hp183691, r := 121528, t := 82180, hrt := by decide, hc1 := Block16640.hc1183691, hpExp := Block16640.hpExp183691, ht := by decide },
  { original := ⟨16711, by norm_num⟩, p := 183691, hp := Block16640.hp183691, r := 122775, t := 7061, hrt := by decide, hc1 := Block16640.hc1183691, hpExp := Block16640.hpExp183691, ht := by decide },
  { original := ⟨16712, by norm_num⟩, p := 183691, hp := Block16640.hp183691, r := 144912, t := 94450, hrt := by decide, hc1 := Block16640.hc1183691, hpExp := Block16640.hpExp183691, ht := by decide },
  { original := ⟨16713, by norm_num⟩, p := 183697, hp := Block16640.hp183697, r := 19034, t := 149453, hrt := by decide, hc1 := Block16640.hc1183697, hpExp := Block16640.hpExp183697, ht := by decide },
  { original := ⟨16714, by norm_num⟩, p := 183707, hp := Block16640.hp183707, r := 96859, t := 18987, hrt := by decide, hc1 := Block16640.hc1183707, hpExp := Block16640.hpExp183707, ht := by decide },
  { original := ⟨16715, by norm_num⟩, p := 183709, hp := Block16640.hp183709, r := 23963, t := 181768, hrt := by decide, hc1 := Block16640.hc1183709, hpExp := Block16640.hpExp183709, ht := by decide },
  { original := ⟨16716, by norm_num⟩, p := 183709, hp := Block16640.hp183709, r := 48755, t := 151247, hrt := by decide, hc1 := Block16640.hc1183709, hpExp := Block16640.hpExp183709, ht := by decide },
  { original := ⟨16717, by norm_num⟩, p := 183709, hp := Block16640.hp183709, r := 135920, t := 34403, hrt := by decide, hc1 := Block16640.hc1183709, hpExp := Block16640.hpExp183709, ht := by decide },
  { original := ⟨16718, by norm_num⟩, p := 183761, hp := Block16640.hp183761, r := 167088, t := 52074, hrt := by decide, hc1 := Block16640.hc1183761, hpExp := Block16640.hpExp183761, ht := by decide },
  { original := ⟨16719, by norm_num⟩, p := 183763, hp := Block16640.hp183763, r := 172587, t := 121296, hrt := by decide, hc1 := Block16640.hc1183763, hpExp := Block16640.hpExp183763, ht := by decide },
  { original := ⟨16720, by norm_num⟩, p := 183797, hp := Block16640.hp183797, r := 133665, t := 182065, hrt := by decide, hc1 := Block16640.hc1183797, hpExp := Block16640.hpExp183797, ht := by decide },
  { original := ⟨16721, by norm_num⟩, p := 183809, hp := Block16640.hp183809, r := 33888, t := 120688, hrt := by decide, hc1 := Block16640.hc1183809, hpExp := Block16640.hpExp183809, ht := by decide },
  { original := ⟨16722, by norm_num⟩, p := 183809, hp := Block16640.hp183809, r := 70209, t := 11994, hrt := by decide, hc1 := Block16640.hc1183809, hpExp := Block16640.hpExp183809, ht := by decide },
  { original := ⟨16723, by norm_num⟩, p := 183809, hp := Block16640.hp183809, r := 131558, t := 51127, hrt := by decide, hc1 := Block16640.hc1183809, hpExp := Block16640.hpExp183809, ht := by decide },
  { original := ⟨16724, by norm_num⟩, p := 183823, hp := Block16640.hp183823, r := 48764, t := 155027, hrt := by decide, hc1 := Block16640.hc1183823, hpExp := Block16640.hpExp183823, ht := by decide },
  { original := ⟨16725, by norm_num⟩, p := 183829, hp := Block16640.hp183829, r := 91163, t := 65317, hrt := by decide, hc1 := Block16640.hc1183829, hpExp := Block16640.hpExp183829, ht := by decide },
  { original := ⟨16726, by norm_num⟩, p := 183871, hp := Block16640.hp183871, r := 51615, t := 128443, hrt := by decide, hc1 := Block16640.hc1183871, hpExp := Block16640.hpExp183871, ht := by decide },
  { original := ⟨16727, by norm_num⟩, p := 183881, hp := Block16640.hp183881, r := 146258, t := 13003, hrt := by decide, hc1 := Block16640.hc1183881, hpExp := Block16640.hpExp183881, ht := by decide },
  { original := ⟨16728, by norm_num⟩, p := 183907, hp := Block16640.hp183907, r := 137268, t := 20046, hrt := by decide, hc1 := Block16640.hc1183907, hpExp := Block16640.hpExp183907, ht := by decide },
  { original := ⟨16729, by norm_num⟩, p := 183917, hp := Block16640.hp183917, r := 93004, t := 12353, hrt := by decide, hc1 := Block16640.hc1183917, hpExp := Block16640.hpExp183917, ht := by decide },
  { original := ⟨16730, by norm_num⟩, p := 183917, hp := Block16640.hp183917, r := 168957, t := 91091, hrt := by decide, hc1 := Block16640.hc1183917, hpExp := Block16640.hpExp183917, ht := by decide },
  { original := ⟨16731, by norm_num⟩, p := 183917, hp := Block16640.hp183917, r := 183334, t := 80473, hrt := by decide, hc1 := Block16640.hc1183917, hpExp := Block16640.hpExp183917, ht := by decide },
  { original := ⟨16732, by norm_num⟩, p := 183919, hp := Block16640.hp183919, r := 94986, t := 136728, hrt := by decide, hc1 := Block16640.hc1183919, hpExp := Block16640.hpExp183919, ht := by decide },
  { original := ⟨16733, by norm_num⟩, p := 183959, hp := Block16640.hp183959, r := 34009, t := 153883, hrt := by decide, hc1 := Block16640.hc1183959, hpExp := Block16640.hpExp183959, ht := by decide },
  { original := ⟨16734, by norm_num⟩, p := 183971, hp := Block16640.hp183971, r := 7606, t := 166709, hrt := by decide, hc1 := Block16640.hc1183971, hpExp := Block16640.hpExp183971, ht := by decide },
  { original := ⟨16735, by norm_num⟩, p := 183979, hp := Block16640.hp183979, r := 141536, t := 119629, hrt := by decide, hc1 := Block16640.hc1183979, hpExp := Block16640.hpExp183979, ht := by decide },
  { original := ⟨16736, by norm_num⟩, p := 184003, hp := Block16640.hp184003, r := 34093, t := 7387, hrt := by decide, hc1 := Block16640.hc1184003, hpExp := Block16640.hpExp184003, ht := by decide },
  { original := ⟨16737, by norm_num⟩, p := 184003, hp := Block16640.hp184003, r := 34595, t := 113598, hrt := by decide, hc1 := Block16640.hc1184003, hpExp := Block16640.hpExp184003, ht := by decide },
  { original := ⟨16738, by norm_num⟩, p := 184003, hp := Block16640.hp184003, r := 114680, t := 63018, hrt := by decide, hc1 := Block16640.hc1184003, hpExp := Block16640.hpExp184003, ht := by decide },
  { original := ⟨16739, by norm_num⟩, p := 184007, hp := Block16640.hp184007, r := 40524, t := 76518, hrt := by decide, hc1 := Block16640.hc1184007, hpExp := Block16640.hpExp184007, ht := by decide },
  { original := ⟨16740, by norm_num⟩, p := 184031, hp := Block16640.hp184031, r := 115916, t := 42929, hrt := by decide, hc1 := Block16640.hc1184031, hpExp := Block16640.hpExp184031, ht := by decide },
  { original := ⟨16741, by norm_num⟩, p := 184039, hp := Block16640.hp184039, r := 67473, t := 43601, hrt := by decide, hc1 := Block16640.hc1184039, hpExp := Block16640.hpExp184039, ht := by decide },
  { original := ⟨16742, by norm_num⟩, p := 184043, hp := Block16640.hp184043, r := 11552, t := 123600, hrt := by decide, hc1 := Block16640.hc1184043, hpExp := Block16640.hpExp184043, ht := by decide },
  { original := ⟨16743, by norm_num⟩, p := 184043, hp := Block16640.hp184043, r := 96997, t := 74338, hrt := by decide, hc1 := Block16640.hc1184043, hpExp := Block16640.hpExp184043, ht := by decide },
  { original := ⟨16744, by norm_num⟩, p := 184043, hp := Block16640.hp184043, r := 171428, t := 170148, hrt := by decide, hc1 := Block16640.hc1184043, hpExp := Block16640.hpExp184043, ht := by decide },
  { original := ⟨16745, by norm_num⟩, p := 184057, hp := Block16640.hp184057, r := 28179, t := 14304, hrt := by decide, hc1 := Block16640.hc1184057, hpExp := Block16640.hpExp184057, ht := by decide },
  { original := ⟨16746, by norm_num⟩, p := 184081, hp := Block16640.hp184081, r := 61021, t := 132351, hrt := by decide, hc1 := Block16640.hc1184081, hpExp := Block16640.hpExp184081, ht := by decide },
  { original := ⟨16747, by norm_num⟩, p := 184081, hp := Block16640.hp184081, r := 103000, t := 38116, hrt := by decide, hc1 := Block16640.hc1184081, hpExp := Block16640.hpExp184081, ht := by decide },
  { original := ⟨16748, by norm_num⟩, p := 184081, hp := Block16640.hp184081, r := 124272, t := 13614, hrt := by decide, hc1 := Block16640.hc1184081, hpExp := Block16640.hpExp184081, ht := by decide },
  { original := ⟨16749, by norm_num⟩, p := 184111, hp := Block16640.hp184111, r := 176625, t := 62221, hrt := by decide, hc1 := Block16640.hc1184111, hpExp := Block16640.hpExp184111, ht := by decide },
  { original := ⟨16750, by norm_num⟩, p := 184153, hp := Block16640.hp184153, r := 7101, t := 60523, hrt := by decide, hc1 := Block16640.hc1184153, hpExp := Block16640.hpExp184153, ht := by decide },
  { original := ⟨16751, by norm_num⟩, p := 184157, hp := Block16640.hp184157, r := 130823, t := 150914, hrt := by decide, hc1 := Block16640.hc1184157, hpExp := Block16640.hpExp184157, ht := by decide },
  { original := ⟨16752, by norm_num⟩, p := 184187, hp := Block16640.hp184187, r := 87770, t := 167569, hrt := by decide, hc1 := Block16640.hc1184187, hpExp := Block16640.hpExp184187, ht := by decide },
  { original := ⟨16753, by norm_num⟩, p := 184211, hp := Block16640.hp184211, r := 155916, t := 67340, hrt := by decide, hc1 := Block16640.hc1184211, hpExp := Block16640.hpExp184211, ht := by decide },
  { original := ⟨16754, by norm_num⟩, p := 184273, hp := Block16640.hp184273, r := 12890, t := 117737, hrt := by decide, hc1 := Block16640.hc1184273, hpExp := Block16640.hpExp184273, ht := by decide },
  { original := ⟨16755, by norm_num⟩, p := 184279, hp := Block16640.hp184279, r := 81079, t := 40651, hrt := by decide, hc1 := Block16640.hc1184279, hpExp := Block16640.hpExp184279, ht := by decide },
  { original := ⟨16756, by norm_num⟩, p := 184279, hp := Block16640.hp184279, r := 132578, t := 144320, hrt := by decide, hc1 := Block16640.hc1184279, hpExp := Block16640.hpExp184279, ht := by decide },
  { original := ⟨16757, by norm_num⟩, p := 184279, hp := Block16640.hp184279, r := 157618, t := 183587, hrt := by decide, hc1 := Block16640.hc1184279, hpExp := Block16640.hpExp184279, ht := by decide },
  { original := ⟨16758, by norm_num⟩, p := 184291, hp := Block16640.hp184291, r := 962, t := 9895, hrt := by decide, hc1 := Block16640.hc1184291, hpExp := Block16640.hpExp184291, ht := by decide },
  { original := ⟨16759, by norm_num⟩, p := 184309, hp := Block16640.hp184309, r := 50696, t := 151351, hrt := by decide, hc1 := Block16640.hc1184309, hpExp := Block16640.hpExp184309, ht := by decide },
  { original := ⟨16760, by norm_num⟩, p := 184351, hp := Block16640.hp184351, r := 55162, t := 97946, hrt := by decide, hc1 := Block16640.hc1184351, hpExp := Block16640.hpExp184351, ht := by decide },
  { original := ⟨16761, by norm_num⟩, p := 184351, hp := Block16640.hp184351, r := 174751, t := 76843, hrt := by decide, hc1 := Block16640.hc1184351, hpExp := Block16640.hpExp184351, ht := by decide },
  { original := ⟨16762, by norm_num⟩, p := 184351, hp := Block16640.hp184351, r := 177043, t := 9562, hrt := by decide, hc1 := Block16640.hc1184351, hpExp := Block16640.hpExp184351, ht := by decide },
  { original := ⟨16763, by norm_num⟩, p := 184417, hp := Block16640.hp184417, r := 144816, t := 108105, hrt := by decide, hc1 := Block16640.hc1184417, hpExp := Block16640.hpExp184417, ht := by decide },
  { original := ⟨16764, by norm_num⟩, p := 184441, hp := Block16640.hp184441, r := 71775, t := 81796, hrt := by decide, hc1 := Block16640.hc1184441, hpExp := Block16640.hpExp184441, ht := by decide },
  { original := ⟨16765, by norm_num⟩, p := 184447, hp := Block16640.hp184447, r := 147979, t := 39820, hrt := by decide, hc1 := Block16640.hc1184447, hpExp := Block16640.hpExp184447, ht := by decide },
  { original := ⟨16766, by norm_num⟩, p := 184463, hp := Block16640.hp184463, r := 10974, t := 118615, hrt := by decide, hc1 := Block16640.hc1184463, hpExp := Block16640.hpExp184463, ht := by decide },
  { original := ⟨16767, by norm_num⟩, p := 184463, hp := Block16640.hp184463, r := 16965, t := 57061, hrt := by decide, hc1 := Block16640.hc1184463, hpExp := Block16640.hpExp184463, ht := by decide },
  { original := ⟨16768, by norm_num⟩, p := 184463, hp := Block16640.hp184463, r := 36929, t := 8787, hrt := by decide, hc1 := Block16640.hc1184463, hpExp := Block16640.hpExp184463, ht := by decide },
  { original := ⟨16769, by norm_num⟩, p := 184477, hp := Block16640.hp184477, r := 38683, t := 34801, hrt := by decide, hc1 := Block16640.hc1184477, hpExp := Block16640.hpExp184477, ht := by decide },
  { original := ⟨16770, by norm_num⟩, p := 184477, hp := Block16640.hp184477, r := 85961, t := 137163, hrt := by decide, hc1 := Block16640.hc1184477, hpExp := Block16640.hpExp184477, ht := by decide },
  { original := ⟨16771, by norm_num⟩, p := 184477, hp := Block16640.hp184477, r := 112011, t := 12513, hrt := by decide, hc1 := Block16640.hc1184477, hpExp := Block16640.hpExp184477, ht := by decide },
  { original := ⟨16772, by norm_num⟩, p := 184487, hp := Block16640.hp184487, r := 8289, t := 67743, hrt := by decide, hc1 := Block16640.hc1184487, hpExp := Block16640.hpExp184487, ht := by decide },
  { original := ⟨16773, by norm_num⟩, p := 184517, hp := Block16640.hp184517, r := 97843, t := 138001, hrt := by decide, hc1 := Block16640.hc1184517, hpExp := Block16640.hpExp184517, ht := by decide },
  { original := ⟨16774, by norm_num⟩, p := 184523, hp := Block16640.hp184523, r := 73781, t := 118966, hrt := by decide, hc1 := Block16640.hc1184523, hpExp := Block16640.hpExp184523, ht := by decide },
  { original := ⟨16775, by norm_num⟩, p := 184553, hp := Block16640.hp184553, r := 69119, t := 163918, hrt := by decide, hc1 := Block16640.hc1184553, hpExp := Block16640.hpExp184553, ht := by decide },
  { original := ⟨16776, by norm_num⟩, p := 184567, hp := Block16640.hp184567, r := 173948, t := 65406, hrt := by decide, hc1 := Block16640.hc1184567, hpExp := Block16640.hpExp184567, ht := by decide },
  { original := ⟨16777, by norm_num⟩, p := 184571, hp := Block16640.hp184571, r := 5790, t := 39183, hrt := by decide, hc1 := Block16640.hc1184571, hpExp := Block16640.hpExp184571, ht := by decide },
  { original := ⟨16778, by norm_num⟩, p := 184571, hp := Block16640.hp184571, r := 128812, t := 118803, hrt := by decide, hc1 := Block16640.hc1184571, hpExp := Block16640.hpExp184571, ht := by decide },
  { original := ⟨16779, by norm_num⟩, p := 184571, hp := Block16640.hp184571, r := 171860, t := 26585, hrt := by decide, hc1 := Block16640.hc1184571, hpExp := Block16640.hpExp184571, ht := by decide },
  { original := ⟨16780, by norm_num⟩, p := 184577, hp := Block16640.hp184577, r := 155950, t := 71213, hrt := by decide, hc1 := Block16640.hc1184577, hpExp := Block16640.hpExp184577, ht := by decide },
  { original := ⟨16781, by norm_num⟩, p := 184607, hp := Block16640.hp184607, r := 158251, t := 158510, hrt := by decide, hc1 := Block16640.hc1184607, hpExp := Block16640.hpExp184607, ht := by decide },
  { original := ⟨16782, by norm_num⟩, p := 184609, hp := Block16640.hp184609, r := 48078, t := 119490, hrt := by decide, hc1 := Block16640.hc1184609, hpExp := Block16640.hpExp184609, ht := by decide },
  { original := ⟨16783, by norm_num⟩, p := 184627, hp := Block16640.hp184627, r := 94642, t := 114638, hrt := by decide, hc1 := Block16640.hc1184627, hpExp := Block16640.hpExp184627, ht := by decide },
  { original := ⟨16784, by norm_num⟩, p := 184631, hp := Block16640.hp184631, r := 137662, t := 155454, hrt := by decide, hc1 := Block16640.hc1184631, hpExp := Block16640.hpExp184631, ht := by decide },
  { original := ⟨16785, by norm_num⟩, p := 184633, hp := Block16640.hp184633, r := 3402, t := 26912, hrt := by decide, hc1 := Block16640.hc1184633, hpExp := Block16640.hpExp184633, ht := by decide },
  { original := ⟨16786, by norm_num⟩, p := 184649, hp := Block16640.hp184649, r := 45662, t := 19347, hrt := by decide, hc1 := Block16640.hc1184649, hpExp := Block16640.hpExp184649, ht := by decide },
  { original := ⟨16787, by norm_num⟩, p := 184687, hp := Block16640.hp184687, r := 109404, t := 119211, hrt := by decide, hc1 := Block16640.hc1184687, hpExp := Block16640.hpExp184687, ht := by decide },
  { original := ⟨16788, by norm_num⟩, p := 184703, hp := Block16640.hp184703, r := 11365, t := 57059, hrt := by decide, hc1 := Block16640.hc1184703, hpExp := Block16640.hpExp184703, ht := by decide },
  { original := ⟨16789, by norm_num⟩, p := 184703, hp := Block16640.hp184703, r := 62540, t := 102976, hrt := by decide, hc1 := Block16640.hc1184703, hpExp := Block16640.hpExp184703, ht := by decide },
  { original := ⟨16790, by norm_num⟩, p := 184703, hp := Block16640.hp184703, r := 137683, t := 24668, hrt := by decide, hc1 := Block16640.hc1184703, hpExp := Block16640.hpExp184703, ht := by decide },
  { original := ⟨16791, by norm_num⟩, p := 184711, hp := Block16640.hp184711, r := 16601, t := 24331, hrt := by decide, hc1 := Block16640.hc1184711, hpExp := Block16640.hpExp184711, ht := by decide },
  { original := ⟨16792, by norm_num⟩, p := 184711, hp := Block16640.hp184711, r := 34410, t := 114300, hrt := by decide, hc1 := Block16640.hc1184711, hpExp := Block16640.hpExp184711, ht := by decide },
  { original := ⟨16793, by norm_num⟩, p := 184711, hp := Block16640.hp184711, r := 121132, t := 46080, hrt := by decide, hc1 := Block16640.hc1184711, hpExp := Block16640.hpExp184711, ht := by decide },
  { original := ⟨16794, by norm_num⟩, p := 184721, hp := Block16640.hp184721, r := 81805, t := 66583, hrt := by decide, hc1 := Block16640.hc1184721, hpExp := Block16640.hpExp184721, ht := by decide },
  { original := ⟨16795, by norm_num⟩, p := 184727, hp := Block16640.hp184727, r := 112860, t := 115765, hrt := by decide, hc1 := Block16640.hc1184727, hpExp := Block16640.hpExp184727, ht := by decide },
  { original := ⟨16796, by norm_num⟩, p := 184733, hp := Block16640.hp184733, r := 166332, t := 114492, hrt := by decide, hc1 := Block16640.hc1184733, hpExp := Block16640.hpExp184733, ht := by decide },
  { original := ⟨16797, by norm_num⟩, p := 184753, hp := Block16640.hp184753, r := 72430, t := 150718, hrt := by decide, hc1 := Block16640.hc1184753, hpExp := Block16640.hpExp184753, ht := by decide },
  { original := ⟨16798, by norm_num⟩, p := 184777, hp := Block16640.hp184777, r := 8, t := 81340, hrt := by decide, hc1 := Block16640.hc1184777, hpExp := Block16640.hpExp184777, ht := by decide },
  { original := ⟨16799, by norm_num⟩, p := 184823, hp := Block16640.hp184823, r := 113951, t := 123706, hrt := by decide, hc1 := Block16640.hc1184823, hpExp := Block16640.hpExp184823, ht := by decide },
  { original := ⟨16800, by norm_num⟩, p := 184823, hp := Block16640.hp184823, r := 169192, t := 20040, hrt := by decide, hc1 := Block16640.hc1184823, hpExp := Block16640.hpExp184823, ht := by decide },
  { original := ⟨16801, by norm_num⟩, p := 184823, hp := Block16640.hp184823, r := 184388, t := 41077, hrt := by decide, hc1 := Block16640.hc1184823, hpExp := Block16640.hpExp184823, ht := by decide },
  { original := ⟨16802, by norm_num⟩, p := 184829, hp := Block16640.hp184829, r := 161709, t := 163121, hrt := by decide, hc1 := Block16640.hc1184829, hpExp := Block16640.hpExp184829, ht := by decide },
  { original := ⟨16803, by norm_num⟩, p := 184837, hp := Block16640.hp184837, r := 101009, t := 3706, hrt := by decide, hc1 := Block16640.hc1184837, hpExp := Block16640.hpExp184837, ht := by decide },
  { original := ⟨16804, by norm_num⟩, p := 184843, hp := Block16640.hp184843, r := 38600, t := 91262, hrt := by decide, hc1 := Block16640.hc1184843, hpExp := Block16640.hpExp184843, ht := by decide },
  { original := ⟨16805, by norm_num⟩, p := 184843, hp := Block16640.hp184843, r := 60275, t := 104861, hrt := by decide, hc1 := Block16640.hc1184843, hpExp := Block16640.hpExp184843, ht := by decide },
  { original := ⟨16806, by norm_num⟩, p := 184843, hp := Block16640.hp184843, r := 98743, t := 173563, hrt := by decide, hc1 := Block16640.hc1184843, hpExp := Block16640.hpExp184843, ht := by decide },
  { original := ⟨16807, by norm_num⟩, p := 184879, hp := Block16640.hp184879, r := 40965, t := 129215, hrt := by decide, hc1 := Block16640.hc1184879, hpExp := Block16640.hpExp184879, ht := by decide },
  { original := ⟨16808, by norm_num⟩, p := 184879, hp := Block16640.hp184879, r := 79077, t := 100856, hrt := by decide, hc1 := Block16640.hc1184879, hpExp := Block16640.hpExp184879, ht := by decide },
  { original := ⟨16809, by norm_num⟩, p := 184879, hp := Block16640.hp184879, r := 138038, t := 139687, hrt := by decide, hc1 := Block16640.hc1184879, hpExp := Block16640.hpExp184879, ht := by decide },
  { original := ⟨16810, by norm_num⟩, p := 184901, hp := Block16640.hp184901, r := 48871, t := 31758, hrt := by decide, hc1 := Block16640.hc1184901, hpExp := Block16640.hpExp184901, ht := by decide },
  { original := ⟨16811, by norm_num⟩, p := 184903, hp := Block16640.hp184903, r := 102127, t := 147603, hrt := by decide, hc1 := Block16640.hc1184903, hpExp := Block16640.hpExp184903, ht := by decide },
  { original := ⟨16812, by norm_num⟩, p := 184913, hp := Block16640.hp184913, r := 58020, t := 158112, hrt := by decide, hc1 := Block16640.hc1184913, hpExp := Block16640.hpExp184913, ht := by decide },
  { original := ⟨16813, by norm_num⟩, p := 184949, hp := Block16640.hp184949, r := 132515, t := 169936, hrt := by decide, hc1 := Block16640.hc1184949, hpExp := Block16640.hpExp184949, ht := by decide },
  { original := ⟨16814, by norm_num⟩, p := 184967, hp := Block16640.hp184967, r := 36858, t := 184294, hrt := by decide, hc1 := Block16640.hc1184967, hpExp := Block16640.hpExp184967, ht := by decide },
  { original := ⟨16815, by norm_num⟩, p := 184993, hp := Block16640.hp184993, r := 133359, t := 43600, hrt := by decide, hc1 := Block16640.hc1184993, hpExp := Block16640.hpExp184993, ht := by decide },
  { original := ⟨16816, by norm_num⟩, p := 184997, hp := Block16640.hp184997, r := 79843, t := 27844, hrt := by decide, hc1 := Block16640.hc1184997, hpExp := Block16640.hpExp184997, ht := by decide },
  { original := ⟨16817, by norm_num⟩, p := 184997, hp := Block16640.hp184997, r := 83754, t := 112349, hrt := by decide, hc1 := Block16640.hc1184997, hpExp := Block16640.hpExp184997, ht := by decide },
  { original := ⟨16818, by norm_num⟩, p := 184997, hp := Block16640.hp184997, r := 108748, t := 44804, hrt := by decide, hc1 := Block16640.hc1184997, hpExp := Block16640.hpExp184997, ht := by decide },
  { original := ⟨16819, by norm_num⟩, p := 184999, hp := Block16640.hp184999, r := 83692, t := 133903, hrt := by decide, hc1 := Block16640.hc1184999, hpExp := Block16640.hpExp184999, ht := by decide },
  { original := ⟨16820, by norm_num⟩, p := 185051, hp := Block16640.hp185051, r := 27479, t := 96164, hrt := by decide, hc1 := Block16640.hc1185051, hpExp := Block16640.hpExp185051, ht := by decide },
  { original := ⟨16821, by norm_num⟩, p := 185057, hp := Block16640.hp185057, r := 42423, t := 84243, hrt := by decide, hc1 := Block16640.hc1185057, hpExp := Block16640.hpExp185057, ht := by decide },
  { original := ⟨16822, by norm_num⟩, p := 185057, hp := Block16640.hp185057, r := 62236, t := 100434, hrt := by decide, hc1 := Block16640.hc1185057, hpExp := Block16640.hpExp185057, ht := by decide },
  { original := ⟨16823, by norm_num⟩, p := 185057, hp := Block16640.hp185057, r := 146207, t := 380, hrt := by decide, hc1 := Block16640.hc1185057, hpExp := Block16640.hpExp185057, ht := by decide },
  { original := ⟨16824, by norm_num⟩, p := 185069, hp := Block16640.hp185069, r := 82715, t := 19760, hrt := by decide, hc1 := Block16640.hc1185069, hpExp := Block16640.hpExp185069, ht := by decide },
  { original := ⟨16825, by norm_num⟩, p := 185071, hp := Block16640.hp185071, r := 63061, t := 7105, hrt := by decide, hc1 := Block16640.hc1185071, hpExp := Block16640.hpExp185071, ht := by decide },
  { original := ⟨16826, by norm_num⟩, p := 185089, hp := Block16640.hp185089, r := 10735, t := 48840, hrt := by decide, hc1 := Block16640.hc1185089, hpExp := Block16640.hpExp185089, ht := by decide },
  { original := ⟨16827, by norm_num⟩, p := 185099, hp := Block16640.hp185099, r := 120036, t := 151061, hrt := by decide, hc1 := Block16640.hc1185099, hpExp := Block16640.hpExp185099, ht := by decide },
  { original := ⟨16828, by norm_num⟩, p := 185149, hp := Block16640.hp185149, r := 7236, t := 41149, hrt := by decide, hc1 := Block16640.hc1185149, hpExp := Block16640.hpExp185149, ht := by decide },
  { original := ⟨16829, by norm_num⟩, p := 185149, hp := Block16640.hp185149, r := 53069, t := 155629, hrt := by decide, hc1 := Block16640.hc1185149, hpExp := Block16640.hpExp185149, ht := by decide },
  { original := ⟨16830, by norm_num⟩, p := 185149, hp := Block16640.hp185149, r := 183265, t := 173520, hrt := by decide, hc1 := Block16640.hc1185149, hpExp := Block16640.hpExp185149, ht := by decide },
  { original := ⟨16831, by norm_num⟩, p := 185153, hp := Block16640.hp185153, r := 76511, t := 65912, hrt := by decide, hc1 := Block16640.hc1185153, hpExp := Block16640.hpExp185153, ht := by decide },
  { original := ⟨16832, by norm_num⟩, p := 185161, hp := Block16640.hp185161, r := 90825, t := 176510, hrt := by decide, hc1 := Block16640.hc1185161, hpExp := Block16640.hpExp185161, ht := by decide },
  { original := ⟨16833, by norm_num⟩, p := 185167, hp := Block16640.hp185167, r := 173542, t := 37122, hrt := by decide, hc1 := Block16640.hc1185167, hpExp := Block16640.hpExp185167, ht := by decide },
  { original := ⟨16834, by norm_num⟩, p := 185183, hp := Block16640.hp185183, r := 106278, t := 62082, hrt := by decide, hc1 := Block16640.hc1185183, hpExp := Block16640.hpExp185183, ht := by decide },
  { original := ⟨16835, by norm_num⟩, p := 185183, hp := Block16640.hp185183, r := 112221, t := 172907, hrt := by decide, hc1 := Block16640.hc1185183, hpExp := Block16640.hpExp185183, ht := by decide },
  { original := ⟨16836, by norm_num⟩, p := 185183, hp := Block16640.hp185183, r := 166862, t := 135377, hrt := by decide, hc1 := Block16640.hc1185183, hpExp := Block16640.hpExp185183, ht := by decide },
  { original := ⟨16837, by norm_num⟩, p := 185189, hp := Block16640.hp185189, r := 141097, t := 121686, hrt := by decide, hc1 := Block16640.hc1185189, hpExp := Block16640.hpExp185189, ht := by decide },
  { original := ⟨16838, by norm_num⟩, p := 185221, hp := Block16640.hp185221, r := 169528, t := 181867, hrt := by decide, hc1 := Block16640.hc1185221, hpExp := Block16640.hpExp185221, ht := by decide },
  { original := ⟨16839, by norm_num⟩, p := 185243, hp := Block16640.hp185243, r := 88189, t := 92345, hrt := by decide, hc1 := Block16640.hc1185243, hpExp := Block16640.hpExp185243, ht := by decide },
  { original := ⟨16840, by norm_num⟩, p := 185299, hp := Block16640.hp185299, r := 179192, t := 109948, hrt := by decide, hc1 := Block16640.hc1185299, hpExp := Block16640.hpExp185299, ht := by decide },
  { original := ⟨16841, by norm_num⟩, p := 185309, hp := Block16640.hp185309, r := 28625, t := 137270, hrt := by decide, hc1 := Block16640.hc1185309, hpExp := Block16640.hpExp185309, ht := by decide },
  { original := ⟨16842, by norm_num⟩, p := 185309, hp := Block16640.hp185309, r := 120637, t := 146579, hrt := by decide, hc1 := Block16640.hc1185309, hpExp := Block16640.hpExp185309, ht := by decide },
  { original := ⟨16843, by norm_num⟩, p := 185309, hp := Block16640.hp185309, r := 133922, t := 86769, hrt := by decide, hc1 := Block16640.hc1185309, hpExp := Block16640.hpExp185309, ht := by decide },
  { original := ⟨16844, by norm_num⟩, p := 185323, hp := Block16640.hp185323, r := 5839, t := 44512, hrt := by decide, hc1 := Block16640.hc1185323, hpExp := Block16640.hpExp185323, ht := by decide },
  { original := ⟨16845, by norm_num⟩, p := 185323, hp := Block16640.hp185323, r := 61861, t := 101762, hrt := by decide, hc1 := Block16640.hc1185323, hpExp := Block16640.hpExp185323, ht := by decide },
  { original := ⟨16846, by norm_num⟩, p := 185323, hp := Block16640.hp185323, r := 150150, t := 39049, hrt := by decide, hc1 := Block16640.hc1185323, hpExp := Block16640.hpExp185323, ht := by decide },
  { original := ⟨16847, by norm_num⟩, p := 185327, hp := Block16640.hp185327, r := 82728, t := 55802, hrt := by decide, hc1 := Block16640.hc1185327, hpExp := Block16640.hpExp185327, ht := by decide },
  { original := ⟨16848, by norm_num⟩, p := 185359, hp := Block16640.hp185359, r := 67728, t := 121398, hrt := by decide, hc1 := Block16640.hc1185359, hpExp := Block16640.hpExp185359, ht := by decide },
  { original := ⟨16849, by norm_num⟩, p := 185363, hp := Block16640.hp185363, r := 4813, t := 116198, hrt := by decide, hc1 := Block16640.hc1185363, hpExp := Block16640.hpExp185363, ht := by decide },
  { original := ⟨16850, by norm_num⟩, p := 185371, hp := Block16640.hp185371, r := 168454, t := 140932, hrt := by decide, hc1 := Block16640.hc1185371, hpExp := Block16640.hpExp185371, ht := by decide },
  { original := ⟨16851, by norm_num⟩, p := 185401, hp := Block16640.hp185401, r := 23410, t := 120552, hrt := by decide, hc1 := Block16640.hc1185401, hpExp := Block16640.hpExp185401, ht := by decide },
  { original := ⟨16852, by norm_num⟩, p := 185429, hp := Block16640.hp185429, r := 156189, t := 31746, hrt := by decide, hc1 := Block16640.hc1185429, hpExp := Block16640.hpExp185429, ht := by decide },
  { original := ⟨16853, by norm_num⟩, p := 185467, hp := Block16640.hp185467, r := 47533, t := 20785, hrt := by decide, hc1 := Block16640.hc1185467, hpExp := Block16640.hpExp185467, ht := by decide },
  { original := ⟨16854, by norm_num⟩, p := 185467, hp := Block16640.hp185467, r := 166052, t := 26220, hrt := by decide, hc1 := Block16640.hc1185467, hpExp := Block16640.hpExp185467, ht := by decide },
  { original := ⟨16855, by norm_num⟩, p := 185467, hp := Block16640.hp185467, r := 168339, t := 138462, hrt := by decide, hc1 := Block16640.hc1185467, hpExp := Block16640.hpExp185467, ht := by decide },
  { original := ⟨16856, by norm_num⟩, p := 185477, hp := Block16640.hp185477, r := 56869, t := 110037, hrt := by decide, hc1 := Block16640.hc1185477, hpExp := Block16640.hpExp185477, ht := by decide },
  { original := ⟨16857, by norm_num⟩, p := 185483, hp := Block16640.hp185483, r := 13899, t := 4136, hrt := by decide, hc1 := Block16640.hc1185483, hpExp := Block16640.hpExp185483, ht := by decide },
  { original := ⟨16858, by norm_num⟩, p := 185483, hp := Block16640.hp185483, r := 56766, t := 145136, hrt := by decide, hc1 := Block16640.hc1185483, hpExp := Block16640.hpExp185483, ht := by decide },
  { original := ⟨16859, by norm_num⟩, p := 185483, hp := Block16640.hp185483, r := 62227, t := 36211, hrt := by decide, hc1 := Block16640.hc1185483, hpExp := Block16640.hpExp185483, ht := by decide },
  { original := ⟨16860, by norm_num⟩, p := 185491, hp := Block16640.hp185491, r := 26241, t := 166544, hrt := by decide, hc1 := Block16640.hc1185491, hpExp := Block16640.hpExp185491, ht := by decide },
  { original := ⟨16861, by norm_num⟩, p := 185491, hp := Block16640.hp185491, r := 65730, t := 102864, hrt := by decide, hc1 := Block16640.hc1185491, hpExp := Block16640.hpExp185491, ht := by decide },
  { original := ⟨16862, by norm_num⟩, p := 185491, hp := Block16640.hp185491, r := 174801, t := 101574, hrt := by decide, hc1 := Block16640.hc1185491, hpExp := Block16640.hpExp185491, ht := by decide },
  { original := ⟨16863, by norm_num⟩, p := 185519, hp := Block16640.hp185519, r := 11989, t := 98167, hrt := by decide, hc1 := Block16640.hc1185519, hpExp := Block16640.hpExp185519, ht := by decide },
  { original := ⟨16864, by norm_num⟩, p := 185519, hp := Block16640.hp185519, r := 151270, t := 178604, hrt := by decide, hc1 := Block16640.hc1185519, hpExp := Block16640.hpExp185519, ht := by decide },
  { original := ⟨16865, by norm_num⟩, p := 185519, hp := Block16640.hp185519, r := 164243, t := 94267, hrt := by decide, hc1 := Block16640.hc1185519, hpExp := Block16640.hpExp185519, ht := by decide },
  { original := ⟨16866, by norm_num⟩, p := 185531, hp := Block16640.hp185531, r := 29730, t := 33408, hrt := by decide, hc1 := Block16640.hc1185531, hpExp := Block16640.hpExp185531, ht := by decide },
  { original := ⟨16867, by norm_num⟩, p := 185539, hp := Block16640.hp185539, r := 85696, t := 98777, hrt := by decide, hc1 := Block16640.hc1185539, hpExp := Block16640.hpExp185539, ht := by decide },
  { original := ⟨16868, by norm_num⟩, p := 185543, hp := Block16640.hp185543, r := 36597, t := 98536, hrt := by decide, hc1 := Block16640.hc1185543, hpExp := Block16640.hpExp185543, ht := by decide },
  { original := ⟨16869, by norm_num⟩, p := 185551, hp := Block16640.hp185551, r := 66960, t := 135192, hrt := by decide, hc1 := Block16640.hc1185551, hpExp := Block16640.hpExp185551, ht := by decide },
  { original := ⟨16870, by norm_num⟩, p := 185567, hp := Block16640.hp185567, r := 34368, t := 113832, hrt := by decide, hc1 := Block16640.hc1185567, hpExp := Block16640.hpExp185567, ht := by decide },
  { original := ⟨16871, by norm_num⟩, p := 185567, hp := Block16640.hp185567, r := 95731, t := 112103, hrt := by decide, hc1 := Block16640.hc1185567, hpExp := Block16640.hpExp185567, ht := by decide },
  { original := ⟨16872, by norm_num⟩, p := 185567, hp := Block16640.hp185567, r := 167518, t := 145199, hrt := by decide, hc1 := Block16640.hc1185567, hpExp := Block16640.hpExp185567, ht := by decide },
  { original := ⟨16873, by norm_num⟩, p := 185569, hp := Block16640.hp185569, r := 68926, t := 3698, hrt := by decide, hc1 := Block16640.hc1185569, hpExp := Block16640.hpExp185569, ht := by decide },
  { original := ⟨16874, by norm_num⟩, p := 185569, hp := Block16640.hp185569, r := 69711, t := 161653, hrt := by decide, hc1 := Block16640.hc1185569, hpExp := Block16640.hpExp185569, ht := by decide },
  { original := ⟨16875, by norm_num⟩, p := 185569, hp := Block16640.hp185569, r := 181838, t := 20218, hrt := by decide, hc1 := Block16640.hc1185569, hpExp := Block16640.hpExp185569, ht := by decide },
  { original := ⟨16876, by norm_num⟩, p := 185593, hp := Block16640.hp185593, r := 33367, t := 56013, hrt := by decide, hc1 := Block16640.hc1185593, hpExp := Block16640.hpExp185593, ht := by decide },
  { original := ⟨16877, by norm_num⟩, p := 185621, hp := Block16640.hp185621, r := 12872, t := 86479, hrt := by decide, hc1 := Block16640.hc1185621, hpExp := Block16640.hpExp185621, ht := by decide },
  { original := ⟨16878, by norm_num⟩, p := 185651, hp := Block16640.hp185651, r := 81987, t := 27124, hrt := by decide, hc1 := Block16640.hc1185651, hpExp := Block16640.hpExp185651, ht := by decide },
  { original := ⟨16879, by norm_num⟩, p := 185677, hp := Block16640.hp185677, r := 46754, t := 45284, hrt := by decide, hc1 := Block16640.hc1185677, hpExp := Block16640.hpExp185677, ht := by decide },
  { original := ⟨16880, by norm_num⟩, p := 185681, hp := Block16640.hp185681, r := 161195, t := 6478, hrt := by decide, hc1 := Block16640.hc1185681, hpExp := Block16640.hpExp185681, ht := by decide },
  { original := ⟨16881, by norm_num⟩, p := 185683, hp := Block16640.hp185683, r := 96499, t := 77142, hrt := by decide, hc1 := Block16640.hc1185683, hpExp := Block16640.hpExp185683, ht := by decide },
  { original := ⟨16882, by norm_num⟩, p := 185699, hp := Block16640.hp185699, r := 53643, t := 129798, hrt := by decide, hc1 := Block16640.hc1185699, hpExp := Block16640.hpExp185699, ht := by decide },
  { original := ⟨16883, by norm_num⟩, p := 185707, hp := Block16640.hp185707, r := 30620, t := 145442, hrt := by decide, hc1 := Block16640.hc1185707, hpExp := Block16640.hpExp185707, ht := by decide },
  { original := ⟨16884, by norm_num⟩, p := 185723, hp := Block16640.hp185723, r := 117807, t := 115159, hrt := by decide, hc1 := Block16640.hc1185723, hpExp := Block16640.hpExp185723, ht := by decide },
  { original := ⟨16885, by norm_num⟩, p := 185737, hp := Block16640.hp185737, r := 138581, t := 129059, hrt := by decide, hc1 := Block16640.hc1185737, hpExp := Block16640.hpExp185737, ht := by decide },
  { original := ⟨16886, by norm_num⟩, p := 185747, hp := Block16640.hp185747, r := 14331, t := 49553, hrt := by decide, hc1 := Block16640.hc1185747, hpExp := Block16640.hpExp185747, ht := by decide },
  { original := ⟨16887, by norm_num⟩, p := 185749, hp := Block16640.hp185749, r := 89208, t := 7480, hrt := by decide, hc1 := Block16640.hc1185749, hpExp := Block16640.hpExp185749, ht := by decide },
  { original := ⟨16888, by norm_num⟩, p := 185767, hp := Block16640.hp185767, r := 22044, t := 119110, hrt := by decide, hc1 := Block16640.hc1185767, hpExp := Block16640.hpExp185767, ht := by decide },
  { original := ⟨16889, by norm_num⟩, p := 185767, hp := Block16640.hp185767, r := 49452, t := 33303, hrt := by decide, hc1 := Block16640.hc1185767, hpExp := Block16640.hpExp185767, ht := by decide },
  { original := ⟨16890, by norm_num⟩, p := 185767, hp := Block16640.hp185767, r := 179882, t := 33354, hrt := by decide, hc1 := Block16640.hc1185767, hpExp := Block16640.hpExp185767, ht := by decide },
  { original := ⟨16891, by norm_num⟩, p := 185797, hp := Block16640.hp185797, r := 33021, t := 158477, hrt := by decide, hc1 := Block16640.hc1185797, hpExp := Block16640.hpExp185797, ht := by decide },
  { original := ⟨16892, by norm_num⟩, p := 185797, hp := Block16640.hp185797, r := 72207, t := 2086, hrt := by decide, hc1 := Block16640.hc1185797, hpExp := Block16640.hpExp185797, ht := by decide },
  { original := ⟨16893, by norm_num⟩, p := 185797, hp := Block16640.hp185797, r := 119772, t := 25234, hrt := by decide, hc1 := Block16640.hc1185797, hpExp := Block16640.hpExp185797, ht := by decide },
  { original := ⟨16894, by norm_num⟩, p := 185813, hp := Block16640.hp185813, r := 84255, t := 162114, hrt := by decide, hc1 := Block16640.hc1185813, hpExp := Block16640.hpExp185813, ht := by decide },
  { original := ⟨16895, by norm_num⟩, p := 185819, hp := Block16640.hp185819, r := 136590, t := 44180, hrt := by decide, hc1 := Block16640.hc1185819, hpExp := Block16640.hpExp185819, ht := by decide },
  { original := ⟨16896, by norm_num⟩, p := 185831, hp := Block16640.hp185831, r := 81448, t := 101752, hrt := by decide, hc1 := Block16640.hc1185831, hpExp := Block16640.hpExp185831, ht := by decide },
  { original := ⟨16897, by norm_num⟩, p := 185833, hp := Block16640.hp185833, r := 127488, t := 170470, hrt := by decide, hc1 := Block16640.hc1185833, hpExp := Block16640.hpExp185833, ht := by decide },
  { original := ⟨16898, by norm_num⟩, p := 185873, hp := Block16640.hp185873, r := 59013, t := 113348, hrt := by decide, hc1 := Block16640.hc1185873, hpExp := Block16640.hpExp185873, ht := by decide },
  { original := ⟨16899, by norm_num⟩, p := 185897, hp := Block16640.hp185897, r := 13919, t := 142738, hrt := by decide, hc1 := Block16640.hc1185897, hpExp := Block16640.hpExp185897, ht := by decide },
  { original := ⟨16900, by norm_num⟩, p := 185903, hp := Block16640.hp185903, r := 35754, t := 156809, hrt := by decide, hc1 := Block16640.hc1185903, hpExp := Block16640.hpExp185903, ht := by decide },
  { original := ⟨16901, by norm_num⟩, p := 185903, hp := Block16640.hp185903, r := 46896, t := 16023, hrt := by decide, hc1 := Block16640.hc1185903, hpExp := Block16640.hpExp185903, ht := by decide },
  { original := ⟨16902, by norm_num⟩, p := 185903, hp := Block16640.hp185903, r := 167321, t := 13071, hrt := by decide, hc1 := Block16640.hc1185903, hpExp := Block16640.hpExp185903, ht := by decide },
  { original := ⟨16903, by norm_num⟩, p := 185917, hp := Block16640.hp185917, r := 159497, t := 66856, hrt := by decide, hc1 := Block16640.hc1185917, hpExp := Block16640.hpExp185917, ht := by decide },
  { original := ⟨16904, by norm_num⟩, p := 185923, hp := Block16640.hp185923, r := 176769, t := 62174, hrt := by decide, hc1 := Block16640.hc1185923, hpExp := Block16640.hpExp185923, ht := by decide },
  { original := ⟨16905, by norm_num⟩, p := 185947, hp := Block16640.hp185947, r := 36516, t := 16345, hrt := by decide, hc1 := Block16640.hc1185947, hpExp := Block16640.hpExp185947, ht := by decide },
  { original := ⟨16906, by norm_num⟩, p := 185951, hp := Block16640.hp185951, r := 64508, t := 51817, hrt := by decide, hc1 := Block16640.hc1185951, hpExp := Block16640.hpExp185951, ht := by decide },
  { original := ⟨16907, by norm_num⟩, p := 185987, hp := Block16640.hp185987, r := 99076, t := 24397, hrt := by decide, hc1 := Block16640.hc1185987, hpExp := Block16640.hpExp185987, ht := by decide },
  { original := ⟨16908, by norm_num⟩, p := 185987, hp := Block16640.hp185987, r := 152229, t := 136351, hrt := by decide, hc1 := Block16640.hc1185987, hpExp := Block16640.hpExp185987, ht := by decide },
  { original := ⟨16909, by norm_num⟩, p := 185987, hp := Block16640.hp185987, r := 184736, t := 25239, hrt := by decide, hc1 := Block16640.hc1185987, hpExp := Block16640.hpExp185987, ht := by decide },
  { original := ⟨16910, by norm_num⟩, p := 186007, hp := Block16640.hp186007, r := 183834, t := 89349, hrt := by decide, hc1 := Block16640.hc1186007, hpExp := Block16640.hpExp186007, ht := by decide },
  { original := ⟨16911, by norm_num⟩, p := 186013, hp := Block16640.hp186013, r := 80665, t := 90192, hrt := by decide, hc1 := Block16640.hc1186013, hpExp := Block16640.hpExp186013, ht := by decide },
  { original := ⟨16912, by norm_num⟩, p := 186019, hp := Block16640.hp186019, r := 125432, t := 81467, hrt := by decide, hc1 := Block16640.hc1186019, hpExp := Block16640.hpExp186019, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime16640 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert16640 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert16640_original : CertSeq 16640 cert16640 := by intro i; fin_cases i <;> rfl

theorem cert16640_rawRoot (i : Fin 256) : rawEval (cert16640 i).p (cert16640 i).r = 0 := by
  exact cert_rawRoot (cert16640 i)

@[simp] theorem prime16640_absNorm (i : Fin 256) :
    (prime16640 i).asIdeal.absNorm = (cert16640 i).p := by
  simp [prime16640]

@[simp] theorem prime16640_inertiaDeg (i : Fin 256) :
    (prime16640 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime16640]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert16640_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert16640_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16640_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime16640_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
