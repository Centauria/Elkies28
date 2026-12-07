import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block59392
theorem hp741343 : Nat.Prime 741343 := by norm_num
theorem hc1741343 : (K28Cubic.c1 : ZMod 741343) ≠ 0 := by decide
theorem hpExp741343 : ¬ 741343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741347 : Nat.Prime 741347 := by norm_num
theorem hc1741347 : (K28Cubic.c1 : ZMod 741347) ≠ 0 := by decide
theorem hpExp741347 : ¬ 741347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741401 : Nat.Prime 741401 := by norm_num
theorem hc1741401 : (K28Cubic.c1 : ZMod 741401) ≠ 0 := by decide
theorem hpExp741401 : ¬ 741401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741409 : Nat.Prime 741409 := by norm_num
theorem hc1741409 : (K28Cubic.c1 : ZMod 741409) ≠ 0 := by decide
theorem hpExp741409 : ¬ 741409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741413 : Nat.Prime 741413 := by norm_num
theorem hc1741413 : (K28Cubic.c1 : ZMod 741413) ≠ 0 := by decide
theorem hpExp741413 : ¬ 741413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741431 : Nat.Prime 741431 := by norm_num
theorem hc1741431 : (K28Cubic.c1 : ZMod 741431) ≠ 0 := by decide
theorem hpExp741431 : ¬ 741431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741457 : Nat.Prime 741457 := by norm_num
theorem hc1741457 : (K28Cubic.c1 : ZMod 741457) ≠ 0 := by decide
theorem hpExp741457 : ¬ 741457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741467 : Nat.Prime 741467 := by norm_num
theorem hc1741467 : (K28Cubic.c1 : ZMod 741467) ≠ 0 := by decide
theorem hpExp741467 : ¬ 741467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741469 : Nat.Prime 741469 := by norm_num
theorem hc1741469 : (K28Cubic.c1 : ZMod 741469) ≠ 0 := by decide
theorem hpExp741469 : ¬ 741469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741491 : Nat.Prime 741491 := by norm_num
theorem hc1741491 : (K28Cubic.c1 : ZMod 741491) ≠ 0 := by decide
theorem hpExp741491 : ¬ 741491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741493 : Nat.Prime 741493 := by norm_num
theorem hc1741493 : (K28Cubic.c1 : ZMod 741493) ≠ 0 := by decide
theorem hpExp741493 : ¬ 741493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741509 : Nat.Prime 741509 := by norm_num
theorem hc1741509 : (K28Cubic.c1 : ZMod 741509) ≠ 0 := by decide
theorem hpExp741509 : ¬ 741509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741569 : Nat.Prime 741569 := by norm_num
theorem hc1741569 : (K28Cubic.c1 : ZMod 741569) ≠ 0 := by decide
theorem hpExp741569 : ¬ 741569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741599 : Nat.Prime 741599 := by norm_num
theorem hc1741599 : (K28Cubic.c1 : ZMod 741599) ≠ 0 := by decide
theorem hpExp741599 : ¬ 741599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741661 : Nat.Prime 741661 := by norm_num
theorem hc1741661 : (K28Cubic.c1 : ZMod 741661) ≠ 0 := by decide
theorem hpExp741661 : ¬ 741661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741667 : Nat.Prime 741667 := by norm_num
theorem hc1741667 : (K28Cubic.c1 : ZMod 741667) ≠ 0 := by decide
theorem hpExp741667 : ¬ 741667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741677 : Nat.Prime 741677 := by norm_num
theorem hc1741677 : (K28Cubic.c1 : ZMod 741677) ≠ 0 := by decide
theorem hpExp741677 : ¬ 741677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741683 : Nat.Prime 741683 := by norm_num
theorem hc1741683 : (K28Cubic.c1 : ZMod 741683) ≠ 0 := by decide
theorem hpExp741683 : ¬ 741683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741691 : Nat.Prime 741691 := by norm_num
theorem hc1741691 : (K28Cubic.c1 : ZMod 741691) ≠ 0 := by decide
theorem hpExp741691 : ¬ 741691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741709 : Nat.Prime 741709 := by norm_num
theorem hc1741709 : (K28Cubic.c1 : ZMod 741709) ≠ 0 := by decide
theorem hpExp741709 : ¬ 741709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741721 : Nat.Prime 741721 := by norm_num
theorem hc1741721 : (K28Cubic.c1 : ZMod 741721) ≠ 0 := by decide
theorem hpExp741721 : ¬ 741721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741781 : Nat.Prime 741781 := by norm_num
theorem hc1741781 : (K28Cubic.c1 : ZMod 741781) ≠ 0 := by decide
theorem hpExp741781 : ¬ 741781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741803 : Nat.Prime 741803 := by norm_num
theorem hc1741803 : (K28Cubic.c1 : ZMod 741803) ≠ 0 := by decide
theorem hpExp741803 : ¬ 741803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741827 : Nat.Prime 741827 := by norm_num
theorem hc1741827 : (K28Cubic.c1 : ZMod 741827) ≠ 0 := by decide
theorem hpExp741827 : ¬ 741827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741833 : Nat.Prime 741833 := by norm_num
theorem hc1741833 : (K28Cubic.c1 : ZMod 741833) ≠ 0 := by decide
theorem hpExp741833 : ¬ 741833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741857 : Nat.Prime 741857 := by norm_num
theorem hc1741857 : (K28Cubic.c1 : ZMod 741857) ≠ 0 := by decide
theorem hpExp741857 : ¬ 741857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741859 : Nat.Prime 741859 := by norm_num
theorem hc1741859 : (K28Cubic.c1 : ZMod 741859) ≠ 0 := by decide
theorem hpExp741859 : ¬ 741859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741869 : Nat.Prime 741869 := by norm_num
theorem hc1741869 : (K28Cubic.c1 : ZMod 741869) ≠ 0 := by decide
theorem hpExp741869 : ¬ 741869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741877 : Nat.Prime 741877 := by norm_num
theorem hc1741877 : (K28Cubic.c1 : ZMod 741877) ≠ 0 := by decide
theorem hpExp741877 : ¬ 741877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741929 : Nat.Prime 741929 := by norm_num
theorem hc1741929 : (K28Cubic.c1 : ZMod 741929) ≠ 0 := by decide
theorem hpExp741929 : ¬ 741929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741967 : Nat.Prime 741967 := by norm_num
theorem hc1741967 : (K28Cubic.c1 : ZMod 741967) ≠ 0 := by decide
theorem hpExp741967 : ¬ 741967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp741991 : Nat.Prime 741991 := by norm_num
theorem hc1741991 : (K28Cubic.c1 : ZMod 741991) ≠ 0 := by decide
theorem hpExp741991 : ¬ 741991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 741991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742009 : Nat.Prime 742009 := by norm_num
theorem hc1742009 : (K28Cubic.c1 : ZMod 742009) ≠ 0 := by decide
theorem hpExp742009 : ¬ 742009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742031 : Nat.Prime 742031 := by norm_num
theorem hc1742031 : (K28Cubic.c1 : ZMod 742031) ≠ 0 := by decide
theorem hpExp742031 : ¬ 742031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742037 : Nat.Prime 742037 := by norm_num
theorem hc1742037 : (K28Cubic.c1 : ZMod 742037) ≠ 0 := by decide
theorem hpExp742037 : ¬ 742037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742057 : Nat.Prime 742057 := by norm_num
theorem hc1742057 : (K28Cubic.c1 : ZMod 742057) ≠ 0 := by decide
theorem hpExp742057 : ¬ 742057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742069 : Nat.Prime 742069 := by norm_num
theorem hc1742069 : (K28Cubic.c1 : ZMod 742069) ≠ 0 := by decide
theorem hpExp742069 : ¬ 742069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742117 : Nat.Prime 742117 := by norm_num
theorem hc1742117 : (K28Cubic.c1 : ZMod 742117) ≠ 0 := by decide
theorem hpExp742117 : ¬ 742117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742127 : Nat.Prime 742127 := by norm_num
theorem hc1742127 : (K28Cubic.c1 : ZMod 742127) ≠ 0 := by decide
theorem hpExp742127 : ¬ 742127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742151 : Nat.Prime 742151 := by norm_num
theorem hc1742151 : (K28Cubic.c1 : ZMod 742151) ≠ 0 := by decide
theorem hpExp742151 : ¬ 742151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742153 : Nat.Prime 742153 := by norm_num
theorem hc1742153 : (K28Cubic.c1 : ZMod 742153) ≠ 0 := by decide
theorem hpExp742153 : ¬ 742153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742193 : Nat.Prime 742193 := by norm_num
theorem hc1742193 : (K28Cubic.c1 : ZMod 742193) ≠ 0 := by decide
theorem hpExp742193 : ¬ 742193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742201 : Nat.Prime 742201 := by norm_num
theorem hc1742201 : (K28Cubic.c1 : ZMod 742201) ≠ 0 := by decide
theorem hpExp742201 : ¬ 742201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742211 : Nat.Prime 742211 := by norm_num
theorem hc1742211 : (K28Cubic.c1 : ZMod 742211) ≠ 0 := by decide
theorem hpExp742211 : ¬ 742211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742213 : Nat.Prime 742213 := by norm_num
theorem hc1742213 : (K28Cubic.c1 : ZMod 742213) ≠ 0 := by decide
theorem hpExp742213 : ¬ 742213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742243 : Nat.Prime 742243 := by norm_num
theorem hc1742243 : (K28Cubic.c1 : ZMod 742243) ≠ 0 := by decide
theorem hpExp742243 : ¬ 742243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742253 : Nat.Prime 742253 := by norm_num
theorem hc1742253 : (K28Cubic.c1 : ZMod 742253) ≠ 0 := by decide
theorem hpExp742253 : ¬ 742253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742283 : Nat.Prime 742283 := by norm_num
theorem hc1742283 : (K28Cubic.c1 : ZMod 742283) ≠ 0 := by decide
theorem hpExp742283 : ¬ 742283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742289 : Nat.Prime 742289 := by norm_num
theorem hc1742289 : (K28Cubic.c1 : ZMod 742289) ≠ 0 := by decide
theorem hpExp742289 : ¬ 742289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742307 : Nat.Prime 742307 := by norm_num
theorem hc1742307 : (K28Cubic.c1 : ZMod 742307) ≠ 0 := by decide
theorem hpExp742307 : ¬ 742307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742333 : Nat.Prime 742333 := by norm_num
theorem hc1742333 : (K28Cubic.c1 : ZMod 742333) ≠ 0 := by decide
theorem hpExp742333 : ¬ 742333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742351 : Nat.Prime 742351 := by norm_num
theorem hc1742351 : (K28Cubic.c1 : ZMod 742351) ≠ 0 := by decide
theorem hpExp742351 : ¬ 742351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742369 : Nat.Prime 742369 := by norm_num
theorem hc1742369 : (K28Cubic.c1 : ZMod 742369) ≠ 0 := by decide
theorem hpExp742369 : ¬ 742369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742393 : Nat.Prime 742393 := by norm_num
theorem hc1742393 : (K28Cubic.c1 : ZMod 742393) ≠ 0 := by decide
theorem hpExp742393 : ¬ 742393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742409 : Nat.Prime 742409 := by norm_num
theorem hc1742409 : (K28Cubic.c1 : ZMod 742409) ≠ 0 := by decide
theorem hpExp742409 : ¬ 742409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742457 : Nat.Prime 742457 := by norm_num
theorem hc1742457 : (K28Cubic.c1 : ZMod 742457) ≠ 0 := by decide
theorem hpExp742457 : ¬ 742457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742507 : Nat.Prime 742507 := by norm_num
theorem hc1742507 : (K28Cubic.c1 : ZMod 742507) ≠ 0 := by decide
theorem hpExp742507 : ¬ 742507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742531 : Nat.Prime 742531 := by norm_num
theorem hc1742531 : (K28Cubic.c1 : ZMod 742531) ≠ 0 := by decide
theorem hpExp742531 : ¬ 742531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742541 : Nat.Prime 742541 := by norm_num
theorem hc1742541 : (K28Cubic.c1 : ZMod 742541) ≠ 0 := by decide
theorem hpExp742541 : ¬ 742541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742549 : Nat.Prime 742549 := by norm_num
theorem hc1742549 : (K28Cubic.c1 : ZMod 742549) ≠ 0 := by decide
theorem hpExp742549 : ¬ 742549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742559 : Nat.Prime 742559 := by norm_num
theorem hc1742559 : (K28Cubic.c1 : ZMod 742559) ≠ 0 := by decide
theorem hpExp742559 : ¬ 742559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742591 : Nat.Prime 742591 := by norm_num
theorem hc1742591 : (K28Cubic.c1 : ZMod 742591) ≠ 0 := by decide
theorem hpExp742591 : ¬ 742591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742607 : Nat.Prime 742607 := by norm_num
theorem hc1742607 : (K28Cubic.c1 : ZMod 742607) ≠ 0 := by decide
theorem hpExp742607 : ¬ 742607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742619 : Nat.Prime 742619 := by norm_num
theorem hc1742619 : (K28Cubic.c1 : ZMod 742619) ≠ 0 := by decide
theorem hpExp742619 : ¬ 742619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742681 : Nat.Prime 742681 := by norm_num
theorem hc1742681 : (K28Cubic.c1 : ZMod 742681) ≠ 0 := by decide
theorem hpExp742681 : ¬ 742681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742699 : Nat.Prime 742699 := by norm_num
theorem hc1742699 : (K28Cubic.c1 : ZMod 742699) ≠ 0 := by decide
theorem hpExp742699 : ¬ 742699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742711 : Nat.Prime 742711 := by norm_num
theorem hc1742711 : (K28Cubic.c1 : ZMod 742711) ≠ 0 := by decide
theorem hpExp742711 : ¬ 742711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742783 : Nat.Prime 742783 := by norm_num
theorem hc1742783 : (K28Cubic.c1 : ZMod 742783) ≠ 0 := by decide
theorem hpExp742783 : ¬ 742783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742789 : Nat.Prime 742789 := by norm_num
theorem hc1742789 : (K28Cubic.c1 : ZMod 742789) ≠ 0 := by decide
theorem hpExp742789 : ¬ 742789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742817 : Nat.Prime 742817 := by norm_num
theorem hc1742817 : (K28Cubic.c1 : ZMod 742817) ≠ 0 := by decide
theorem hpExp742817 : ¬ 742817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742891 : Nat.Prime 742891 := by norm_num
theorem hc1742891 : (K28Cubic.c1 : ZMod 742891) ≠ 0 := by decide
theorem hpExp742891 : ¬ 742891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742897 : Nat.Prime 742897 := by norm_num
theorem hc1742897 : (K28Cubic.c1 : ZMod 742897) ≠ 0 := by decide
theorem hpExp742897 : ¬ 742897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742909 : Nat.Prime 742909 := by norm_num
theorem hc1742909 : (K28Cubic.c1 : ZMod 742909) ≠ 0 := by decide
theorem hpExp742909 : ¬ 742909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742913 : Nat.Prime 742913 := by norm_num
theorem hc1742913 : (K28Cubic.c1 : ZMod 742913) ≠ 0 := by decide
theorem hpExp742913 : ¬ 742913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742943 : Nat.Prime 742943 := by norm_num
theorem hc1742943 : (K28Cubic.c1 : ZMod 742943) ≠ 0 := by decide
theorem hpExp742943 : ¬ 742943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742949 : Nat.Prime 742949 := by norm_num
theorem hc1742949 : (K28Cubic.c1 : ZMod 742949) ≠ 0 := by decide
theorem hpExp742949 : ¬ 742949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742967 : Nat.Prime 742967 := by norm_num
theorem hc1742967 : (K28Cubic.c1 : ZMod 742967) ≠ 0 := by decide
theorem hpExp742967 : ¬ 742967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742991 : Nat.Prime 742991 := by norm_num
theorem hc1742991 : (K28Cubic.c1 : ZMod 742991) ≠ 0 := by decide
theorem hpExp742991 : ¬ 742991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp742999 : Nat.Prime 742999 := by norm_num
theorem hc1742999 : (K28Cubic.c1 : ZMod 742999) ≠ 0 := by decide
theorem hpExp742999 : ¬ 742999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 742999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743047 : Nat.Prime 743047 := by norm_num
theorem hc1743047 : (K28Cubic.c1 : ZMod 743047) ≠ 0 := by decide
theorem hpExp743047 : ¬ 743047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743059 : Nat.Prime 743059 := by norm_num
theorem hc1743059 : (K28Cubic.c1 : ZMod 743059) ≠ 0 := by decide
theorem hpExp743059 : ¬ 743059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743069 : Nat.Prime 743069 := by norm_num
theorem hc1743069 : (K28Cubic.c1 : ZMod 743069) ≠ 0 := by decide
theorem hpExp743069 : ¬ 743069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743111 : Nat.Prime 743111 := by norm_num
theorem hc1743111 : (K28Cubic.c1 : ZMod 743111) ≠ 0 := by decide
theorem hpExp743111 : ¬ 743111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743129 : Nat.Prime 743129 := by norm_num
theorem hc1743129 : (K28Cubic.c1 : ZMod 743129) ≠ 0 := by decide
theorem hpExp743129 : ¬ 743129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743131 : Nat.Prime 743131 := by norm_num
theorem hc1743131 : (K28Cubic.c1 : ZMod 743131) ≠ 0 := by decide
theorem hpExp743131 : ¬ 743131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743137 : Nat.Prime 743137 := by norm_num
theorem hc1743137 : (K28Cubic.c1 : ZMod 743137) ≠ 0 := by decide
theorem hpExp743137 : ¬ 743137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743143 : Nat.Prime 743143 := by norm_num
theorem hc1743143 : (K28Cubic.c1 : ZMod 743143) ≠ 0 := by decide
theorem hpExp743143 : ¬ 743143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743159 : Nat.Prime 743159 := by norm_num
theorem hc1743159 : (K28Cubic.c1 : ZMod 743159) ≠ 0 := by decide
theorem hpExp743159 : ¬ 743159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743161 : Nat.Prime 743161 := by norm_num
theorem hc1743161 : (K28Cubic.c1 : ZMod 743161) ≠ 0 := by decide
theorem hpExp743161 : ¬ 743161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743177 : Nat.Prime 743177 := by norm_num
theorem hc1743177 : (K28Cubic.c1 : ZMod 743177) ≠ 0 := by decide
theorem hpExp743177 : ¬ 743177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743203 : Nat.Prime 743203 := by norm_num
theorem hc1743203 : (K28Cubic.c1 : ZMod 743203) ≠ 0 := by decide
theorem hpExp743203 : ¬ 743203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743251 : Nat.Prime 743251 := by norm_num
theorem hc1743251 : (K28Cubic.c1 : ZMod 743251) ≠ 0 := by decide
theorem hpExp743251 : ¬ 743251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743269 : Nat.Prime 743269 := by norm_num
theorem hc1743269 : (K28Cubic.c1 : ZMod 743269) ≠ 0 := by decide
theorem hpExp743269 : ¬ 743269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743321 : Nat.Prime 743321 := by norm_num
theorem hc1743321 : (K28Cubic.c1 : ZMod 743321) ≠ 0 := by decide
theorem hpExp743321 : ¬ 743321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743333 : Nat.Prime 743333 := by norm_num
theorem hc1743333 : (K28Cubic.c1 : ZMod 743333) ≠ 0 := by decide
theorem hpExp743333 : ¬ 743333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743339 : Nat.Prime 743339 := by norm_num
theorem hc1743339 : (K28Cubic.c1 : ZMod 743339) ≠ 0 := by decide
theorem hpExp743339 : ¬ 743339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743401 : Nat.Prime 743401 := by norm_num
theorem hc1743401 : (K28Cubic.c1 : ZMod 743401) ≠ 0 := by decide
theorem hpExp743401 : ¬ 743401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743423 : Nat.Prime 743423 := by norm_num
theorem hc1743423 : (K28Cubic.c1 : ZMod 743423) ≠ 0 := by decide
theorem hpExp743423 : ¬ 743423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743447 : Nat.Prime 743447 := by norm_num
theorem hc1743447 : (K28Cubic.c1 : ZMod 743447) ≠ 0 := by decide
theorem hpExp743447 : ¬ 743447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743507 : Nat.Prime 743507 := by norm_num
theorem hc1743507 : (K28Cubic.c1 : ZMod 743507) ≠ 0 := by decide
theorem hpExp743507 : ¬ 743507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743549 : Nat.Prime 743549 := by norm_num
theorem hc1743549 : (K28Cubic.c1 : ZMod 743549) ≠ 0 := by decide
theorem hpExp743549 : ¬ 743549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743551 : Nat.Prime 743551 := by norm_num
theorem hc1743551 : (K28Cubic.c1 : ZMod 743551) ≠ 0 := by decide
theorem hpExp743551 : ¬ 743551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743579 : Nat.Prime 743579 := by norm_num
theorem hc1743579 : (K28Cubic.c1 : ZMod 743579) ≠ 0 := by decide
theorem hpExp743579 : ¬ 743579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743591 : Nat.Prime 743591 := by norm_num
theorem hc1743591 : (K28Cubic.c1 : ZMod 743591) ≠ 0 := by decide
theorem hpExp743591 : ¬ 743591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743657 : Nat.Prime 743657 := by norm_num
theorem hc1743657 : (K28Cubic.c1 : ZMod 743657) ≠ 0 := by decide
theorem hpExp743657 : ¬ 743657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743669 : Nat.Prime 743669 := by norm_num
theorem hc1743669 : (K28Cubic.c1 : ZMod 743669) ≠ 0 := by decide
theorem hpExp743669 : ¬ 743669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743731 : Nat.Prime 743731 := by norm_num
theorem hc1743731 : (K28Cubic.c1 : ZMod 743731) ≠ 0 := by decide
theorem hpExp743731 : ¬ 743731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743777 : Nat.Prime 743777 := by norm_num
theorem hc1743777 : (K28Cubic.c1 : ZMod 743777) ≠ 0 := by decide
theorem hpExp743777 : ¬ 743777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743791 : Nat.Prime 743791 := by norm_num
theorem hc1743791 : (K28Cubic.c1 : ZMod 743791) ≠ 0 := by decide
theorem hpExp743791 : ¬ 743791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743833 : Nat.Prime 743833 := by norm_num
theorem hc1743833 : (K28Cubic.c1 : ZMod 743833) ≠ 0 := by decide
theorem hpExp743833 : ¬ 743833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743849 : Nat.Prime 743849 := by norm_num
theorem hc1743849 : (K28Cubic.c1 : ZMod 743849) ≠ 0 := by decide
theorem hpExp743849 : ¬ 743849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743851 : Nat.Prime 743851 := by norm_num
theorem hc1743851 : (K28Cubic.c1 : ZMod 743851) ≠ 0 := by decide
theorem hpExp743851 : ¬ 743851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743881 : Nat.Prime 743881 := by norm_num
theorem hc1743881 : (K28Cubic.c1 : ZMod 743881) ≠ 0 := by decide
theorem hpExp743881 : ¬ 743881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743891 : Nat.Prime 743891 := by norm_num
theorem hc1743891 : (K28Cubic.c1 : ZMod 743891) ≠ 0 := by decide
theorem hpExp743891 : ¬ 743891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743917 : Nat.Prime 743917 := by norm_num
theorem hc1743917 : (K28Cubic.c1 : ZMod 743917) ≠ 0 := by decide
theorem hpExp743917 : ¬ 743917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743921 : Nat.Prime 743921 := by norm_num
theorem hc1743921 : (K28Cubic.c1 : ZMod 743921) ≠ 0 := by decide
theorem hpExp743921 : ¬ 743921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743923 : Nat.Prime 743923 := by norm_num
theorem hc1743923 : (K28Cubic.c1 : ZMod 743923) ≠ 0 := by decide
theorem hpExp743923 : ¬ 743923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743947 : Nat.Prime 743947 := by norm_num
theorem hc1743947 : (K28Cubic.c1 : ZMod 743947) ≠ 0 := by decide
theorem hpExp743947 : ¬ 743947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp743989 : Nat.Prime 743989 := by norm_num
theorem hc1743989 : (K28Cubic.c1 : ZMod 743989) ≠ 0 := by decide
theorem hpExp743989 : ¬ 743989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744043 : Nat.Prime 744043 := by norm_num
theorem hc1744043 : (K28Cubic.c1 : ZMod 744043) ≠ 0 := by decide
theorem hpExp744043 : ¬ 744043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744077 : Nat.Prime 744077 := by norm_num
theorem hc1744077 : (K28Cubic.c1 : ZMod 744077) ≠ 0 := by decide
theorem hpExp744077 : ¬ 744077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744083 : Nat.Prime 744083 := by norm_num
theorem hc1744083 : (K28Cubic.c1 : ZMod 744083) ≠ 0 := by decide
theorem hpExp744083 : ¬ 744083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744113 : Nat.Prime 744113 := by norm_num
theorem hc1744113 : (K28Cubic.c1 : ZMod 744113) ≠ 0 := by decide
theorem hpExp744113 : ¬ 744113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744127 : Nat.Prime 744127 := by norm_num
theorem hc1744127 : (K28Cubic.c1 : ZMod 744127) ≠ 0 := by decide
theorem hpExp744127 : ¬ 744127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744137 : Nat.Prime 744137 := by norm_num
theorem hc1744137 : (K28Cubic.c1 : ZMod 744137) ≠ 0 := by decide
theorem hpExp744137 : ¬ 744137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744199 : Nat.Prime 744199 := by norm_num
theorem hc1744199 : (K28Cubic.c1 : ZMod 744199) ≠ 0 := by decide
theorem hpExp744199 : ¬ 744199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744221 : Nat.Prime 744221 := by norm_num
theorem hc1744221 : (K28Cubic.c1 : ZMod 744221) ≠ 0 := by decide
theorem hpExp744221 : ¬ 744221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744239 : Nat.Prime 744239 := by norm_num
theorem hc1744239 : (K28Cubic.c1 : ZMod 744239) ≠ 0 := by decide
theorem hpExp744239 : ¬ 744239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744251 : Nat.Prime 744251 := by norm_num
theorem hc1744251 : (K28Cubic.c1 : ZMod 744251) ≠ 0 := by decide
theorem hpExp744251 : ¬ 744251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744253 : Nat.Prime 744253 := by norm_num
theorem hc1744253 : (K28Cubic.c1 : ZMod 744253) ≠ 0 := by decide
theorem hpExp744253 : ¬ 744253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744301 : Nat.Prime 744301 := by norm_num
theorem hc1744301 : (K28Cubic.c1 : ZMod 744301) ≠ 0 := by decide
theorem hpExp744301 : ¬ 744301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744353 : Nat.Prime 744353 := by norm_num
theorem hc1744353 : (K28Cubic.c1 : ZMod 744353) ≠ 0 := by decide
theorem hpExp744353 : ¬ 744353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744377 : Nat.Prime 744377 := by norm_num
theorem hc1744377 : (K28Cubic.c1 : ZMod 744377) ≠ 0 := by decide
theorem hpExp744377 : ¬ 744377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744391 : Nat.Prime 744391 := by norm_num
theorem hc1744391 : (K28Cubic.c1 : ZMod 744391) ≠ 0 := by decide
theorem hpExp744391 : ¬ 744391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744409 : Nat.Prime 744409 := by norm_num
theorem hc1744409 : (K28Cubic.c1 : ZMod 744409) ≠ 0 := by decide
theorem hpExp744409 : ¬ 744409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744503 : Nat.Prime 744503 := by norm_num
theorem hc1744503 : (K28Cubic.c1 : ZMod 744503) ≠ 0 := by decide
theorem hpExp744503 : ¬ 744503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744539 : Nat.Prime 744539 := by norm_num
theorem hc1744539 : (K28Cubic.c1 : ZMod 744539) ≠ 0 := by decide
theorem hpExp744539 : ¬ 744539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744547 : Nat.Prime 744547 := by norm_num
theorem hc1744547 : (K28Cubic.c1 : ZMod 744547) ≠ 0 := by decide
theorem hpExp744547 : ¬ 744547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744599 : Nat.Prime 744599 := by norm_num
theorem hc1744599 : (K28Cubic.c1 : ZMod 744599) ≠ 0 := by decide
theorem hpExp744599 : ¬ 744599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744607 : Nat.Prime 744607 := by norm_num
theorem hc1744607 : (K28Cubic.c1 : ZMod 744607) ≠ 0 := by decide
theorem hpExp744607 : ¬ 744607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744637 : Nat.Prime 744637 := by norm_num
theorem hc1744637 : (K28Cubic.c1 : ZMod 744637) ≠ 0 := by decide
theorem hpExp744637 : ¬ 744637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744659 : Nat.Prime 744659 := by norm_num
theorem hc1744659 : (K28Cubic.c1 : ZMod 744659) ≠ 0 := by decide
theorem hpExp744659 : ¬ 744659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744661 : Nat.Prime 744661 := by norm_num
theorem hc1744661 : (K28Cubic.c1 : ZMod 744661) ≠ 0 := by decide
theorem hpExp744661 : ¬ 744661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744701 : Nat.Prime 744701 := by norm_num
theorem hc1744701 : (K28Cubic.c1 : ZMod 744701) ≠ 0 := by decide
theorem hpExp744701 : ¬ 744701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744739 : Nat.Prime 744739 := by norm_num
theorem hc1744739 : (K28Cubic.c1 : ZMod 744739) ≠ 0 := by decide
theorem hpExp744739 : ¬ 744739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744761 : Nat.Prime 744761 := by norm_num
theorem hc1744761 : (K28Cubic.c1 : ZMod 744761) ≠ 0 := by decide
theorem hpExp744761 : ¬ 744761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744767 : Nat.Prime 744767 := by norm_num
theorem hc1744767 : (K28Cubic.c1 : ZMod 744767) ≠ 0 := by decide
theorem hpExp744767 : ¬ 744767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744791 : Nat.Prime 744791 := by norm_num
theorem hc1744791 : (K28Cubic.c1 : ZMod 744791) ≠ 0 := by decide
theorem hpExp744791 : ¬ 744791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744811 : Nat.Prime 744811 := by norm_num
theorem hc1744811 : (K28Cubic.c1 : ZMod 744811) ≠ 0 := by decide
theorem hpExp744811 : ¬ 744811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744817 : Nat.Prime 744817 := by norm_num
theorem hc1744817 : (K28Cubic.c1 : ZMod 744817) ≠ 0 := by decide
theorem hpExp744817 : ¬ 744817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744833 : Nat.Prime 744833 := by norm_num
theorem hc1744833 : (K28Cubic.c1 : ZMod 744833) ≠ 0 := by decide
theorem hpExp744833 : ¬ 744833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744859 : Nat.Prime 744859 := by norm_num
theorem hc1744859 : (K28Cubic.c1 : ZMod 744859) ≠ 0 := by decide
theorem hpExp744859 : ¬ 744859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744893 : Nat.Prime 744893 := by norm_num
theorem hc1744893 : (K28Cubic.c1 : ZMod 744893) ≠ 0 := by decide
theorem hpExp744893 : ¬ 744893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744911 : Nat.Prime 744911 := by norm_num
theorem hc1744911 : (K28Cubic.c1 : ZMod 744911) ≠ 0 := by decide
theorem hpExp744911 : ¬ 744911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744917 : Nat.Prime 744917 := by norm_num
theorem hc1744917 : (K28Cubic.c1 : ZMod 744917) ≠ 0 := by decide
theorem hpExp744917 : ¬ 744917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744941 : Nat.Prime 744941 := by norm_num
theorem hc1744941 : (K28Cubic.c1 : ZMod 744941) ≠ 0 := by decide
theorem hpExp744941 : ¬ 744941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp744959 : Nat.Prime 744959 := by norm_num
theorem hc1744959 : (K28Cubic.c1 : ZMod 744959) ≠ 0 := by decide
theorem hpExp744959 : ¬ 744959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 744959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745001 : Nat.Prime 745001 := by norm_num
theorem hc1745001 : (K28Cubic.c1 : ZMod 745001) ≠ 0 := by decide
theorem hpExp745001 : ¬ 745001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block59392

/-- Raw-root certificates 59392 through 59647; original columns are stored explicitly. -/
def cert59392 : Fin 256 → RootCert := ![
  { original := ⟨59409, by norm_num⟩, p := 741343, hp := Block59392.hp741343, r := 228730, t := 739795, hrt := by decide, hc1 := Block59392.hc1741343, hpExp := Block59392.hpExp741343, ht := by decide },
  { original := ⟨59410, by norm_num⟩, p := 741347, hp := Block59392.hp741347, r := 53285, t := 383335, hrt := by decide, hc1 := Block59392.hc1741347, hpExp := Block59392.hpExp741347, ht := by decide },
  { original := ⟨59411, by norm_num⟩, p := 741401, hp := Block59392.hp741401, r := 505212, t := 150009, hrt := by decide, hc1 := Block59392.hc1741401, hpExp := Block59392.hpExp741401, ht := by decide },
  { original := ⟨59412, by norm_num⟩, p := 741409, hp := Block59392.hp741409, r := 439937, t := 254147, hrt := by decide, hc1 := Block59392.hc1741409, hpExp := Block59392.hpExp741409, ht := by decide },
  { original := ⟨59413, by norm_num⟩, p := 741413, hp := Block59392.hp741413, r := 430968, t := 251128, hrt := by decide, hc1 := Block59392.hc1741413, hpExp := Block59392.hpExp741413, ht := by decide },
  { original := ⟨59414, by norm_num⟩, p := 741431, hp := Block59392.hp741431, r := 29838, t := 360022, hrt := by decide, hc1 := Block59392.hc1741431, hpExp := Block59392.hpExp741431, ht := by decide },
  { original := ⟨59415, by norm_num⟩, p := 741457, hp := Block59392.hp741457, r := 391324, t := 104818, hrt := by decide, hc1 := Block59392.hc1741457, hpExp := Block59392.hpExp741457, ht := by decide },
  { original := ⟨59416, by norm_num⟩, p := 741457, hp := Block59392.hp741457, r := 483534, t := 58098, hrt := by decide, hc1 := Block59392.hc1741457, hpExp := Block59392.hpExp741457, ht := by decide },
  { original := ⟨59417, by norm_num⟩, p := 741457, hp := Block59392.hp741457, r := 643284, t := 578541, hrt := by decide, hc1 := Block59392.hc1741457, hpExp := Block59392.hpExp741457, ht := by decide },
  { original := ⟨59418, by norm_num⟩, p := 741467, hp := Block59392.hp741467, r := 38734, t := 300820, hrt := by decide, hc1 := Block59392.hc1741467, hpExp := Block59392.hpExp741467, ht := by decide },
  { original := ⟨59419, by norm_num⟩, p := 741467, hp := Block59392.hp741467, r := 161458, t := 158019, hrt := by decide, hc1 := Block59392.hc1741467, hpExp := Block59392.hpExp741467, ht := by decide },
  { original := ⟨59420, by norm_num⟩, p := 741467, hp := Block59392.hp741467, r := 579451, t := 282628, hrt := by decide, hc1 := Block59392.hc1741467, hpExp := Block59392.hpExp741467, ht := by decide },
  { original := ⟨59421, by norm_num⟩, p := 741469, hp := Block59392.hp741469, r := 139840, t := 557111, hrt := by decide, hc1 := Block59392.hc1741469, hpExp := Block59392.hpExp741469, ht := by decide },
  { original := ⟨59422, by norm_num⟩, p := 741491, hp := Block59392.hp741491, r := 623431, t := 210458, hrt := by decide, hc1 := Block59392.hc1741491, hpExp := Block59392.hpExp741491, ht := by decide },
  { original := ⟨59423, by norm_num⟩, p := 741493, hp := Block59392.hp741493, r := 59152, t := 417418, hrt := by decide, hc1 := Block59392.hc1741493, hpExp := Block59392.hpExp741493, ht := by decide },
  { original := ⟨59424, by norm_num⟩, p := 741509, hp := Block59392.hp741509, r := 37470, t := 39915, hrt := by decide, hc1 := Block59392.hc1741509, hpExp := Block59392.hpExp741509, ht := by decide },
  { original := ⟨59425, by norm_num⟩, p := 741509, hp := Block59392.hp741509, r := 583856, t := 57797, hrt := by decide, hc1 := Block59392.hc1741509, hpExp := Block59392.hpExp741509, ht := by decide },
  { original := ⟨59426, by norm_num⟩, p := 741509, hp := Block59392.hp741509, r := 658999, t := 643797, hrt := by decide, hc1 := Block59392.hc1741509, hpExp := Block59392.hpExp741509, ht := by decide },
  { original := ⟨59427, by norm_num⟩, p := 741569, hp := Block59392.hp741569, r := 107576, t := 436881, hrt := by decide, hc1 := Block59392.hc1741569, hpExp := Block59392.hpExp741569, ht := by decide },
  { original := ⟨59428, by norm_num⟩, p := 741569, hp := Block59392.hp741569, r := 278859, t := 279565, hrt := by decide, hc1 := Block59392.hc1741569, hpExp := Block59392.hpExp741569, ht := by decide },
  { original := ⟨59429, by norm_num⟩, p := 741569, hp := Block59392.hp741569, r := 610921, t := 25123, hrt := by decide, hc1 := Block59392.hc1741569, hpExp := Block59392.hpExp741569, ht := by decide },
  { original := ⟨59430, by norm_num⟩, p := 741599, hp := Block59392.hp741599, r := 5759, t := 493865, hrt := by decide, hc1 := Block59392.hc1741599, hpExp := Block59392.hpExp741599, ht := by decide },
  { original := ⟨59431, by norm_num⟩, p := 741599, hp := Block59392.hp741599, r := 128115, t := 712050, hrt := by decide, hc1 := Block59392.hc1741599, hpExp := Block59392.hpExp741599, ht := by decide },
  { original := ⟨59432, by norm_num⟩, p := 741599, hp := Block59392.hp741599, r := 723104, t := 277283, hrt := by decide, hc1 := Block59392.hc1741599, hpExp := Block59392.hpExp741599, ht := by decide },
  { original := ⟨59433, by norm_num⟩, p := 741661, hp := Block59392.hp741661, r := 123042, t := 236052, hrt := by decide, hc1 := Block59392.hc1741661, hpExp := Block59392.hpExp741661, ht := by decide },
  { original := ⟨59434, by norm_num⟩, p := 741667, hp := Block59392.hp741667, r := 250021, t := 547383, hrt := by decide, hc1 := Block59392.hc1741667, hpExp := Block59392.hpExp741667, ht := by decide },
  { original := ⟨59435, by norm_num⟩, p := 741677, hp := Block59392.hp741677, r := 606418, t := 4126, hrt := by decide, hc1 := Block59392.hc1741677, hpExp := Block59392.hpExp741677, ht := by decide },
  { original := ⟨59436, by norm_num⟩, p := 741683, hp := Block59392.hp741683, r := 230963, t := 602926, hrt := by decide, hc1 := Block59392.hc1741683, hpExp := Block59392.hpExp741683, ht := by decide },
  { original := ⟨59437, by norm_num⟩, p := 741683, hp := Block59392.hp741683, r := 441436, t := 572364, hrt := by decide, hc1 := Block59392.hc1741683, hpExp := Block59392.hpExp741683, ht := by decide },
  { original := ⟨59438, by norm_num⟩, p := 741683, hp := Block59392.hp741683, r := 459613, t := 308076, hrt := by decide, hc1 := Block59392.hc1741683, hpExp := Block59392.hpExp741683, ht := by decide },
  { original := ⟨59439, by norm_num⟩, p := 741691, hp := Block59392.hp741691, r := 106275, t := 131460, hrt := by decide, hc1 := Block59392.hc1741691, hpExp := Block59392.hpExp741691, ht := by decide },
  { original := ⟨59440, by norm_num⟩, p := 741709, hp := Block59392.hp741709, r := 488414, t := 456917, hrt := by decide, hc1 := Block59392.hc1741709, hpExp := Block59392.hpExp741709, ht := by decide },
  { original := ⟨59441, by norm_num⟩, p := 741721, hp := Block59392.hp741721, r := 14340, t := 591313, hrt := by decide, hc1 := Block59392.hc1741721, hpExp := Block59392.hpExp741721, ht := by decide },
  { original := ⟨59442, by norm_num⟩, p := 741721, hp := Block59392.hp741721, r := 75658, t := 729115, hrt := by decide, hc1 := Block59392.hc1741721, hpExp := Block59392.hpExp741721, ht := by decide },
  { original := ⟨59443, by norm_num⟩, p := 741721, hp := Block59392.hp741721, r := 441327, t := 163014, hrt := by decide, hc1 := Block59392.hc1741721, hpExp := Block59392.hpExp741721, ht := by decide },
  { original := ⟨59444, by norm_num⟩, p := 741781, hp := Block59392.hp741781, r := 152636, t := 346246, hrt := by decide, hc1 := Block59392.hc1741781, hpExp := Block59392.hpExp741781, ht := by decide },
  { original := ⟨59445, by norm_num⟩, p := 741803, hp := Block59392.hp741803, r := 474578, t := 128640, hrt := by decide, hc1 := Block59392.hc1741803, hpExp := Block59392.hpExp741803, ht := by decide },
  { original := ⟨59446, by norm_num⟩, p := 741827, hp := Block59392.hp741827, r := 285710, t := 702119, hrt := by decide, hc1 := Block59392.hc1741827, hpExp := Block59392.hpExp741827, ht := by decide },
  { original := ⟨59447, by norm_num⟩, p := 741827, hp := Block59392.hp741827, r := 304067, t := 489864, hrt := by decide, hc1 := Block59392.hc1741827, hpExp := Block59392.hpExp741827, ht := by decide },
  { original := ⟨59448, by norm_num⟩, p := 741827, hp := Block59392.hp741827, r := 497589, t := 291671, hrt := by decide, hc1 := Block59392.hc1741827, hpExp := Block59392.hpExp741827, ht := by decide },
  { original := ⟨59449, by norm_num⟩, p := 741833, hp := Block59392.hp741833, r := 356619, t := 509461, hrt := by decide, hc1 := Block59392.hc1741833, hpExp := Block59392.hpExp741833, ht := by decide },
  { original := ⟨59450, by norm_num⟩, p := 741857, hp := Block59392.hp741857, r := 225760, t := 682195, hrt := by decide, hc1 := Block59392.hc1741857, hpExp := Block59392.hpExp741857, ht := by decide },
  { original := ⟨59451, by norm_num⟩, p := 741857, hp := Block59392.hp741857, r := 456517, t := 325147, hrt := by decide, hc1 := Block59392.hc1741857, hpExp := Block59392.hpExp741857, ht := by decide },
  { original := ⟨59452, by norm_num⟩, p := 741857, hp := Block59392.hp741857, r := 488078, t := 476372, hrt := by decide, hc1 := Block59392.hc1741857, hpExp := Block59392.hpExp741857, ht := by decide },
  { original := ⟨59453, by norm_num⟩, p := 741859, hp := Block59392.hp741859, r := 638798, t := 614713, hrt := by decide, hc1 := Block59392.hc1741859, hpExp := Block59392.hpExp741859, ht := by decide },
  { original := ⟨59454, by norm_num⟩, p := 741869, hp := Block59392.hp741869, r := 99765, t := 732573, hrt := by decide, hc1 := Block59392.hc1741869, hpExp := Block59392.hpExp741869, ht := by decide },
  { original := ⟨59455, by norm_num⟩, p := 741869, hp := Block59392.hp741869, r := 271046, t := 684104, hrt := by decide, hc1 := Block59392.hc1741869, hpExp := Block59392.hpExp741869, ht := by decide },
  { original := ⟨59456, by norm_num⟩, p := 741869, hp := Block59392.hp741869, r := 289604, t := 67061, hrt := by decide, hc1 := Block59392.hc1741869, hpExp := Block59392.hpExp741869, ht := by decide },
  { original := ⟨59457, by norm_num⟩, p := 741877, hp := Block59392.hp741877, r := 290745, t := 254854, hrt := by decide, hc1 := Block59392.hc1741877, hpExp := Block59392.hpExp741877, ht := by decide },
  { original := ⟨59458, by norm_num⟩, p := 741929, hp := Block59392.hp741929, r := 75604, t := 65632, hrt := by decide, hc1 := Block59392.hc1741929, hpExp := Block59392.hpExp741929, ht := by decide },
  { original := ⟨59459, by norm_num⟩, p := 741929, hp := Block59392.hp741929, r := 307544, t := 161520, hrt := by decide, hc1 := Block59392.hc1741929, hpExp := Block59392.hpExp741929, ht := by decide },
  { original := ⟨59460, by norm_num⟩, p := 741929, hp := Block59392.hp741929, r := 483326, t := 514777, hrt := by decide, hc1 := Block59392.hc1741929, hpExp := Block59392.hpExp741929, ht := by decide },
  { original := ⟨59461, by norm_num⟩, p := 741967, hp := Block59392.hp741967, r := 377391, t := 210564, hrt := by decide, hc1 := Block59392.hc1741967, hpExp := Block59392.hpExp741967, ht := by decide },
  { original := ⟨59462, by norm_num⟩, p := 741991, hp := Block59392.hp741991, r := 494285, t := 83697, hrt := by decide, hc1 := Block59392.hc1741991, hpExp := Block59392.hpExp741991, ht := by decide },
  { original := ⟨59463, by norm_num⟩, p := 742009, hp := Block59392.hp742009, r := 567641, t := 412968, hrt := by decide, hc1 := Block59392.hc1742009, hpExp := Block59392.hpExp742009, ht := by decide },
  { original := ⟨59464, by norm_num⟩, p := 742031, hp := Block59392.hp742031, r := 838, t := 670387, hrt := by decide, hc1 := Block59392.hc1742031, hpExp := Block59392.hpExp742031, ht := by decide },
  { original := ⟨59465, by norm_num⟩, p := 742037, hp := Block59392.hp742037, r := 417152, t := 563463, hrt := by decide, hc1 := Block59392.hc1742037, hpExp := Block59392.hpExp742037, ht := by decide },
  { original := ⟨59466, by norm_num⟩, p := 742057, hp := Block59392.hp742057, r := 196263, t := 407845, hrt := by decide, hc1 := Block59392.hc1742057, hpExp := Block59392.hpExp742057, ht := by decide },
  { original := ⟨59467, by norm_num⟩, p := 742069, hp := Block59392.hp742069, r := 621563, t := 602776, hrt := by decide, hc1 := Block59392.hc1742069, hpExp := Block59392.hpExp742069, ht := by decide },
  { original := ⟨59468, by norm_num⟩, p := 742117, hp := Block59392.hp742117, r := 84243, t := 629299, hrt := by decide, hc1 := Block59392.hc1742117, hpExp := Block59392.hpExp742117, ht := by decide },
  { original := ⟨59469, by norm_num⟩, p := 742117, hp := Block59392.hp742117, r := 678504, t := 211795, hrt := by decide, hc1 := Block59392.hc1742117, hpExp := Block59392.hpExp742117, ht := by decide },
  { original := ⟨59470, by norm_num⟩, p := 742117, hp := Block59392.hp742117, r := 739656, t := 643140, hrt := by decide, hc1 := Block59392.hc1742117, hpExp := Block59392.hpExp742117, ht := by decide },
  { original := ⟨59471, by norm_num⟩, p := 742127, hp := Block59392.hp742127, r := 172864, t := 637844, hrt := by decide, hc1 := Block59392.hc1742127, hpExp := Block59392.hpExp742127, ht := by decide },
  { original := ⟨59472, by norm_num⟩, p := 742151, hp := Block59392.hp742151, r := 180216, t := 566793, hrt := by decide, hc1 := Block59392.hc1742151, hpExp := Block59392.hpExp742151, ht := by decide },
  { original := ⟨59473, by norm_num⟩, p := 742153, hp := Block59392.hp742153, r := 29908, t := 50637, hrt := by decide, hc1 := Block59392.hc1742153, hpExp := Block59392.hpExp742153, ht := by decide },
  { original := ⟨59474, by norm_num⟩, p := 742193, hp := Block59392.hp742193, r := 37236, t := 237160, hrt := by decide, hc1 := Block59392.hc1742193, hpExp := Block59392.hpExp742193, ht := by decide },
  { original := ⟨59475, by norm_num⟩, p := 742201, hp := Block59392.hp742201, r := 249486, t := 673201, hrt := by decide, hc1 := Block59392.hc1742201, hpExp := Block59392.hpExp742201, ht := by decide },
  { original := ⟨59476, by norm_num⟩, p := 742201, hp := Block59392.hp742201, r := 611649, t := 137509, hrt := by decide, hc1 := Block59392.hc1742201, hpExp := Block59392.hpExp742201, ht := by decide },
  { original := ⟨59477, by norm_num⟩, p := 742201, hp := Block59392.hp742201, r := 687860, t := 673692, hrt := by decide, hc1 := Block59392.hc1742201, hpExp := Block59392.hpExp742201, ht := by decide },
  { original := ⟨59478, by norm_num⟩, p := 742211, hp := Block59392.hp742211, r := 211830, t := 722357, hrt := by decide, hc1 := Block59392.hc1742211, hpExp := Block59392.hpExp742211, ht := by decide },
  { original := ⟨59479, by norm_num⟩, p := 742213, hp := Block59392.hp742213, r := 612346, t := 48033, hrt := by decide, hc1 := Block59392.hc1742213, hpExp := Block59392.hpExp742213, ht := by decide },
  { original := ⟨59480, by norm_num⟩, p := 742243, hp := Block59392.hp742243, r := 93066, t := 690453, hrt := by decide, hc1 := Block59392.hc1742243, hpExp := Block59392.hpExp742243, ht := by decide },
  { original := ⟨59481, by norm_num⟩, p := 742253, hp := Block59392.hp742253, r := 363495, t := 599456, hrt := by decide, hc1 := Block59392.hc1742253, hpExp := Block59392.hpExp742253, ht := by decide },
  { original := ⟨59482, by norm_num⟩, p := 742283, hp := Block59392.hp742283, r := 313986, t := 350171, hrt := by decide, hc1 := Block59392.hc1742283, hpExp := Block59392.hpExp742283, ht := by decide },
  { original := ⟨59483, by norm_num⟩, p := 742289, hp := Block59392.hp742289, r := 199434, t := 432860, hrt := by decide, hc1 := Block59392.hc1742289, hpExp := Block59392.hpExp742289, ht := by decide },
  { original := ⟨59484, by norm_num⟩, p := 742307, hp := Block59392.hp742307, r := 428035, t := 536776, hrt := by decide, hc1 := Block59392.hc1742307, hpExp := Block59392.hpExp742307, ht := by decide },
  { original := ⟨59485, by norm_num⟩, p := 742333, hp := Block59392.hp742333, r := 457588, t := 349314, hrt := by decide, hc1 := Block59392.hc1742333, hpExp := Block59392.hpExp742333, ht := by decide },
  { original := ⟨59486, by norm_num⟩, p := 742351, hp := Block59392.hp742351, r := 403283, t := 5247, hrt := by decide, hc1 := Block59392.hc1742351, hpExp := Block59392.hpExp742351, ht := by decide },
  { original := ⟨59487, by norm_num⟩, p := 742369, hp := Block59392.hp742369, r := 223814, t := 559029, hrt := by decide, hc1 := Block59392.hc1742369, hpExp := Block59392.hpExp742369, ht := by decide },
  { original := ⟨59488, by norm_num⟩, p := 742369, hp := Block59392.hp742369, r := 343662, t := 709868, hrt := by decide, hc1 := Block59392.hc1742369, hpExp := Block59392.hpExp742369, ht := by decide },
  { original := ⟨59489, by norm_num⟩, p := 742369, hp := Block59392.hp742369, r := 449724, t := 215841, hrt := by decide, hc1 := Block59392.hc1742369, hpExp := Block59392.hpExp742369, ht := by decide },
  { original := ⟨59490, by norm_num⟩, p := 742393, hp := Block59392.hp742393, r := 597822, t := 695867, hrt := by decide, hc1 := Block59392.hc1742393, hpExp := Block59392.hpExp742393, ht := by decide },
  { original := ⟨59491, by norm_num⟩, p := 742409, hp := Block59392.hp742409, r := 292348, t := 532654, hrt := by decide, hc1 := Block59392.hc1742409, hpExp := Block59392.hpExp742409, ht := by decide },
  { original := ⟨59492, by norm_num⟩, p := 742409, hp := Block59392.hp742409, r := 504159, t := 46504, hrt := by decide, hc1 := Block59392.hc1742409, hpExp := Block59392.hpExp742409, ht := by decide },
  { original := ⟨59493, by norm_num⟩, p := 742409, hp := Block59392.hp742409, r := 618853, t := 163251, hrt := by decide, hc1 := Block59392.hc1742409, hpExp := Block59392.hpExp742409, ht := by decide },
  { original := ⟨59494, by norm_num⟩, p := 742457, hp := Block59392.hp742457, r := 375830, t := 707846, hrt := by decide, hc1 := Block59392.hc1742457, hpExp := Block59392.hpExp742457, ht := by decide },
  { original := ⟨59495, by norm_num⟩, p := 742507, hp := Block59392.hp742507, r := 529562, t := 2539, hrt := by decide, hc1 := Block59392.hc1742507, hpExp := Block59392.hpExp742507, ht := by decide },
  { original := ⟨59496, by norm_num⟩, p := 742531, hp := Block59392.hp742531, r := 616632, t := 705506, hrt := by decide, hc1 := Block59392.hc1742531, hpExp := Block59392.hpExp742531, ht := by decide },
  { original := ⟨59497, by norm_num⟩, p := 742541, hp := Block59392.hp742541, r := 52547, t := 617956, hrt := by decide, hc1 := Block59392.hc1742541, hpExp := Block59392.hpExp742541, ht := by decide },
  { original := ⟨59498, by norm_num⟩, p := 742541, hp := Block59392.hp742541, r := 337138, t := 178621, hrt := by decide, hc1 := Block59392.hc1742541, hpExp := Block59392.hpExp742541, ht := by decide },
  { original := ⟨59499, by norm_num⟩, p := 742541, hp := Block59392.hp742541, r := 531746, t := 688505, hrt := by decide, hc1 := Block59392.hc1742541, hpExp := Block59392.hpExp742541, ht := by decide },
  { original := ⟨59500, by norm_num⟩, p := 742549, hp := Block59392.hp742549, r := 282066, t := 542304, hrt := by decide, hc1 := Block59392.hc1742549, hpExp := Block59392.hpExp742549, ht := by decide },
  { original := ⟨59501, by norm_num⟩, p := 742559, hp := Block59392.hp742559, r := 352706, t := 434305, hrt := by decide, hc1 := Block59392.hc1742559, hpExp := Block59392.hpExp742559, ht := by decide },
  { original := ⟨59502, by norm_num⟩, p := 742591, hp := Block59392.hp742591, r := 554794, t := 52039, hrt := by decide, hc1 := Block59392.hc1742591, hpExp := Block59392.hpExp742591, ht := by decide },
  { original := ⟨59503, by norm_num⟩, p := 742607, hp := Block59392.hp742607, r := 520327, t := 15683, hrt := by decide, hc1 := Block59392.hc1742607, hpExp := Block59392.hpExp742607, ht := by decide },
  { original := ⟨59504, by norm_num⟩, p := 742619, hp := Block59392.hp742619, r := 181258, t := 121757, hrt := by decide, hc1 := Block59392.hc1742619, hpExp := Block59392.hpExp742619, ht := by decide },
  { original := ⟨59505, by norm_num⟩, p := 742619, hp := Block59392.hp742619, r := 590555, t := 81, hrt := by decide, hc1 := Block59392.hc1742619, hpExp := Block59392.hpExp742619, ht := by decide },
  { original := ⟨59506, by norm_num⟩, p := 742619, hp := Block59392.hp742619, r := 695452, t := 620781, hrt := by decide, hc1 := Block59392.hc1742619, hpExp := Block59392.hpExp742619, ht := by decide },
  { original := ⟨59507, by norm_num⟩, p := 742681, hp := Block59392.hp742681, r := 339524, t := 317064, hrt := by decide, hc1 := Block59392.hc1742681, hpExp := Block59392.hpExp742681, ht := by decide },
  { original := ⟨59508, by norm_num⟩, p := 742681, hp := Block59392.hp742681, r := 462131, t := 237874, hrt := by decide, hc1 := Block59392.hc1742681, hpExp := Block59392.hpExp742681, ht := by decide },
  { original := ⟨59509, by norm_num⟩, p := 742681, hp := Block59392.hp742681, r := 572506, t := 187743, hrt := by decide, hc1 := Block59392.hc1742681, hpExp := Block59392.hpExp742681, ht := by decide },
  { original := ⟨59510, by norm_num⟩, p := 742699, hp := Block59392.hp742699, r := 483696, t := 524587, hrt := by decide, hc1 := Block59392.hc1742699, hpExp := Block59392.hpExp742699, ht := by decide },
  { original := ⟨59511, by norm_num⟩, p := 742711, hp := Block59392.hp742711, r := 317492, t := 594196, hrt := by decide, hc1 := Block59392.hc1742711, hpExp := Block59392.hpExp742711, ht := by decide },
  { original := ⟨59512, by norm_num⟩, p := 742711, hp := Block59392.hp742711, r := 427428, t := 547720, hrt := by decide, hc1 := Block59392.hc1742711, hpExp := Block59392.hpExp742711, ht := by decide },
  { original := ⟨59513, by norm_num⟩, p := 742711, hp := Block59392.hp742711, r := 496971, t := 343506, hrt := by decide, hc1 := Block59392.hc1742711, hpExp := Block59392.hpExp742711, ht := by decide },
  { original := ⟨59514, by norm_num⟩, p := 742783, hp := Block59392.hp742783, r := 37466, t := 345747, hrt := by decide, hc1 := Block59392.hc1742783, hpExp := Block59392.hpExp742783, ht := by decide },
  { original := ⟨59515, by norm_num⟩, p := 742783, hp := Block59392.hp742783, r := 85317, t := 190320, hrt := by decide, hc1 := Block59392.hc1742783, hpExp := Block59392.hpExp742783, ht := by decide },
  { original := ⟨59516, by norm_num⟩, p := 742783, hp := Block59392.hp742783, r := 286554, t := 206716, hrt := by decide, hc1 := Block59392.hc1742783, hpExp := Block59392.hpExp742783, ht := by decide },
  { original := ⟨59517, by norm_num⟩, p := 742789, hp := Block59392.hp742789, r := 413222, t := 83204, hrt := by decide, hc1 := Block59392.hc1742789, hpExp := Block59392.hpExp742789, ht := by decide },
  { original := ⟨59518, by norm_num⟩, p := 742817, hp := Block59392.hp742817, r := 169632, t := 577611, hrt := by decide, hc1 := Block59392.hc1742817, hpExp := Block59392.hpExp742817, ht := by decide },
  { original := ⟨59519, by norm_num⟩, p := 742891, hp := Block59392.hp742891, r := 683942, t := 183171, hrt := by decide, hc1 := Block59392.hc1742891, hpExp := Block59392.hpExp742891, ht := by decide },
  { original := ⟨59520, by norm_num⟩, p := 742897, hp := Block59392.hp742897, r := 192708, t := 111695, hrt := by decide, hc1 := Block59392.hc1742897, hpExp := Block59392.hpExp742897, ht := by decide },
  { original := ⟨59521, by norm_num⟩, p := 742909, hp := Block59392.hp742909, r := 135033, t := 358273, hrt := by decide, hc1 := Block59392.hc1742909, hpExp := Block59392.hpExp742909, ht := by decide },
  { original := ⟨59522, by norm_num⟩, p := 742909, hp := Block59392.hp742909, r := 447750, t := 323258, hrt := by decide, hc1 := Block59392.hc1742909, hpExp := Block59392.hpExp742909, ht := by decide },
  { original := ⟨59523, by norm_num⟩, p := 742909, hp := Block59392.hp742909, r := 524442, t := 61378, hrt := by decide, hc1 := Block59392.hc1742909, hpExp := Block59392.hpExp742909, ht := by decide },
  { original := ⟨59524, by norm_num⟩, p := 742913, hp := Block59392.hp742913, r := 135392, t := 291212, hrt := by decide, hc1 := Block59392.hc1742913, hpExp := Block59392.hpExp742913, ht := by decide },
  { original := ⟨59525, by norm_num⟩, p := 742913, hp := Block59392.hp742913, r := 226164, t := 715736, hrt := by decide, hc1 := Block59392.hc1742913, hpExp := Block59392.hpExp742913, ht := by decide },
  { original := ⟨59526, by norm_num⟩, p := 742913, hp := Block59392.hp742913, r := 336574, t := 478878, hrt := by decide, hc1 := Block59392.hc1742913, hpExp := Block59392.hpExp742913, ht := by decide },
  { original := ⟨59527, by norm_num⟩, p := 742943, hp := Block59392.hp742943, r := 79664, t := 651743, hrt := by decide, hc1 := Block59392.hc1742943, hpExp := Block59392.hpExp742943, ht := by decide },
  { original := ⟨59528, by norm_num⟩, p := 742943, hp := Block59392.hp742943, r := 80835, t := 141156, hrt := by decide, hc1 := Block59392.hc1742943, hpExp := Block59392.hpExp742943, ht := by decide },
  { original := ⟨59529, by norm_num⟩, p := 742943, hp := Block59392.hp742943, r := 263622, t := 692987, hrt := by decide, hc1 := Block59392.hc1742943, hpExp := Block59392.hpExp742943, ht := by decide },
  { original := ⟨59530, by norm_num⟩, p := 742949, hp := Block59392.hp742949, r := 393390, t := 167162, hrt := by decide, hc1 := Block59392.hc1742949, hpExp := Block59392.hpExp742949, ht := by decide },
  { original := ⟨59531, by norm_num⟩, p := 742967, hp := Block59392.hp742967, r := 438456, t := 520762, hrt := by decide, hc1 := Block59392.hc1742967, hpExp := Block59392.hpExp742967, ht := by decide },
  { original := ⟨59532, by norm_num⟩, p := 742991, hp := Block59392.hp742991, r := 73750, t := 395492, hrt := by decide, hc1 := Block59392.hc1742991, hpExp := Block59392.hpExp742991, ht := by decide },
  { original := ⟨59533, by norm_num⟩, p := 742991, hp := Block59392.hp742991, r := 450610, t := 387494, hrt := by decide, hc1 := Block59392.hc1742991, hpExp := Block59392.hpExp742991, ht := by decide },
  { original := ⟨59534, by norm_num⟩, p := 742991, hp := Block59392.hp742991, r := 629254, t := 702996, hrt := by decide, hc1 := Block59392.hc1742991, hpExp := Block59392.hpExp742991, ht := by decide },
  { original := ⟨59535, by norm_num⟩, p := 742999, hp := Block59392.hp742999, r := 274603, t := 357649, hrt := by decide, hc1 := Block59392.hc1742999, hpExp := Block59392.hpExp742999, ht := by decide },
  { original := ⟨59536, by norm_num⟩, p := 743047, hp := Block59392.hp743047, r := 38722, t := 114035, hrt := by decide, hc1 := Block59392.hc1743047, hpExp := Block59392.hpExp743047, ht := by decide },
  { original := ⟨59537, by norm_num⟩, p := 743047, hp := Block59392.hp743047, r := 212079, t := 226911, hrt := by decide, hc1 := Block59392.hc1743047, hpExp := Block59392.hpExp743047, ht := by decide },
  { original := ⟨59538, by norm_num⟩, p := 743047, hp := Block59392.hp743047, r := 631610, t := 402101, hrt := by decide, hc1 := Block59392.hc1743047, hpExp := Block59392.hpExp743047, ht := by decide },
  { original := ⟨59539, by norm_num⟩, p := 743059, hp := Block59392.hp743059, r := 172602, t := 109859, hrt := by decide, hc1 := Block59392.hc1743059, hpExp := Block59392.hpExp743059, ht := by decide },
  { original := ⟨59540, by norm_num⟩, p := 743069, hp := Block59392.hp743069, r := 145973, t := 577087, hrt := by decide, hc1 := Block59392.hc1743069, hpExp := Block59392.hpExp743069, ht := by decide },
  { original := ⟨59541, by norm_num⟩, p := 743069, hp := Block59392.hp743069, r := 569060, t := 561638, hrt := by decide, hc1 := Block59392.hc1743069, hpExp := Block59392.hpExp743069, ht := by decide },
  { original := ⟨59542, by norm_num⟩, p := 743069, hp := Block59392.hp743069, r := 610134, t := 347413, hrt := by decide, hc1 := Block59392.hc1743069, hpExp := Block59392.hpExp743069, ht := by decide },
  { original := ⟨59543, by norm_num⟩, p := 743111, hp := Block59392.hp743111, r := 36742, t := 630157, hrt := by decide, hc1 := Block59392.hc1743111, hpExp := Block59392.hpExp743111, ht := by decide },
  { original := ⟨59544, by norm_num⟩, p := 743129, hp := Block59392.hp743129, r := 175972, t := 284672, hrt := by decide, hc1 := Block59392.hc1743129, hpExp := Block59392.hpExp743129, ht := by decide },
  { original := ⟨59545, by norm_num⟩, p := 743129, hp := Block59392.hp743129, r := 269428, t := 139766, hrt := by decide, hc1 := Block59392.hc1743129, hpExp := Block59392.hpExp743129, ht := by decide },
  { original := ⟨59546, by norm_num⟩, p := 743129, hp := Block59392.hp743129, r := 668508, t := 318691, hrt := by decide, hc1 := Block59392.hc1743129, hpExp := Block59392.hpExp743129, ht := by decide },
  { original := ⟨59547, by norm_num⟩, p := 743131, hp := Block59392.hp743131, r := 416347, t := 558289, hrt := by decide, hc1 := Block59392.hc1743131, hpExp := Block59392.hpExp743131, ht := by decide },
  { original := ⟨59548, by norm_num⟩, p := 743131, hp := Block59392.hp743131, r := 424033, t := 272923, hrt := by decide, hc1 := Block59392.hc1743131, hpExp := Block59392.hpExp743131, ht := by decide },
  { original := ⟨59549, by norm_num⟩, p := 743131, hp := Block59392.hp743131, r := 721065, t := 655050, hrt := by decide, hc1 := Block59392.hc1743131, hpExp := Block59392.hpExp743131, ht := by decide },
  { original := ⟨59550, by norm_num⟩, p := 743137, hp := Block59392.hp743137, r := 22748, t := 130159, hrt := by decide, hc1 := Block59392.hc1743137, hpExp := Block59392.hpExp743137, ht := by decide },
  { original := ⟨59551, by norm_num⟩, p := 743137, hp := Block59392.hp743137, r := 548466, t := 627481, hrt := by decide, hc1 := Block59392.hc1743137, hpExp := Block59392.hpExp743137, ht := by decide },
  { original := ⟨59552, by norm_num⟩, p := 743137, hp := Block59392.hp743137, r := 690806, t := 728634, hrt := by decide, hc1 := Block59392.hc1743137, hpExp := Block59392.hpExp743137, ht := by decide },
  { original := ⟨59553, by norm_num⟩, p := 743143, hp := Block59392.hp743143, r := 289593, t := 543028, hrt := by decide, hc1 := Block59392.hc1743143, hpExp := Block59392.hpExp743143, ht := by decide },
  { original := ⟨59554, by norm_num⟩, p := 743159, hp := Block59392.hp743159, r := 740515, t := 112632, hrt := by decide, hc1 := Block59392.hc1743159, hpExp := Block59392.hpExp743159, ht := by decide },
  { original := ⟨59555, by norm_num⟩, p := 743161, hp := Block59392.hp743161, r := 683014, t := 503961, hrt := by decide, hc1 := Block59392.hc1743161, hpExp := Block59392.hpExp743161, ht := by decide },
  { original := ⟨59556, by norm_num⟩, p := 743177, hp := Block59392.hp743177, r := 52041, t := 17835, hrt := by decide, hc1 := Block59392.hc1743177, hpExp := Block59392.hpExp743177, ht := by decide },
  { original := ⟨59557, by norm_num⟩, p := 743177, hp := Block59392.hp743177, r := 77562, t := 56243, hrt := by decide, hc1 := Block59392.hc1743177, hpExp := Block59392.hpExp743177, ht := by decide },
  { original := ⟨59558, by norm_num⟩, p := 743177, hp := Block59392.hp743177, r := 668685, t := 669099, hrt := by decide, hc1 := Block59392.hc1743177, hpExp := Block59392.hpExp743177, ht := by decide },
  { original := ⟨59559, by norm_num⟩, p := 743203, hp := Block59392.hp743203, r := 83627, t := 707966, hrt := by decide, hc1 := Block59392.hc1743203, hpExp := Block59392.hpExp743203, ht := by decide },
  { original := ⟨59560, by norm_num⟩, p := 743251, hp := Block59392.hp743251, r := 342614, t := 543285, hrt := by decide, hc1 := Block59392.hc1743251, hpExp := Block59392.hpExp743251, ht := by decide },
  { original := ⟨59561, by norm_num⟩, p := 743251, hp := Block59392.hp743251, r := 424410, t := 100817, hrt := by decide, hc1 := Block59392.hc1743251, hpExp := Block59392.hpExp743251, ht := by decide },
  { original := ⟨59562, by norm_num⟩, p := 743251, hp := Block59392.hp743251, r := 703099, t := 99149, hrt := by decide, hc1 := Block59392.hc1743251, hpExp := Block59392.hpExp743251, ht := by decide },
  { original := ⟨59563, by norm_num⟩, p := 743269, hp := Block59392.hp743269, r := 195088, t := 116138, hrt := by decide, hc1 := Block59392.hc1743269, hpExp := Block59392.hpExp743269, ht := by decide },
  { original := ⟨59564, by norm_num⟩, p := 743321, hp := Block59392.hp743321, r := 712280, t := 335751, hrt := by decide, hc1 := Block59392.hc1743321, hpExp := Block59392.hpExp743321, ht := by decide },
  { original := ⟨59565, by norm_num⟩, p := 743333, hp := Block59392.hp743333, r := 303909, t := 382843, hrt := by decide, hc1 := Block59392.hc1743333, hpExp := Block59392.hpExp743333, ht := by decide },
  { original := ⟨59566, by norm_num⟩, p := 743333, hp := Block59392.hp743333, r := 319821, t := 371882, hrt := by decide, hc1 := Block59392.hc1743333, hpExp := Block59392.hpExp743333, ht := by decide },
  { original := ⟨59567, by norm_num⟩, p := 743333, hp := Block59392.hp743333, r := 366375, t := 731941, hrt := by decide, hc1 := Block59392.hc1743333, hpExp := Block59392.hpExp743333, ht := by decide },
  { original := ⟨59568, by norm_num⟩, p := 743339, hp := Block59392.hp743339, r := 344530, t := 459196, hrt := by decide, hc1 := Block59392.hc1743339, hpExp := Block59392.hpExp743339, ht := by decide },
  { original := ⟨59569, by norm_num⟩, p := 743401, hp := Block59392.hp743401, r := 40290, t := 661878, hrt := by decide, hc1 := Block59392.hc1743401, hpExp := Block59392.hpExp743401, ht := by decide },
  { original := ⟨59570, by norm_num⟩, p := 743423, hp := Block59392.hp743423, r := 473567, t := 154195, hrt := by decide, hc1 := Block59392.hc1743423, hpExp := Block59392.hpExp743423, ht := by decide },
  { original := ⟨59571, by norm_num⟩, p := 743447, hp := Block59392.hp743447, r := 48967, t := 414482, hrt := by decide, hc1 := Block59392.hc1743447, hpExp := Block59392.hpExp743447, ht := by decide },
  { original := ⟨59572, by norm_num⟩, p := 743447, hp := Block59392.hp743447, r := 543931, t := 25258, hrt := by decide, hc1 := Block59392.hc1743447, hpExp := Block59392.hpExp743447, ht := by decide },
  { original := ⟨59573, by norm_num⟩, p := 743447, hp := Block59392.hp743447, r := 675614, t := 303707, hrt := by decide, hc1 := Block59392.hc1743447, hpExp := Block59392.hpExp743447, ht := by decide },
  { original := ⟨59574, by norm_num⟩, p := 743507, hp := Block59392.hp743507, r := 145520, t := 134805, hrt := by decide, hc1 := Block59392.hc1743507, hpExp := Block59392.hpExp743507, ht := by decide },
  { original := ⟨59575, by norm_num⟩, p := 743507, hp := Block59392.hp743507, r := 448431, t := 742697, hrt := by decide, hc1 := Block59392.hc1743507, hpExp := Block59392.hpExp743507, ht := by decide },
  { original := ⟨59576, by norm_num⟩, p := 743507, hp := Block59392.hp743507, r := 564170, t := 609512, hrt := by decide, hc1 := Block59392.hc1743507, hpExp := Block59392.hpExp743507, ht := by decide },
  { original := ⟨59577, by norm_num⟩, p := 743549, hp := Block59392.hp743549, r := 63905, t := 639222, hrt := by decide, hc1 := Block59392.hc1743549, hpExp := Block59392.hpExp743549, ht := by decide },
  { original := ⟨59578, by norm_num⟩, p := 743551, hp := Block59392.hp743551, r := 25773, t := 303107, hrt := by decide, hc1 := Block59392.hc1743551, hpExp := Block59392.hpExp743551, ht := by decide },
  { original := ⟨59579, by norm_num⟩, p := 743579, hp := Block59392.hp743579, r := 285791, t := 69188, hrt := by decide, hc1 := Block59392.hc1743579, hpExp := Block59392.hpExp743579, ht := by decide },
  { original := ⟨59580, by norm_num⟩, p := 743591, hp := Block59392.hp743591, r := 573868, t := 235116, hrt := by decide, hc1 := Block59392.hc1743591, hpExp := Block59392.hpExp743591, ht := by decide },
  { original := ⟨59581, by norm_num⟩, p := 743657, hp := Block59392.hp743657, r := 95268, t := 444298, hrt := by decide, hc1 := Block59392.hc1743657, hpExp := Block59392.hpExp743657, ht := by decide },
  { original := ⟨59582, by norm_num⟩, p := 743669, hp := Block59392.hp743669, r := 589388, t := 343479, hrt := by decide, hc1 := Block59392.hc1743669, hpExp := Block59392.hpExp743669, ht := by decide },
  { original := ⟨59583, by norm_num⟩, p := 743669, hp := Block59392.hp743669, r := 704914, t := 730509, hrt := by decide, hc1 := Block59392.hc1743669, hpExp := Block59392.hpExp743669, ht := by decide },
  { original := ⟨59584, by norm_num⟩, p := 743669, hp := Block59392.hp743669, r := 730540, t := 413350, hrt := by decide, hc1 := Block59392.hc1743669, hpExp := Block59392.hpExp743669, ht := by decide },
  { original := ⟨59585, by norm_num⟩, p := 743731, hp := Block59392.hp743731, r := 208939, t := 218501, hrt := by decide, hc1 := Block59392.hc1743731, hpExp := Block59392.hpExp743731, ht := by decide },
  { original := ⟨59586, by norm_num⟩, p := 743777, hp := Block59392.hp743777, r := 99528, t := 311798, hrt := by decide, hc1 := Block59392.hc1743777, hpExp := Block59392.hpExp743777, ht := by decide },
  { original := ⟨59587, by norm_num⟩, p := 743791, hp := Block59392.hp743791, r := 250662, t := 625278, hrt := by decide, hc1 := Block59392.hc1743791, hpExp := Block59392.hpExp743791, ht := by decide },
  { original := ⟨59588, by norm_num⟩, p := 743791, hp := Block59392.hp743791, r := 354830, t := 715995, hrt := by decide, hc1 := Block59392.hc1743791, hpExp := Block59392.hpExp743791, ht := by decide },
  { original := ⟨59589, by norm_num⟩, p := 743791, hp := Block59392.hp743791, r := 436094, t := 146309, hrt := by decide, hc1 := Block59392.hc1743791, hpExp := Block59392.hpExp743791, ht := by decide },
  { original := ⟨59590, by norm_num⟩, p := 743833, hp := Block59392.hp743833, r := 590543, t := 78484, hrt := by decide, hc1 := Block59392.hc1743833, hpExp := Block59392.hpExp743833, ht := by decide },
  { original := ⟨59591, by norm_num⟩, p := 743849, hp := Block59392.hp743849, r := 342870, t := 641705, hrt := by decide, hc1 := Block59392.hc1743849, hpExp := Block59392.hpExp743849, ht := by decide },
  { original := ⟨59592, by norm_num⟩, p := 743851, hp := Block59392.hp743851, r := 5381, t := 377218, hrt := by decide, hc1 := Block59392.hc1743851, hpExp := Block59392.hpExp743851, ht := by decide },
  { original := ⟨59593, by norm_num⟩, p := 743881, hp := Block59392.hp743881, r := 147335, t := 280672, hrt := by decide, hc1 := Block59392.hc1743881, hpExp := Block59392.hpExp743881, ht := by decide },
  { original := ⟨59594, by norm_num⟩, p := 743881, hp := Block59392.hp743881, r := 426542, t := 76048, hrt := by decide, hc1 := Block59392.hc1743881, hpExp := Block59392.hpExp743881, ht := by decide },
  { original := ⟨59595, by norm_num⟩, p := 743881, hp := Block59392.hp743881, r := 734887, t := 387161, hrt := by decide, hc1 := Block59392.hc1743881, hpExp := Block59392.hpExp743881, ht := by decide },
  { original := ⟨59596, by norm_num⟩, p := 743891, hp := Block59392.hp743891, r := 277704, t := 22692, hrt := by decide, hc1 := Block59392.hc1743891, hpExp := Block59392.hpExp743891, ht := by decide },
  { original := ⟨59597, by norm_num⟩, p := 743917, hp := Block59392.hp743917, r := 628451, t := 207685, hrt := by decide, hc1 := Block59392.hc1743917, hpExp := Block59392.hpExp743917, ht := by decide },
  { original := ⟨59598, by norm_num⟩, p := 743921, hp := Block59392.hp743921, r := 420111, t := 486615, hrt := by decide, hc1 := Block59392.hc1743921, hpExp := Block59392.hpExp743921, ht := by decide },
  { original := ⟨59599, by norm_num⟩, p := 743921, hp := Block59392.hp743921, r := 441228, t := 41700, hrt := by decide, hc1 := Block59392.hc1743921, hpExp := Block59392.hpExp743921, ht := by decide },
  { original := ⟨59600, by norm_num⟩, p := 743921, hp := Block59392.hp743921, r := 614328, t := 215606, hrt := by decide, hc1 := Block59392.hc1743921, hpExp := Block59392.hpExp743921, ht := by decide },
  { original := ⟨59601, by norm_num⟩, p := 743923, hp := Block59392.hp743923, r := 163694, t := 142459, hrt := by decide, hc1 := Block59392.hc1743923, hpExp := Block59392.hpExp743923, ht := by decide },
  { original := ⟨59602, by norm_num⟩, p := 743947, hp := Block59392.hp743947, r := 652099, t := 105814, hrt := by decide, hc1 := Block59392.hc1743947, hpExp := Block59392.hpExp743947, ht := by decide },
  { original := ⟨59603, by norm_num⟩, p := 743989, hp := Block59392.hp743989, r := 338979, t := 249413, hrt := by decide, hc1 := Block59392.hc1743989, hpExp := Block59392.hpExp743989, ht := by decide },
  { original := ⟨59604, by norm_num⟩, p := 744043, hp := Block59392.hp744043, r := 454676, t := 630514, hrt := by decide, hc1 := Block59392.hc1744043, hpExp := Block59392.hpExp744043, ht := by decide },
  { original := ⟨59605, by norm_num⟩, p := 744077, hp := Block59392.hp744077, r := 225233, t := 721168, hrt := by decide, hc1 := Block59392.hc1744077, hpExp := Block59392.hpExp744077, ht := by decide },
  { original := ⟨59606, by norm_num⟩, p := 744083, hp := Block59392.hp744083, r := 190271, t := 577823, hrt := by decide, hc1 := Block59392.hc1744083, hpExp := Block59392.hpExp744083, ht := by decide },
  { original := ⟨59607, by norm_num⟩, p := 744083, hp := Block59392.hp744083, r := 276231, t := 505481, hrt := by decide, hc1 := Block59392.hc1744083, hpExp := Block59392.hpExp744083, ht := by decide },
  { original := ⟨59608, by norm_num⟩, p := 744083, hp := Block59392.hp744083, r := 654886, t := 404862, hrt := by decide, hc1 := Block59392.hc1744083, hpExp := Block59392.hpExp744083, ht := by decide },
  { original := ⟨59609, by norm_num⟩, p := 744113, hp := Block59392.hp744113, r := 435029, t := 364964, hrt := by decide, hc1 := Block59392.hc1744113, hpExp := Block59392.hpExp744113, ht := by decide },
  { original := ⟨59610, by norm_num⟩, p := 744127, hp := Block59392.hp744127, r := 241457, t := 219981, hrt := by decide, hc1 := Block59392.hc1744127, hpExp := Block59392.hpExp744127, ht := by decide },
  { original := ⟨59611, by norm_num⟩, p := 744137, hp := Block59392.hp744137, r := 71990, t := 90713, hrt := by decide, hc1 := Block59392.hc1744137, hpExp := Block59392.hpExp744137, ht := by decide },
  { original := ⟨59612, by norm_num⟩, p := 744137, hp := Block59392.hp744137, r := 149156, t := 424890, hrt := by decide, hc1 := Block59392.hc1744137, hpExp := Block59392.hpExp744137, ht := by decide },
  { original := ⟨59613, by norm_num⟩, p := 744137, hp := Block59392.hp744137, r := 280997, t := 228534, hrt := by decide, hc1 := Block59392.hc1744137, hpExp := Block59392.hpExp744137, ht := by decide },
  { original := ⟨59614, by norm_num⟩, p := 744199, hp := Block59392.hp744199, r := 12647, t := 161397, hrt := by decide, hc1 := Block59392.hc1744199, hpExp := Block59392.hpExp744199, ht := by decide },
  { original := ⟨59615, by norm_num⟩, p := 744199, hp := Block59392.hp744199, r := 490878, t := 523428, hrt := by decide, hc1 := Block59392.hc1744199, hpExp := Block59392.hpExp744199, ht := by decide },
  { original := ⟨59616, by norm_num⟩, p := 744199, hp := Block59392.hp744199, r := 619121, t := 59374, hrt := by decide, hc1 := Block59392.hc1744199, hpExp := Block59392.hpExp744199, ht := by decide },
  { original := ⟨59617, by norm_num⟩, p := 744221, hp := Block59392.hp744221, r := 13817, t := 447456, hrt := by decide, hc1 := Block59392.hc1744221, hpExp := Block59392.hpExp744221, ht := by decide },
  { original := ⟨59618, by norm_num⟩, p := 744221, hp := Block59392.hp744221, r := 257113, t := 398994, hrt := by decide, hc1 := Block59392.hc1744221, hpExp := Block59392.hpExp744221, ht := by decide },
  { original := ⟨59619, by norm_num⟩, p := 744221, hp := Block59392.hp744221, r := 689693, t := 641992, hrt := by decide, hc1 := Block59392.hc1744221, hpExp := Block59392.hpExp744221, ht := by decide },
  { original := ⟨59620, by norm_num⟩, p := 744239, hp := Block59392.hp744239, r := 643413, t := 406248, hrt := by decide, hc1 := Block59392.hc1744239, hpExp := Block59392.hpExp744239, ht := by decide },
  { original := ⟨59621, by norm_num⟩, p := 744251, hp := Block59392.hp744251, r := 721970, t := 703028, hrt := by decide, hc1 := Block59392.hc1744251, hpExp := Block59392.hpExp744251, ht := by decide },
  { original := ⟨59622, by norm_num⟩, p := 744253, hp := Block59392.hp744253, r := 236152, t := 511464, hrt := by decide, hc1 := Block59392.hc1744253, hpExp := Block59392.hpExp744253, ht := by decide },
  { original := ⟨59623, by norm_num⟩, p := 744253, hp := Block59392.hp744253, r := 612414, t := 231884, hrt := by decide, hc1 := Block59392.hc1744253, hpExp := Block59392.hpExp744253, ht := by decide },
  { original := ⟨59624, by norm_num⟩, p := 744253, hp := Block59392.hp744253, r := 683296, t := 905, hrt := by decide, hc1 := Block59392.hc1744253, hpExp := Block59392.hpExp744253, ht := by decide },
  { original := ⟨59625, by norm_num⟩, p := 744301, hp := Block59392.hp744301, r := 601578, t := 621183, hrt := by decide, hc1 := Block59392.hc1744301, hpExp := Block59392.hpExp744301, ht := by decide },
  { original := ⟨59626, by norm_num⟩, p := 744353, hp := Block59392.hp744353, r := 251106, t := 98002, hrt := by decide, hc1 := Block59392.hc1744353, hpExp := Block59392.hpExp744353, ht := by decide },
  { original := ⟨59627, by norm_num⟩, p := 744377, hp := Block59392.hp744377, r := 528249, t := 378198, hrt := by decide, hc1 := Block59392.hc1744377, hpExp := Block59392.hpExp744377, ht := by decide },
  { original := ⟨59628, by norm_num⟩, p := 744391, hp := Block59392.hp744391, r := 275887, t := 285182, hrt := by decide, hc1 := Block59392.hc1744391, hpExp := Block59392.hpExp744391, ht := by decide },
  { original := ⟨59629, by norm_num⟩, p := 744409, hp := Block59392.hp744409, r := 437277, t := 542792, hrt := by decide, hc1 := Block59392.hc1744409, hpExp := Block59392.hpExp744409, ht := by decide },
  { original := ⟨59630, by norm_num⟩, p := 744503, hp := Block59392.hp744503, r := 1280, t := 443490, hrt := by decide, hc1 := Block59392.hc1744503, hpExp := Block59392.hpExp744503, ht := by decide },
  { original := ⟨59631, by norm_num⟩, p := 744503, hp := Block59392.hp744503, r := 218935, t := 463309, hrt := by decide, hc1 := Block59392.hc1744503, hpExp := Block59392.hpExp744503, ht := by decide },
  { original := ⟨59632, by norm_num⟩, p := 744503, hp := Block59392.hp744503, r := 424933, t := 582207, hrt := by decide, hc1 := Block59392.hc1744503, hpExp := Block59392.hpExp744503, ht := by decide },
  { original := ⟨59633, by norm_num⟩, p := 744539, hp := Block59392.hp744539, r := 194991, t := 208140, hrt := by decide, hc1 := Block59392.hc1744539, hpExp := Block59392.hpExp744539, ht := by decide },
  { original := ⟨59634, by norm_num⟩, p := 744547, hp := Block59392.hp744547, r := 150157, t := 140800, hrt := by decide, hc1 := Block59392.hc1744547, hpExp := Block59392.hpExp744547, ht := by decide },
  { original := ⟨59635, by norm_num⟩, p := 744547, hp := Block59392.hp744547, r := 529827, t := 394097, hrt := by decide, hc1 := Block59392.hc1744547, hpExp := Block59392.hpExp744547, ht := by decide },
  { original := ⟨59636, by norm_num⟩, p := 744547, hp := Block59392.hp744547, r := 549357, t := 209650, hrt := by decide, hc1 := Block59392.hc1744547, hpExp := Block59392.hpExp744547, ht := by decide },
  { original := ⟨59637, by norm_num⟩, p := 744599, hp := Block59392.hp744599, r := 77164, t := 275140, hrt := by decide, hc1 := Block59392.hc1744599, hpExp := Block59392.hpExp744599, ht := by decide },
  { original := ⟨59638, by norm_num⟩, p := 744607, hp := Block59392.hp744607, r := 110777, t := 672338, hrt := by decide, hc1 := Block59392.hc1744607, hpExp := Block59392.hpExp744607, ht := by decide },
  { original := ⟨59639, by norm_num⟩, p := 744637, hp := Block59392.hp744637, r := 346084, t := 193698, hrt := by decide, hc1 := Block59392.hc1744637, hpExp := Block59392.hpExp744637, ht := by decide },
  { original := ⟨59640, by norm_num⟩, p := 744659, hp := Block59392.hp744659, r := 493436, t := 20560, hrt := by decide, hc1 := Block59392.hc1744659, hpExp := Block59392.hpExp744659, ht := by decide },
  { original := ⟨59641, by norm_num⟩, p := 744661, hp := Block59392.hp744661, r := 163999, t := 30707, hrt := by decide, hc1 := Block59392.hc1744661, hpExp := Block59392.hpExp744661, ht := by decide },
  { original := ⟨59642, by norm_num⟩, p := 744661, hp := Block59392.hp744661, r := 276799, t := 156198, hrt := by decide, hc1 := Block59392.hc1744661, hpExp := Block59392.hpExp744661, ht := by decide },
  { original := ⟨59643, by norm_num⟩, p := 744661, hp := Block59392.hp744661, r := 394003, t := 557756, hrt := by decide, hc1 := Block59392.hc1744661, hpExp := Block59392.hpExp744661, ht := by decide },
  { original := ⟨59644, by norm_num⟩, p := 744701, hp := Block59392.hp744701, r := 254704, t := 461462, hrt := by decide, hc1 := Block59392.hc1744701, hpExp := Block59392.hpExp744701, ht := by decide },
  { original := ⟨59645, by norm_num⟩, p := 744739, hp := Block59392.hp744739, r := 129291, t := 85454, hrt := by decide, hc1 := Block59392.hc1744739, hpExp := Block59392.hpExp744739, ht := by decide },
  { original := ⟨59646, by norm_num⟩, p := 744761, hp := Block59392.hp744761, r := 602183, t := 626264, hrt := by decide, hc1 := Block59392.hc1744761, hpExp := Block59392.hpExp744761, ht := by decide },
  { original := ⟨59647, by norm_num⟩, p := 744767, hp := Block59392.hp744767, r := 137708, t := 726043, hrt := by decide, hc1 := Block59392.hc1744767, hpExp := Block59392.hpExp744767, ht := by decide },
  { original := ⟨59648, by norm_num⟩, p := 744767, hp := Block59392.hp744767, r := 198200, t := 362179, hrt := by decide, hc1 := Block59392.hc1744767, hpExp := Block59392.hpExp744767, ht := by decide },
  { original := ⟨59649, by norm_num⟩, p := 744767, hp := Block59392.hp744767, r := 506701, t := 401312, hrt := by decide, hc1 := Block59392.hc1744767, hpExp := Block59392.hpExp744767, ht := by decide },
  { original := ⟨59650, by norm_num⟩, p := 744791, hp := Block59392.hp744791, r := 184355, t := 612957, hrt := by decide, hc1 := Block59392.hc1744791, hpExp := Block59392.hpExp744791, ht := by decide },
  { original := ⟨59651, by norm_num⟩, p := 744811, hp := Block59392.hp744811, r := 726432, t := 516768, hrt := by decide, hc1 := Block59392.hc1744811, hpExp := Block59392.hpExp744811, ht := by decide },
  { original := ⟨59652, by norm_num⟩, p := 744817, hp := Block59392.hp744817, r := 350753, t := 182048, hrt := by decide, hc1 := Block59392.hc1744817, hpExp := Block59392.hpExp744817, ht := by decide },
  { original := ⟨59653, by norm_num⟩, p := 744833, hp := Block59392.hp744833, r := 302466, t := 300191, hrt := by decide, hc1 := Block59392.hc1744833, hpExp := Block59392.hpExp744833, ht := by decide },
  { original := ⟨59654, by norm_num⟩, p := 744859, hp := Block59392.hp744859, r := 394022, t := 226432, hrt := by decide, hc1 := Block59392.hc1744859, hpExp := Block59392.hpExp744859, ht := by decide },
  { original := ⟨59655, by norm_num⟩, p := 744893, hp := Block59392.hp744893, r := 133861, t := 469514, hrt := by decide, hc1 := Block59392.hc1744893, hpExp := Block59392.hpExp744893, ht := by decide },
  { original := ⟨59656, by norm_num⟩, p := 744911, hp := Block59392.hp744911, r := 588884, t := 280441, hrt := by decide, hc1 := Block59392.hc1744911, hpExp := Block59392.hpExp744911, ht := by decide },
  { original := ⟨59657, by norm_num⟩, p := 744917, hp := Block59392.hp744917, r := 435810, t := 328549, hrt := by decide, hc1 := Block59392.hc1744917, hpExp := Block59392.hpExp744917, ht := by decide },
  { original := ⟨59658, by norm_num⟩, p := 744941, hp := Block59392.hp744941, r := 9838, t := 11260, hrt := by decide, hc1 := Block59392.hc1744941, hpExp := Block59392.hpExp744941, ht := by decide },
  { original := ⟨59659, by norm_num⟩, p := 744941, hp := Block59392.hp744941, r := 470931, t := 552326, hrt := by decide, hc1 := Block59392.hc1744941, hpExp := Block59392.hpExp744941, ht := by decide },
  { original := ⟨59660, by norm_num⟩, p := 744941, hp := Block59392.hp744941, r := 701896, t := 181355, hrt := by decide, hc1 := Block59392.hc1744941, hpExp := Block59392.hpExp744941, ht := by decide },
  { original := ⟨59661, by norm_num⟩, p := 744959, hp := Block59392.hp744959, r := 173875, t := 581992, hrt := by decide, hc1 := Block59392.hc1744959, hpExp := Block59392.hpExp744959, ht := by decide },
  { original := ⟨59662, by norm_num⟩, p := 744959, hp := Block59392.hp744959, r := 535807, t := 275828, hrt := by decide, hc1 := Block59392.hc1744959, hpExp := Block59392.hpExp744959, ht := by decide },
  { original := ⟨59663, by norm_num⟩, p := 744959, hp := Block59392.hp744959, r := 560035, t := 632098, hrt := by decide, hc1 := Block59392.hc1744959, hpExp := Block59392.hpExp744959, ht := by decide },
  { original := ⟨59664, by norm_num⟩, p := 745001, hp := Block59392.hp745001, r := 5989, t := 6648, hrt := by decide, hc1 := Block59392.hc1745001, hpExp := Block59392.hpExp745001, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime59392 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert59392 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert59392_original : CertSeq 59392 cert59392 := by intro i; fin_cases i <;> rfl

theorem cert59392_rawRoot (i : Fin 256) : rawEval (cert59392 i).p (cert59392 i).r = 0 := by
  exact cert_rawRoot (cert59392 i)

@[simp] theorem prime59392_absNorm (i : Fin 256) :
    (prime59392 i).asIdeal.absNorm = (cert59392 i).p := by
  simp [prime59392]

@[simp] theorem prime59392_inertiaDeg (i : Fin 256) :
    (prime59392 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime59392]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert59392_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert59392_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59392_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59392_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
