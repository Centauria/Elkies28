import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block44544
theorem hp540679 : Nat.Prime 540679 := by norm_num
theorem hc1540679 : (K28Cubic.c1 : ZMod 540679) ≠ 0 := by decide
theorem hpExp540679 : ¬ 540679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540689 : Nat.Prime 540689 := by norm_num
theorem hc1540689 : (K28Cubic.c1 : ZMod 540689) ≠ 0 := by decide
theorem hpExp540689 : ¬ 540689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540691 : Nat.Prime 540691 := by norm_num
theorem hc1540691 : (K28Cubic.c1 : ZMod 540691) ≠ 0 := by decide
theorem hpExp540691 : ¬ 540691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540697 : Nat.Prime 540697 := by norm_num
theorem hc1540697 : (K28Cubic.c1 : ZMod 540697) ≠ 0 := by decide
theorem hpExp540697 : ¬ 540697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540703 : Nat.Prime 540703 := by norm_num
theorem hc1540703 : (K28Cubic.c1 : ZMod 540703) ≠ 0 := by decide
theorem hpExp540703 : ¬ 540703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540713 : Nat.Prime 540713 := by norm_num
theorem hc1540713 : (K28Cubic.c1 : ZMod 540713) ≠ 0 := by decide
theorem hpExp540713 : ¬ 540713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540751 : Nat.Prime 540751 := by norm_num
theorem hc1540751 : (K28Cubic.c1 : ZMod 540751) ≠ 0 := by decide
theorem hpExp540751 : ¬ 540751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540773 : Nat.Prime 540773 := by norm_num
theorem hc1540773 : (K28Cubic.c1 : ZMod 540773) ≠ 0 := by decide
theorem hpExp540773 : ¬ 540773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540779 : Nat.Prime 540779 := by norm_num
theorem hc1540779 : (K28Cubic.c1 : ZMod 540779) ≠ 0 := by decide
theorem hpExp540779 : ¬ 540779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540803 : Nat.Prime 540803 := by norm_num
theorem hc1540803 : (K28Cubic.c1 : ZMod 540803) ≠ 0 := by decide
theorem hpExp540803 : ¬ 540803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540863 : Nat.Prime 540863 := by norm_num
theorem hc1540863 : (K28Cubic.c1 : ZMod 540863) ≠ 0 := by decide
theorem hpExp540863 : ¬ 540863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540871 : Nat.Prime 540871 := by norm_num
theorem hc1540871 : (K28Cubic.c1 : ZMod 540871) ≠ 0 := by decide
theorem hpExp540871 : ¬ 540871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540901 : Nat.Prime 540901 := by norm_num
theorem hc1540901 : (K28Cubic.c1 : ZMod 540901) ≠ 0 := by decide
theorem hpExp540901 : ¬ 540901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540961 : Nat.Prime 540961 := by norm_num
theorem hc1540961 : (K28Cubic.c1 : ZMod 540961) ≠ 0 := by decide
theorem hpExp540961 : ¬ 540961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp540989 : Nat.Prime 540989 := by norm_num
theorem hc1540989 : (K28Cubic.c1 : ZMod 540989) ≠ 0 := by decide
theorem hpExp540989 : ¬ 540989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 540989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541001 : Nat.Prime 541001 := by norm_num
theorem hc1541001 : (K28Cubic.c1 : ZMod 541001) ≠ 0 := by decide
theorem hpExp541001 : ¬ 541001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541027 : Nat.Prime 541027 := by norm_num
theorem hc1541027 : (K28Cubic.c1 : ZMod 541027) ≠ 0 := by decide
theorem hpExp541027 : ¬ 541027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541049 : Nat.Prime 541049 := by norm_num
theorem hc1541049 : (K28Cubic.c1 : ZMod 541049) ≠ 0 := by decide
theorem hpExp541049 : ¬ 541049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541061 : Nat.Prime 541061 := by norm_num
theorem hc1541061 : (K28Cubic.c1 : ZMod 541061) ≠ 0 := by decide
theorem hpExp541061 : ¬ 541061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541087 : Nat.Prime 541087 := by norm_num
theorem hc1541087 : (K28Cubic.c1 : ZMod 541087) ≠ 0 := by decide
theorem hpExp541087 : ¬ 541087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541129 : Nat.Prime 541129 := by norm_num
theorem hc1541129 : (K28Cubic.c1 : ZMod 541129) ≠ 0 := by decide
theorem hpExp541129 : ¬ 541129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541133 : Nat.Prime 541133 := by norm_num
theorem hc1541133 : (K28Cubic.c1 : ZMod 541133) ≠ 0 := by decide
theorem hpExp541133 : ¬ 541133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541141 : Nat.Prime 541141 := by norm_num
theorem hc1541141 : (K28Cubic.c1 : ZMod 541141) ≠ 0 := by decide
theorem hpExp541141 : ¬ 541141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541153 : Nat.Prime 541153 := by norm_num
theorem hc1541153 : (K28Cubic.c1 : ZMod 541153) ≠ 0 := by decide
theorem hpExp541153 : ¬ 541153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541181 : Nat.Prime 541181 := by norm_num
theorem hc1541181 : (K28Cubic.c1 : ZMod 541181) ≠ 0 := by decide
theorem hpExp541181 : ¬ 541181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541237 : Nat.Prime 541237 := by norm_num
theorem hc1541237 : (K28Cubic.c1 : ZMod 541237) ≠ 0 := by decide
theorem hpExp541237 : ¬ 541237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541271 : Nat.Prime 541271 := by norm_num
theorem hc1541271 : (K28Cubic.c1 : ZMod 541271) ≠ 0 := by decide
theorem hpExp541271 : ¬ 541271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541301 : Nat.Prime 541301 := by norm_num
theorem hc1541301 : (K28Cubic.c1 : ZMod 541301) ≠ 0 := by decide
theorem hpExp541301 : ¬ 541301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541361 : Nat.Prime 541361 := by norm_num
theorem hc1541361 : (K28Cubic.c1 : ZMod 541361) ≠ 0 := by decide
theorem hpExp541361 : ¬ 541361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541363 : Nat.Prime 541363 := by norm_num
theorem hc1541363 : (K28Cubic.c1 : ZMod 541363) ≠ 0 := by decide
theorem hpExp541363 : ¬ 541363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541369 : Nat.Prime 541369 := by norm_num
theorem hc1541369 : (K28Cubic.c1 : ZMod 541369) ≠ 0 := by decide
theorem hpExp541369 : ¬ 541369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541381 : Nat.Prime 541381 := by norm_num
theorem hc1541381 : (K28Cubic.c1 : ZMod 541381) ≠ 0 := by decide
theorem hpExp541381 : ¬ 541381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541391 : Nat.Prime 541391 := by norm_num
theorem hc1541391 : (K28Cubic.c1 : ZMod 541391) ≠ 0 := by decide
theorem hpExp541391 : ¬ 541391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541417 : Nat.Prime 541417 := by norm_num
theorem hc1541417 : (K28Cubic.c1 : ZMod 541417) ≠ 0 := by decide
theorem hpExp541417 : ¬ 541417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541447 : Nat.Prime 541447 := by norm_num
theorem hc1541447 : (K28Cubic.c1 : ZMod 541447) ≠ 0 := by decide
theorem hpExp541447 : ¬ 541447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541483 : Nat.Prime 541483 := by norm_num
theorem hc1541483 : (K28Cubic.c1 : ZMod 541483) ≠ 0 := by decide
theorem hpExp541483 : ¬ 541483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541507 : Nat.Prime 541507 := by norm_num
theorem hc1541507 : (K28Cubic.c1 : ZMod 541507) ≠ 0 := by decide
theorem hpExp541507 : ¬ 541507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541511 : Nat.Prime 541511 := by norm_num
theorem hc1541511 : (K28Cubic.c1 : ZMod 541511) ≠ 0 := by decide
theorem hpExp541511 : ¬ 541511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541523 : Nat.Prime 541523 := by norm_num
theorem hc1541523 : (K28Cubic.c1 : ZMod 541523) ≠ 0 := by decide
theorem hpExp541523 : ¬ 541523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541543 : Nat.Prime 541543 := by norm_num
theorem hc1541543 : (K28Cubic.c1 : ZMod 541543) ≠ 0 := by decide
theorem hpExp541543 : ¬ 541543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541549 : Nat.Prime 541549 := by norm_num
theorem hc1541549 : (K28Cubic.c1 : ZMod 541549) ≠ 0 := by decide
theorem hpExp541549 : ¬ 541549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541571 : Nat.Prime 541571 := by norm_num
theorem hc1541571 : (K28Cubic.c1 : ZMod 541571) ≠ 0 := by decide
theorem hpExp541571 : ¬ 541571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541577 : Nat.Prime 541577 := by norm_num
theorem hc1541577 : (K28Cubic.c1 : ZMod 541577) ≠ 0 := by decide
theorem hpExp541577 : ¬ 541577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541589 : Nat.Prime 541589 := by norm_num
theorem hc1541589 : (K28Cubic.c1 : ZMod 541589) ≠ 0 := by decide
theorem hpExp541589 : ¬ 541589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541631 : Nat.Prime 541631 := by norm_num
theorem hc1541631 : (K28Cubic.c1 : ZMod 541631) ≠ 0 := by decide
theorem hpExp541631 : ¬ 541631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541657 : Nat.Prime 541657 := by norm_num
theorem hc1541657 : (K28Cubic.c1 : ZMod 541657) ≠ 0 := by decide
theorem hpExp541657 : ¬ 541657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541661 : Nat.Prime 541661 := by norm_num
theorem hc1541661 : (K28Cubic.c1 : ZMod 541661) ≠ 0 := by decide
theorem hpExp541661 : ¬ 541661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541669 : Nat.Prime 541669 := by norm_num
theorem hc1541669 : (K28Cubic.c1 : ZMod 541669) ≠ 0 := by decide
theorem hpExp541669 : ¬ 541669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541699 : Nat.Prime 541699 := by norm_num
theorem hc1541699 : (K28Cubic.c1 : ZMod 541699) ≠ 0 := by decide
theorem hpExp541699 : ¬ 541699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541711 : Nat.Prime 541711 := by norm_num
theorem hc1541711 : (K28Cubic.c1 : ZMod 541711) ≠ 0 := by decide
theorem hpExp541711 : ¬ 541711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541721 : Nat.Prime 541721 := by norm_num
theorem hc1541721 : (K28Cubic.c1 : ZMod 541721) ≠ 0 := by decide
theorem hpExp541721 : ¬ 541721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541759 : Nat.Prime 541759 := by norm_num
theorem hc1541759 : (K28Cubic.c1 : ZMod 541759) ≠ 0 := by decide
theorem hpExp541759 : ¬ 541759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541763 : Nat.Prime 541763 := by norm_num
theorem hc1541763 : (K28Cubic.c1 : ZMod 541763) ≠ 0 := by decide
theorem hpExp541763 : ¬ 541763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541771 : Nat.Prime 541771 := by norm_num
theorem hc1541771 : (K28Cubic.c1 : ZMod 541771) ≠ 0 := by decide
theorem hpExp541771 : ¬ 541771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541781 : Nat.Prime 541781 := by norm_num
theorem hc1541781 : (K28Cubic.c1 : ZMod 541781) ≠ 0 := by decide
theorem hpExp541781 : ¬ 541781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541799 : Nat.Prime 541799 := by norm_num
theorem hc1541799 : (K28Cubic.c1 : ZMod 541799) ≠ 0 := by decide
theorem hpExp541799 : ¬ 541799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541817 : Nat.Prime 541817 := by norm_num
theorem hc1541817 : (K28Cubic.c1 : ZMod 541817) ≠ 0 := by decide
theorem hpExp541817 : ¬ 541817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541859 : Nat.Prime 541859 := by norm_num
theorem hc1541859 : (K28Cubic.c1 : ZMod 541859) ≠ 0 := by decide
theorem hpExp541859 : ¬ 541859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541889 : Nat.Prime 541889 := by norm_num
theorem hc1541889 : (K28Cubic.c1 : ZMod 541889) ≠ 0 := by decide
theorem hpExp541889 : ¬ 541889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541951 : Nat.Prime 541951 := by norm_num
theorem hc1541951 : (K28Cubic.c1 : ZMod 541951) ≠ 0 := by decide
theorem hpExp541951 : ¬ 541951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541967 : Nat.Prime 541967 := by norm_num
theorem hc1541967 : (K28Cubic.c1 : ZMod 541967) ≠ 0 := by decide
theorem hpExp541967 : ¬ 541967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541993 : Nat.Prime 541993 := by norm_num
theorem hc1541993 : (K28Cubic.c1 : ZMod 541993) ≠ 0 := by decide
theorem hpExp541993 : ¬ 541993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp541999 : Nat.Prime 541999 := by norm_num
theorem hc1541999 : (K28Cubic.c1 : ZMod 541999) ≠ 0 := by decide
theorem hpExp541999 : ¬ 541999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542021 : Nat.Prime 542021 := by norm_num
theorem hc1542021 : (K28Cubic.c1 : ZMod 542021) ≠ 0 := by decide
theorem hpExp542021 : ¬ 542021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542053 : Nat.Prime 542053 := by norm_num
theorem hc1542053 : (K28Cubic.c1 : ZMod 542053) ≠ 0 := by decide
theorem hpExp542053 : ¬ 542053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542063 : Nat.Prime 542063 := by norm_num
theorem hc1542063 : (K28Cubic.c1 : ZMod 542063) ≠ 0 := by decide
theorem hpExp542063 : ¬ 542063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542071 : Nat.Prime 542071 := by norm_num
theorem hc1542071 : (K28Cubic.c1 : ZMod 542071) ≠ 0 := by decide
theorem hpExp542071 : ¬ 542071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542081 : Nat.Prime 542081 := by norm_num
theorem hc1542081 : (K28Cubic.c1 : ZMod 542081) ≠ 0 := by decide
theorem hpExp542081 : ¬ 542081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542111 : Nat.Prime 542111 := by norm_num
theorem hc1542111 : (K28Cubic.c1 : ZMod 542111) ≠ 0 := by decide
theorem hpExp542111 : ¬ 542111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542123 : Nat.Prime 542123 := by norm_num
theorem hc1542123 : (K28Cubic.c1 : ZMod 542123) ≠ 0 := by decide
theorem hpExp542123 : ¬ 542123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542131 : Nat.Prime 542131 := by norm_num
theorem hc1542131 : (K28Cubic.c1 : ZMod 542131) ≠ 0 := by decide
theorem hpExp542131 : ¬ 542131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542149 : Nat.Prime 542149 := by norm_num
theorem hc1542149 : (K28Cubic.c1 : ZMod 542149) ≠ 0 := by decide
theorem hpExp542149 : ¬ 542149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542153 : Nat.Prime 542153 := by norm_num
theorem hc1542153 : (K28Cubic.c1 : ZMod 542153) ≠ 0 := by decide
theorem hpExp542153 : ¬ 542153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542167 : Nat.Prime 542167 := by norm_num
theorem hc1542167 : (K28Cubic.c1 : ZMod 542167) ≠ 0 := by decide
theorem hpExp542167 : ¬ 542167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542183 : Nat.Prime 542183 := by norm_num
theorem hc1542183 : (K28Cubic.c1 : ZMod 542183) ≠ 0 := by decide
theorem hpExp542183 : ¬ 542183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542189 : Nat.Prime 542189 := by norm_num
theorem hc1542189 : (K28Cubic.c1 : ZMod 542189) ≠ 0 := by decide
theorem hpExp542189 : ¬ 542189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542197 : Nat.Prime 542197 := by norm_num
theorem hc1542197 : (K28Cubic.c1 : ZMod 542197) ≠ 0 := by decide
theorem hpExp542197 : ¬ 542197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542207 : Nat.Prime 542207 := by norm_num
theorem hc1542207 : (K28Cubic.c1 : ZMod 542207) ≠ 0 := by decide
theorem hpExp542207 : ¬ 542207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542219 : Nat.Prime 542219 := by norm_num
theorem hc1542219 : (K28Cubic.c1 : ZMod 542219) ≠ 0 := by decide
theorem hpExp542219 : ¬ 542219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542237 : Nat.Prime 542237 := by norm_num
theorem hc1542237 : (K28Cubic.c1 : ZMod 542237) ≠ 0 := by decide
theorem hpExp542237 : ¬ 542237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542261 : Nat.Prime 542261 := by norm_num
theorem hc1542261 : (K28Cubic.c1 : ZMod 542261) ≠ 0 := by decide
theorem hpExp542261 : ¬ 542261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542281 : Nat.Prime 542281 := by norm_num
theorem hc1542281 : (K28Cubic.c1 : ZMod 542281) ≠ 0 := by decide
theorem hpExp542281 : ¬ 542281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542293 : Nat.Prime 542293 := by norm_num
theorem hc1542293 : (K28Cubic.c1 : ZMod 542293) ≠ 0 := by decide
theorem hpExp542293 : ¬ 542293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542299 : Nat.Prime 542299 := by norm_num
theorem hc1542299 : (K28Cubic.c1 : ZMod 542299) ≠ 0 := by decide
theorem hpExp542299 : ¬ 542299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542401 : Nat.Prime 542401 := by norm_num
theorem hc1542401 : (K28Cubic.c1 : ZMod 542401) ≠ 0 := by decide
theorem hpExp542401 : ¬ 542401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542441 : Nat.Prime 542441 := by norm_num
theorem hc1542441 : (K28Cubic.c1 : ZMod 542441) ≠ 0 := by decide
theorem hpExp542441 : ¬ 542441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542447 : Nat.Prime 542447 := by norm_num
theorem hc1542447 : (K28Cubic.c1 : ZMod 542447) ≠ 0 := by decide
theorem hpExp542447 : ¬ 542447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542461 : Nat.Prime 542461 := by norm_num
theorem hc1542461 : (K28Cubic.c1 : ZMod 542461) ≠ 0 := by decide
theorem hpExp542461 : ¬ 542461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542467 : Nat.Prime 542467 := by norm_num
theorem hc1542467 : (K28Cubic.c1 : ZMod 542467) ≠ 0 := by decide
theorem hpExp542467 : ¬ 542467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542483 : Nat.Prime 542483 := by norm_num
theorem hc1542483 : (K28Cubic.c1 : ZMod 542483) ≠ 0 := by decide
theorem hpExp542483 : ¬ 542483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542489 : Nat.Prime 542489 := by norm_num
theorem hc1542489 : (K28Cubic.c1 : ZMod 542489) ≠ 0 := by decide
theorem hpExp542489 : ¬ 542489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542497 : Nat.Prime 542497 := by norm_num
theorem hc1542497 : (K28Cubic.c1 : ZMod 542497) ≠ 0 := by decide
theorem hpExp542497 : ¬ 542497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542519 : Nat.Prime 542519 := by norm_num
theorem hc1542519 : (K28Cubic.c1 : ZMod 542519) ≠ 0 := by decide
theorem hpExp542519 : ¬ 542519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542533 : Nat.Prime 542533 := by norm_num
theorem hc1542533 : (K28Cubic.c1 : ZMod 542533) ≠ 0 := by decide
theorem hpExp542533 : ¬ 542533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542537 : Nat.Prime 542537 := by norm_num
theorem hc1542537 : (K28Cubic.c1 : ZMod 542537) ≠ 0 := by decide
theorem hpExp542537 : ¬ 542537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542539 : Nat.Prime 542539 := by norm_num
theorem hc1542539 : (K28Cubic.c1 : ZMod 542539) ≠ 0 := by decide
theorem hpExp542539 : ¬ 542539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542557 : Nat.Prime 542557 := by norm_num
theorem hc1542557 : (K28Cubic.c1 : ZMod 542557) ≠ 0 := by decide
theorem hpExp542557 : ¬ 542557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542567 : Nat.Prime 542567 := by norm_num
theorem hc1542567 : (K28Cubic.c1 : ZMod 542567) ≠ 0 := by decide
theorem hpExp542567 : ¬ 542567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542579 : Nat.Prime 542579 := by norm_num
theorem hc1542579 : (K28Cubic.c1 : ZMod 542579) ≠ 0 := by decide
theorem hpExp542579 : ¬ 542579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542587 : Nat.Prime 542587 := by norm_num
theorem hc1542587 : (K28Cubic.c1 : ZMod 542587) ≠ 0 := by decide
theorem hpExp542587 : ¬ 542587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542599 : Nat.Prime 542599 := by norm_num
theorem hc1542599 : (K28Cubic.c1 : ZMod 542599) ≠ 0 := by decide
theorem hpExp542599 : ¬ 542599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542603 : Nat.Prime 542603 := by norm_num
theorem hc1542603 : (K28Cubic.c1 : ZMod 542603) ≠ 0 := by decide
theorem hpExp542603 : ¬ 542603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542683 : Nat.Prime 542683 := by norm_num
theorem hc1542683 : (K28Cubic.c1 : ZMod 542683) ≠ 0 := by decide
theorem hpExp542683 : ¬ 542683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542713 : Nat.Prime 542713 := by norm_num
theorem hc1542713 : (K28Cubic.c1 : ZMod 542713) ≠ 0 := by decide
theorem hpExp542713 : ¬ 542713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542719 : Nat.Prime 542719 := by norm_num
theorem hc1542719 : (K28Cubic.c1 : ZMod 542719) ≠ 0 := by decide
theorem hpExp542719 : ¬ 542719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542747 : Nat.Prime 542747 := by norm_num
theorem hc1542747 : (K28Cubic.c1 : ZMod 542747) ≠ 0 := by decide
theorem hpExp542747 : ¬ 542747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542761 : Nat.Prime 542761 := by norm_num
theorem hc1542761 : (K28Cubic.c1 : ZMod 542761) ≠ 0 := by decide
theorem hpExp542761 : ¬ 542761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542771 : Nat.Prime 542771 := by norm_num
theorem hc1542771 : (K28Cubic.c1 : ZMod 542771) ≠ 0 := by decide
theorem hpExp542771 : ¬ 542771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542783 : Nat.Prime 542783 := by norm_num
theorem hc1542783 : (K28Cubic.c1 : ZMod 542783) ≠ 0 := by decide
theorem hpExp542783 : ¬ 542783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542797 : Nat.Prime 542797 := by norm_num
theorem hc1542797 : (K28Cubic.c1 : ZMod 542797) ≠ 0 := by decide
theorem hpExp542797 : ¬ 542797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542821 : Nat.Prime 542821 := by norm_num
theorem hc1542821 : (K28Cubic.c1 : ZMod 542821) ≠ 0 := by decide
theorem hpExp542821 : ¬ 542821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542831 : Nat.Prime 542831 := by norm_num
theorem hc1542831 : (K28Cubic.c1 : ZMod 542831) ≠ 0 := by decide
theorem hpExp542831 : ¬ 542831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542891 : Nat.Prime 542891 := by norm_num
theorem hc1542891 : (K28Cubic.c1 : ZMod 542891) ≠ 0 := by decide
theorem hpExp542891 : ¬ 542891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542921 : Nat.Prime 542921 := by norm_num
theorem hc1542921 : (K28Cubic.c1 : ZMod 542921) ≠ 0 := by decide
theorem hpExp542921 : ¬ 542921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542933 : Nat.Prime 542933 := by norm_num
theorem hc1542933 : (K28Cubic.c1 : ZMod 542933) ≠ 0 := by decide
theorem hpExp542933 : ¬ 542933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542939 : Nat.Prime 542939 := by norm_num
theorem hc1542939 : (K28Cubic.c1 : ZMod 542939) ≠ 0 := by decide
theorem hpExp542939 : ¬ 542939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542981 : Nat.Prime 542981 := by norm_num
theorem hc1542981 : (K28Cubic.c1 : ZMod 542981) ≠ 0 := by decide
theorem hpExp542981 : ¬ 542981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp542999 : Nat.Prime 542999 := by norm_num
theorem hc1542999 : (K28Cubic.c1 : ZMod 542999) ≠ 0 := by decide
theorem hpExp542999 : ¬ 542999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 542999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543017 : Nat.Prime 543017 := by norm_num
theorem hc1543017 : (K28Cubic.c1 : ZMod 543017) ≠ 0 := by decide
theorem hpExp543017 : ¬ 543017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543019 : Nat.Prime 543019 := by norm_num
theorem hc1543019 : (K28Cubic.c1 : ZMod 543019) ≠ 0 := by decide
theorem hpExp543019 : ¬ 543019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543029 : Nat.Prime 543029 := by norm_num
theorem hc1543029 : (K28Cubic.c1 : ZMod 543029) ≠ 0 := by decide
theorem hpExp543029 : ¬ 543029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543061 : Nat.Prime 543061 := by norm_num
theorem hc1543061 : (K28Cubic.c1 : ZMod 543061) ≠ 0 := by decide
theorem hpExp543061 : ¬ 543061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543097 : Nat.Prime 543097 := by norm_num
theorem hc1543097 : (K28Cubic.c1 : ZMod 543097) ≠ 0 := by decide
theorem hpExp543097 : ¬ 543097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543113 : Nat.Prime 543113 := by norm_num
theorem hc1543113 : (K28Cubic.c1 : ZMod 543113) ≠ 0 := by decide
theorem hpExp543113 : ¬ 543113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543131 : Nat.Prime 543131 := by norm_num
theorem hc1543131 : (K28Cubic.c1 : ZMod 543131) ≠ 0 := by decide
theorem hpExp543131 : ¬ 543131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543139 : Nat.Prime 543139 := by norm_num
theorem hc1543139 : (K28Cubic.c1 : ZMod 543139) ≠ 0 := by decide
theorem hpExp543139 : ¬ 543139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543143 : Nat.Prime 543143 := by norm_num
theorem hc1543143 : (K28Cubic.c1 : ZMod 543143) ≠ 0 := by decide
theorem hpExp543143 : ¬ 543143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543149 : Nat.Prime 543149 := by norm_num
theorem hc1543149 : (K28Cubic.c1 : ZMod 543149) ≠ 0 := by decide
theorem hpExp543149 : ¬ 543149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543157 : Nat.Prime 543157 := by norm_num
theorem hc1543157 : (K28Cubic.c1 : ZMod 543157) ≠ 0 := by decide
theorem hpExp543157 : ¬ 543157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543161 : Nat.Prime 543161 := by norm_num
theorem hc1543161 : (K28Cubic.c1 : ZMod 543161) ≠ 0 := by decide
theorem hpExp543161 : ¬ 543161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543203 : Nat.Prime 543203 := by norm_num
theorem hc1543203 : (K28Cubic.c1 : ZMod 543203) ≠ 0 := by decide
theorem hpExp543203 : ¬ 543203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543217 : Nat.Prime 543217 := by norm_num
theorem hc1543217 : (K28Cubic.c1 : ZMod 543217) ≠ 0 := by decide
theorem hpExp543217 : ¬ 543217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543223 : Nat.Prime 543223 := by norm_num
theorem hc1543223 : (K28Cubic.c1 : ZMod 543223) ≠ 0 := by decide
theorem hpExp543223 : ¬ 543223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543227 : Nat.Prime 543227 := by norm_num
theorem hc1543227 : (K28Cubic.c1 : ZMod 543227) ≠ 0 := by decide
theorem hpExp543227 : ¬ 543227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543241 : Nat.Prime 543241 := by norm_num
theorem hc1543241 : (K28Cubic.c1 : ZMod 543241) ≠ 0 := by decide
theorem hpExp543241 : ¬ 543241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543253 : Nat.Prime 543253 := by norm_num
theorem hc1543253 : (K28Cubic.c1 : ZMod 543253) ≠ 0 := by decide
theorem hpExp543253 : ¬ 543253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543259 : Nat.Prime 543259 := by norm_num
theorem hc1543259 : (K28Cubic.c1 : ZMod 543259) ≠ 0 := by decide
theorem hpExp543259 : ¬ 543259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543281 : Nat.Prime 543281 := by norm_num
theorem hc1543281 : (K28Cubic.c1 : ZMod 543281) ≠ 0 := by decide
theorem hpExp543281 : ¬ 543281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543289 : Nat.Prime 543289 := by norm_num
theorem hc1543289 : (K28Cubic.c1 : ZMod 543289) ≠ 0 := by decide
theorem hpExp543289 : ¬ 543289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543307 : Nat.Prime 543307 := by norm_num
theorem hc1543307 : (K28Cubic.c1 : ZMod 543307) ≠ 0 := by decide
theorem hpExp543307 : ¬ 543307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543311 : Nat.Prime 543311 := by norm_num
theorem hc1543311 : (K28Cubic.c1 : ZMod 543311) ≠ 0 := by decide
theorem hpExp543311 : ¬ 543311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543313 : Nat.Prime 543313 := by norm_num
theorem hc1543313 : (K28Cubic.c1 : ZMod 543313) ≠ 0 := by decide
theorem hpExp543313 : ¬ 543313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543341 : Nat.Prime 543341 := by norm_num
theorem hc1543341 : (K28Cubic.c1 : ZMod 543341) ≠ 0 := by decide
theorem hpExp543341 : ¬ 543341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543349 : Nat.Prime 543349 := by norm_num
theorem hc1543349 : (K28Cubic.c1 : ZMod 543349) ≠ 0 := by decide
theorem hpExp543349 : ¬ 543349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543353 : Nat.Prime 543353 := by norm_num
theorem hc1543353 : (K28Cubic.c1 : ZMod 543353) ≠ 0 := by decide
theorem hpExp543353 : ¬ 543353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543379 : Nat.Prime 543379 := by norm_num
theorem hc1543379 : (K28Cubic.c1 : ZMod 543379) ≠ 0 := by decide
theorem hpExp543379 : ¬ 543379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543383 : Nat.Prime 543383 := by norm_num
theorem hc1543383 : (K28Cubic.c1 : ZMod 543383) ≠ 0 := by decide
theorem hpExp543383 : ¬ 543383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543407 : Nat.Prime 543407 := by norm_num
theorem hc1543407 : (K28Cubic.c1 : ZMod 543407) ≠ 0 := by decide
theorem hpExp543407 : ¬ 543407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543427 : Nat.Prime 543427 := by norm_num
theorem hc1543427 : (K28Cubic.c1 : ZMod 543427) ≠ 0 := by decide
theorem hpExp543427 : ¬ 543427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543463 : Nat.Prime 543463 := by norm_num
theorem hc1543463 : (K28Cubic.c1 : ZMod 543463) ≠ 0 := by decide
theorem hpExp543463 : ¬ 543463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543497 : Nat.Prime 543497 := by norm_num
theorem hc1543497 : (K28Cubic.c1 : ZMod 543497) ≠ 0 := by decide
theorem hpExp543497 : ¬ 543497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543503 : Nat.Prime 543503 := by norm_num
theorem hc1543503 : (K28Cubic.c1 : ZMod 543503) ≠ 0 := by decide
theorem hpExp543503 : ¬ 543503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543509 : Nat.Prime 543509 := by norm_num
theorem hc1543509 : (K28Cubic.c1 : ZMod 543509) ≠ 0 := by decide
theorem hpExp543509 : ¬ 543509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543539 : Nat.Prime 543539 := by norm_num
theorem hc1543539 : (K28Cubic.c1 : ZMod 543539) ≠ 0 := by decide
theorem hpExp543539 : ¬ 543539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543551 : Nat.Prime 543551 := by norm_num
theorem hc1543551 : (K28Cubic.c1 : ZMod 543551) ≠ 0 := by decide
theorem hpExp543551 : ¬ 543551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543553 : Nat.Prime 543553 := by norm_num
theorem hc1543553 : (K28Cubic.c1 : ZMod 543553) ≠ 0 := by decide
theorem hpExp543553 : ¬ 543553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543593 : Nat.Prime 543593 := by norm_num
theorem hc1543593 : (K28Cubic.c1 : ZMod 543593) ≠ 0 := by decide
theorem hpExp543593 : ¬ 543593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543611 : Nat.Prime 543611 := by norm_num
theorem hc1543611 : (K28Cubic.c1 : ZMod 543611) ≠ 0 := by decide
theorem hpExp543611 : ¬ 543611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543637 : Nat.Prime 543637 := by norm_num
theorem hc1543637 : (K28Cubic.c1 : ZMod 543637) ≠ 0 := by decide
theorem hpExp543637 : ¬ 543637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543659 : Nat.Prime 543659 := by norm_num
theorem hc1543659 : (K28Cubic.c1 : ZMod 543659) ≠ 0 := by decide
theorem hpExp543659 : ¬ 543659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543689 : Nat.Prime 543689 := by norm_num
theorem hc1543689 : (K28Cubic.c1 : ZMod 543689) ≠ 0 := by decide
theorem hpExp543689 : ¬ 543689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543703 : Nat.Prime 543703 := by norm_num
theorem hc1543703 : (K28Cubic.c1 : ZMod 543703) ≠ 0 := by decide
theorem hpExp543703 : ¬ 543703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543707 : Nat.Prime 543707 := by norm_num
theorem hc1543707 : (K28Cubic.c1 : ZMod 543707) ≠ 0 := by decide
theorem hpExp543707 : ¬ 543707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543713 : Nat.Prime 543713 := by norm_num
theorem hc1543713 : (K28Cubic.c1 : ZMod 543713) ≠ 0 := by decide
theorem hpExp543713 : ¬ 543713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543769 : Nat.Prime 543769 := by norm_num
theorem hc1543769 : (K28Cubic.c1 : ZMod 543769) ≠ 0 := by decide
theorem hpExp543769 : ¬ 543769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543773 : Nat.Prime 543773 := by norm_num
theorem hc1543773 : (K28Cubic.c1 : ZMod 543773) ≠ 0 := by decide
theorem hpExp543773 : ¬ 543773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543791 : Nat.Prime 543791 := by norm_num
theorem hc1543791 : (K28Cubic.c1 : ZMod 543791) ≠ 0 := by decide
theorem hpExp543791 : ¬ 543791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543793 : Nat.Prime 543793 := by norm_num
theorem hc1543793 : (K28Cubic.c1 : ZMod 543793) ≠ 0 := by decide
theorem hpExp543793 : ¬ 543793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543811 : Nat.Prime 543811 := by norm_num
theorem hc1543811 : (K28Cubic.c1 : ZMod 543811) ≠ 0 := by decide
theorem hpExp543811 : ¬ 543811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543827 : Nat.Prime 543827 := by norm_num
theorem hc1543827 : (K28Cubic.c1 : ZMod 543827) ≠ 0 := by decide
theorem hpExp543827 : ¬ 543827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543841 : Nat.Prime 543841 := by norm_num
theorem hc1543841 : (K28Cubic.c1 : ZMod 543841) ≠ 0 := by decide
theorem hpExp543841 : ¬ 543841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543853 : Nat.Prime 543853 := by norm_num
theorem hc1543853 : (K28Cubic.c1 : ZMod 543853) ≠ 0 := by decide
theorem hpExp543853 : ¬ 543853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543859 : Nat.Prime 543859 := by norm_num
theorem hc1543859 : (K28Cubic.c1 : ZMod 543859) ≠ 0 := by decide
theorem hpExp543859 : ¬ 543859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543871 : Nat.Prime 543871 := by norm_num
theorem hc1543871 : (K28Cubic.c1 : ZMod 543871) ≠ 0 := by decide
theorem hpExp543871 : ¬ 543871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543877 : Nat.Prime 543877 := by norm_num
theorem hc1543877 : (K28Cubic.c1 : ZMod 543877) ≠ 0 := by decide
theorem hpExp543877 : ¬ 543877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543887 : Nat.Prime 543887 := by norm_num
theorem hc1543887 : (K28Cubic.c1 : ZMod 543887) ≠ 0 := by decide
theorem hpExp543887 : ¬ 543887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block44544

/-- Raw-root certificates 44544 through 44799; original columns are stored explicitly. -/
def cert44544 : Fin 256 → RootCert := ![
  { original := ⟨44561, by norm_num⟩, p := 540679, hp := Block44544.hp540679, r := 102772, t := 437377, hrt := by decide, hc1 := Block44544.hc1540679, hpExp := Block44544.hpExp540679, ht := by decide },
  { original := ⟨44562, by norm_num⟩, p := 540689, hp := Block44544.hp540689, r := 395125, t := 283697, hrt := by decide, hc1 := Block44544.hc1540689, hpExp := Block44544.hpExp540689, ht := by decide },
  { original := ⟨44563, by norm_num⟩, p := 540691, hp := Block44544.hp540691, r := 43727, t := 66168, hrt := by decide, hc1 := Block44544.hc1540691, hpExp := Block44544.hpExp540691, ht := by decide },
  { original := ⟨44564, by norm_num⟩, p := 540697, hp := Block44544.hp540697, r := 66934, t := 172846, hrt := by decide, hc1 := Block44544.hc1540697, hpExp := Block44544.hpExp540697, ht := by decide },
  { original := ⟨44565, by norm_num⟩, p := 540703, hp := Block44544.hp540703, r := 102071, t := 428813, hrt := by decide, hc1 := Block44544.hc1540703, hpExp := Block44544.hpExp540703, ht := by decide },
  { original := ⟨44566, by norm_num⟩, p := 540703, hp := Block44544.hp540703, r := 122849, t := 206038, hrt := by decide, hc1 := Block44544.hc1540703, hpExp := Block44544.hpExp540703, ht := by decide },
  { original := ⟨44567, by norm_num⟩, p := 540703, hp := Block44544.hp540703, r := 437828, t := 446555, hrt := by decide, hc1 := Block44544.hc1540703, hpExp := Block44544.hpExp540703, ht := by decide },
  { original := ⟨44568, by norm_num⟩, p := 540713, hp := Block44544.hp540713, r := 110915, t := 22415, hrt := by decide, hc1 := Block44544.hc1540713, hpExp := Block44544.hpExp540713, ht := by decide },
  { original := ⟨44569, by norm_num⟩, p := 540751, hp := Block44544.hp540751, r := 299051, t := 283872, hrt := by decide, hc1 := Block44544.hc1540751, hpExp := Block44544.hpExp540751, ht := by decide },
  { original := ⟨44570, by norm_num⟩, p := 540751, hp := Block44544.hp540751, r := 417628, t := 464057, hrt := by decide, hc1 := Block44544.hc1540751, hpExp := Block44544.hpExp540751, ht := by decide },
  { original := ⟨44571, by norm_num⟩, p := 540751, hp := Block44544.hp540751, r := 490480, t := 333573, hrt := by decide, hc1 := Block44544.hc1540751, hpExp := Block44544.hpExp540751, ht := by decide },
  { original := ⟨44572, by norm_num⟩, p := 540773, hp := Block44544.hp540773, r := 264369, t := 435936, hrt := by decide, hc1 := Block44544.hc1540773, hpExp := Block44544.hpExp540773, ht := by decide },
  { original := ⟨44573, by norm_num⟩, p := 540773, hp := Block44544.hp540773, r := 369753, t := 52143, hrt := by decide, hc1 := Block44544.hc1540773, hpExp := Block44544.hpExp540773, ht := by decide },
  { original := ⟨44574, by norm_num⟩, p := 540773, hp := Block44544.hp540773, r := 403786, t := 52694, hrt := by decide, hc1 := Block44544.hc1540773, hpExp := Block44544.hpExp540773, ht := by decide },
  { original := ⟨44575, by norm_num⟩, p := 540779, hp := Block44544.hp540779, r := 207770, t := 418692, hrt := by decide, hc1 := Block44544.hc1540779, hpExp := Block44544.hpExp540779, ht := by decide },
  { original := ⟨44576, by norm_num⟩, p := 540803, hp := Block44544.hp540803, r := 336545, t := 366768, hrt := by decide, hc1 := Block44544.hc1540803, hpExp := Block44544.hpExp540803, ht := by decide },
  { original := ⟨44577, by norm_num⟩, p := 540863, hp := Block44544.hp540863, r := 335947, t := 390313, hrt := by decide, hc1 := Block44544.hc1540863, hpExp := Block44544.hpExp540863, ht := by decide },
  { original := ⟨44578, by norm_num⟩, p := 540871, hp := Block44544.hp540871, r := 254727, t := 286373, hrt := by decide, hc1 := Block44544.hc1540871, hpExp := Block44544.hpExp540871, ht := by decide },
  { original := ⟨44579, by norm_num⟩, p := 540901, hp := Block44544.hp540901, r := 320904, t := 184163, hrt := by decide, hc1 := Block44544.hc1540901, hpExp := Block44544.hpExp540901, ht := by decide },
  { original := ⟨44580, by norm_num⟩, p := 540961, hp := Block44544.hp540961, r := 73542, t := 289586, hrt := by decide, hc1 := Block44544.hc1540961, hpExp := Block44544.hpExp540961, ht := by decide },
  { original := ⟨44581, by norm_num⟩, p := 540989, hp := Block44544.hp540989, r := 141601, t := 281023, hrt := by decide, hc1 := Block44544.hc1540989, hpExp := Block44544.hpExp540989, ht := by decide },
  { original := ⟨44582, by norm_num⟩, p := 541001, hp := Block44544.hp541001, r := 426421, t := 515887, hrt := by decide, hc1 := Block44544.hc1541001, hpExp := Block44544.hpExp541001, ht := by decide },
  { original := ⟨44583, by norm_num⟩, p := 541027, hp := Block44544.hp541027, r := 77455, t := 26268, hrt := by decide, hc1 := Block44544.hc1541027, hpExp := Block44544.hpExp541027, ht := by decide },
  { original := ⟨44584, by norm_num⟩, p := 541049, hp := Block44544.hp541049, r := 209493, t := 71758, hrt := by decide, hc1 := Block44544.hc1541049, hpExp := Block44544.hpExp541049, ht := by decide },
  { original := ⟨44585, by norm_num⟩, p := 541061, hp := Block44544.hp541061, r := 52562, t := 68101, hrt := by decide, hc1 := Block44544.hc1541061, hpExp := Block44544.hpExp541061, ht := by decide },
  { original := ⟨44586, by norm_num⟩, p := 541061, hp := Block44544.hp541061, r := 110790, t := 169301, hrt := by decide, hc1 := Block44544.hc1541061, hpExp := Block44544.hpExp541061, ht := by decide },
  { original := ⟨44587, by norm_num⟩, p := 541061, hp := Block44544.hp541061, r := 159311, t := 303659, hrt := by decide, hc1 := Block44544.hc1541061, hpExp := Block44544.hpExp541061, ht := by decide },
  { original := ⟨44588, by norm_num⟩, p := 541087, hp := Block44544.hp541087, r := 198303, t := 416776, hrt := by decide, hc1 := Block44544.hc1541087, hpExp := Block44544.hpExp541087, ht := by decide },
  { original := ⟨44589, by norm_num⟩, p := 541129, hp := Block44544.hp541129, r := 70488, t := 97650, hrt := by decide, hc1 := Block44544.hc1541129, hpExp := Block44544.hpExp541129, ht := by decide },
  { original := ⟨44590, by norm_num⟩, p := 541129, hp := Block44544.hp541129, r := 71290, t := 489419, hrt := by decide, hc1 := Block44544.hc1541129, hpExp := Block44544.hpExp541129, ht := by decide },
  { original := ⟨44591, by norm_num⟩, p := 541129, hp := Block44544.hp541129, r := 99156, t := 495189, hrt := by decide, hc1 := Block44544.hc1541129, hpExp := Block44544.hpExp541129, ht := by decide },
  { original := ⟨44592, by norm_num⟩, p := 541133, hp := Block44544.hp541133, r := 29566, t := 119577, hrt := by decide, hc1 := Block44544.hc1541133, hpExp := Block44544.hpExp541133, ht := by decide },
  { original := ⟨44593, by norm_num⟩, p := 541133, hp := Block44544.hp541133, r := 287210, t := 504456, hrt := by decide, hc1 := Block44544.hc1541133, hpExp := Block44544.hpExp541133, ht := by decide },
  { original := ⟨44594, by norm_num⟩, p := 541133, hp := Block44544.hp541133, r := 485468, t := 458233, hrt := by decide, hc1 := Block44544.hc1541133, hpExp := Block44544.hpExp541133, ht := by decide },
  { original := ⟨44595, by norm_num⟩, p := 541141, hp := Block44544.hp541141, r := 462112, t := 279356, hrt := by decide, hc1 := Block44544.hc1541141, hpExp := Block44544.hpExp541141, ht := by decide },
  { original := ⟨44596, by norm_num⟩, p := 541153, hp := Block44544.hp541153, r := 259441, t := 308070, hrt := by decide, hc1 := Block44544.hc1541153, hpExp := Block44544.hpExp541153, ht := by decide },
  { original := ⟨44597, by norm_num⟩, p := 541181, hp := Block44544.hp541181, r := 395622, t := 121053, hrt := by decide, hc1 := Block44544.hc1541181, hpExp := Block44544.hpExp541181, ht := by decide },
  { original := ⟨44598, by norm_num⟩, p := 541237, hp := Block44544.hp541237, r := 149462, t := 491860, hrt := by decide, hc1 := Block44544.hc1541237, hpExp := Block44544.hpExp541237, ht := by decide },
  { original := ⟨44599, by norm_num⟩, p := 541271, hp := Block44544.hp541271, r := 381437, t := 145511, hrt := by decide, hc1 := Block44544.hc1541271, hpExp := Block44544.hpExp541271, ht := by decide },
  { original := ⟨44600, by norm_num⟩, p := 541301, hp := Block44544.hp541301, r := 506660, t := 258177, hrt := by decide, hc1 := Block44544.hc1541301, hpExp := Block44544.hpExp541301, ht := by decide },
  { original := ⟨44601, by norm_num⟩, p := 541361, hp := Block44544.hp541361, r := 227322, t := 443962, hrt := by decide, hc1 := Block44544.hc1541361, hpExp := Block44544.hpExp541361, ht := by decide },
  { original := ⟨44602, by norm_num⟩, p := 541361, hp := Block44544.hp541361, r := 318552, t := 172835, hrt := by decide, hc1 := Block44544.hc1541361, hpExp := Block44544.hpExp541361, ht := by decide },
  { original := ⟨44603, by norm_num⟩, p := 541361, hp := Block44544.hp541361, r := 364695, t := 465925, hrt := by decide, hc1 := Block44544.hc1541361, hpExp := Block44544.hpExp541361, ht := by decide },
  { original := ⟨44604, by norm_num⟩, p := 541363, hp := Block44544.hp541363, r := 20718, t := 393114, hrt := by decide, hc1 := Block44544.hc1541363, hpExp := Block44544.hpExp541363, ht := by decide },
  { original := ⟨44605, by norm_num⟩, p := 541363, hp := Block44544.hp541363, r := 26137, t := 466386, hrt := by decide, hc1 := Block44544.hc1541363, hpExp := Block44544.hpExp541363, ht := by decide },
  { original := ⟨44606, by norm_num⟩, p := 541363, hp := Block44544.hp541363, r := 232229, t := 223226, hrt := by decide, hc1 := Block44544.hc1541363, hpExp := Block44544.hpExp541363, ht := by decide },
  { original := ⟨44607, by norm_num⟩, p := 541369, hp := Block44544.hp541369, r := 490522, t := 431447, hrt := by decide, hc1 := Block44544.hc1541369, hpExp := Block44544.hpExp541369, ht := by decide },
  { original := ⟨44608, by norm_num⟩, p := 541381, hp := Block44544.hp541381, r := 178774, t := 2958, hrt := by decide, hc1 := Block44544.hc1541381, hpExp := Block44544.hpExp541381, ht := by decide },
  { original := ⟨44609, by norm_num⟩, p := 541381, hp := Block44544.hp541381, r := 403523, t := 410774, hrt := by decide, hc1 := Block44544.hc1541381, hpExp := Block44544.hpExp541381, ht := by decide },
  { original := ⟨44610, by norm_num⟩, p := 541381, hp := Block44544.hp541381, r := 430950, t := 127649, hrt := by decide, hc1 := Block44544.hc1541381, hpExp := Block44544.hpExp541381, ht := by decide },
  { original := ⟨44611, by norm_num⟩, p := 541391, hp := Block44544.hp541391, r := 520576, t := 279433, hrt := by decide, hc1 := Block44544.hc1541391, hpExp := Block44544.hpExp541391, ht := by decide },
  { original := ⟨44612, by norm_num⟩, p := 541417, hp := Block44544.hp541417, r := 464648, t := 472821, hrt := by decide, hc1 := Block44544.hc1541417, hpExp := Block44544.hpExp541417, ht := by decide },
  { original := ⟨44613, by norm_num⟩, p := 541447, hp := Block44544.hp541447, r := 385203, t := 438709, hrt := by decide, hc1 := Block44544.hc1541447, hpExp := Block44544.hpExp541447, ht := by decide },
  { original := ⟨44614, by norm_num⟩, p := 541483, hp := Block44544.hp541483, r := 475267, t := 10119, hrt := by decide, hc1 := Block44544.hc1541483, hpExp := Block44544.hpExp541483, ht := by decide },
  { original := ⟨44615, by norm_num⟩, p := 541507, hp := Block44544.hp541507, r := 42206, t := 274337, hrt := by decide, hc1 := Block44544.hc1541507, hpExp := Block44544.hpExp541507, ht := by decide },
  { original := ⟨44616, by norm_num⟩, p := 541507, hp := Block44544.hp541507, r := 59331, t := 75562, hrt := by decide, hc1 := Block44544.hc1541507, hpExp := Block44544.hpExp541507, ht := by decide },
  { original := ⟨44617, by norm_num⟩, p := 541507, hp := Block44544.hp541507, r := 199506, t := 191608, hrt := by decide, hc1 := Block44544.hc1541507, hpExp := Block44544.hpExp541507, ht := by decide },
  { original := ⟨44618, by norm_num⟩, p := 541511, hp := Block44544.hp541511, r := 518386, t := 312554, hrt := by decide, hc1 := Block44544.hc1541511, hpExp := Block44544.hpExp541511, ht := by decide },
  { original := ⟨44619, by norm_num⟩, p := 541523, hp := Block44544.hp541523, r := 9744, t := 276550, hrt := by decide, hc1 := Block44544.hc1541523, hpExp := Block44544.hpExp541523, ht := by decide },
  { original := ⟨44620, by norm_num⟩, p := 541543, hp := Block44544.hp541543, r := 346554, t := 409449, hrt := by decide, hc1 := Block44544.hc1541543, hpExp := Block44544.hpExp541543, ht := by decide },
  { original := ⟨44621, by norm_num⟩, p := 541549, hp := Block44544.hp541549, r := 61321, t := 83935, hrt := by decide, hc1 := Block44544.hc1541549, hpExp := Block44544.hpExp541549, ht := by decide },
  { original := ⟨44622, by norm_num⟩, p := 541571, hp := Block44544.hp541571, r := 172177, t := 221271, hrt := by decide, hc1 := Block44544.hc1541571, hpExp := Block44544.hpExp541571, ht := by decide },
  { original := ⟨44623, by norm_num⟩, p := 541577, hp := Block44544.hp541577, r := 40523, t := 146440, hrt := by decide, hc1 := Block44544.hc1541577, hpExp := Block44544.hpExp541577, ht := by decide },
  { original := ⟨44624, by norm_num⟩, p := 541589, hp := Block44544.hp541589, r := 452698, t := 493205, hrt := by decide, hc1 := Block44544.hc1541589, hpExp := Block44544.hpExp541589, ht := by decide },
  { original := ⟨44625, by norm_num⟩, p := 541631, hp := Block44544.hp541631, r := 78835, t := 387819, hrt := by decide, hc1 := Block44544.hc1541631, hpExp := Block44544.hpExp541631, ht := by decide },
  { original := ⟨44626, by norm_num⟩, p := 541631, hp := Block44544.hp541631, r := 207600, t := 533749, hrt := by decide, hc1 := Block44544.hc1541631, hpExp := Block44544.hpExp541631, ht := by decide },
  { original := ⟨44627, by norm_num⟩, p := 541631, hp := Block44544.hp541631, r := 257351, t := 161694, hrt := by decide, hc1 := Block44544.hc1541631, hpExp := Block44544.hpExp541631, ht := by decide },
  { original := ⟨44628, by norm_num⟩, p := 541657, hp := Block44544.hp541657, r := 110704, t := 60508, hrt := by decide, hc1 := Block44544.hc1541657, hpExp := Block44544.hpExp541657, ht := by decide },
  { original := ⟨44629, by norm_num⟩, p := 541657, hp := Block44544.hp541657, r := 248243, t := 275718, hrt := by decide, hc1 := Block44544.hc1541657, hpExp := Block44544.hpExp541657, ht := by decide },
  { original := ⟨44630, by norm_num⟩, p := 541657, hp := Block44544.hp541657, r := 425737, t := 205431, hrt := by decide, hc1 := Block44544.hc1541657, hpExp := Block44544.hpExp541657, ht := by decide },
  { original := ⟨44631, by norm_num⟩, p := 541661, hp := Block44544.hp541661, r := 486548, t := 258767, hrt := by decide, hc1 := Block44544.hc1541661, hpExp := Block44544.hpExp541661, ht := by decide },
  { original := ⟨44632, by norm_num⟩, p := 541669, hp := Block44544.hp541669, r := 362030, t := 215117, hrt := by decide, hc1 := Block44544.hc1541669, hpExp := Block44544.hpExp541669, ht := by decide },
  { original := ⟨44633, by norm_num⟩, p := 541699, hp := Block44544.hp541699, r := 59393, t := 382977, hrt := by decide, hc1 := Block44544.hc1541699, hpExp := Block44544.hpExp541699, ht := by decide },
  { original := ⟨44634, by norm_num⟩, p := 541711, hp := Block44544.hp541711, r := 374884, t := 186104, hrt := by decide, hc1 := Block44544.hc1541711, hpExp := Block44544.hpExp541711, ht := by decide },
  { original := ⟨44635, by norm_num⟩, p := 541721, hp := Block44544.hp541721, r := 247782, t := 295208, hrt := by decide, hc1 := Block44544.hc1541721, hpExp := Block44544.hpExp541721, ht := by decide },
  { original := ⟨44636, by norm_num⟩, p := 541759, hp := Block44544.hp541759, r := 9619, t := 345215, hrt := by decide, hc1 := Block44544.hc1541759, hpExp := Block44544.hpExp541759, ht := by decide },
  { original := ⟨44637, by norm_num⟩, p := 541763, hp := Block44544.hp541763, r := 8464, t := 398250, hrt := by decide, hc1 := Block44544.hc1541763, hpExp := Block44544.hpExp541763, ht := by decide },
  { original := ⟨44638, by norm_num⟩, p := 541763, hp := Block44544.hp541763, r := 267346, t := 529811, hrt := by decide, hc1 := Block44544.hc1541763, hpExp := Block44544.hpExp541763, ht := by decide },
  { original := ⟨44639, by norm_num⟩, p := 541763, hp := Block44544.hp541763, r := 346293, t := 155465, hrt := by decide, hc1 := Block44544.hc1541763, hpExp := Block44544.hpExp541763, ht := by decide },
  { original := ⟨44640, by norm_num⟩, p := 541771, hp := Block44544.hp541771, r := 410774, t := 152698, hrt := by decide, hc1 := Block44544.hc1541771, hpExp := Block44544.hpExp541771, ht := by decide },
  { original := ⟨44641, by norm_num⟩, p := 541781, hp := Block44544.hp541781, r := 197388, t := 75168, hrt := by decide, hc1 := Block44544.hc1541781, hpExp := Block44544.hpExp541781, ht := by decide },
  { original := ⟨44642, by norm_num⟩, p := 541799, hp := Block44544.hp541799, r := 245767, t := 374141, hrt := by decide, hc1 := Block44544.hc1541799, hpExp := Block44544.hpExp541799, ht := by decide },
  { original := ⟨44643, by norm_num⟩, p := 541817, hp := Block44544.hp541817, r := 483282, t := 459910, hrt := by decide, hc1 := Block44544.hc1541817, hpExp := Block44544.hpExp541817, ht := by decide },
  { original := ⟨44644, by norm_num⟩, p := 541859, hp := Block44544.hp541859, r := 215852, t := 401438, hrt := by decide, hc1 := Block44544.hc1541859, hpExp := Block44544.hpExp541859, ht := by decide },
  { original := ⟨44645, by norm_num⟩, p := 541889, hp := Block44544.hp541889, r := 305163, t := 216547, hrt := by decide, hc1 := Block44544.hc1541889, hpExp := Block44544.hpExp541889, ht := by decide },
  { original := ⟨44646, by norm_num⟩, p := 541951, hp := Block44544.hp541951, r := 236307, t := 368940, hrt := by decide, hc1 := Block44544.hc1541951, hpExp := Block44544.hpExp541951, ht := by decide },
  { original := ⟨44647, by norm_num⟩, p := 541951, hp := Block44544.hp541951, r := 262857, t := 171283, hrt := by decide, hc1 := Block44544.hc1541951, hpExp := Block44544.hpExp541951, ht := by decide },
  { original := ⟨44648, by norm_num⟩, p := 541951, hp := Block44544.hp541951, r := 390424, t := 1728, hrt := by decide, hc1 := Block44544.hc1541951, hpExp := Block44544.hpExp541951, ht := by decide },
  { original := ⟨44649, by norm_num⟩, p := 541967, hp := Block44544.hp541967, r := 133356, t := 44215, hrt := by decide, hc1 := Block44544.hc1541967, hpExp := Block44544.hpExp541967, ht := by decide },
  { original := ⟨44650, by norm_num⟩, p := 541967, hp := Block44544.hp541967, r := 144153, t := 143710, hrt := by decide, hc1 := Block44544.hc1541967, hpExp := Block44544.hpExp541967, ht := by decide },
  { original := ⟨44651, by norm_num⟩, p := 541967, hp := Block44544.hp541967, r := 433688, t := 354042, hrt := by decide, hc1 := Block44544.hc1541967, hpExp := Block44544.hpExp541967, ht := by decide },
  { original := ⟨44652, by norm_num⟩, p := 541993, hp := Block44544.hp541993, r := 191866, t := 93036, hrt := by decide, hc1 := Block44544.hc1541993, hpExp := Block44544.hpExp541993, ht := by decide },
  { original := ⟨44653, by norm_num⟩, p := 541999, hp := Block44544.hp541999, r := 393302, t := 356701, hrt := by decide, hc1 := Block44544.hc1541999, hpExp := Block44544.hpExp541999, ht := by decide },
  { original := ⟨44654, by norm_num⟩, p := 542021, hp := Block44544.hp542021, r := 310632, t := 249121, hrt := by decide, hc1 := Block44544.hc1542021, hpExp := Block44544.hpExp542021, ht := by decide },
  { original := ⟨44655, by norm_num⟩, p := 542053, hp := Block44544.hp542053, r := 32291, t := 160076, hrt := by decide, hc1 := Block44544.hc1542053, hpExp := Block44544.hpExp542053, ht := by decide },
  { original := ⟨44656, by norm_num⟩, p := 542063, hp := Block44544.hp542063, r := 498044, t := 442508, hrt := by decide, hc1 := Block44544.hc1542063, hpExp := Block44544.hpExp542063, ht := by decide },
  { original := ⟨44657, by norm_num⟩, p := 542071, hp := Block44544.hp542071, r := 22356, t := 325170, hrt := by decide, hc1 := Block44544.hc1542071, hpExp := Block44544.hpExp542071, ht := by decide },
  { original := ⟨44658, by norm_num⟩, p := 542081, hp := Block44544.hp542081, r := 185871, t := 294118, hrt := by decide, hc1 := Block44544.hc1542081, hpExp := Block44544.hpExp542081, ht := by decide },
  { original := ⟨44659, by norm_num⟩, p := 542111, hp := Block44544.hp542111, r := 338202, t := 282004, hrt := by decide, hc1 := Block44544.hc1542111, hpExp := Block44544.hpExp542111, ht := by decide },
  { original := ⟨44660, by norm_num⟩, p := 542123, hp := Block44544.hp542123, r := 28345, t := 432973, hrt := by decide, hc1 := Block44544.hc1542123, hpExp := Block44544.hpExp542123, ht := by decide },
  { original := ⟨44661, by norm_num⟩, p := 542131, hp := Block44544.hp542131, r := 27219, t := 150154, hrt := by decide, hc1 := Block44544.hc1542131, hpExp := Block44544.hpExp542131, ht := by decide },
  { original := ⟨44662, by norm_num⟩, p := 542131, hp := Block44544.hp542131, r := 37962, t := 370098, hrt := by decide, hc1 := Block44544.hc1542131, hpExp := Block44544.hpExp542131, ht := by decide },
  { original := ⟨44663, by norm_num⟩, p := 542131, hp := Block44544.hp542131, r := 497221, t := 21879, hrt := by decide, hc1 := Block44544.hc1542131, hpExp := Block44544.hpExp542131, ht := by decide },
  { original := ⟨44664, by norm_num⟩, p := 542149, hp := Block44544.hp542149, r := 427274, t := 525433, hrt := by decide, hc1 := Block44544.hc1542149, hpExp := Block44544.hpExp542149, ht := by decide },
  { original := ⟨44665, by norm_num⟩, p := 542153, hp := Block44544.hp542153, r := 497772, t := 451966, hrt := by decide, hc1 := Block44544.hc1542153, hpExp := Block44544.hpExp542153, ht := by decide },
  { original := ⟨44666, by norm_num⟩, p := 542167, hp := Block44544.hp542167, r := 369117, t := 178810, hrt := by decide, hc1 := Block44544.hc1542167, hpExp := Block44544.hpExp542167, ht := by decide },
  { original := ⟨44667, by norm_num⟩, p := 542183, hp := Block44544.hp542183, r := 105417, t := 508356, hrt := by decide, hc1 := Block44544.hc1542183, hpExp := Block44544.hpExp542183, ht := by decide },
  { original := ⟨44668, by norm_num⟩, p := 542183, hp := Block44544.hp542183, r := 172261, t := 168879, hrt := by decide, hc1 := Block44544.hc1542183, hpExp := Block44544.hpExp542183, ht := by decide },
  { original := ⟨44669, by norm_num⟩, p := 542183, hp := Block44544.hp542183, r := 225850, t := 407131, hrt := by decide, hc1 := Block44544.hc1542183, hpExp := Block44544.hpExp542183, ht := by decide },
  { original := ⟨44670, by norm_num⟩, p := 542189, hp := Block44544.hp542189, r := 34213, t := 79296, hrt := by decide, hc1 := Block44544.hc1542189, hpExp := Block44544.hpExp542189, ht := by decide },
  { original := ⟨44671, by norm_num⟩, p := 542189, hp := Block44544.hp542189, r := 64878, t := 489016, hrt := by decide, hc1 := Block44544.hc1542189, hpExp := Block44544.hpExp542189, ht := by decide },
  { original := ⟨44672, by norm_num⟩, p := 542189, hp := Block44544.hp542189, r := 474153, t := 516066, hrt := by decide, hc1 := Block44544.hc1542189, hpExp := Block44544.hpExp542189, ht := by decide },
  { original := ⟨44673, by norm_num⟩, p := 542197, hp := Block44544.hp542197, r := 249563, t := 280928, hrt := by decide, hc1 := Block44544.hc1542197, hpExp := Block44544.hpExp542197, ht := by decide },
  { original := ⟨44674, by norm_num⟩, p := 542207, hp := Block44544.hp542207, r := 310200, t := 400600, hrt := by decide, hc1 := Block44544.hc1542207, hpExp := Block44544.hpExp542207, ht := by decide },
  { original := ⟨44675, by norm_num⟩, p := 542219, hp := Block44544.hp542219, r := 419916, t := 221714, hrt := by decide, hc1 := Block44544.hc1542219, hpExp := Block44544.hpExp542219, ht := by decide },
  { original := ⟨44676, by norm_num⟩, p := 542237, hp := Block44544.hp542237, r := 306287, t := 281026, hrt := by decide, hc1 := Block44544.hc1542237, hpExp := Block44544.hpExp542237, ht := by decide },
  { original := ⟨44677, by norm_num⟩, p := 542261, hp := Block44544.hp542261, r := 39765, t := 376703, hrt := by decide, hc1 := Block44544.hc1542261, hpExp := Block44544.hpExp542261, ht := by decide },
  { original := ⟨44678, by norm_num⟩, p := 542281, hp := Block44544.hp542281, r := 291232, t := 337987, hrt := by decide, hc1 := Block44544.hc1542281, hpExp := Block44544.hpExp542281, ht := by decide },
  { original := ⟨44679, by norm_num⟩, p := 542293, hp := Block44544.hp542293, r := 471692, t := 325599, hrt := by decide, hc1 := Block44544.hc1542293, hpExp := Block44544.hpExp542293, ht := by decide },
  { original := ⟨44680, by norm_num⟩, p := 542299, hp := Block44544.hp542299, r := 109238, t := 283752, hrt := by decide, hc1 := Block44544.hc1542299, hpExp := Block44544.hpExp542299, ht := by decide },
  { original := ⟨44681, by norm_num⟩, p := 542299, hp := Block44544.hp542299, r := 141991, t := 398905, hrt := by decide, hc1 := Block44544.hc1542299, hpExp := Block44544.hpExp542299, ht := by decide },
  { original := ⟨44682, by norm_num⟩, p := 542299, hp := Block44544.hp542299, r := 517462, t := 401941, hrt := by decide, hc1 := Block44544.hc1542299, hpExp := Block44544.hpExp542299, ht := by decide },
  { original := ⟨44683, by norm_num⟩, p := 542401, hp := Block44544.hp542401, r := 314422, t := 107482, hrt := by decide, hc1 := Block44544.hc1542401, hpExp := Block44544.hpExp542401, ht := by decide },
  { original := ⟨44684, by norm_num⟩, p := 542441, hp := Block44544.hp542441, r := 60844, t := 522846, hrt := by decide, hc1 := Block44544.hc1542441, hpExp := Block44544.hpExp542441, ht := by decide },
  { original := ⟨44685, by norm_num⟩, p := 542447, hp := Block44544.hp542447, r := 125875, t := 490157, hrt := by decide, hc1 := Block44544.hc1542447, hpExp := Block44544.hpExp542447, ht := by decide },
  { original := ⟨44686, by norm_num⟩, p := 542461, hp := Block44544.hp542461, r := 383115, t := 370452, hrt := by decide, hc1 := Block44544.hc1542461, hpExp := Block44544.hpExp542461, ht := by decide },
  { original := ⟨44687, by norm_num⟩, p := 542467, hp := Block44544.hp542467, r := 290745, t := 370257, hrt := by decide, hc1 := Block44544.hc1542467, hpExp := Block44544.hpExp542467, ht := by decide },
  { original := ⟨44688, by norm_num⟩, p := 542483, hp := Block44544.hp542483, r := 316152, t := 180289, hrt := by decide, hc1 := Block44544.hc1542483, hpExp := Block44544.hpExp542483, ht := by decide },
  { original := ⟨44689, by norm_num⟩, p := 542489, hp := Block44544.hp542489, r := 184872, t := 291499, hrt := by decide, hc1 := Block44544.hc1542489, hpExp := Block44544.hpExp542489, ht := by decide },
  { original := ⟨44690, by norm_num⟩, p := 542489, hp := Block44544.hp542489, r := 460125, t := 380945, hrt := by decide, hc1 := Block44544.hc1542489, hpExp := Block44544.hpExp542489, ht := by decide },
  { original := ⟨44691, by norm_num⟩, p := 542489, hp := Block44544.hp542489, r := 483784, t := 412534, hrt := by decide, hc1 := Block44544.hc1542489, hpExp := Block44544.hpExp542489, ht := by decide },
  { original := ⟨44692, by norm_num⟩, p := 542497, hp := Block44544.hp542497, r := 269463, t := 103726, hrt := by decide, hc1 := Block44544.hc1542497, hpExp := Block44544.hpExp542497, ht := by decide },
  { original := ⟨44693, by norm_num⟩, p := 542519, hp := Block44544.hp542519, r := 92919, t := 307237, hrt := by decide, hc1 := Block44544.hc1542519, hpExp := Block44544.hpExp542519, ht := by decide },
  { original := ⟨44694, by norm_num⟩, p := 542519, hp := Block44544.hp542519, r := 101449, t := 389265, hrt := by decide, hc1 := Block44544.hc1542519, hpExp := Block44544.hpExp542519, ht := by decide },
  { original := ⟨44695, by norm_num⟩, p := 542519, hp := Block44544.hp542519, r := 288690, t := 388536, hrt := by decide, hc1 := Block44544.hc1542519, hpExp := Block44544.hpExp542519, ht := by decide },
  { original := ⟨44696, by norm_num⟩, p := 542533, hp := Block44544.hp542533, r := 77206, t := 276706, hrt := by decide, hc1 := Block44544.hc1542533, hpExp := Block44544.hpExp542533, ht := by decide },
  { original := ⟨44697, by norm_num⟩, p := 542537, hp := Block44544.hp542537, r := 69914, t := 63133, hrt := by decide, hc1 := Block44544.hc1542537, hpExp := Block44544.hpExp542537, ht := by decide },
  { original := ⟨44698, by norm_num⟩, p := 542539, hp := Block44544.hp542539, r := 224920, t := 208701, hrt := by decide, hc1 := Block44544.hc1542539, hpExp := Block44544.hpExp542539, ht := by decide },
  { original := ⟨44699, by norm_num⟩, p := 542557, hp := Block44544.hp542557, r := 533017, t := 163368, hrt := by decide, hc1 := Block44544.hc1542557, hpExp := Block44544.hpExp542557, ht := by decide },
  { original := ⟨44700, by norm_num⟩, p := 542567, hp := Block44544.hp542567, r := 14076, t := 68294, hrt := by decide, hc1 := Block44544.hc1542567, hpExp := Block44544.hpExp542567, ht := by decide },
  { original := ⟨44701, by norm_num⟩, p := 542567, hp := Block44544.hp542567, r := 121919, t := 13435, hrt := by decide, hc1 := Block44544.hc1542567, hpExp := Block44544.hpExp542567, ht := by decide },
  { original := ⟨44702, by norm_num⟩, p := 542567, hp := Block44544.hp542567, r := 150128, t := 460838, hrt := by decide, hc1 := Block44544.hc1542567, hpExp := Block44544.hpExp542567, ht := by decide },
  { original := ⟨44703, by norm_num⟩, p := 542579, hp := Block44544.hp542579, r := 309016, t := 117536, hrt := by decide, hc1 := Block44544.hc1542579, hpExp := Block44544.hpExp542579, ht := by decide },
  { original := ⟨44704, by norm_num⟩, p := 542587, hp := Block44544.hp542587, r := 227045, t := 483704, hrt := by decide, hc1 := Block44544.hc1542587, hpExp := Block44544.hpExp542587, ht := by decide },
  { original := ⟨44705, by norm_num⟩, p := 542599, hp := Block44544.hp542599, r := 441721, t := 92597, hrt := by decide, hc1 := Block44544.hc1542599, hpExp := Block44544.hpExp542599, ht := by decide },
  { original := ⟨44706, by norm_num⟩, p := 542603, hp := Block44544.hp542603, r := 85498, t := 380368, hrt := by decide, hc1 := Block44544.hc1542603, hpExp := Block44544.hpExp542603, ht := by decide },
  { original := ⟨44707, by norm_num⟩, p := 542603, hp := Block44544.hp542603, r := 111023, t := 246176, hrt := by decide, hc1 := Block44544.hc1542603, hpExp := Block44544.hpExp542603, ht := by decide },
  { original := ⟨44708, by norm_num⟩, p := 542603, hp := Block44544.hp542603, r := 133142, t := 458662, hrt := by decide, hc1 := Block44544.hc1542603, hpExp := Block44544.hpExp542603, ht := by decide },
  { original := ⟨44709, by norm_num⟩, p := 542683, hp := Block44544.hp542683, r := 11590, t := 82797, hrt := by decide, hc1 := Block44544.hc1542683, hpExp := Block44544.hpExp542683, ht := by decide },
  { original := ⟨44710, by norm_num⟩, p := 542713, hp := Block44544.hp542713, r := 250192, t := 531751, hrt := by decide, hc1 := Block44544.hc1542713, hpExp := Block44544.hpExp542713, ht := by decide },
  { original := ⟨44711, by norm_num⟩, p := 542719, hp := Block44544.hp542719, r := 454113, t := 195239, hrt := by decide, hc1 := Block44544.hc1542719, hpExp := Block44544.hpExp542719, ht := by decide },
  { original := ⟨44712, by norm_num⟩, p := 542747, hp := Block44544.hp542747, r := 29401, t := 126146, hrt := by decide, hc1 := Block44544.hc1542747, hpExp := Block44544.hpExp542747, ht := by decide },
  { original := ⟨44713, by norm_num⟩, p := 542761, hp := Block44544.hp542761, r := 288147, t := 13616, hrt := by decide, hc1 := Block44544.hc1542761, hpExp := Block44544.hpExp542761, ht := by decide },
  { original := ⟨44714, by norm_num⟩, p := 542771, hp := Block44544.hp542771, r := 176867, t := 163723, hrt := by decide, hc1 := Block44544.hc1542771, hpExp := Block44544.hpExp542771, ht := by decide },
  { original := ⟨44715, by norm_num⟩, p := 542771, hp := Block44544.hp542771, r := 199683, t := 275471, hrt := by decide, hc1 := Block44544.hc1542771, hpExp := Block44544.hpExp542771, ht := by decide },
  { original := ⟨44716, by norm_num⟩, p := 542771, hp := Block44544.hp542771, r := 511811, t := 103577, hrt := by decide, hc1 := Block44544.hc1542771, hpExp := Block44544.hpExp542771, ht := by decide },
  { original := ⟨44717, by norm_num⟩, p := 542783, hp := Block44544.hp542783, r := 227424, t := 274042, hrt := by decide, hc1 := Block44544.hc1542783, hpExp := Block44544.hpExp542783, ht := by decide },
  { original := ⟨44718, by norm_num⟩, p := 542783, hp := Block44544.hp542783, r := 495717, t := 536961, hrt := by decide, hc1 := Block44544.hc1542783, hpExp := Block44544.hpExp542783, ht := by decide },
  { original := ⟨44719, by norm_num⟩, p := 542783, hp := Block44544.hp542783, r := 535955, t := 274563, hrt := by decide, hc1 := Block44544.hc1542783, hpExp := Block44544.hpExp542783, ht := by decide },
  { original := ⟨44720, by norm_num⟩, p := 542797, hp := Block44544.hp542797, r := 93494, t := 30371, hrt := by decide, hc1 := Block44544.hc1542797, hpExp := Block44544.hpExp542797, ht := by decide },
  { original := ⟨44721, by norm_num⟩, p := 542821, hp := Block44544.hp542821, r := 281896, t := 527250, hrt := by decide, hc1 := Block44544.hc1542821, hpExp := Block44544.hpExp542821, ht := by decide },
  { original := ⟨44722, by norm_num⟩, p := 542831, hp := Block44544.hp542831, r := 170883, t := 282423, hrt := by decide, hc1 := Block44544.hc1542831, hpExp := Block44544.hpExp542831, ht := by decide },
  { original := ⟨44723, by norm_num⟩, p := 542891, hp := Block44544.hp542891, r := 230308, t := 165539, hrt := by decide, hc1 := Block44544.hc1542891, hpExp := Block44544.hpExp542891, ht := by decide },
  { original := ⟨44724, by norm_num⟩, p := 542891, hp := Block44544.hp542891, r := 235716, t := 207585, hrt := by decide, hc1 := Block44544.hc1542891, hpExp := Block44544.hpExp542891, ht := by decide },
  { original := ⟨44725, by norm_num⟩, p := 542891, hp := Block44544.hp542891, r := 265972, t := 169767, hrt := by decide, hc1 := Block44544.hc1542891, hpExp := Block44544.hpExp542891, ht := by decide },
  { original := ⟨44726, by norm_num⟩, p := 542921, hp := Block44544.hp542921, r := 419355, t := 15456, hrt := by decide, hc1 := Block44544.hc1542921, hpExp := Block44544.hpExp542921, ht := by decide },
  { original := ⟨44727, by norm_num⟩, p := 542933, hp := Block44544.hp542933, r := 35082, t := 79442, hrt := by decide, hc1 := Block44544.hc1542933, hpExp := Block44544.hpExp542933, ht := by decide },
  { original := ⟨44728, by norm_num⟩, p := 542933, hp := Block44544.hp542933, r := 193837, t := 320156, hrt := by decide, hc1 := Block44544.hc1542933, hpExp := Block44544.hpExp542933, ht := by decide },
  { original := ⟨44729, by norm_num⟩, p := 542933, hp := Block44544.hp542933, r := 241645, t := 143335, hrt := by decide, hc1 := Block44544.hc1542933, hpExp := Block44544.hpExp542933, ht := by decide },
  { original := ⟨44730, by norm_num⟩, p := 542939, hp := Block44544.hp542939, r := 339800, t := 493742, hrt := by decide, hc1 := Block44544.hc1542939, hpExp := Block44544.hpExp542939, ht := by decide },
  { original := ⟨44731, by norm_num⟩, p := 542981, hp := Block44544.hp542981, r := 462830, t := 255519, hrt := by decide, hc1 := Block44544.hc1542981, hpExp := Block44544.hpExp542981, ht := by decide },
  { original := ⟨44732, by norm_num⟩, p := 542999, hp := Block44544.hp542999, r := 80421, t := 254345, hrt := by decide, hc1 := Block44544.hc1542999, hpExp := Block44544.hpExp542999, ht := by decide },
  { original := ⟨44733, by norm_num⟩, p := 543017, hp := Block44544.hp543017, r := 421697, t := 212679, hrt := by decide, hc1 := Block44544.hc1543017, hpExp := Block44544.hpExp543017, ht := by decide },
  { original := ⟨44734, by norm_num⟩, p := 543019, hp := Block44544.hp543019, r := 363094, t := 5084, hrt := by decide, hc1 := Block44544.hc1543019, hpExp := Block44544.hpExp543019, ht := by decide },
  { original := ⟨44735, by norm_num⟩, p := 543029, hp := Block44544.hp543029, r := 183475, t := 521302, hrt := by decide, hc1 := Block44544.hc1543029, hpExp := Block44544.hpExp543029, ht := by decide },
  { original := ⟨44736, by norm_num⟩, p := 543061, hp := Block44544.hp543061, r := 132506, t := 91208, hrt := by decide, hc1 := Block44544.hc1543061, hpExp := Block44544.hpExp543061, ht := by decide },
  { original := ⟨44737, by norm_num⟩, p := 543097, hp := Block44544.hp543097, r := 131202, t := 225228, hrt := by decide, hc1 := Block44544.hc1543097, hpExp := Block44544.hpExp543097, ht := by decide },
  { original := ⟨44738, by norm_num⟩, p := 543097, hp := Block44544.hp543097, r := 276077, t := 163558, hrt := by decide, hc1 := Block44544.hc1543097, hpExp := Block44544.hpExp543097, ht := by decide },
  { original := ⟨44739, by norm_num⟩, p := 543097, hp := Block44544.hp543097, r := 315369, t := 154311, hrt := by decide, hc1 := Block44544.hc1543097, hpExp := Block44544.hpExp543097, ht := by decide },
  { original := ⟨44740, by norm_num⟩, p := 543113, hp := Block44544.hp543113, r := 433349, t := 253541, hrt := by decide, hc1 := Block44544.hc1543113, hpExp := Block44544.hpExp543113, ht := by decide },
  { original := ⟨44741, by norm_num⟩, p := 543113, hp := Block44544.hp543113, r := 473576, t := 387372, hrt := by decide, hc1 := Block44544.hc1543113, hpExp := Block44544.hpExp543113, ht := by decide },
  { original := ⟨44742, by norm_num⟩, p := 543113, hp := Block44544.hp543113, r := 479491, t := 445313, hrt := by decide, hc1 := Block44544.hc1543113, hpExp := Block44544.hpExp543113, ht := by decide },
  { original := ⟨44743, by norm_num⟩, p := 543131, hp := Block44544.hp543131, r := 218118, t := 166485, hrt := by decide, hc1 := Block44544.hc1543131, hpExp := Block44544.hpExp543131, ht := by decide },
  { original := ⟨44744, by norm_num⟩, p := 543139, hp := Block44544.hp543139, r := 43415, t := 67137, hrt := by decide, hc1 := Block44544.hc1543139, hpExp := Block44544.hpExp543139, ht := by decide },
  { original := ⟨44745, by norm_num⟩, p := 543139, hp := Block44544.hp543139, r := 178116, t := 443058, hrt := by decide, hc1 := Block44544.hc1543139, hpExp := Block44544.hpExp543139, ht := by decide },
  { original := ⟨44746, by norm_num⟩, p := 543139, hp := Block44544.hp543139, r := 383961, t := 32944, hrt := by decide, hc1 := Block44544.hc1543139, hpExp := Block44544.hpExp543139, ht := by decide },
  { original := ⟨44747, by norm_num⟩, p := 543143, hp := Block44544.hp543143, r := 297828, t := 457358, hrt := by decide, hc1 := Block44544.hc1543143, hpExp := Block44544.hpExp543143, ht := by decide },
  { original := ⟨44748, by norm_num⟩, p := 543149, hp := Block44544.hp543149, r := 351966, t := 138064, hrt := by decide, hc1 := Block44544.hc1543149, hpExp := Block44544.hpExp543149, ht := by decide },
  { original := ⟨44749, by norm_num⟩, p := 543149, hp := Block44544.hp543149, r := 407073, t := 50949, hrt := by decide, hc1 := Block44544.hc1543149, hpExp := Block44544.hpExp543149, ht := by decide },
  { original := ⟨44750, by norm_num⟩, p := 543149, hp := Block44544.hp543149, r := 529994, t := 354136, hrt := by decide, hc1 := Block44544.hc1543149, hpExp := Block44544.hpExp543149, ht := by decide },
  { original := ⟨44751, by norm_num⟩, p := 543157, hp := Block44544.hp543157, r := 307343, t := 73694, hrt := by decide, hc1 := Block44544.hc1543157, hpExp := Block44544.hpExp543157, ht := by decide },
  { original := ⟨44752, by norm_num⟩, p := 543161, hp := Block44544.hp543161, r := 140490, t := 124727, hrt := by decide, hc1 := Block44544.hc1543161, hpExp := Block44544.hpExp543161, ht := by decide },
  { original := ⟨44753, by norm_num⟩, p := 543161, hp := Block44544.hp543161, r := 169127, t := 457929, hrt := by decide, hc1 := Block44544.hc1543161, hpExp := Block44544.hpExp543161, ht := by decide },
  { original := ⟨44754, by norm_num⟩, p := 543161, hp := Block44544.hp543161, r := 290823, t := 503666, hrt := by decide, hc1 := Block44544.hc1543161, hpExp := Block44544.hpExp543161, ht := by decide },
  { original := ⟨44755, by norm_num⟩, p := 543203, hp := Block44544.hp543203, r := 29845, t := 61878, hrt := by decide, hc1 := Block44544.hc1543203, hpExp := Block44544.hpExp543203, ht := by decide },
  { original := ⟨44756, by norm_num⟩, p := 543217, hp := Block44544.hp543217, r := 134102, t := 391731, hrt := by decide, hc1 := Block44544.hc1543217, hpExp := Block44544.hpExp543217, ht := by decide },
  { original := ⟨44757, by norm_num⟩, p := 543223, hp := Block44544.hp543223, r := 191410, t := 185576, hrt := by decide, hc1 := Block44544.hc1543223, hpExp := Block44544.hpExp543223, ht := by decide },
  { original := ⟨44758, by norm_num⟩, p := 543227, hp := Block44544.hp543227, r := 141998, t := 536575, hrt := by decide, hc1 := Block44544.hc1543227, hpExp := Block44544.hpExp543227, ht := by decide },
  { original := ⟨44759, by norm_num⟩, p := 543241, hp := Block44544.hp543241, r := 159375, t := 124190, hrt := by decide, hc1 := Block44544.hc1543241, hpExp := Block44544.hpExp543241, ht := by decide },
  { original := ⟨44760, by norm_num⟩, p := 543253, hp := Block44544.hp543253, r := 390620, t := 116521, hrt := by decide, hc1 := Block44544.hc1543253, hpExp := Block44544.hpExp543253, ht := by decide },
  { original := ⟨44761, by norm_num⟩, p := 543259, hp := Block44544.hp543259, r := 366944, t := 29896, hrt := by decide, hc1 := Block44544.hc1543259, hpExp := Block44544.hpExp543259, ht := by decide },
  { original := ⟨44762, by norm_num⟩, p := 543281, hp := Block44544.hp543281, r := 152647, t := 195183, hrt := by decide, hc1 := Block44544.hc1543281, hpExp := Block44544.hpExp543281, ht := by decide },
  { original := ⟨44763, by norm_num⟩, p := 543289, hp := Block44544.hp543289, r := 530723, t := 525475, hrt := by decide, hc1 := Block44544.hc1543289, hpExp := Block44544.hpExp543289, ht := by decide },
  { original := ⟨44764, by norm_num⟩, p := 543307, hp := Block44544.hp543307, r := 129355, t := 520765, hrt := by decide, hc1 := Block44544.hc1543307, hpExp := Block44544.hpExp543307, ht := by decide },
  { original := ⟨44765, by norm_num⟩, p := 543311, hp := Block44544.hp543311, r := 55986, t := 490329, hrt := by decide, hc1 := Block44544.hc1543311, hpExp := Block44544.hpExp543311, ht := by decide },
  { original := ⟨44766, by norm_num⟩, p := 543311, hp := Block44544.hp543311, r := 80474, t := 158225, hrt := by decide, hc1 := Block44544.hc1543311, hpExp := Block44544.hpExp543311, ht := by decide },
  { original := ⟨44767, by norm_num⟩, p := 543311, hp := Block44544.hp543311, r := 148077, t := 438068, hrt := by decide, hc1 := Block44544.hc1543311, hpExp := Block44544.hpExp543311, ht := by decide },
  { original := ⟨44768, by norm_num⟩, p := 543313, hp := Block44544.hp543313, r := 175607, t := 488598, hrt := by decide, hc1 := Block44544.hc1543313, hpExp := Block44544.hpExp543313, ht := by decide },
  { original := ⟨44769, by norm_num⟩, p := 543341, hp := Block44544.hp543341, r := 354680, t := 536052, hrt := by decide, hc1 := Block44544.hc1543341, hpExp := Block44544.hpExp543341, ht := by decide },
  { original := ⟨44770, by norm_num⟩, p := 543349, hp := Block44544.hp543349, r := 455454, t := 43417, hrt := by decide, hc1 := Block44544.hc1543349, hpExp := Block44544.hpExp543349, ht := by decide },
  { original := ⟨44771, by norm_num⟩, p := 543353, hp := Block44544.hp543353, r := 496019, t := 541731, hrt := by decide, hc1 := Block44544.hc1543353, hpExp := Block44544.hpExp543353, ht := by decide },
  { original := ⟨44772, by norm_num⟩, p := 543379, hp := Block44544.hp543379, r := 269521, t := 155769, hrt := by decide, hc1 := Block44544.hc1543379, hpExp := Block44544.hpExp543379, ht := by decide },
  { original := ⟨44773, by norm_num⟩, p := 543383, hp := Block44544.hp543383, r := 282227, t := 215201, hrt := by decide, hc1 := Block44544.hc1543383, hpExp := Block44544.hpExp543383, ht := by decide },
  { original := ⟨44774, by norm_num⟩, p := 543407, hp := Block44544.hp543407, r := 481465, t := 165372, hrt := by decide, hc1 := Block44544.hc1543407, hpExp := Block44544.hpExp543407, ht := by decide },
  { original := ⟨44775, by norm_num⟩, p := 543427, hp := Block44544.hp543427, r := 232072, t := 193565, hrt := by decide, hc1 := Block44544.hc1543427, hpExp := Block44544.hpExp543427, ht := by decide },
  { original := ⟨44776, by norm_num⟩, p := 543463, hp := Block44544.hp543463, r := 133517, t := 337990, hrt := by decide, hc1 := Block44544.hc1543463, hpExp := Block44544.hpExp543463, ht := by decide },
  { original := ⟨44777, by norm_num⟩, p := 543463, hp := Block44544.hp543463, r := 161334, t := 143532, hrt := by decide, hc1 := Block44544.hc1543463, hpExp := Block44544.hpExp543463, ht := by decide },
  { original := ⟨44778, by norm_num⟩, p := 543463, hp := Block44544.hp543463, r := 306553, t := 61941, hrt := by decide, hc1 := Block44544.hc1543463, hpExp := Block44544.hpExp543463, ht := by decide },
  { original := ⟨44779, by norm_num⟩, p := 543497, hp := Block44544.hp543497, r := 84185, t := 500709, hrt := by decide, hc1 := Block44544.hc1543497, hpExp := Block44544.hpExp543497, ht := by decide },
  { original := ⟨44780, by norm_num⟩, p := 543503, hp := Block44544.hp543503, r := 77379, t := 33053, hrt := by decide, hc1 := Block44544.hc1543503, hpExp := Block44544.hpExp543503, ht := by decide },
  { original := ⟨44781, by norm_num⟩, p := 543503, hp := Block44544.hp543503, r := 81078, t := 228135, hrt := by decide, hc1 := Block44544.hc1543503, hpExp := Block44544.hpExp543503, ht := by decide },
  { original := ⟨44782, by norm_num⟩, p := 543503, hp := Block44544.hp543503, r := 459149, t := 282315, hrt := by decide, hc1 := Block44544.hc1543503, hpExp := Block44544.hpExp543503, ht := by decide },
  { original := ⟨44783, by norm_num⟩, p := 543509, hp := Block44544.hp543509, r := 288888, t := 371518, hrt := by decide, hc1 := Block44544.hc1543509, hpExp := Block44544.hpExp543509, ht := by decide },
  { original := ⟨44784, by norm_num⟩, p := 543539, hp := Block44544.hp543539, r := 148604, t := 62235, hrt := by decide, hc1 := Block44544.hc1543539, hpExp := Block44544.hpExp543539, ht := by decide },
  { original := ⟨44785, by norm_num⟩, p := 543539, hp := Block44544.hp543539, r := 360933, t := 223130, hrt := by decide, hc1 := Block44544.hc1543539, hpExp := Block44544.hpExp543539, ht := by decide },
  { original := ⟨44786, by norm_num⟩, p := 543539, hp := Block44544.hp543539, r := 469393, t := 258174, hrt := by decide, hc1 := Block44544.hc1543539, hpExp := Block44544.hpExp543539, ht := by decide },
  { original := ⟨44787, by norm_num⟩, p := 543551, hp := Block44544.hp543551, r := 26772, t := 168945, hrt := by decide, hc1 := Block44544.hc1543551, hpExp := Block44544.hpExp543551, ht := by decide },
  { original := ⟨44788, by norm_num⟩, p := 543553, hp := Block44544.hp543553, r := 409131, t := 214192, hrt := by decide, hc1 := Block44544.hc1543553, hpExp := Block44544.hpExp543553, ht := by decide },
  { original := ⟨44789, by norm_num⟩, p := 543593, hp := Block44544.hp543593, r := 7967, t := 402327, hrt := by decide, hc1 := Block44544.hc1543593, hpExp := Block44544.hpExp543593, ht := by decide },
  { original := ⟨44790, by norm_num⟩, p := 543611, hp := Block44544.hp543611, r := 78278, t := 469425, hrt := by decide, hc1 := Block44544.hc1543611, hpExp := Block44544.hpExp543611, ht := by decide },
  { original := ⟨44791, by norm_num⟩, p := 543611, hp := Block44544.hp543611, r := 147288, t := 314059, hrt := by decide, hc1 := Block44544.hc1543611, hpExp := Block44544.hpExp543611, ht := by decide },
  { original := ⟨44792, by norm_num⟩, p := 543611, hp := Block44544.hp543611, r := 245727, t := 303738, hrt := by decide, hc1 := Block44544.hc1543611, hpExp := Block44544.hpExp543611, ht := by decide },
  { original := ⟨44793, by norm_num⟩, p := 543637, hp := Block44544.hp543637, r := 277483, t := 10652, hrt := by decide, hc1 := Block44544.hc1543637, hpExp := Block44544.hpExp543637, ht := by decide },
  { original := ⟨44794, by norm_num⟩, p := 543659, hp := Block44544.hp543659, r := 413370, t := 429015, hrt := by decide, hc1 := Block44544.hc1543659, hpExp := Block44544.hpExp543659, ht := by decide },
  { original := ⟨44795, by norm_num⟩, p := 543689, hp := Block44544.hp543689, r := 182734, t := 530830, hrt := by decide, hc1 := Block44544.hc1543689, hpExp := Block44544.hpExp543689, ht := by decide },
  { original := ⟨44796, by norm_num⟩, p := 543689, hp := Block44544.hp543689, r := 394939, t := 237984, hrt := by decide, hc1 := Block44544.hc1543689, hpExp := Block44544.hpExp543689, ht := by decide },
  { original := ⟨44797, by norm_num⟩, p := 543689, hp := Block44544.hp543689, r := 412987, t := 318564, hrt := by decide, hc1 := Block44544.hc1543689, hpExp := Block44544.hpExp543689, ht := by decide },
  { original := ⟨44798, by norm_num⟩, p := 543703, hp := Block44544.hp543703, r := 16316, t := 301588, hrt := by decide, hc1 := Block44544.hc1543703, hpExp := Block44544.hpExp543703, ht := by decide },
  { original := ⟨44799, by norm_num⟩, p := 543703, hp := Block44544.hp543703, r := 133525, t := 65245, hrt := by decide, hc1 := Block44544.hc1543703, hpExp := Block44544.hpExp543703, ht := by decide },
  { original := ⟨44800, by norm_num⟩, p := 543703, hp := Block44544.hp543703, r := 480395, t := 176870, hrt := by decide, hc1 := Block44544.hc1543703, hpExp := Block44544.hpExp543703, ht := by decide },
  { original := ⟨44801, by norm_num⟩, p := 543707, hp := Block44544.hp543707, r := 448865, t := 102248, hrt := by decide, hc1 := Block44544.hc1543707, hpExp := Block44544.hpExp543707, ht := by decide },
  { original := ⟨44802, by norm_num⟩, p := 543713, hp := Block44544.hp543713, r := 502152, t := 468227, hrt := by decide, hc1 := Block44544.hc1543713, hpExp := Block44544.hpExp543713, ht := by decide },
  { original := ⟨44803, by norm_num⟩, p := 543769, hp := Block44544.hp543769, r := 197914, t := 337301, hrt := by decide, hc1 := Block44544.hc1543769, hpExp := Block44544.hpExp543769, ht := by decide },
  { original := ⟨44804, by norm_num⟩, p := 543773, hp := Block44544.hp543773, r := 318729, t := 37291, hrt := by decide, hc1 := Block44544.hc1543773, hpExp := Block44544.hpExp543773, ht := by decide },
  { original := ⟨44805, by norm_num⟩, p := 543791, hp := Block44544.hp543791, r := 355398, t := 491410, hrt := by decide, hc1 := Block44544.hc1543791, hpExp := Block44544.hpExp543791, ht := by decide },
  { original := ⟨44806, by norm_num⟩, p := 543793, hp := Block44544.hp543793, r := 494199, t := 157680, hrt := by decide, hc1 := Block44544.hc1543793, hpExp := Block44544.hpExp543793, ht := by decide },
  { original := ⟨44807, by norm_num⟩, p := 543811, hp := Block44544.hp543811, r := 127787, t := 16610, hrt := by decide, hc1 := Block44544.hc1543811, hpExp := Block44544.hpExp543811, ht := by decide },
  { original := ⟨44808, by norm_num⟩, p := 543827, hp := Block44544.hp543827, r := 403295, t := 244449, hrt := by decide, hc1 := Block44544.hc1543827, hpExp := Block44544.hpExp543827, ht := by decide },
  { original := ⟨44809, by norm_num⟩, p := 543841, hp := Block44544.hp543841, r := 395263, t := 497670, hrt := by decide, hc1 := Block44544.hc1543841, hpExp := Block44544.hpExp543841, ht := by decide },
  { original := ⟨44810, by norm_num⟩, p := 543841, hp := Block44544.hp543841, r := 438800, t := 286364, hrt := by decide, hc1 := Block44544.hc1543841, hpExp := Block44544.hpExp543841, ht := by decide },
  { original := ⟨44811, by norm_num⟩, p := 543841, hp := Block44544.hp543841, r := 444427, t := 303648, hrt := by decide, hc1 := Block44544.hc1543841, hpExp := Block44544.hpExp543841, ht := by decide },
  { original := ⟨44812, by norm_num⟩, p := 543853, hp := Block44544.hp543853, r := 43325, t := 5582, hrt := by decide, hc1 := Block44544.hc1543853, hpExp := Block44544.hpExp543853, ht := by decide },
  { original := ⟨44813, by norm_num⟩, p := 543859, hp := Block44544.hp543859, r := 284580, t := 440081, hrt := by decide, hc1 := Block44544.hc1543859, hpExp := Block44544.hpExp543859, ht := by decide },
  { original := ⟨44814, by norm_num⟩, p := 543871, hp := Block44544.hp543871, r := 429158, t := 39698, hrt := by decide, hc1 := Block44544.hc1543871, hpExp := Block44544.hpExp543871, ht := by decide },
  { original := ⟨44815, by norm_num⟩, p := 543877, hp := Block44544.hp543877, r := 189914, t := 442287, hrt := by decide, hc1 := Block44544.hc1543877, hpExp := Block44544.hpExp543877, ht := by decide },
  { original := ⟨44816, by norm_num⟩, p := 543887, hp := Block44544.hp543887, r := 119101, t := 57196, hrt := by decide, hc1 := Block44544.hc1543887, hpExp := Block44544.hpExp543887, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime44544 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert44544 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert44544_original : CertSeq 44544 cert44544 := by intro i; fin_cases i <;> rfl

theorem cert44544_rawRoot (i : Fin 256) : rawEval (cert44544 i).p (cert44544 i).r = 0 := by
  exact cert_rawRoot (cert44544 i)

@[simp] theorem prime44544_absNorm (i : Fin 256) :
    (prime44544 i).asIdeal.absNorm = (cert44544 i).p := by
  simp [prime44544]

@[simp] theorem prime44544_inertiaDeg (i : Fin 256) :
    (prime44544 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime44544]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert44544_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert44544_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44544_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44544_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
