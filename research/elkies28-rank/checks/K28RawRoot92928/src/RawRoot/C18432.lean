import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block18432
theorem hp205463 : Nat.Prime 205463 := by norm_num
theorem hc1205463 : (K28Cubic.c1 : ZMod 205463) ≠ 0 := by decide
theorem hpExp205463 : ¬ 205463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205487 : Nat.Prime 205487 := by norm_num
theorem hc1205487 : (K28Cubic.c1 : ZMod 205487) ≠ 0 := by decide
theorem hpExp205487 : ¬ 205487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205493 : Nat.Prime 205493 := by norm_num
theorem hc1205493 : (K28Cubic.c1 : ZMod 205493) ≠ 0 := by decide
theorem hpExp205493 : ¬ 205493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205507 : Nat.Prime 205507 := by norm_num
theorem hc1205507 : (K28Cubic.c1 : ZMod 205507) ≠ 0 := by decide
theorem hpExp205507 : ¬ 205507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205519 : Nat.Prime 205519 := by norm_num
theorem hc1205519 : (K28Cubic.c1 : ZMod 205519) ≠ 0 := by decide
theorem hpExp205519 : ¬ 205519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205537 : Nat.Prime 205537 := by norm_num
theorem hc1205537 : (K28Cubic.c1 : ZMod 205537) ≠ 0 := by decide
theorem hpExp205537 : ¬ 205537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205549 : Nat.Prime 205549 := by norm_num
theorem hc1205549 : (K28Cubic.c1 : ZMod 205549) ≠ 0 := by decide
theorem hpExp205549 : ¬ 205549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205553 : Nat.Prime 205553 := by norm_num
theorem hc1205553 : (K28Cubic.c1 : ZMod 205553) ≠ 0 := by decide
theorem hpExp205553 : ¬ 205553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205559 : Nat.Prime 205559 := by norm_num
theorem hc1205559 : (K28Cubic.c1 : ZMod 205559) ≠ 0 := by decide
theorem hpExp205559 : ¬ 205559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205589 : Nat.Prime 205589 := by norm_num
theorem hc1205589 : (K28Cubic.c1 : ZMod 205589) ≠ 0 := by decide
theorem hpExp205589 : ¬ 205589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205607 : Nat.Prime 205607 := by norm_num
theorem hc1205607 : (K28Cubic.c1 : ZMod 205607) ≠ 0 := by decide
theorem hpExp205607 : ¬ 205607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205619 : Nat.Prime 205619 := by norm_num
theorem hc1205619 : (K28Cubic.c1 : ZMod 205619) ≠ 0 := by decide
theorem hpExp205619 : ¬ 205619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205627 : Nat.Prime 205627 := by norm_num
theorem hc1205627 : (K28Cubic.c1 : ZMod 205627) ≠ 0 := by decide
theorem hpExp205627 : ¬ 205627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205633 : Nat.Prime 205633 := by norm_num
theorem hc1205633 : (K28Cubic.c1 : ZMod 205633) ≠ 0 := by decide
theorem hpExp205633 : ¬ 205633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205651 : Nat.Prime 205651 := by norm_num
theorem hc1205651 : (K28Cubic.c1 : ZMod 205651) ≠ 0 := by decide
theorem hpExp205651 : ¬ 205651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205657 : Nat.Prime 205657 := by norm_num
theorem hc1205657 : (K28Cubic.c1 : ZMod 205657) ≠ 0 := by decide
theorem hpExp205657 : ¬ 205657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205703 : Nat.Prime 205703 := by norm_num
theorem hc1205703 : (K28Cubic.c1 : ZMod 205703) ≠ 0 := by decide
theorem hpExp205703 : ¬ 205703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205721 : Nat.Prime 205721 := by norm_num
theorem hc1205721 : (K28Cubic.c1 : ZMod 205721) ≠ 0 := by decide
theorem hpExp205721 : ¬ 205721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205763 : Nat.Prime 205763 := by norm_num
theorem hc1205763 : (K28Cubic.c1 : ZMod 205763) ≠ 0 := by decide
theorem hpExp205763 : ¬ 205763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205817 : Nat.Prime 205817 := by norm_num
theorem hc1205817 : (K28Cubic.c1 : ZMod 205817) ≠ 0 := by decide
theorem hpExp205817 : ¬ 205817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205823 : Nat.Prime 205823 := by norm_num
theorem hc1205823 : (K28Cubic.c1 : ZMod 205823) ≠ 0 := by decide
theorem hpExp205823 : ¬ 205823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205837 : Nat.Prime 205837 := by norm_num
theorem hc1205837 : (K28Cubic.c1 : ZMod 205837) ≠ 0 := by decide
theorem hpExp205837 : ¬ 205837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205847 : Nat.Prime 205847 := by norm_num
theorem hc1205847 : (K28Cubic.c1 : ZMod 205847) ≠ 0 := by decide
theorem hpExp205847 : ¬ 205847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205883 : Nat.Prime 205883 := by norm_num
theorem hc1205883 : (K28Cubic.c1 : ZMod 205883) ≠ 0 := by decide
theorem hpExp205883 : ¬ 205883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205937 : Nat.Prime 205937 := by norm_num
theorem hc1205937 : (K28Cubic.c1 : ZMod 205937) ≠ 0 := by decide
theorem hpExp205937 : ¬ 205937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205949 : Nat.Prime 205949 := by norm_num
theorem hc1205949 : (K28Cubic.c1 : ZMod 205949) ≠ 0 := by decide
theorem hpExp205949 : ¬ 205949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205957 : Nat.Prime 205957 := by norm_num
theorem hc1205957 : (K28Cubic.c1 : ZMod 205957) ≠ 0 := by decide
theorem hpExp205957 : ¬ 205957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205981 : Nat.Prime 205981 := by norm_num
theorem hc1205981 : (K28Cubic.c1 : ZMod 205981) ≠ 0 := by decide
theorem hpExp205981 : ¬ 205981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205991 : Nat.Prime 205991 := by norm_num
theorem hc1205991 : (K28Cubic.c1 : ZMod 205991) ≠ 0 := by decide
theorem hpExp205991 : ¬ 205991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp205993 : Nat.Prime 205993 := by norm_num
theorem hc1205993 : (K28Cubic.c1 : ZMod 205993) ≠ 0 := by decide
theorem hpExp205993 : ¬ 205993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 205993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206009 : Nat.Prime 206009 := by norm_num
theorem hc1206009 : (K28Cubic.c1 : ZMod 206009) ≠ 0 := by decide
theorem hpExp206009 : ¬ 206009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206033 : Nat.Prime 206033 := by norm_num
theorem hc1206033 : (K28Cubic.c1 : ZMod 206033) ≠ 0 := by decide
theorem hpExp206033 : ¬ 206033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206039 : Nat.Prime 206039 := by norm_num
theorem hc1206039 : (K28Cubic.c1 : ZMod 206039) ≠ 0 := by decide
theorem hpExp206039 : ¬ 206039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206077 : Nat.Prime 206077 := by norm_num
theorem hc1206077 : (K28Cubic.c1 : ZMod 206077) ≠ 0 := by decide
theorem hpExp206077 : ¬ 206077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206081 : Nat.Prime 206081 := by norm_num
theorem hc1206081 : (K28Cubic.c1 : ZMod 206081) ≠ 0 := by decide
theorem hpExp206081 : ¬ 206081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206123 : Nat.Prime 206123 := by norm_num
theorem hc1206123 : (K28Cubic.c1 : ZMod 206123) ≠ 0 := by decide
theorem hpExp206123 : ¬ 206123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206191 : Nat.Prime 206191 := by norm_num
theorem hc1206191 : (K28Cubic.c1 : ZMod 206191) ≠ 0 := by decide
theorem hpExp206191 : ¬ 206191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206203 : Nat.Prime 206203 := by norm_num
theorem hc1206203 : (K28Cubic.c1 : ZMod 206203) ≠ 0 := by decide
theorem hpExp206203 : ¬ 206203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206209 : Nat.Prime 206209 := by norm_num
theorem hc1206209 : (K28Cubic.c1 : ZMod 206209) ≠ 0 := by decide
theorem hpExp206209 : ¬ 206209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206237 : Nat.Prime 206237 := by norm_num
theorem hc1206237 : (K28Cubic.c1 : ZMod 206237) ≠ 0 := by decide
theorem hpExp206237 : ¬ 206237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206251 : Nat.Prime 206251 := by norm_num
theorem hc1206251 : (K28Cubic.c1 : ZMod 206251) ≠ 0 := by decide
theorem hpExp206251 : ¬ 206251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206263 : Nat.Prime 206263 := by norm_num
theorem hc1206263 : (K28Cubic.c1 : ZMod 206263) ≠ 0 := by decide
theorem hpExp206263 : ¬ 206263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206273 : Nat.Prime 206273 := by norm_num
theorem hc1206273 : (K28Cubic.c1 : ZMod 206273) ≠ 0 := by decide
theorem hpExp206273 : ¬ 206273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206281 : Nat.Prime 206281 := by norm_num
theorem hc1206281 : (K28Cubic.c1 : ZMod 206281) ≠ 0 := by decide
theorem hpExp206281 : ¬ 206281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206291 : Nat.Prime 206291 := by norm_num
theorem hc1206291 : (K28Cubic.c1 : ZMod 206291) ≠ 0 := by decide
theorem hpExp206291 : ¬ 206291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206299 : Nat.Prime 206299 := by norm_num
theorem hc1206299 : (K28Cubic.c1 : ZMod 206299) ≠ 0 := by decide
theorem hpExp206299 : ¬ 206299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206303 : Nat.Prime 206303 := by norm_num
theorem hc1206303 : (K28Cubic.c1 : ZMod 206303) ≠ 0 := by decide
theorem hpExp206303 : ¬ 206303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206341 : Nat.Prime 206341 := by norm_num
theorem hc1206341 : (K28Cubic.c1 : ZMod 206341) ≠ 0 := by decide
theorem hpExp206341 : ¬ 206341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206351 : Nat.Prime 206351 := by norm_num
theorem hc1206351 : (K28Cubic.c1 : ZMod 206351) ≠ 0 := by decide
theorem hpExp206351 : ¬ 206351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206369 : Nat.Prime 206369 := by norm_num
theorem hc1206369 : (K28Cubic.c1 : ZMod 206369) ≠ 0 := by decide
theorem hpExp206369 : ¬ 206369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206383 : Nat.Prime 206383 := by norm_num
theorem hc1206383 : (K28Cubic.c1 : ZMod 206383) ≠ 0 := by decide
theorem hpExp206383 : ¬ 206383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206399 : Nat.Prime 206399 := by norm_num
theorem hc1206399 : (K28Cubic.c1 : ZMod 206399) ≠ 0 := by decide
theorem hpExp206399 : ¬ 206399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206413 : Nat.Prime 206413 := by norm_num
theorem hc1206413 : (K28Cubic.c1 : ZMod 206413) ≠ 0 := by decide
theorem hpExp206413 : ¬ 206413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206419 : Nat.Prime 206419 := by norm_num
theorem hc1206419 : (K28Cubic.c1 : ZMod 206419) ≠ 0 := by decide
theorem hpExp206419 : ¬ 206419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206477 : Nat.Prime 206477 := by norm_num
theorem hc1206477 : (K28Cubic.c1 : ZMod 206477) ≠ 0 := by decide
theorem hpExp206477 : ¬ 206477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206501 : Nat.Prime 206501 := by norm_num
theorem hc1206501 : (K28Cubic.c1 : ZMod 206501) ≠ 0 := by decide
theorem hpExp206501 : ¬ 206501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206519 : Nat.Prime 206519 := by norm_num
theorem hc1206519 : (K28Cubic.c1 : ZMod 206519) ≠ 0 := by decide
theorem hpExp206519 : ¬ 206519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206543 : Nat.Prime 206543 := by norm_num
theorem hc1206543 : (K28Cubic.c1 : ZMod 206543) ≠ 0 := by decide
theorem hpExp206543 : ¬ 206543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206593 : Nat.Prime 206593 := by norm_num
theorem hc1206593 : (K28Cubic.c1 : ZMod 206593) ≠ 0 := by decide
theorem hpExp206593 : ¬ 206593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206597 : Nat.Prime 206597 := by norm_num
theorem hc1206597 : (K28Cubic.c1 : ZMod 206597) ≠ 0 := by decide
theorem hpExp206597 : ¬ 206597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206603 : Nat.Prime 206603 := by norm_num
theorem hc1206603 : (K28Cubic.c1 : ZMod 206603) ≠ 0 := by decide
theorem hpExp206603 : ¬ 206603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206627 : Nat.Prime 206627 := by norm_num
theorem hc1206627 : (K28Cubic.c1 : ZMod 206627) ≠ 0 := by decide
theorem hpExp206627 : ¬ 206627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206639 : Nat.Prime 206639 := by norm_num
theorem hc1206639 : (K28Cubic.c1 : ZMod 206639) ≠ 0 := by decide
theorem hpExp206639 : ¬ 206639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206641 : Nat.Prime 206641 := by norm_num
theorem hc1206641 : (K28Cubic.c1 : ZMod 206641) ≠ 0 := by decide
theorem hpExp206641 : ¬ 206641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206651 : Nat.Prime 206651 := by norm_num
theorem hc1206651 : (K28Cubic.c1 : ZMod 206651) ≠ 0 := by decide
theorem hpExp206651 : ¬ 206651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206699 : Nat.Prime 206699 := by norm_num
theorem hc1206699 : (K28Cubic.c1 : ZMod 206699) ≠ 0 := by decide
theorem hpExp206699 : ¬ 206699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206749 : Nat.Prime 206749 := by norm_num
theorem hc1206749 : (K28Cubic.c1 : ZMod 206749) ≠ 0 := by decide
theorem hpExp206749 : ¬ 206749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206779 : Nat.Prime 206779 := by norm_num
theorem hc1206779 : (K28Cubic.c1 : ZMod 206779) ≠ 0 := by decide
theorem hpExp206779 : ¬ 206779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206783 : Nat.Prime 206783 := by norm_num
theorem hc1206783 : (K28Cubic.c1 : ZMod 206783) ≠ 0 := by decide
theorem hpExp206783 : ¬ 206783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206807 : Nat.Prime 206807 := by norm_num
theorem hc1206807 : (K28Cubic.c1 : ZMod 206807) ≠ 0 := by decide
theorem hpExp206807 : ¬ 206807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206813 : Nat.Prime 206813 := by norm_num
theorem hc1206813 : (K28Cubic.c1 : ZMod 206813) ≠ 0 := by decide
theorem hpExp206813 : ¬ 206813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206821 : Nat.Prime 206821 := by norm_num
theorem hc1206821 : (K28Cubic.c1 : ZMod 206821) ≠ 0 := by decide
theorem hpExp206821 : ¬ 206821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206827 : Nat.Prime 206827 := by norm_num
theorem hc1206827 : (K28Cubic.c1 : ZMod 206827) ≠ 0 := by decide
theorem hpExp206827 : ¬ 206827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206897 : Nat.Prime 206897 := by norm_num
theorem hc1206897 : (K28Cubic.c1 : ZMod 206897) ≠ 0 := by decide
theorem hpExp206897 : ¬ 206897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206909 : Nat.Prime 206909 := by norm_num
theorem hc1206909 : (K28Cubic.c1 : ZMod 206909) ≠ 0 := by decide
theorem hpExp206909 : ¬ 206909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206917 : Nat.Prime 206917 := by norm_num
theorem hc1206917 : (K28Cubic.c1 : ZMod 206917) ≠ 0 := by decide
theorem hpExp206917 : ¬ 206917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206923 : Nat.Prime 206923 := by norm_num
theorem hc1206923 : (K28Cubic.c1 : ZMod 206923) ≠ 0 := by decide
theorem hpExp206923 : ¬ 206923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206933 : Nat.Prime 206933 := by norm_num
theorem hc1206933 : (K28Cubic.c1 : ZMod 206933) ≠ 0 := by decide
theorem hpExp206933 : ¬ 206933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp206953 : Nat.Prime 206953 := by norm_num
theorem hc1206953 : (K28Cubic.c1 : ZMod 206953) ≠ 0 := by decide
theorem hpExp206953 : ¬ 206953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 206953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207013 : Nat.Prime 207013 := by norm_num
theorem hc1207013 : (K28Cubic.c1 : ZMod 207013) ≠ 0 := by decide
theorem hpExp207013 : ¬ 207013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207041 : Nat.Prime 207041 := by norm_num
theorem hc1207041 : (K28Cubic.c1 : ZMod 207041) ≠ 0 := by decide
theorem hpExp207041 : ¬ 207041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207073 : Nat.Prime 207073 := by norm_num
theorem hc1207073 : (K28Cubic.c1 : ZMod 207073) ≠ 0 := by decide
theorem hpExp207073 : ¬ 207073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207079 : Nat.Prime 207079 := by norm_num
theorem hc1207079 : (K28Cubic.c1 : ZMod 207079) ≠ 0 := by decide
theorem hpExp207079 : ¬ 207079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207121 : Nat.Prime 207121 := by norm_num
theorem hc1207121 : (K28Cubic.c1 : ZMod 207121) ≠ 0 := by decide
theorem hpExp207121 : ¬ 207121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207127 : Nat.Prime 207127 := by norm_num
theorem hc1207127 : (K28Cubic.c1 : ZMod 207127) ≠ 0 := by decide
theorem hpExp207127 : ¬ 207127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207139 : Nat.Prime 207139 := by norm_num
theorem hc1207139 : (K28Cubic.c1 : ZMod 207139) ≠ 0 := by decide
theorem hpExp207139 : ¬ 207139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207187 : Nat.Prime 207187 := by norm_num
theorem hc1207187 : (K28Cubic.c1 : ZMod 207187) ≠ 0 := by decide
theorem hpExp207187 : ¬ 207187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207191 : Nat.Prime 207191 := by norm_num
theorem hc1207191 : (K28Cubic.c1 : ZMod 207191) ≠ 0 := by decide
theorem hpExp207191 : ¬ 207191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207197 : Nat.Prime 207197 := by norm_num
theorem hc1207197 : (K28Cubic.c1 : ZMod 207197) ≠ 0 := by decide
theorem hpExp207197 : ¬ 207197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207239 : Nat.Prime 207239 := by norm_num
theorem hc1207239 : (K28Cubic.c1 : ZMod 207239) ≠ 0 := by decide
theorem hpExp207239 : ¬ 207239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207269 : Nat.Prime 207269 := by norm_num
theorem hc1207269 : (K28Cubic.c1 : ZMod 207269) ≠ 0 := by decide
theorem hpExp207269 : ¬ 207269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207287 : Nat.Prime 207287 := by norm_num
theorem hc1207287 : (K28Cubic.c1 : ZMod 207287) ≠ 0 := by decide
theorem hpExp207287 : ¬ 207287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207293 : Nat.Prime 207293 := by norm_num
theorem hc1207293 : (K28Cubic.c1 : ZMod 207293) ≠ 0 := by decide
theorem hpExp207293 : ¬ 207293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207301 : Nat.Prime 207301 := by norm_num
theorem hc1207301 : (K28Cubic.c1 : ZMod 207301) ≠ 0 := by decide
theorem hpExp207301 : ¬ 207301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207307 : Nat.Prime 207307 := by norm_num
theorem hc1207307 : (K28Cubic.c1 : ZMod 207307) ≠ 0 := by decide
theorem hpExp207307 : ¬ 207307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207329 : Nat.Prime 207329 := by norm_num
theorem hc1207329 : (K28Cubic.c1 : ZMod 207329) ≠ 0 := by decide
theorem hpExp207329 : ¬ 207329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207341 : Nat.Prime 207341 := by norm_num
theorem hc1207341 : (K28Cubic.c1 : ZMod 207341) ≠ 0 := by decide
theorem hpExp207341 : ¬ 207341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207343 : Nat.Prime 207343 := by norm_num
theorem hc1207343 : (K28Cubic.c1 : ZMod 207343) ≠ 0 := by decide
theorem hpExp207343 : ¬ 207343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207371 : Nat.Prime 207371 := by norm_num
theorem hc1207371 : (K28Cubic.c1 : ZMod 207371) ≠ 0 := by decide
theorem hpExp207371 : ¬ 207371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207377 : Nat.Prime 207377 := by norm_num
theorem hc1207377 : (K28Cubic.c1 : ZMod 207377) ≠ 0 := by decide
theorem hpExp207377 : ¬ 207377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207401 : Nat.Prime 207401 := by norm_num
theorem hc1207401 : (K28Cubic.c1 : ZMod 207401) ≠ 0 := by decide
theorem hpExp207401 : ¬ 207401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207433 : Nat.Prime 207433 := by norm_num
theorem hc1207433 : (K28Cubic.c1 : ZMod 207433) ≠ 0 := by decide
theorem hpExp207433 : ¬ 207433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207443 : Nat.Prime 207443 := by norm_num
theorem hc1207443 : (K28Cubic.c1 : ZMod 207443) ≠ 0 := by decide
theorem hpExp207443 : ¬ 207443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207457 : Nat.Prime 207457 := by norm_num
theorem hc1207457 : (K28Cubic.c1 : ZMod 207457) ≠ 0 := by decide
theorem hpExp207457 : ¬ 207457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207463 : Nat.Prime 207463 := by norm_num
theorem hc1207463 : (K28Cubic.c1 : ZMod 207463) ≠ 0 := by decide
theorem hpExp207463 : ¬ 207463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207479 : Nat.Prime 207479 := by norm_num
theorem hc1207479 : (K28Cubic.c1 : ZMod 207479) ≠ 0 := by decide
theorem hpExp207479 : ¬ 207479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207481 : Nat.Prime 207481 := by norm_num
theorem hc1207481 : (K28Cubic.c1 : ZMod 207481) ≠ 0 := by decide
theorem hpExp207481 : ¬ 207481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207491 : Nat.Prime 207491 := by norm_num
theorem hc1207491 : (K28Cubic.c1 : ZMod 207491) ≠ 0 := by decide
theorem hpExp207491 : ¬ 207491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207497 : Nat.Prime 207497 := by norm_num
theorem hc1207497 : (K28Cubic.c1 : ZMod 207497) ≠ 0 := by decide
theorem hpExp207497 : ¬ 207497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207509 : Nat.Prime 207509 := by norm_num
theorem hc1207509 : (K28Cubic.c1 : ZMod 207509) ≠ 0 := by decide
theorem hpExp207509 : ¬ 207509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207521 : Nat.Prime 207521 := by norm_num
theorem hc1207521 : (K28Cubic.c1 : ZMod 207521) ≠ 0 := by decide
theorem hpExp207521 : ¬ 207521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207523 : Nat.Prime 207523 := by norm_num
theorem hc1207523 : (K28Cubic.c1 : ZMod 207523) ≠ 0 := by decide
theorem hpExp207523 : ¬ 207523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207547 : Nat.Prime 207547 := by norm_num
theorem hc1207547 : (K28Cubic.c1 : ZMod 207547) ≠ 0 := by decide
theorem hpExp207547 : ¬ 207547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207551 : Nat.Prime 207551 := by norm_num
theorem hc1207551 : (K28Cubic.c1 : ZMod 207551) ≠ 0 := by decide
theorem hpExp207551 : ¬ 207551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207563 : Nat.Prime 207563 := by norm_num
theorem hc1207563 : (K28Cubic.c1 : ZMod 207563) ≠ 0 := by decide
theorem hpExp207563 : ¬ 207563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207589 : Nat.Prime 207589 := by norm_num
theorem hc1207589 : (K28Cubic.c1 : ZMod 207589) ≠ 0 := by decide
theorem hpExp207589 : ¬ 207589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207619 : Nat.Prime 207619 := by norm_num
theorem hc1207619 : (K28Cubic.c1 : ZMod 207619) ≠ 0 := by decide
theorem hpExp207619 : ¬ 207619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207629 : Nat.Prime 207629 := by norm_num
theorem hc1207629 : (K28Cubic.c1 : ZMod 207629) ≠ 0 := by decide
theorem hpExp207629 : ¬ 207629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207643 : Nat.Prime 207643 := by norm_num
theorem hc1207643 : (K28Cubic.c1 : ZMod 207643) ≠ 0 := by decide
theorem hpExp207643 : ¬ 207643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207653 : Nat.Prime 207653 := by norm_num
theorem hc1207653 : (K28Cubic.c1 : ZMod 207653) ≠ 0 := by decide
theorem hpExp207653 : ¬ 207653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207673 : Nat.Prime 207673 := by norm_num
theorem hc1207673 : (K28Cubic.c1 : ZMod 207673) ≠ 0 := by decide
theorem hpExp207673 : ¬ 207673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207679 : Nat.Prime 207679 := by norm_num
theorem hc1207679 : (K28Cubic.c1 : ZMod 207679) ≠ 0 := by decide
theorem hpExp207679 : ¬ 207679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207709 : Nat.Prime 207709 := by norm_num
theorem hc1207709 : (K28Cubic.c1 : ZMod 207709) ≠ 0 := by decide
theorem hpExp207709 : ¬ 207709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207769 : Nat.Prime 207769 := by norm_num
theorem hc1207769 : (K28Cubic.c1 : ZMod 207769) ≠ 0 := by decide
theorem hpExp207769 : ¬ 207769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207797 : Nat.Prime 207797 := by norm_num
theorem hc1207797 : (K28Cubic.c1 : ZMod 207797) ≠ 0 := by decide
theorem hpExp207797 : ¬ 207797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207811 : Nat.Prime 207811 := by norm_num
theorem hc1207811 : (K28Cubic.c1 : ZMod 207811) ≠ 0 := by decide
theorem hpExp207811 : ¬ 207811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207821 : Nat.Prime 207821 := by norm_num
theorem hc1207821 : (K28Cubic.c1 : ZMod 207821) ≠ 0 := by decide
theorem hpExp207821 : ¬ 207821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207877 : Nat.Prime 207877 := by norm_num
theorem hc1207877 : (K28Cubic.c1 : ZMod 207877) ≠ 0 := by decide
theorem hpExp207877 : ¬ 207877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207931 : Nat.Prime 207931 := by norm_num
theorem hc1207931 : (K28Cubic.c1 : ZMod 207931) ≠ 0 := by decide
theorem hpExp207931 : ¬ 207931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207941 : Nat.Prime 207941 := by norm_num
theorem hc1207941 : (K28Cubic.c1 : ZMod 207941) ≠ 0 := by decide
theorem hpExp207941 : ¬ 207941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207947 : Nat.Prime 207947 := by norm_num
theorem hc1207947 : (K28Cubic.c1 : ZMod 207947) ≠ 0 := by decide
theorem hpExp207947 : ¬ 207947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207953 : Nat.Prime 207953 := by norm_num
theorem hc1207953 : (K28Cubic.c1 : ZMod 207953) ≠ 0 := by decide
theorem hpExp207953 : ¬ 207953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207971 : Nat.Prime 207971 := by norm_num
theorem hc1207971 : (K28Cubic.c1 : ZMod 207971) ≠ 0 := by decide
theorem hpExp207971 : ¬ 207971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207973 : Nat.Prime 207973 := by norm_num
theorem hc1207973 : (K28Cubic.c1 : ZMod 207973) ≠ 0 := by decide
theorem hpExp207973 : ¬ 207973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp207997 : Nat.Prime 207997 := by norm_num
theorem hc1207997 : (K28Cubic.c1 : ZMod 207997) ≠ 0 := by decide
theorem hpExp207997 : ¬ 207997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 207997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208001 : Nat.Prime 208001 := by norm_num
theorem hc1208001 : (K28Cubic.c1 : ZMod 208001) ≠ 0 := by decide
theorem hpExp208001 : ¬ 208001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208003 : Nat.Prime 208003 := by norm_num
theorem hc1208003 : (K28Cubic.c1 : ZMod 208003) ≠ 0 := by decide
theorem hpExp208003 : ¬ 208003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208009 : Nat.Prime 208009 := by norm_num
theorem hc1208009 : (K28Cubic.c1 : ZMod 208009) ≠ 0 := by decide
theorem hpExp208009 : ¬ 208009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208049 : Nat.Prime 208049 := by norm_num
theorem hc1208049 : (K28Cubic.c1 : ZMod 208049) ≠ 0 := by decide
theorem hpExp208049 : ¬ 208049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208073 : Nat.Prime 208073 := by norm_num
theorem hc1208073 : (K28Cubic.c1 : ZMod 208073) ≠ 0 := by decide
theorem hpExp208073 : ¬ 208073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208121 : Nat.Prime 208121 := by norm_num
theorem hc1208121 : (K28Cubic.c1 : ZMod 208121) ≠ 0 := by decide
theorem hpExp208121 : ¬ 208121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208139 : Nat.Prime 208139 := by norm_num
theorem hc1208139 : (K28Cubic.c1 : ZMod 208139) ≠ 0 := by decide
theorem hpExp208139 : ¬ 208139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208141 : Nat.Prime 208141 := by norm_num
theorem hc1208141 : (K28Cubic.c1 : ZMod 208141) ≠ 0 := by decide
theorem hpExp208141 : ¬ 208141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208147 : Nat.Prime 208147 := by norm_num
theorem hc1208147 : (K28Cubic.c1 : ZMod 208147) ≠ 0 := by decide
theorem hpExp208147 : ¬ 208147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208207 : Nat.Prime 208207 := by norm_num
theorem hc1208207 : (K28Cubic.c1 : ZMod 208207) ≠ 0 := by decide
theorem hpExp208207 : ¬ 208207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208213 : Nat.Prime 208213 := by norm_num
theorem hc1208213 : (K28Cubic.c1 : ZMod 208213) ≠ 0 := by decide
theorem hpExp208213 : ¬ 208213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208217 : Nat.Prime 208217 := by norm_num
theorem hc1208217 : (K28Cubic.c1 : ZMod 208217) ≠ 0 := by decide
theorem hpExp208217 : ¬ 208217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208223 : Nat.Prime 208223 := by norm_num
theorem hc1208223 : (K28Cubic.c1 : ZMod 208223) ≠ 0 := by decide
theorem hpExp208223 : ¬ 208223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208231 : Nat.Prime 208231 := by norm_num
theorem hc1208231 : (K28Cubic.c1 : ZMod 208231) ≠ 0 := by decide
theorem hpExp208231 : ¬ 208231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208261 : Nat.Prime 208261 := by norm_num
theorem hc1208261 : (K28Cubic.c1 : ZMod 208261) ≠ 0 := by decide
theorem hpExp208261 : ¬ 208261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208277 : Nat.Prime 208277 := by norm_num
theorem hc1208277 : (K28Cubic.c1 : ZMod 208277) ≠ 0 := by decide
theorem hpExp208277 : ¬ 208277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208291 : Nat.Prime 208291 := by norm_num
theorem hc1208291 : (K28Cubic.c1 : ZMod 208291) ≠ 0 := by decide
theorem hpExp208291 : ¬ 208291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208319 : Nat.Prime 208319 := by norm_num
theorem hc1208319 : (K28Cubic.c1 : ZMod 208319) ≠ 0 := by decide
theorem hpExp208319 : ¬ 208319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208333 : Nat.Prime 208333 := by norm_num
theorem hc1208333 : (K28Cubic.c1 : ZMod 208333) ≠ 0 := by decide
theorem hpExp208333 : ¬ 208333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208379 : Nat.Prime 208379 := by norm_num
theorem hc1208379 : (K28Cubic.c1 : ZMod 208379) ≠ 0 := by decide
theorem hpExp208379 : ¬ 208379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208387 : Nat.Prime 208387 := by norm_num
theorem hc1208387 : (K28Cubic.c1 : ZMod 208387) ≠ 0 := by decide
theorem hpExp208387 : ¬ 208387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208393 : Nat.Prime 208393 := by norm_num
theorem hc1208393 : (K28Cubic.c1 : ZMod 208393) ≠ 0 := by decide
theorem hpExp208393 : ¬ 208393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208409 : Nat.Prime 208409 := by norm_num
theorem hc1208409 : (K28Cubic.c1 : ZMod 208409) ≠ 0 := by decide
theorem hpExp208409 : ¬ 208409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208463 : Nat.Prime 208463 := by norm_num
theorem hc1208463 : (K28Cubic.c1 : ZMod 208463) ≠ 0 := by decide
theorem hpExp208463 : ¬ 208463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208489 : Nat.Prime 208489 := by norm_num
theorem hc1208489 : (K28Cubic.c1 : ZMod 208489) ≠ 0 := by decide
theorem hpExp208489 : ¬ 208489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208499 : Nat.Prime 208499 := by norm_num
theorem hc1208499 : (K28Cubic.c1 : ZMod 208499) ≠ 0 := by decide
theorem hpExp208499 : ¬ 208499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208501 : Nat.Prime 208501 := by norm_num
theorem hc1208501 : (K28Cubic.c1 : ZMod 208501) ≠ 0 := by decide
theorem hpExp208501 : ¬ 208501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208511 : Nat.Prime 208511 := by norm_num
theorem hc1208511 : (K28Cubic.c1 : ZMod 208511) ≠ 0 := by decide
theorem hpExp208511 : ¬ 208511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208513 : Nat.Prime 208513 := by norm_num
theorem hc1208513 : (K28Cubic.c1 : ZMod 208513) ≠ 0 := by decide
theorem hpExp208513 : ¬ 208513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208519 : Nat.Prime 208519 := by norm_num
theorem hc1208519 : (K28Cubic.c1 : ZMod 208519) ≠ 0 := by decide
theorem hpExp208519 : ¬ 208519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208577 : Nat.Prime 208577 := by norm_num
theorem hc1208577 : (K28Cubic.c1 : ZMod 208577) ≠ 0 := by decide
theorem hpExp208577 : ¬ 208577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208589 : Nat.Prime 208589 := by norm_num
theorem hc1208589 : (K28Cubic.c1 : ZMod 208589) ≠ 0 := by decide
theorem hpExp208589 : ¬ 208589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208591 : Nat.Prime 208591 := by norm_num
theorem hc1208591 : (K28Cubic.c1 : ZMod 208591) ≠ 0 := by decide
theorem hpExp208591 : ¬ 208591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208627 : Nat.Prime 208627 := by norm_num
theorem hc1208627 : (K28Cubic.c1 : ZMod 208627) ≠ 0 := by decide
theorem hpExp208627 : ¬ 208627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208657 : Nat.Prime 208657 := by norm_num
theorem hc1208657 : (K28Cubic.c1 : ZMod 208657) ≠ 0 := by decide
theorem hpExp208657 : ¬ 208657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208673 : Nat.Prime 208673 := by norm_num
theorem hc1208673 : (K28Cubic.c1 : ZMod 208673) ≠ 0 := by decide
theorem hpExp208673 : ¬ 208673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208687 : Nat.Prime 208687 := by norm_num
theorem hc1208687 : (K28Cubic.c1 : ZMod 208687) ≠ 0 := by decide
theorem hpExp208687 : ¬ 208687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208721 : Nat.Prime 208721 := by norm_num
theorem hc1208721 : (K28Cubic.c1 : ZMod 208721) ≠ 0 := by decide
theorem hpExp208721 : ¬ 208721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208729 : Nat.Prime 208729 := by norm_num
theorem hc1208729 : (K28Cubic.c1 : ZMod 208729) ≠ 0 := by decide
theorem hpExp208729 : ¬ 208729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208739 : Nat.Prime 208739 := by norm_num
theorem hc1208739 : (K28Cubic.c1 : ZMod 208739) ≠ 0 := by decide
theorem hpExp208739 : ¬ 208739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208759 : Nat.Prime 208759 := by norm_num
theorem hc1208759 : (K28Cubic.c1 : ZMod 208759) ≠ 0 := by decide
theorem hpExp208759 : ¬ 208759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208807 : Nat.Prime 208807 := by norm_num
theorem hc1208807 : (K28Cubic.c1 : ZMod 208807) ≠ 0 := by decide
theorem hpExp208807 : ¬ 208807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block18432

/-- Raw-root certificates 18432 through 18687; original columns are stored explicitly. -/
def cert18432 : Fin 256 → RootCert := ![
  { original := ⟨18449, by norm_num⟩, p := 205463, hp := Block18432.hp205463, r := 129474, t := 159853, hrt := by decide, hc1 := Block18432.hc1205463, hpExp := Block18432.hpExp205463, ht := by decide },
  { original := ⟨18450, by norm_num⟩, p := 205463, hp := Block18432.hp205463, r := 180353, t := 113343, hrt := by decide, hc1 := Block18432.hc1205463, hpExp := Block18432.hpExp205463, ht := by decide },
  { original := ⟨18451, by norm_num⟩, p := 205487, hp := Block18432.hp205487, r := 27710, t := 131259, hrt := by decide, hc1 := Block18432.hc1205487, hpExp := Block18432.hpExp205487, ht := by decide },
  { original := ⟨18452, by norm_num⟩, p := 205493, hp := Block18432.hp205493, r := 140422, t := 150741, hrt := by decide, hc1 := Block18432.hc1205493, hpExp := Block18432.hpExp205493, ht := by decide },
  { original := ⟨18453, by norm_num⟩, p := 205507, hp := Block18432.hp205507, r := 78289, t := 3904, hrt := by decide, hc1 := Block18432.hc1205507, hpExp := Block18432.hpExp205507, ht := by decide },
  { original := ⟨18454, by norm_num⟩, p := 205519, hp := Block18432.hp205519, r := 45703, t := 87540, hrt := by decide, hc1 := Block18432.hc1205519, hpExp := Block18432.hpExp205519, ht := by decide },
  { original := ⟨18455, by norm_num⟩, p := 205519, hp := Block18432.hp205519, r := 122212, t := 174652, hrt := by decide, hc1 := Block18432.hc1205519, hpExp := Block18432.hpExp205519, ht := by decide },
  { original := ⟨18456, by norm_num⟩, p := 205519, hp := Block18432.hp205519, r := 186844, t := 148846, hrt := by decide, hc1 := Block18432.hc1205519, hpExp := Block18432.hpExp205519, ht := by decide },
  { original := ⟨18457, by norm_num⟩, p := 205537, hp := Block18432.hp205537, r := 38343, t := 26450, hrt := by decide, hc1 := Block18432.hc1205537, hpExp := Block18432.hpExp205537, ht := by decide },
  { original := ⟨18458, by norm_num⟩, p := 205537, hp := Block18432.hp205537, r := 72431, t := 125982, hrt := by decide, hc1 := Block18432.hc1205537, hpExp := Block18432.hpExp205537, ht := by decide },
  { original := ⟨18459, by norm_num⟩, p := 205537, hp := Block18432.hp205537, r := 152070, t := 53105, hrt := by decide, hc1 := Block18432.hc1205537, hpExp := Block18432.hpExp205537, ht := by decide },
  { original := ⟨18460, by norm_num⟩, p := 205549, hp := Block18432.hp205549, r := 141580, t := 157168, hrt := by decide, hc1 := Block18432.hc1205549, hpExp := Block18432.hpExp205549, ht := by decide },
  { original := ⟨18461, by norm_num⟩, p := 205553, hp := Block18432.hp205553, r := 128191, t := 132082, hrt := by decide, hc1 := Block18432.hc1205553, hpExp := Block18432.hpExp205553, ht := by decide },
  { original := ⟨18462, by norm_num⟩, p := 205559, hp := Block18432.hp205559, r := 86583, t := 24042, hrt := by decide, hc1 := Block18432.hc1205559, hpExp := Block18432.hpExp205559, ht := by decide },
  { original := ⟨18463, by norm_num⟩, p := 205559, hp := Block18432.hp205559, r := 152639, t := 60372, hrt := by decide, hc1 := Block18432.hc1205559, hpExp := Block18432.hpExp205559, ht := by decide },
  { original := ⟨18464, by norm_num⟩, p := 205559, hp := Block18432.hp205559, r := 162978, t := 121145, hrt := by decide, hc1 := Block18432.hc1205559, hpExp := Block18432.hpExp205559, ht := by decide },
  { original := ⟨18465, by norm_num⟩, p := 205589, hp := Block18432.hp205589, r := 164489, t := 32723, hrt := by decide, hc1 := Block18432.hc1205589, hpExp := Block18432.hpExp205589, ht := by decide },
  { original := ⟨18466, by norm_num⟩, p := 205607, hp := Block18432.hp205607, r := 83131, t := 125851, hrt := by decide, hc1 := Block18432.hc1205607, hpExp := Block18432.hpExp205607, ht := by decide },
  { original := ⟨18467, by norm_num⟩, p := 205619, hp := Block18432.hp205619, r := 177743, t := 122035, hrt := by decide, hc1 := Block18432.hc1205619, hpExp := Block18432.hpExp205619, ht := by decide },
  { original := ⟨18468, by norm_num⟩, p := 205627, hp := Block18432.hp205627, r := 108553, t := 196954, hrt := by decide, hc1 := Block18432.hc1205627, hpExp := Block18432.hpExp205627, ht := by decide },
  { original := ⟨18469, by norm_num⟩, p := 205633, hp := Block18432.hp205633, r := 27280, t := 187953, hrt := by decide, hc1 := Block18432.hc1205633, hpExp := Block18432.hpExp205633, ht := by decide },
  { original := ⟨18470, by norm_num⟩, p := 205651, hp := Block18432.hp205651, r := 27260, t := 85983, hrt := by decide, hc1 := Block18432.hc1205651, hpExp := Block18432.hpExp205651, ht := by decide },
  { original := ⟨18471, by norm_num⟩, p := 205657, hp := Block18432.hp205657, r := 195861, t := 34248, hrt := by decide, hc1 := Block18432.hc1205657, hpExp := Block18432.hpExp205657, ht := by decide },
  { original := ⟨18472, by norm_num⟩, p := 205703, hp := Block18432.hp205703, r := 25069, t := 76763, hrt := by decide, hc1 := Block18432.hc1205703, hpExp := Block18432.hpExp205703, ht := by decide },
  { original := ⟨18473, by norm_num⟩, p := 205721, hp := Block18432.hp205721, r := 82444, t := 11944, hrt := by decide, hc1 := Block18432.hc1205721, hpExp := Block18432.hpExp205721, ht := by decide },
  { original := ⟨18474, by norm_num⟩, p := 205763, hp := Block18432.hp205763, r := 30287, t := 83130, hrt := by decide, hc1 := Block18432.hc1205763, hpExp := Block18432.hpExp205763, ht := by decide },
  { original := ⟨18475, by norm_num⟩, p := 205817, hp := Block18432.hp205817, r := 200325, t := 132340, hrt := by decide, hc1 := Block18432.hc1205817, hpExp := Block18432.hpExp205817, ht := by decide },
  { original := ⟨18476, by norm_num⟩, p := 205823, hp := Block18432.hp205823, r := 112346, t := 169908, hrt := by decide, hc1 := Block18432.hc1205823, hpExp := Block18432.hpExp205823, ht := by decide },
  { original := ⟨18477, by norm_num⟩, p := 205837, hp := Block18432.hp205837, r := 3123, t := 86383, hrt := by decide, hc1 := Block18432.hc1205837, hpExp := Block18432.hpExp205837, ht := by decide },
  { original := ⟨18478, by norm_num⟩, p := 205847, hp := Block18432.hp205847, r := 161225, t := 140670, hrt := by decide, hc1 := Block18432.hc1205847, hpExp := Block18432.hpExp205847, ht := by decide },
  { original := ⟨18479, by norm_num⟩, p := 205883, hp := Block18432.hp205883, r := 94856, t := 81100, hrt := by decide, hc1 := Block18432.hc1205883, hpExp := Block18432.hpExp205883, ht := by decide },
  { original := ⟨18480, by norm_num⟩, p := 205937, hp := Block18432.hp205937, r := 168440, t := 2163, hrt := by decide, hc1 := Block18432.hc1205937, hpExp := Block18432.hpExp205937, ht := by decide },
  { original := ⟨18481, by norm_num⟩, p := 205949, hp := Block18432.hp205949, r := 8874, t := 48622, hrt := by decide, hc1 := Block18432.hc1205949, hpExp := Block18432.hpExp205949, ht := by decide },
  { original := ⟨18482, by norm_num⟩, p := 205949, hp := Block18432.hp205949, r := 37262, t := 113712, hrt := by decide, hc1 := Block18432.hc1205949, hpExp := Block18432.hpExp205949, ht := by decide },
  { original := ⟨18483, by norm_num⟩, p := 205949, hp := Block18432.hp205949, r := 202432, t := 43615, hrt := by decide, hc1 := Block18432.hc1205949, hpExp := Block18432.hpExp205949, ht := by decide },
  { original := ⟨18484, by norm_num⟩, p := 205957, hp := Block18432.hp205957, r := 145864, t := 121159, hrt := by decide, hc1 := Block18432.hc1205957, hpExp := Block18432.hpExp205957, ht := by decide },
  { original := ⟨18485, by norm_num⟩, p := 205981, hp := Block18432.hp205981, r := 149058, t := 139622, hrt := by decide, hc1 := Block18432.hc1205981, hpExp := Block18432.hpExp205981, ht := by decide },
  { original := ⟨18486, by norm_num⟩, p := 205981, hp := Block18432.hp205981, r := 181891, t := 158890, hrt := by decide, hc1 := Block18432.hc1205981, hpExp := Block18432.hpExp205981, ht := by decide },
  { original := ⟨18487, by norm_num⟩, p := 205981, hp := Block18432.hp205981, r := 195713, t := 113450, hrt := by decide, hc1 := Block18432.hc1205981, hpExp := Block18432.hpExp205981, ht := by decide },
  { original := ⟨18488, by norm_num⟩, p := 205991, hp := Block18432.hp205991, r := 91560, t := 120139, hrt := by decide, hc1 := Block18432.hc1205991, hpExp := Block18432.hpExp205991, ht := by decide },
  { original := ⟨18489, by norm_num⟩, p := 205993, hp := Block18432.hp205993, r := 96818, t := 139756, hrt := by decide, hc1 := Block18432.hc1205993, hpExp := Block18432.hpExp205993, ht := by decide },
  { original := ⟨18490, by norm_num⟩, p := 206009, hp := Block18432.hp206009, r := 79354, t := 156713, hrt := by decide, hc1 := Block18432.hc1206009, hpExp := Block18432.hpExp206009, ht := by decide },
  { original := ⟨18491, by norm_num⟩, p := 206033, hp := Block18432.hp206033, r := 108899, t := 106145, hrt := by decide, hc1 := Block18432.hc1206033, hpExp := Block18432.hpExp206033, ht := by decide },
  { original := ⟨18492, by norm_num⟩, p := 206039, hp := Block18432.hp206039, r := 17847, t := 158514, hrt := by decide, hc1 := Block18432.hc1206039, hpExp := Block18432.hpExp206039, ht := by decide },
  { original := ⟨18493, by norm_num⟩, p := 206077, hp := Block18432.hp206077, r := 123974, t := 106679, hrt := by decide, hc1 := Block18432.hc1206077, hpExp := Block18432.hpExp206077, ht := by decide },
  { original := ⟨18494, by norm_num⟩, p := 206081, hp := Block18432.hp206081, r := 55587, t := 7398, hrt := by decide, hc1 := Block18432.hc1206081, hpExp := Block18432.hpExp206081, ht := by decide },
  { original := ⟨18495, by norm_num⟩, p := 206081, hp := Block18432.hp206081, r := 183615, t := 13371, hrt := by decide, hc1 := Block18432.hc1206081, hpExp := Block18432.hpExp206081, ht := by decide },
  { original := ⟨18496, by norm_num⟩, p := 206081, hp := Block18432.hp206081, r := 190360, t := 185312, hrt := by decide, hc1 := Block18432.hc1206081, hpExp := Block18432.hpExp206081, ht := by decide },
  { original := ⟨18497, by norm_num⟩, p := 206123, hp := Block18432.hp206123, r := 153729, t := 133716, hrt := by decide, hc1 := Block18432.hc1206123, hpExp := Block18432.hpExp206123, ht := by decide },
  { original := ⟨18498, by norm_num⟩, p := 206191, hp := Block18432.hp206191, r := 74659, t := 89557, hrt := by decide, hc1 := Block18432.hc1206191, hpExp := Block18432.hpExp206191, ht := by decide },
  { original := ⟨18499, by norm_num⟩, p := 206203, hp := Block18432.hp206203, r := 5325, t := 124921, hrt := by decide, hc1 := Block18432.hc1206203, hpExp := Block18432.hpExp206203, ht := by decide },
  { original := ⟨18500, by norm_num⟩, p := 206209, hp := Block18432.hp206209, r := 58570, t := 7435, hrt := by decide, hc1 := Block18432.hc1206209, hpExp := Block18432.hpExp206209, ht := by decide },
  { original := ⟨18501, by norm_num⟩, p := 206237, hp := Block18432.hp206237, r := 58568, t := 102670, hrt := by decide, hc1 := Block18432.hc1206237, hpExp := Block18432.hpExp206237, ht := by decide },
  { original := ⟨18502, by norm_num⟩, p := 206237, hp := Block18432.hp206237, r := 77251, t := 157182, hrt := by decide, hc1 := Block18432.hc1206237, hpExp := Block18432.hpExp206237, ht := by decide },
  { original := ⟨18503, by norm_num⟩, p := 206237, hp := Block18432.hp206237, r := 104502, t := 152622, hrt := by decide, hc1 := Block18432.hc1206237, hpExp := Block18432.hpExp206237, ht := by decide },
  { original := ⟨18504, by norm_num⟩, p := 206251, hp := Block18432.hp206251, r := 194508, t := 174115, hrt := by decide, hc1 := Block18432.hc1206251, hpExp := Block18432.hpExp206251, ht := by decide },
  { original := ⟨18505, by norm_num⟩, p := 206263, hp := Block18432.hp206263, r := 196204, t := 14450, hrt := by decide, hc1 := Block18432.hc1206263, hpExp := Block18432.hpExp206263, ht := by decide },
  { original := ⟨18506, by norm_num⟩, p := 206273, hp := Block18432.hp206273, r := 130925, t := 28414, hrt := by decide, hc1 := Block18432.hc1206273, hpExp := Block18432.hpExp206273, ht := by decide },
  { original := ⟨18507, by norm_num⟩, p := 206281, hp := Block18432.hp206281, r := 4296, t := 167559, hrt := by decide, hc1 := Block18432.hc1206281, hpExp := Block18432.hpExp206281, ht := by decide },
  { original := ⟨18508, by norm_num⟩, p := 206281, hp := Block18432.hp206281, r := 43593, t := 20679, hrt := by decide, hc1 := Block18432.hc1206281, hpExp := Block18432.hpExp206281, ht := by decide },
  { original := ⟨18509, by norm_num⟩, p := 206281, hp := Block18432.hp206281, r := 47652, t := 18043, hrt := by decide, hc1 := Block18432.hc1206281, hpExp := Block18432.hpExp206281, ht := by decide },
  { original := ⟨18510, by norm_num⟩, p := 206291, hp := Block18432.hp206291, r := 130830, t := 164882, hrt := by decide, hc1 := Block18432.hc1206291, hpExp := Block18432.hpExp206291, ht := by decide },
  { original := ⟨18511, by norm_num⟩, p := 206299, hp := Block18432.hp206299, r := 80963, t := 124633, hrt := by decide, hc1 := Block18432.hc1206299, hpExp := Block18432.hpExp206299, ht := by decide },
  { original := ⟨18512, by norm_num⟩, p := 206303, hp := Block18432.hp206303, r := 71163, t := 205153, hrt := by decide, hc1 := Block18432.hc1206303, hpExp := Block18432.hpExp206303, ht := by decide },
  { original := ⟨18513, by norm_num⟩, p := 206341, hp := Block18432.hp206341, r := 164480, t := 177091, hrt := by decide, hc1 := Block18432.hc1206341, hpExp := Block18432.hpExp206341, ht := by decide },
  { original := ⟨18514, by norm_num⟩, p := 206351, hp := Block18432.hp206351, r := 22653, t := 135616, hrt := by decide, hc1 := Block18432.hc1206351, hpExp := Block18432.hpExp206351, ht := by decide },
  { original := ⟨18515, by norm_num⟩, p := 206351, hp := Block18432.hp206351, r := 46948, t := 11699, hrt := by decide, hc1 := Block18432.hc1206351, hpExp := Block18432.hpExp206351, ht := by decide },
  { original := ⟨18516, by norm_num⟩, p := 206351, hp := Block18432.hp206351, r := 164315, t := 59036, hrt := by decide, hc1 := Block18432.hc1206351, hpExp := Block18432.hpExp206351, ht := by decide },
  { original := ⟨18517, by norm_num⟩, p := 206369, hp := Block18432.hp206369, r := 164169, t := 22268, hrt := by decide, hc1 := Block18432.hc1206369, hpExp := Block18432.hpExp206369, ht := by decide },
  { original := ⟨18518, by norm_num⟩, p := 206383, hp := Block18432.hp206383, r := 87923, t := 39186, hrt := by decide, hc1 := Block18432.hc1206383, hpExp := Block18432.hpExp206383, ht := by decide },
  { original := ⟨18519, by norm_num⟩, p := 206399, hp := Block18432.hp206399, r := 62235, t := 31047, hrt := by decide, hc1 := Block18432.hc1206399, hpExp := Block18432.hpExp206399, ht := by decide },
  { original := ⟨18520, by norm_num⟩, p := 206413, hp := Block18432.hp206413, r := 196476, t := 78845, hrt := by decide, hc1 := Block18432.hc1206413, hpExp := Block18432.hpExp206413, ht := by decide },
  { original := ⟨18521, by norm_num⟩, p := 206419, hp := Block18432.hp206419, r := 19096, t := 57348, hrt := by decide, hc1 := Block18432.hc1206419, hpExp := Block18432.hpExp206419, ht := by decide },
  { original := ⟨18522, by norm_num⟩, p := 206477, hp := Block18432.hp206477, r := 13700, t := 115221, hrt := by decide, hc1 := Block18432.hc1206477, hpExp := Block18432.hpExp206477, ht := by decide },
  { original := ⟨18523, by norm_num⟩, p := 206477, hp := Block18432.hp206477, r := 120959, t := 156720, hrt := by decide, hc1 := Block18432.hc1206477, hpExp := Block18432.hpExp206477, ht := by decide },
  { original := ⟨18524, by norm_num⟩, p := 206477, hp := Block18432.hp206477, r := 147382, t := 141013, hrt := by decide, hc1 := Block18432.hc1206477, hpExp := Block18432.hpExp206477, ht := by decide },
  { original := ⟨18525, by norm_num⟩, p := 206501, hp := Block18432.hp206501, r := 196860, t := 117200, hrt := by decide, hc1 := Block18432.hc1206501, hpExp := Block18432.hpExp206501, ht := by decide },
  { original := ⟨18526, by norm_num⟩, p := 206519, hp := Block18432.hp206519, r := 9933, t := 61333, hrt := by decide, hc1 := Block18432.hc1206519, hpExp := Block18432.hpExp206519, ht := by decide },
  { original := ⟨18527, by norm_num⟩, p := 206519, hp := Block18432.hp206519, r := 113160, t := 116117, hrt := by decide, hc1 := Block18432.hc1206519, hpExp := Block18432.hpExp206519, ht := by decide },
  { original := ⟨18528, by norm_num⟩, p := 206519, hp := Block18432.hp206519, r := 202855, t := 29069, hrt := by decide, hc1 := Block18432.hc1206519, hpExp := Block18432.hpExp206519, ht := by decide },
  { original := ⟨18529, by norm_num⟩, p := 206543, hp := Block18432.hp206543, r := 193680, t := 203880, hrt := by decide, hc1 := Block18432.hc1206543, hpExp := Block18432.hpExp206543, ht := by decide },
  { original := ⟨18530, by norm_num⟩, p := 206593, hp := Block18432.hp206593, r := 85297, t := 92739, hrt := by decide, hc1 := Block18432.hc1206593, hpExp := Block18432.hpExp206593, ht := by decide },
  { original := ⟨18531, by norm_num⟩, p := 206597, hp := Block18432.hp206597, r := 36397, t := 77374, hrt := by decide, hc1 := Block18432.hc1206597, hpExp := Block18432.hpExp206597, ht := by decide },
  { original := ⟨18532, by norm_num⟩, p := 206597, hp := Block18432.hp206597, r := 86011, t := 11202, hrt := by decide, hc1 := Block18432.hc1206597, hpExp := Block18432.hpExp206597, ht := by decide },
  { original := ⟨18533, by norm_num⟩, p := 206597, hp := Block18432.hp206597, r := 199736, t := 118021, hrt := by decide, hc1 := Block18432.hc1206597, hpExp := Block18432.hpExp206597, ht := by decide },
  { original := ⟨18534, by norm_num⟩, p := 206603, hp := Block18432.hp206603, r := 31931, t := 31779, hrt := by decide, hc1 := Block18432.hc1206603, hpExp := Block18432.hpExp206603, ht := by decide },
  { original := ⟨18535, by norm_num⟩, p := 206627, hp := Block18432.hp206627, r := 182140, t := 65861, hrt := by decide, hc1 := Block18432.hc1206627, hpExp := Block18432.hpExp206627, ht := by decide },
  { original := ⟨18536, by norm_num⟩, p := 206639, hp := Block18432.hp206639, r := 139767, t := 201138, hrt := by decide, hc1 := Block18432.hc1206639, hpExp := Block18432.hpExp206639, ht := by decide },
  { original := ⟨18537, by norm_num⟩, p := 206641, hp := Block18432.hp206641, r := 148637, t := 40249, hrt := by decide, hc1 := Block18432.hc1206641, hpExp := Block18432.hpExp206641, ht := by decide },
  { original := ⟨18538, by norm_num⟩, p := 206651, hp := Block18432.hp206651, r := 7961, t := 118395, hrt := by decide, hc1 := Block18432.hc1206651, hpExp := Block18432.hpExp206651, ht := by decide },
  { original := ⟨18539, by norm_num⟩, p := 206651, hp := Block18432.hp206651, r := 86243, t := 140017, hrt := by decide, hc1 := Block18432.hc1206651, hpExp := Block18432.hpExp206651, ht := by decide },
  { original := ⟨18540, by norm_num⟩, p := 206651, hp := Block18432.hp206651, r := 146016, t := 154890, hrt := by decide, hc1 := Block18432.hc1206651, hpExp := Block18432.hpExp206651, ht := by decide },
  { original := ⟨18541, by norm_num⟩, p := 206699, hp := Block18432.hp206699, r := 101328, t := 164412, hrt := by decide, hc1 := Block18432.hc1206699, hpExp := Block18432.hpExp206699, ht := by decide },
  { original := ⟨18542, by norm_num⟩, p := 206749, hp := Block18432.hp206749, r := 137979, t := 31063, hrt := by decide, hc1 := Block18432.hc1206749, hpExp := Block18432.hpExp206749, ht := by decide },
  { original := ⟨18543, by norm_num⟩, p := 206779, hp := Block18432.hp206779, r := 124696, t := 82704, hrt := by decide, hc1 := Block18432.hc1206779, hpExp := Block18432.hpExp206779, ht := by decide },
  { original := ⟨18544, by norm_num⟩, p := 206783, hp := Block18432.hp206783, r := 101668, t := 2683, hrt := by decide, hc1 := Block18432.hc1206783, hpExp := Block18432.hpExp206783, ht := by decide },
  { original := ⟨18545, by norm_num⟩, p := 206807, hp := Block18432.hp206807, r := 75109, t := 151924, hrt := by decide, hc1 := Block18432.hc1206807, hpExp := Block18432.hpExp206807, ht := by decide },
  { original := ⟨18546, by norm_num⟩, p := 206813, hp := Block18432.hp206813, r := 144179, t := 150365, hrt := by decide, hc1 := Block18432.hc1206813, hpExp := Block18432.hpExp206813, ht := by decide },
  { original := ⟨18547, by norm_num⟩, p := 206821, hp := Block18432.hp206821, r := 51881, t := 167287, hrt := by decide, hc1 := Block18432.hc1206821, hpExp := Block18432.hpExp206821, ht := by decide },
  { original := ⟨18548, by norm_num⟩, p := 206827, hp := Block18432.hp206827, r := 129966, t := 23496, hrt := by decide, hc1 := Block18432.hc1206827, hpExp := Block18432.hpExp206827, ht := by decide },
  { original := ⟨18549, by norm_num⟩, p := 206897, hp := Block18432.hp206897, r := 94438, t := 180090, hrt := by decide, hc1 := Block18432.hc1206897, hpExp := Block18432.hpExp206897, ht := by decide },
  { original := ⟨18550, by norm_num⟩, p := 206909, hp := Block18432.hp206909, r := 71459, t := 118258, hrt := by decide, hc1 := Block18432.hc1206909, hpExp := Block18432.hpExp206909, ht := by decide },
  { original := ⟨18551, by norm_num⟩, p := 206917, hp := Block18432.hp206917, r := 32022, t := 15319, hrt := by decide, hc1 := Block18432.hc1206917, hpExp := Block18432.hpExp206917, ht := by decide },
  { original := ⟨18552, by norm_num⟩, p := 206917, hp := Block18432.hp206917, r := 144620, t := 152185, hrt := by decide, hc1 := Block18432.hc1206917, hpExp := Block18432.hpExp206917, ht := by decide },
  { original := ⟨18553, by norm_num⟩, p := 206917, hp := Block18432.hp206917, r := 196885, t := 39413, hrt := by decide, hc1 := Block18432.hc1206917, hpExp := Block18432.hpExp206917, ht := by decide },
  { original := ⟨18554, by norm_num⟩, p := 206923, hp := Block18432.hp206923, r := 202539, t := 16779, hrt := by decide, hc1 := Block18432.hc1206923, hpExp := Block18432.hpExp206923, ht := by decide },
  { original := ⟨18555, by norm_num⟩, p := 206933, hp := Block18432.hp206933, r := 4994, t := 50832, hrt := by decide, hc1 := Block18432.hc1206933, hpExp := Block18432.hpExp206933, ht := by decide },
  { original := ⟨18556, by norm_num⟩, p := 206933, hp := Block18432.hp206933, r := 85741, t := 122384, hrt := by decide, hc1 := Block18432.hc1206933, hpExp := Block18432.hpExp206933, ht := by decide },
  { original := ⟨18557, by norm_num⟩, p := 206933, hp := Block18432.hp206933, r := 185501, t := 33717, hrt := by decide, hc1 := Block18432.hc1206933, hpExp := Block18432.hpExp206933, ht := by decide },
  { original := ⟨18558, by norm_num⟩, p := 206953, hp := Block18432.hp206953, r := 24667, t := 75078, hrt := by decide, hc1 := Block18432.hc1206953, hpExp := Block18432.hpExp206953, ht := by decide },
  { original := ⟨18559, by norm_num⟩, p := 207013, hp := Block18432.hp207013, r := 2377, t := 43629, hrt := by decide, hc1 := Block18432.hc1207013, hpExp := Block18432.hpExp207013, ht := by decide },
  { original := ⟨18560, by norm_num⟩, p := 207013, hp := Block18432.hp207013, r := 115914, t := 84471, hrt := by decide, hc1 := Block18432.hc1207013, hpExp := Block18432.hpExp207013, ht := by decide },
  { original := ⟨18561, by norm_num⟩, p := 207013, hp := Block18432.hp207013, r := 174445, t := 78913, hrt := by decide, hc1 := Block18432.hc1207013, hpExp := Block18432.hpExp207013, ht := by decide },
  { original := ⟨18562, by norm_num⟩, p := 207041, hp := Block18432.hp207041, r := 21630, t := 189328, hrt := by decide, hc1 := Block18432.hc1207041, hpExp := Block18432.hpExp207041, ht := by decide },
  { original := ⟨18563, by norm_num⟩, p := 207073, hp := Block18432.hp207073, r := 95592, t := 189657, hrt := by decide, hc1 := Block18432.hc1207073, hpExp := Block18432.hpExp207073, ht := by decide },
  { original := ⟨18564, by norm_num⟩, p := 207079, hp := Block18432.hp207079, r := 140718, t := 5433, hrt := by decide, hc1 := Block18432.hc1207079, hpExp := Block18432.hpExp207079, ht := by decide },
  { original := ⟨18565, by norm_num⟩, p := 207121, hp := Block18432.hp207121, r := 16692, t := 116341, hrt := by decide, hc1 := Block18432.hc1207121, hpExp := Block18432.hpExp207121, ht := by decide },
  { original := ⟨18566, by norm_num⟩, p := 207127, hp := Block18432.hp207127, r := 47781, t := 8170, hrt := by decide, hc1 := Block18432.hc1207127, hpExp := Block18432.hpExp207127, ht := by decide },
  { original := ⟨18567, by norm_num⟩, p := 207127, hp := Block18432.hp207127, r := 70169, t := 168657, hrt := by decide, hc1 := Block18432.hc1207127, hpExp := Block18432.hpExp207127, ht := by decide },
  { original := ⟨18568, by norm_num⟩, p := 207127, hp := Block18432.hp207127, r := 147472, t := 30300, hrt := by decide, hc1 := Block18432.hc1207127, hpExp := Block18432.hpExp207127, ht := by decide },
  { original := ⟨18569, by norm_num⟩, p := 207139, hp := Block18432.hp207139, r := 18222, t := 135954, hrt := by decide, hc1 := Block18432.hc1207139, hpExp := Block18432.hpExp207139, ht := by decide },
  { original := ⟨18570, by norm_num⟩, p := 207139, hp := Block18432.hp207139, r := 53455, t := 73675, hrt := by decide, hc1 := Block18432.hc1207139, hpExp := Block18432.hpExp207139, ht := by decide },
  { original := ⟨18571, by norm_num⟩, p := 207139, hp := Block18432.hp207139, r := 175313, t := 204649, hrt := by decide, hc1 := Block18432.hc1207139, hpExp := Block18432.hpExp207139, ht := by decide },
  { original := ⟨18572, by norm_num⟩, p := 207187, hp := Block18432.hp207187, r := 41955, t := 90524, hrt := by decide, hc1 := Block18432.hc1207187, hpExp := Block18432.hpExp207187, ht := by decide },
  { original := ⟨18573, by norm_num⟩, p := 207191, hp := Block18432.hp207191, r := 91892, t := 55529, hrt := by decide, hc1 := Block18432.hc1207191, hpExp := Block18432.hpExp207191, ht := by decide },
  { original := ⟨18574, by norm_num⟩, p := 207197, hp := Block18432.hp207197, r := 85849, t := 78156, hrt := by decide, hc1 := Block18432.hc1207197, hpExp := Block18432.hpExp207197, ht := by decide },
  { original := ⟨18575, by norm_num⟩, p := 207239, hp := Block18432.hp207239, r := 76079, t := 205456, hrt := by decide, hc1 := Block18432.hc1207239, hpExp := Block18432.hpExp207239, ht := by decide },
  { original := ⟨18576, by norm_num⟩, p := 207269, hp := Block18432.hp207269, r := 194763, t := 52718, hrt := by decide, hc1 := Block18432.hc1207269, hpExp := Block18432.hpExp207269, ht := by decide },
  { original := ⟨18577, by norm_num⟩, p := 207287, hp := Block18432.hp207287, r := 23188, t := 39840, hrt := by decide, hc1 := Block18432.hc1207287, hpExp := Block18432.hpExp207287, ht := by decide },
  { original := ⟨18578, by norm_num⟩, p := 207287, hp := Block18432.hp207287, r := 169174, t := 193124, hrt := by decide, hc1 := Block18432.hc1207287, hpExp := Block18432.hpExp207287, ht := by decide },
  { original := ⟨18579, by norm_num⟩, p := 207287, hp := Block18432.hp207287, r := 204641, t := 181610, hrt := by decide, hc1 := Block18432.hc1207287, hpExp := Block18432.hpExp207287, ht := by decide },
  { original := ⟨18580, by norm_num⟩, p := 207293, hp := Block18432.hp207293, r := 16386, t := 57528, hrt := by decide, hc1 := Block18432.hc1207293, hpExp := Block18432.hpExp207293, ht := by decide },
  { original := ⟨18581, by norm_num⟩, p := 207301, hp := Block18432.hp207301, r := 99869, t := 86634, hrt := by decide, hc1 := Block18432.hc1207301, hpExp := Block18432.hpExp207301, ht := by decide },
  { original := ⟨18582, by norm_num⟩, p := 207307, hp := Block18432.hp207307, r := 55297, t := 204860, hrt := by decide, hc1 := Block18432.hc1207307, hpExp := Block18432.hpExp207307, ht := by decide },
  { original := ⟨18583, by norm_num⟩, p := 207329, hp := Block18432.hp207329, r := 88173, t := 125417, hrt := by decide, hc1 := Block18432.hc1207329, hpExp := Block18432.hpExp207329, ht := by decide },
  { original := ⟨18584, by norm_num⟩, p := 207341, hp := Block18432.hp207341, r := 150789, t := 105866, hrt := by decide, hc1 := Block18432.hc1207341, hpExp := Block18432.hpExp207341, ht := by decide },
  { original := ⟨18585, by norm_num⟩, p := 207343, hp := Block18432.hp207343, r := 188597, t := 52202, hrt := by decide, hc1 := Block18432.hc1207343, hpExp := Block18432.hpExp207343, ht := by decide },
  { original := ⟨18586, by norm_num⟩, p := 207371, hp := Block18432.hp207371, r := 46767, t := 178648, hrt := by decide, hc1 := Block18432.hc1207371, hpExp := Block18432.hpExp207371, ht := by decide },
  { original := ⟨18587, by norm_num⟩, p := 207377, hp := Block18432.hp207377, r := 96143, t := 7524, hrt := by decide, hc1 := Block18432.hc1207377, hpExp := Block18432.hpExp207377, ht := by decide },
  { original := ⟨18588, by norm_num⟩, p := 207377, hp := Block18432.hp207377, r := 132577, t := 112507, hrt := by decide, hc1 := Block18432.hc1207377, hpExp := Block18432.hpExp207377, ht := by decide },
  { original := ⟨18589, by norm_num⟩, p := 207377, hp := Block18432.hp207377, r := 185438, t := 87346, hrt := by decide, hc1 := Block18432.hc1207377, hpExp := Block18432.hpExp207377, ht := by decide },
  { original := ⟨18590, by norm_num⟩, p := 207401, hp := Block18432.hp207401, r := 72239, t := 121567, hrt := by decide, hc1 := Block18432.hc1207401, hpExp := Block18432.hpExp207401, ht := by decide },
  { original := ⟨18591, by norm_num⟩, p := 207433, hp := Block18432.hp207433, r := 91028, t := 167421, hrt := by decide, hc1 := Block18432.hc1207433, hpExp := Block18432.hpExp207433, ht := by decide },
  { original := ⟨18592, by norm_num⟩, p := 207433, hp := Block18432.hp207433, r := 160802, t := 75351, hrt := by decide, hc1 := Block18432.hc1207433, hpExp := Block18432.hpExp207433, ht := by decide },
  { original := ⟨18593, by norm_num⟩, p := 207433, hp := Block18432.hp207433, r := 199199, t := 172094, hrt := by decide, hc1 := Block18432.hc1207433, hpExp := Block18432.hpExp207433, ht := by decide },
  { original := ⟨18594, by norm_num⟩, p := 207443, hp := Block18432.hp207443, r := 129999, t := 29329, hrt := by decide, hc1 := Block18432.hc1207443, hpExp := Block18432.hpExp207443, ht := by decide },
  { original := ⟨18595, by norm_num⟩, p := 207457, hp := Block18432.hp207457, r := 58068, t := 147112, hrt := by decide, hc1 := Block18432.hc1207457, hpExp := Block18432.hpExp207457, ht := by decide },
  { original := ⟨18596, by norm_num⟩, p := 207463, hp := Block18432.hp207463, r := 83900, t := 143248, hrt := by decide, hc1 := Block18432.hc1207463, hpExp := Block18432.hpExp207463, ht := by decide },
  { original := ⟨18597, by norm_num⟩, p := 207479, hp := Block18432.hp207479, r := 44370, t := 22754, hrt := by decide, hc1 := Block18432.hc1207479, hpExp := Block18432.hpExp207479, ht := by decide },
  { original := ⟨18598, by norm_num⟩, p := 207481, hp := Block18432.hp207481, r := 171733, t := 99332, hrt := by decide, hc1 := Block18432.hc1207481, hpExp := Block18432.hpExp207481, ht := by decide },
  { original := ⟨18599, by norm_num⟩, p := 207491, hp := Block18432.hp207491, r := 32081, t := 200692, hrt := by decide, hc1 := Block18432.hc1207491, hpExp := Block18432.hpExp207491, ht := by decide },
  { original := ⟨18600, by norm_num⟩, p := 207497, hp := Block18432.hp207497, r := 76126, t := 143017, hrt := by decide, hc1 := Block18432.hc1207497, hpExp := Block18432.hpExp207497, ht := by decide },
  { original := ⟨18601, by norm_num⟩, p := 207509, hp := Block18432.hp207509, r := 62138, t := 32778, hrt := by decide, hc1 := Block18432.hc1207509, hpExp := Block18432.hpExp207509, ht := by decide },
  { original := ⟨18602, by norm_num⟩, p := 207509, hp := Block18432.hp207509, r := 149601, t := 205327, hrt := by decide, hc1 := Block18432.hc1207509, hpExp := Block18432.hpExp207509, ht := by decide },
  { original := ⟨18603, by norm_num⟩, p := 207509, hp := Block18432.hp207509, r := 191852, t := 176913, hrt := by decide, hc1 := Block18432.hc1207509, hpExp := Block18432.hpExp207509, ht := by decide },
  { original := ⟨18604, by norm_num⟩, p := 207521, hp := Block18432.hp207521, r := 140512, t := 163315, hrt := by decide, hc1 := Block18432.hc1207521, hpExp := Block18432.hpExp207521, ht := by decide },
  { original := ⟨18605, by norm_num⟩, p := 207523, hp := Block18432.hp207523, r := 176551, t := 3007, hrt := by decide, hc1 := Block18432.hc1207523, hpExp := Block18432.hpExp207523, ht := by decide },
  { original := ⟨18606, by norm_num⟩, p := 207547, hp := Block18432.hp207547, r := 113379, t := 68762, hrt := by decide, hc1 := Block18432.hc1207547, hpExp := Block18432.hpExp207547, ht := by decide },
  { original := ⟨18607, by norm_num⟩, p := 207551, hp := Block18432.hp207551, r := 21703, t := 178827, hrt := by decide, hc1 := Block18432.hc1207551, hpExp := Block18432.hpExp207551, ht := by decide },
  { original := ⟨18608, by norm_num⟩, p := 207563, hp := Block18432.hp207563, r := 103522, t := 24685, hrt := by decide, hc1 := Block18432.hc1207563, hpExp := Block18432.hpExp207563, ht := by decide },
  { original := ⟨18609, by norm_num⟩, p := 207563, hp := Block18432.hp207563, r := 109096, t := 111461, hrt := by decide, hc1 := Block18432.hc1207563, hpExp := Block18432.hpExp207563, ht := by decide },
  { original := ⟨18610, by norm_num⟩, p := 207563, hp := Block18432.hp207563, r := 165997, t := 71417, hrt := by decide, hc1 := Block18432.hc1207563, hpExp := Block18432.hpExp207563, ht := by decide },
  { original := ⟨18611, by norm_num⟩, p := 207589, hp := Block18432.hp207589, r := 95055, t := 71530, hrt := by decide, hc1 := Block18432.hc1207589, hpExp := Block18432.hpExp207589, ht := by decide },
  { original := ⟨18612, by norm_num⟩, p := 207619, hp := Block18432.hp207619, r := 146035, t := 182050, hrt := by decide, hc1 := Block18432.hc1207619, hpExp := Block18432.hpExp207619, ht := by decide },
  { original := ⟨18613, by norm_num⟩, p := 207629, hp := Block18432.hp207629, r := 51824, t := 41525, hrt := by decide, hc1 := Block18432.hc1207629, hpExp := Block18432.hpExp207629, ht := by decide },
  { original := ⟨18614, by norm_num⟩, p := 207629, hp := Block18432.hp207629, r := 96324, t := 133890, hrt := by decide, hc1 := Block18432.hc1207629, hpExp := Block18432.hpExp207629, ht := by decide },
  { original := ⟨18615, by norm_num⟩, p := 207629, hp := Block18432.hp207629, r := 202703, t := 32214, hrt := by decide, hc1 := Block18432.hc1207629, hpExp := Block18432.hpExp207629, ht := by decide },
  { original := ⟨18616, by norm_num⟩, p := 207643, hp := Block18432.hp207643, r := 80033, t := 15780, hrt := by decide, hc1 := Block18432.hc1207643, hpExp := Block18432.hpExp207643, ht := by decide },
  { original := ⟨18617, by norm_num⟩, p := 207653, hp := Block18432.hp207653, r := 132927, t := 124313, hrt := by decide, hc1 := Block18432.hc1207653, hpExp := Block18432.hpExp207653, ht := by decide },
  { original := ⟨18618, by norm_num⟩, p := 207673, hp := Block18432.hp207673, r := 116615, t := 79058, hrt := by decide, hc1 := Block18432.hc1207673, hpExp := Block18432.hpExp207673, ht := by decide },
  { original := ⟨18619, by norm_num⟩, p := 207679, hp := Block18432.hp207679, r := 111984, t := 101742, hrt := by decide, hc1 := Block18432.hc1207679, hpExp := Block18432.hpExp207679, ht := by decide },
  { original := ⟨18620, by norm_num⟩, p := 207709, hp := Block18432.hp207709, r := 92011, t := 33454, hrt := by decide, hc1 := Block18432.hc1207709, hpExp := Block18432.hpExp207709, ht := by decide },
  { original := ⟨18621, by norm_num⟩, p := 207769, hp := Block18432.hp207769, r := 16992, t := 197780, hrt := by decide, hc1 := Block18432.hc1207769, hpExp := Block18432.hpExp207769, ht := by decide },
  { original := ⟨18622, by norm_num⟩, p := 207769, hp := Block18432.hp207769, r := 38503, t := 57727, hrt := by decide, hc1 := Block18432.hc1207769, hpExp := Block18432.hpExp207769, ht := by decide },
  { original := ⟨18623, by norm_num⟩, p := 207769, hp := Block18432.hp207769, r := 135459, t := 160031, hrt := by decide, hc1 := Block18432.hc1207769, hpExp := Block18432.hpExp207769, ht := by decide },
  { original := ⟨18624, by norm_num⟩, p := 207797, hp := Block18432.hp207797, r := 180771, t := 98463, hrt := by decide, hc1 := Block18432.hc1207797, hpExp := Block18432.hpExp207797, ht := by decide },
  { original := ⟨18625, by norm_num⟩, p := 207811, hp := Block18432.hp207811, r := 115876, t := 1209, hrt := by decide, hc1 := Block18432.hc1207811, hpExp := Block18432.hpExp207811, ht := by decide },
  { original := ⟨18626, by norm_num⟩, p := 207821, hp := Block18432.hp207821, r := 104910, t := 23133, hrt := by decide, hc1 := Block18432.hc1207821, hpExp := Block18432.hpExp207821, ht := by decide },
  { original := ⟨18627, by norm_num⟩, p := 207877, hp := Block18432.hp207877, r := 75449, t := 75674, hrt := by decide, hc1 := Block18432.hc1207877, hpExp := Block18432.hpExp207877, ht := by decide },
  { original := ⟨18628, by norm_num⟩, p := 207931, hp := Block18432.hp207931, r := 56292, t := 52720, hrt := by decide, hc1 := Block18432.hc1207931, hpExp := Block18432.hpExp207931, ht := by decide },
  { original := ⟨18629, by norm_num⟩, p := 207941, hp := Block18432.hp207941, r := 83994, t := 151157, hrt := by decide, hc1 := Block18432.hc1207941, hpExp := Block18432.hpExp207941, ht := by decide },
  { original := ⟨18630, by norm_num⟩, p := 207941, hp := Block18432.hp207941, r := 145133, t := 151638, hrt := by decide, hc1 := Block18432.hc1207941, hpExp := Block18432.hpExp207941, ht := by decide },
  { original := ⟨18631, by norm_num⟩, p := 207941, hp := Block18432.hp207941, r := 168132, t := 113087, hrt := by decide, hc1 := Block18432.hc1207941, hpExp := Block18432.hpExp207941, ht := by decide },
  { original := ⟨18632, by norm_num⟩, p := 207947, hp := Block18432.hp207947, r := 70519, t := 60880, hrt := by decide, hc1 := Block18432.hc1207947, hpExp := Block18432.hpExp207947, ht := by decide },
  { original := ⟨18633, by norm_num⟩, p := 207953, hp := Block18432.hp207953, r := 66459, t := 187552, hrt := by decide, hc1 := Block18432.hc1207953, hpExp := Block18432.hpExp207953, ht := by decide },
  { original := ⟨18634, by norm_num⟩, p := 207971, hp := Block18432.hp207971, r := 156813, t := 162947, hrt := by decide, hc1 := Block18432.hc1207971, hpExp := Block18432.hpExp207971, ht := by decide },
  { original := ⟨18635, by norm_num⟩, p := 207973, hp := Block18432.hp207973, r := 25022, t := 94977, hrt := by decide, hc1 := Block18432.hc1207973, hpExp := Block18432.hpExp207973, ht := by decide },
  { original := ⟨18636, by norm_num⟩, p := 207973, hp := Block18432.hp207973, r := 32432, t := 163282, hrt := by decide, hc1 := Block18432.hc1207973, hpExp := Block18432.hpExp207973, ht := by decide },
  { original := ⟨18637, by norm_num⟩, p := 207973, hp := Block18432.hp207973, r := 190625, t := 157687, hrt := by decide, hc1 := Block18432.hc1207973, hpExp := Block18432.hpExp207973, ht := by decide },
  { original := ⟨18638, by norm_num⟩, p := 207997, hp := Block18432.hp207997, r := 146174, t := 8114, hrt := by decide, hc1 := Block18432.hc1207997, hpExp := Block18432.hpExp207997, ht := by decide },
  { original := ⟨18639, by norm_num⟩, p := 208001, hp := Block18432.hp208001, r := 125378, t := 96616, hrt := by decide, hc1 := Block18432.hc1208001, hpExp := Block18432.hpExp208001, ht := by decide },
  { original := ⟨18640, by norm_num⟩, p := 208003, hp := Block18432.hp208003, r := 150284, t := 63920, hrt := by decide, hc1 := Block18432.hc1208003, hpExp := Block18432.hpExp208003, ht := by decide },
  { original := ⟨18641, by norm_num⟩, p := 208009, hp := Block18432.hp208009, r := 63198, t := 22224, hrt := by decide, hc1 := Block18432.hc1208009, hpExp := Block18432.hpExp208009, ht := by decide },
  { original := ⟨18642, by norm_num⟩, p := 208049, hp := Block18432.hp208049, r := 172576, t := 122134, hrt := by decide, hc1 := Block18432.hc1208049, hpExp := Block18432.hpExp208049, ht := by decide },
  { original := ⟨18643, by norm_num⟩, p := 208073, hp := Block18432.hp208073, r := 82334, t := 108859, hrt := by decide, hc1 := Block18432.hc1208073, hpExp := Block18432.hpExp208073, ht := by decide },
  { original := ⟨18644, by norm_num⟩, p := 208073, hp := Block18432.hp208073, r := 171289, t := 66476, hrt := by decide, hc1 := Block18432.hc1208073, hpExp := Block18432.hpExp208073, ht := by decide },
  { original := ⟨18645, by norm_num⟩, p := 208073, hp := Block18432.hp208073, r := 198912, t := 32738, hrt := by decide, hc1 := Block18432.hc1208073, hpExp := Block18432.hpExp208073, ht := by decide },
  { original := ⟨18646, by norm_num⟩, p := 208121, hp := Block18432.hp208121, r := 4973, t := 171951, hrt := by decide, hc1 := Block18432.hc1208121, hpExp := Block18432.hpExp208121, ht := by decide },
  { original := ⟨18647, by norm_num⟩, p := 208121, hp := Block18432.hp208121, r := 79447, t := 32626, hrt := by decide, hc1 := Block18432.hc1208121, hpExp := Block18432.hpExp208121, ht := by decide },
  { original := ⟨18648, by norm_num⟩, p := 208121, hp := Block18432.hp208121, r := 94831, t := 3544, hrt := by decide, hc1 := Block18432.hc1208121, hpExp := Block18432.hpExp208121, ht := by decide },
  { original := ⟨18649, by norm_num⟩, p := 208139, hp := Block18432.hp208139, r := 34558, t := 51368, hrt := by decide, hc1 := Block18432.hc1208139, hpExp := Block18432.hpExp208139, ht := by decide },
  { original := ⟨18650, by norm_num⟩, p := 208141, hp := Block18432.hp208141, r := 35700, t := 96957, hrt := by decide, hc1 := Block18432.hc1208141, hpExp := Block18432.hpExp208141, ht := by decide },
  { original := ⟨18651, by norm_num⟩, p := 208147, hp := Block18432.hp208147, r := 100584, t := 152510, hrt := by decide, hc1 := Block18432.hc1208147, hpExp := Block18432.hpExp208147, ht := by decide },
  { original := ⟨18652, by norm_num⟩, p := 208207, hp := Block18432.hp208207, r := 131621, t := 89015, hrt := by decide, hc1 := Block18432.hc1208207, hpExp := Block18432.hpExp208207, ht := by decide },
  { original := ⟨18653, by norm_num⟩, p := 208213, hp := Block18432.hp208213, r := 108236, t := 184290, hrt := by decide, hc1 := Block18432.hc1208213, hpExp := Block18432.hpExp208213, ht := by decide },
  { original := ⟨18654, by norm_num⟩, p := 208217, hp := Block18432.hp208217, r := 152661, t := 33154, hrt := by decide, hc1 := Block18432.hc1208217, hpExp := Block18432.hpExp208217, ht := by decide },
  { original := ⟨18655, by norm_num⟩, p := 208223, hp := Block18432.hp208223, r := 85969, t := 29071, hrt := by decide, hc1 := Block18432.hc1208223, hpExp := Block18432.hpExp208223, ht := by decide },
  { original := ⟨18656, by norm_num⟩, p := 208223, hp := Block18432.hp208223, r := 156205, t := 19354, hrt := by decide, hc1 := Block18432.hc1208223, hpExp := Block18432.hpExp208223, ht := by decide },
  { original := ⟨18657, by norm_num⟩, p := 208223, hp := Block18432.hp208223, r := 178633, t := 159798, hrt := by decide, hc1 := Block18432.hc1208223, hpExp := Block18432.hpExp208223, ht := by decide },
  { original := ⟨18658, by norm_num⟩, p := 208231, hp := Block18432.hp208231, r := 51466, t := 112653, hrt := by decide, hc1 := Block18432.hc1208231, hpExp := Block18432.hpExp208231, ht := by decide },
  { original := ⟨18659, by norm_num⟩, p := 208231, hp := Block18432.hp208231, r := 116088, t := 106140, hrt := by decide, hc1 := Block18432.hc1208231, hpExp := Block18432.hpExp208231, ht := by decide },
  { original := ⟨18660, by norm_num⟩, p := 208231, hp := Block18432.hp208231, r := 187259, t := 197669, hrt := by decide, hc1 := Block18432.hc1208231, hpExp := Block18432.hpExp208231, ht := by decide },
  { original := ⟨18661, by norm_num⟩, p := 208261, hp := Block18432.hp208261, r := 204733, t := 106386, hrt := by decide, hc1 := Block18432.hc1208261, hpExp := Block18432.hpExp208261, ht := by decide },
  { original := ⟨18662, by norm_num⟩, p := 208277, hp := Block18432.hp208277, r := 160843, t := 159473, hrt := by decide, hc1 := Block18432.hc1208277, hpExp := Block18432.hpExp208277, ht := by decide },
  { original := ⟨18663, by norm_num⟩, p := 208291, hp := Block18432.hp208291, r := 60305, t := 177770, hrt := by decide, hc1 := Block18432.hc1208291, hpExp := Block18432.hpExp208291, ht := by decide },
  { original := ⟨18664, by norm_num⟩, p := 208291, hp := Block18432.hp208291, r := 72069, t := 13200, hrt := by decide, hc1 := Block18432.hc1208291, hpExp := Block18432.hpExp208291, ht := by decide },
  { original := ⟨18665, by norm_num⟩, p := 208291, hp := Block18432.hp208291, r := 83373, t := 17321, hrt := by decide, hc1 := Block18432.hc1208291, hpExp := Block18432.hpExp208291, ht := by decide },
  { original := ⟨18666, by norm_num⟩, p := 208319, hp := Block18432.hp208319, r := 93102, t := 3012, hrt := by decide, hc1 := Block18432.hc1208319, hpExp := Block18432.hpExp208319, ht := by decide },
  { original := ⟨18667, by norm_num⟩, p := 208333, hp := Block18432.hp208333, r := 344, t := 152288, hrt := by decide, hc1 := Block18432.hc1208333, hpExp := Block18432.hpExp208333, ht := by decide },
  { original := ⟨18668, by norm_num⟩, p := 208379, hp := Block18432.hp208379, r := 39135, t := 174839, hrt := by decide, hc1 := Block18432.hc1208379, hpExp := Block18432.hpExp208379, ht := by decide },
  { original := ⟨18669, by norm_num⟩, p := 208387, hp := Block18432.hp208387, r := 163889, t := 53435, hrt := by decide, hc1 := Block18432.hc1208387, hpExp := Block18432.hpExp208387, ht := by decide },
  { original := ⟨18670, by norm_num⟩, p := 208387, hp := Block18432.hp208387, r := 195728, t := 61892, hrt := by decide, hc1 := Block18432.hc1208387, hpExp := Block18432.hpExp208387, ht := by decide },
  { original := ⟨18671, by norm_num⟩, p := 208387, hp := Block18432.hp208387, r := 200412, t := 93060, hrt := by decide, hc1 := Block18432.hc1208387, hpExp := Block18432.hpExp208387, ht := by decide },
  { original := ⟨18672, by norm_num⟩, p := 208393, hp := Block18432.hp208393, r := 27937, t := 169268, hrt := by decide, hc1 := Block18432.hc1208393, hpExp := Block18432.hpExp208393, ht := by decide },
  { original := ⟨18673, by norm_num⟩, p := 208409, hp := Block18432.hp208409, r := 2674, t := 23435, hrt := by decide, hc1 := Block18432.hc1208409, hpExp := Block18432.hpExp208409, ht := by decide },
  { original := ⟨18674, by norm_num⟩, p := 208409, hp := Block18432.hp208409, r := 20713, t := 129092, hrt := by decide, hc1 := Block18432.hc1208409, hpExp := Block18432.hpExp208409, ht := by decide },
  { original := ⟨18675, by norm_num⟩, p := 208409, hp := Block18432.hp208409, r := 191207, t := 55882, hrt := by decide, hc1 := Block18432.hc1208409, hpExp := Block18432.hpExp208409, ht := by decide },
  { original := ⟨18676, by norm_num⟩, p := 208463, hp := Block18432.hp208463, r := 59266, t := 65350, hrt := by decide, hc1 := Block18432.hc1208463, hpExp := Block18432.hpExp208463, ht := by decide },
  { original := ⟨18677, by norm_num⟩, p := 208489, hp := Block18432.hp208489, r := 29259, t := 201966, hrt := by decide, hc1 := Block18432.hc1208489, hpExp := Block18432.hpExp208489, ht := by decide },
  { original := ⟨18678, by norm_num⟩, p := 208489, hp := Block18432.hp208489, r := 119667, t := 61076, hrt := by decide, hc1 := Block18432.hc1208489, hpExp := Block18432.hpExp208489, ht := by decide },
  { original := ⟨18679, by norm_num⟩, p := 208489, hp := Block18432.hp208489, r := 150806, t := 153936, hrt := by decide, hc1 := Block18432.hc1208489, hpExp := Block18432.hpExp208489, ht := by decide },
  { original := ⟨18680, by norm_num⟩, p := 208499, hp := Block18432.hp208499, r := 51489, t := 72895, hrt := by decide, hc1 := Block18432.hc1208499, hpExp := Block18432.hpExp208499, ht := by decide },
  { original := ⟨18681, by norm_num⟩, p := 208501, hp := Block18432.hp208501, r := 78539, t := 16758, hrt := by decide, hc1 := Block18432.hc1208501, hpExp := Block18432.hpExp208501, ht := by decide },
  { original := ⟨18682, by norm_num⟩, p := 208511, hp := Block18432.hp208511, r := 63783, t := 128911, hrt := by decide, hc1 := Block18432.hc1208511, hpExp := Block18432.hpExp208511, ht := by decide },
  { original := ⟨18683, by norm_num⟩, p := 208511, hp := Block18432.hp208511, r := 191594, t := 110346, hrt := by decide, hc1 := Block18432.hc1208511, hpExp := Block18432.hpExp208511, ht := by decide },
  { original := ⟨18684, by norm_num⟩, p := 208511, hp := Block18432.hp208511, r := 201064, t := 177765, hrt := by decide, hc1 := Block18432.hc1208511, hpExp := Block18432.hpExp208511, ht := by decide },
  { original := ⟨18685, by norm_num⟩, p := 208513, hp := Block18432.hp208513, r := 31586, t := 84641, hrt := by decide, hc1 := Block18432.hc1208513, hpExp := Block18432.hpExp208513, ht := by decide },
  { original := ⟨18686, by norm_num⟩, p := 208519, hp := Block18432.hp208519, r := 6971, t := 59721, hrt := by decide, hc1 := Block18432.hc1208519, hpExp := Block18432.hpExp208519, ht := by decide },
  { original := ⟨18687, by norm_num⟩, p := 208519, hp := Block18432.hp208519, r := 46319, t := 168289, hrt := by decide, hc1 := Block18432.hc1208519, hpExp := Block18432.hpExp208519, ht := by decide },
  { original := ⟨18688, by norm_num⟩, p := 208519, hp := Block18432.hp208519, r := 99846, t := 189028, hrt := by decide, hc1 := Block18432.hc1208519, hpExp := Block18432.hpExp208519, ht := by decide },
  { original := ⟨18689, by norm_num⟩, p := 208577, hp := Block18432.hp208577, r := 19356, t := 182916, hrt := by decide, hc1 := Block18432.hc1208577, hpExp := Block18432.hpExp208577, ht := by decide },
  { original := ⟨18690, by norm_num⟩, p := 208577, hp := Block18432.hp208577, r := 109117, t := 84260, hrt := by decide, hc1 := Block18432.hc1208577, hpExp := Block18432.hpExp208577, ht := by decide },
  { original := ⟨18691, by norm_num⟩, p := 208577, hp := Block18432.hp208577, r := 180687, t := 149978, hrt := by decide, hc1 := Block18432.hc1208577, hpExp := Block18432.hpExp208577, ht := by decide },
  { original := ⟨18692, by norm_num⟩, p := 208589, hp := Block18432.hp208589, r := 107097, t := 39441, hrt := by decide, hc1 := Block18432.hc1208589, hpExp := Block18432.hpExp208589, ht := by decide },
  { original := ⟨18693, by norm_num⟩, p := 208591, hp := Block18432.hp208591, r := 16815, t := 70879, hrt := by decide, hc1 := Block18432.hc1208591, hpExp := Block18432.hpExp208591, ht := by decide },
  { original := ⟨18694, by norm_num⟩, p := 208591, hp := Block18432.hp208591, r := 20579, t := 105358, hrt := by decide, hc1 := Block18432.hc1208591, hpExp := Block18432.hpExp208591, ht := by decide },
  { original := ⟨18695, by norm_num⟩, p := 208591, hp := Block18432.hp208591, r := 68334, t := 32354, hrt := by decide, hc1 := Block18432.hc1208591, hpExp := Block18432.hpExp208591, ht := by decide },
  { original := ⟨18696, by norm_num⟩, p := 208627, hp := Block18432.hp208627, r := 202010, t := 11054, hrt := by decide, hc1 := Block18432.hc1208627, hpExp := Block18432.hpExp208627, ht := by decide },
  { original := ⟨18697, by norm_num⟩, p := 208657, hp := Block18432.hp208657, r := 14955, t := 59174, hrt := by decide, hc1 := Block18432.hc1208657, hpExp := Block18432.hpExp208657, ht := by decide },
  { original := ⟨18698, by norm_num⟩, p := 208673, hp := Block18432.hp208673, r := 119576, t := 129361, hrt := by decide, hc1 := Block18432.hc1208673, hpExp := Block18432.hpExp208673, ht := by decide },
  { original := ⟨18699, by norm_num⟩, p := 208687, hp := Block18432.hp208687, r := 96733, t := 152884, hrt := by decide, hc1 := Block18432.hc1208687, hpExp := Block18432.hpExp208687, ht := by decide },
  { original := ⟨18700, by norm_num⟩, p := 208721, hp := Block18432.hp208721, r := 185241, t := 33116, hrt := by decide, hc1 := Block18432.hc1208721, hpExp := Block18432.hpExp208721, ht := by decide },
  { original := ⟨18701, by norm_num⟩, p := 208729, hp := Block18432.hp208729, r := 121676, t := 91621, hrt := by decide, hc1 := Block18432.hc1208729, hpExp := Block18432.hpExp208729, ht := by decide },
  { original := ⟨18702, by norm_num⟩, p := 208739, hp := Block18432.hp208739, r := 81819, t := 41086, hrt := by decide, hc1 := Block18432.hc1208739, hpExp := Block18432.hpExp208739, ht := by decide },
  { original := ⟨18703, by norm_num⟩, p := 208759, hp := Block18432.hp208759, r := 169400, t := 107125, hrt := by decide, hc1 := Block18432.hc1208759, hpExp := Block18432.hpExp208759, ht := by decide },
  { original := ⟨18704, by norm_num⟩, p := 208807, hp := Block18432.hp208807, r := 133712, t := 120693, hrt := by decide, hc1 := Block18432.hc1208807, hpExp := Block18432.hpExp208807, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime18432 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert18432 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert18432_original : CertSeq 18432 cert18432 := by intro i; fin_cases i <;> rfl

theorem cert18432_rawRoot (i : Fin 256) : rawEval (cert18432 i).p (cert18432 i).r = 0 := by
  exact cert_rawRoot (cert18432 i)

@[simp] theorem prime18432_absNorm (i : Fin 256) :
    (prime18432 i).asIdeal.absNorm = (cert18432 i).p := by
  simp [prime18432]

@[simp] theorem prime18432_inertiaDeg (i : Fin 256) :
    (prime18432 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime18432]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert18432_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert18432_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18432_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18432_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
