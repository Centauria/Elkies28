import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block49664
theorem hp609107 : Nat.Prime 609107 := by norm_num
theorem hc1609107 : (K28Cubic.c1 : ZMod 609107) ≠ 0 := by decide
theorem hpExp609107 : ¬ 609107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609113 : Nat.Prime 609113 := by norm_num
theorem hc1609113 : (K28Cubic.c1 : ZMod 609113) ≠ 0 := by decide
theorem hpExp609113 : ¬ 609113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609143 : Nat.Prime 609143 := by norm_num
theorem hc1609143 : (K28Cubic.c1 : ZMod 609143) ≠ 0 := by decide
theorem hpExp609143 : ¬ 609143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609149 : Nat.Prime 609149 := by norm_num
theorem hc1609149 : (K28Cubic.c1 : ZMod 609149) ≠ 0 := by decide
theorem hpExp609149 : ¬ 609149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609163 : Nat.Prime 609163 := by norm_num
theorem hc1609163 : (K28Cubic.c1 : ZMod 609163) ≠ 0 := by decide
theorem hpExp609163 : ¬ 609163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609179 : Nat.Prime 609179 := by norm_num
theorem hc1609179 : (K28Cubic.c1 : ZMod 609179) ≠ 0 := by decide
theorem hpExp609179 : ¬ 609179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609209 : Nat.Prime 609209 := by norm_num
theorem hc1609209 : (K28Cubic.c1 : ZMod 609209) ≠ 0 := by decide
theorem hpExp609209 : ¬ 609209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609221 : Nat.Prime 609221 := by norm_num
theorem hc1609221 : (K28Cubic.c1 : ZMod 609221) ≠ 0 := by decide
theorem hpExp609221 : ¬ 609221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609227 : Nat.Prime 609227 := by norm_num
theorem hc1609227 : (K28Cubic.c1 : ZMod 609227) ≠ 0 := by decide
theorem hpExp609227 : ¬ 609227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609241 : Nat.Prime 609241 := by norm_num
theorem hc1609241 : (K28Cubic.c1 : ZMod 609241) ≠ 0 := by decide
theorem hpExp609241 : ¬ 609241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609269 : Nat.Prime 609269 := by norm_num
theorem hc1609269 : (K28Cubic.c1 : ZMod 609269) ≠ 0 := by decide
theorem hpExp609269 : ¬ 609269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609277 : Nat.Prime 609277 := by norm_num
theorem hc1609277 : (K28Cubic.c1 : ZMod 609277) ≠ 0 := by decide
theorem hpExp609277 : ¬ 609277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609289 : Nat.Prime 609289 := by norm_num
theorem hc1609289 : (K28Cubic.c1 : ZMod 609289) ≠ 0 := by decide
theorem hpExp609289 : ¬ 609289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609313 : Nat.Prime 609313 := by norm_num
theorem hc1609313 : (K28Cubic.c1 : ZMod 609313) ≠ 0 := by decide
theorem hpExp609313 : ¬ 609313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609337 : Nat.Prime 609337 := by norm_num
theorem hc1609337 : (K28Cubic.c1 : ZMod 609337) ≠ 0 := by decide
theorem hpExp609337 : ¬ 609337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609373 : Nat.Prime 609373 := by norm_num
theorem hc1609373 : (K28Cubic.c1 : ZMod 609373) ≠ 0 := by decide
theorem hpExp609373 : ¬ 609373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609379 : Nat.Prime 609379 := by norm_num
theorem hc1609379 : (K28Cubic.c1 : ZMod 609379) ≠ 0 := by decide
theorem hpExp609379 : ¬ 609379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609391 : Nat.Prime 609391 := by norm_num
theorem hc1609391 : (K28Cubic.c1 : ZMod 609391) ≠ 0 := by decide
theorem hpExp609391 : ¬ 609391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609407 : Nat.Prime 609407 := by norm_num
theorem hc1609407 : (K28Cubic.c1 : ZMod 609407) ≠ 0 := by decide
theorem hpExp609407 : ¬ 609407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609421 : Nat.Prime 609421 := by norm_num
theorem hc1609421 : (K28Cubic.c1 : ZMod 609421) ≠ 0 := by decide
theorem hpExp609421 : ¬ 609421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609437 : Nat.Prime 609437 := by norm_num
theorem hc1609437 : (K28Cubic.c1 : ZMod 609437) ≠ 0 := by decide
theorem hpExp609437 : ¬ 609437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609443 : Nat.Prime 609443 := by norm_num
theorem hc1609443 : (K28Cubic.c1 : ZMod 609443) ≠ 0 := by decide
theorem hpExp609443 : ¬ 609443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609461 : Nat.Prime 609461 := by norm_num
theorem hc1609461 : (K28Cubic.c1 : ZMod 609461) ≠ 0 := by decide
theorem hpExp609461 : ¬ 609461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609487 : Nat.Prime 609487 := by norm_num
theorem hc1609487 : (K28Cubic.c1 : ZMod 609487) ≠ 0 := by decide
theorem hpExp609487 : ¬ 609487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609503 : Nat.Prime 609503 := by norm_num
theorem hc1609503 : (K28Cubic.c1 : ZMod 609503) ≠ 0 := by decide
theorem hpExp609503 : ¬ 609503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609509 : Nat.Prime 609509 := by norm_num
theorem hc1609509 : (K28Cubic.c1 : ZMod 609509) ≠ 0 := by decide
theorem hpExp609509 : ¬ 609509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609527 : Nat.Prime 609527 := by norm_num
theorem hc1609527 : (K28Cubic.c1 : ZMod 609527) ≠ 0 := by decide
theorem hpExp609527 : ¬ 609527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609571 : Nat.Prime 609571 := by norm_num
theorem hc1609571 : (K28Cubic.c1 : ZMod 609571) ≠ 0 := by decide
theorem hpExp609571 : ¬ 609571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609593 : Nat.Prime 609593 := by norm_num
theorem hc1609593 : (K28Cubic.c1 : ZMod 609593) ≠ 0 := by decide
theorem hpExp609593 : ¬ 609593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609601 : Nat.Prime 609601 := by norm_num
theorem hc1609601 : (K28Cubic.c1 : ZMod 609601) ≠ 0 := by decide
theorem hpExp609601 : ¬ 609601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609607 : Nat.Prime 609607 := by norm_num
theorem hc1609607 : (K28Cubic.c1 : ZMod 609607) ≠ 0 := by decide
theorem hpExp609607 : ¬ 609607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609617 : Nat.Prime 609617 := by norm_num
theorem hc1609617 : (K28Cubic.c1 : ZMod 609617) ≠ 0 := by decide
theorem hpExp609617 : ¬ 609617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609619 : Nat.Prime 609619 := by norm_num
theorem hc1609619 : (K28Cubic.c1 : ZMod 609619) ≠ 0 := by decide
theorem hpExp609619 : ¬ 609619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609641 : Nat.Prime 609641 := by norm_num
theorem hc1609641 : (K28Cubic.c1 : ZMod 609641) ≠ 0 := by decide
theorem hpExp609641 : ¬ 609641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609673 : Nat.Prime 609673 := by norm_num
theorem hc1609673 : (K28Cubic.c1 : ZMod 609673) ≠ 0 := by decide
theorem hpExp609673 : ¬ 609673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609683 : Nat.Prime 609683 := by norm_num
theorem hc1609683 : (K28Cubic.c1 : ZMod 609683) ≠ 0 := by decide
theorem hpExp609683 : ¬ 609683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609701 : Nat.Prime 609701 := by norm_num
theorem hc1609701 : (K28Cubic.c1 : ZMod 609701) ≠ 0 := by decide
theorem hpExp609701 : ¬ 609701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609743 : Nat.Prime 609743 := by norm_num
theorem hc1609743 : (K28Cubic.c1 : ZMod 609743) ≠ 0 := by decide
theorem hpExp609743 : ¬ 609743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609751 : Nat.Prime 609751 := by norm_num
theorem hc1609751 : (K28Cubic.c1 : ZMod 609751) ≠ 0 := by decide
theorem hpExp609751 : ¬ 609751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609757 : Nat.Prime 609757 := by norm_num
theorem hc1609757 : (K28Cubic.c1 : ZMod 609757) ≠ 0 := by decide
theorem hpExp609757 : ¬ 609757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609781 : Nat.Prime 609781 := by norm_num
theorem hc1609781 : (K28Cubic.c1 : ZMod 609781) ≠ 0 := by decide
theorem hpExp609781 : ¬ 609781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609803 : Nat.Prime 609803 := by norm_num
theorem hc1609803 : (K28Cubic.c1 : ZMod 609803) ≠ 0 := by decide
theorem hpExp609803 : ¬ 609803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609809 : Nat.Prime 609809 := by norm_num
theorem hc1609809 : (K28Cubic.c1 : ZMod 609809) ≠ 0 := by decide
theorem hpExp609809 : ¬ 609809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609821 : Nat.Prime 609821 := by norm_num
theorem hc1609821 : (K28Cubic.c1 : ZMod 609821) ≠ 0 := by decide
theorem hpExp609821 : ¬ 609821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609859 : Nat.Prime 609859 := by norm_num
theorem hc1609859 : (K28Cubic.c1 : ZMod 609859) ≠ 0 := by decide
theorem hpExp609859 : ¬ 609859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609887 : Nat.Prime 609887 := by norm_num
theorem hc1609887 : (K28Cubic.c1 : ZMod 609887) ≠ 0 := by decide
theorem hpExp609887 : ¬ 609887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609907 : Nat.Prime 609907 := by norm_num
theorem hc1609907 : (K28Cubic.c1 : ZMod 609907) ≠ 0 := by decide
theorem hpExp609907 : ¬ 609907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609913 : Nat.Prime 609913 := by norm_num
theorem hc1609913 : (K28Cubic.c1 : ZMod 609913) ≠ 0 := by decide
theorem hpExp609913 : ¬ 609913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609923 : Nat.Prime 609923 := by norm_num
theorem hc1609923 : (K28Cubic.c1 : ZMod 609923) ≠ 0 := by decide
theorem hpExp609923 : ¬ 609923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609929 : Nat.Prime 609929 := by norm_num
theorem hc1609929 : (K28Cubic.c1 : ZMod 609929) ≠ 0 := by decide
theorem hpExp609929 : ¬ 609929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609979 : Nat.Prime 609979 := by norm_num
theorem hc1609979 : (K28Cubic.c1 : ZMod 609979) ≠ 0 := by decide
theorem hpExp609979 : ¬ 609979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609989 : Nat.Prime 609989 := by norm_num
theorem hc1609989 : (K28Cubic.c1 : ZMod 609989) ≠ 0 := by decide
theorem hpExp609989 : ¬ 609989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp609991 : Nat.Prime 609991 := by norm_num
theorem hc1609991 : (K28Cubic.c1 : ZMod 609991) ≠ 0 := by decide
theorem hpExp609991 : ¬ 609991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 609991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610031 : Nat.Prime 610031 := by norm_num
theorem hc1610031 : (K28Cubic.c1 : ZMod 610031) ≠ 0 := by decide
theorem hpExp610031 : ¬ 610031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610063 : Nat.Prime 610063 := by norm_num
theorem hc1610063 : (K28Cubic.c1 : ZMod 610063) ≠ 0 := by decide
theorem hpExp610063 : ¬ 610063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610081 : Nat.Prime 610081 := by norm_num
theorem hc1610081 : (K28Cubic.c1 : ZMod 610081) ≠ 0 := by decide
theorem hpExp610081 : ¬ 610081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610163 : Nat.Prime 610163 := by norm_num
theorem hc1610163 : (K28Cubic.c1 : ZMod 610163) ≠ 0 := by decide
theorem hpExp610163 : ¬ 610163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610187 : Nat.Prime 610187 := by norm_num
theorem hc1610187 : (K28Cubic.c1 : ZMod 610187) ≠ 0 := by decide
theorem hpExp610187 : ¬ 610187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610199 : Nat.Prime 610199 := by norm_num
theorem hc1610199 : (K28Cubic.c1 : ZMod 610199) ≠ 0 := by decide
theorem hpExp610199 : ¬ 610199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610219 : Nat.Prime 610219 := by norm_num
theorem hc1610219 : (K28Cubic.c1 : ZMod 610219) ≠ 0 := by decide
theorem hpExp610219 : ¬ 610219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610271 : Nat.Prime 610271 := by norm_num
theorem hc1610271 : (K28Cubic.c1 : ZMod 610271) ≠ 0 := by decide
theorem hpExp610271 : ¬ 610271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610279 : Nat.Prime 610279 := by norm_num
theorem hc1610279 : (K28Cubic.c1 : ZMod 610279) ≠ 0 := by decide
theorem hpExp610279 : ¬ 610279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610289 : Nat.Prime 610289 := by norm_num
theorem hc1610289 : (K28Cubic.c1 : ZMod 610289) ≠ 0 := by decide
theorem hpExp610289 : ¬ 610289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610301 : Nat.Prime 610301 := by norm_num
theorem hc1610301 : (K28Cubic.c1 : ZMod 610301) ≠ 0 := by decide
theorem hpExp610301 : ¬ 610301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610327 : Nat.Prime 610327 := by norm_num
theorem hc1610327 : (K28Cubic.c1 : ZMod 610327) ≠ 0 := by decide
theorem hpExp610327 : ¬ 610327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610331 : Nat.Prime 610331 := by norm_num
theorem hc1610331 : (K28Cubic.c1 : ZMod 610331) ≠ 0 := by decide
theorem hpExp610331 : ¬ 610331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610339 : Nat.Prime 610339 := by norm_num
theorem hc1610339 : (K28Cubic.c1 : ZMod 610339) ≠ 0 := by decide
theorem hpExp610339 : ¬ 610339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610391 : Nat.Prime 610391 := by norm_num
theorem hc1610391 : (K28Cubic.c1 : ZMod 610391) ≠ 0 := by decide
theorem hpExp610391 : ¬ 610391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610409 : Nat.Prime 610409 := by norm_num
theorem hc1610409 : (K28Cubic.c1 : ZMod 610409) ≠ 0 := by decide
theorem hpExp610409 : ¬ 610409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610439 : Nat.Prime 610439 := by norm_num
theorem hc1610439 : (K28Cubic.c1 : ZMod 610439) ≠ 0 := by decide
theorem hpExp610439 : ¬ 610439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610457 : Nat.Prime 610457 := by norm_num
theorem hc1610457 : (K28Cubic.c1 : ZMod 610457) ≠ 0 := by decide
theorem hpExp610457 : ¬ 610457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610469 : Nat.Prime 610469 := by norm_num
theorem hc1610469 : (K28Cubic.c1 : ZMod 610469) ≠ 0 := by decide
theorem hpExp610469 : ¬ 610469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610501 : Nat.Prime 610501 := by norm_num
theorem hc1610501 : (K28Cubic.c1 : ZMod 610501) ≠ 0 := by decide
theorem hpExp610501 : ¬ 610501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610567 : Nat.Prime 610567 := by norm_num
theorem hc1610567 : (K28Cubic.c1 : ZMod 610567) ≠ 0 := by decide
theorem hpExp610567 : ¬ 610567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610579 : Nat.Prime 610579 := by norm_num
theorem hc1610579 : (K28Cubic.c1 : ZMod 610579) ≠ 0 := by decide
theorem hpExp610579 : ¬ 610579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610583 : Nat.Prime 610583 := by norm_num
theorem hc1610583 : (K28Cubic.c1 : ZMod 610583) ≠ 0 := by decide
theorem hpExp610583 : ¬ 610583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610619 : Nat.Prime 610619 := by norm_num
theorem hc1610619 : (K28Cubic.c1 : ZMod 610619) ≠ 0 := by decide
theorem hpExp610619 : ¬ 610619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610651 : Nat.Prime 610651 := by norm_num
theorem hc1610651 : (K28Cubic.c1 : ZMod 610651) ≠ 0 := by decide
theorem hpExp610651 : ¬ 610651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610661 : Nat.Prime 610661 := by norm_num
theorem hc1610661 : (K28Cubic.c1 : ZMod 610661) ≠ 0 := by decide
theorem hpExp610661 : ¬ 610661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610667 : Nat.Prime 610667 := by norm_num
theorem hc1610667 : (K28Cubic.c1 : ZMod 610667) ≠ 0 := by decide
theorem hpExp610667 : ¬ 610667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610699 : Nat.Prime 610699 := by norm_num
theorem hc1610699 : (K28Cubic.c1 : ZMod 610699) ≠ 0 := by decide
theorem hpExp610699 : ¬ 610699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610703 : Nat.Prime 610703 := by norm_num
theorem hc1610703 : (K28Cubic.c1 : ZMod 610703) ≠ 0 := by decide
theorem hpExp610703 : ¬ 610703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610721 : Nat.Prime 610721 := by norm_num
theorem hc1610721 : (K28Cubic.c1 : ZMod 610721) ≠ 0 := by decide
theorem hpExp610721 : ¬ 610721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610733 : Nat.Prime 610733 := by norm_num
theorem hc1610733 : (K28Cubic.c1 : ZMod 610733) ≠ 0 := by decide
theorem hpExp610733 : ¬ 610733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610739 : Nat.Prime 610739 := by norm_num
theorem hc1610739 : (K28Cubic.c1 : ZMod 610739) ≠ 0 := by decide
theorem hpExp610739 : ¬ 610739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610781 : Nat.Prime 610781 := by norm_num
theorem hc1610781 : (K28Cubic.c1 : ZMod 610781) ≠ 0 := by decide
theorem hpExp610781 : ¬ 610781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610787 : Nat.Prime 610787 := by norm_num
theorem hc1610787 : (K28Cubic.c1 : ZMod 610787) ≠ 0 := by decide
theorem hpExp610787 : ¬ 610787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610801 : Nat.Prime 610801 := by norm_num
theorem hc1610801 : (K28Cubic.c1 : ZMod 610801) ≠ 0 := by decide
theorem hpExp610801 : ¬ 610801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610817 : Nat.Prime 610817 := by norm_num
theorem hc1610817 : (K28Cubic.c1 : ZMod 610817) ≠ 0 := by decide
theorem hpExp610817 : ¬ 610817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610837 : Nat.Prime 610837 := by norm_num
theorem hc1610837 : (K28Cubic.c1 : ZMod 610837) ≠ 0 := by decide
theorem hpExp610837 : ¬ 610837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610843 : Nat.Prime 610843 := by norm_num
theorem hc1610843 : (K28Cubic.c1 : ZMod 610843) ≠ 0 := by decide
theorem hpExp610843 : ¬ 610843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610847 : Nat.Prime 610847 := by norm_num
theorem hc1610847 : (K28Cubic.c1 : ZMod 610847) ≠ 0 := by decide
theorem hpExp610847 : ¬ 610847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610849 : Nat.Prime 610849 := by norm_num
theorem hc1610849 : (K28Cubic.c1 : ZMod 610849) ≠ 0 := by decide
theorem hpExp610849 : ¬ 610849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610879 : Nat.Prime 610879 := by norm_num
theorem hc1610879 : (K28Cubic.c1 : ZMod 610879) ≠ 0 := by decide
theorem hpExp610879 : ¬ 610879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610891 : Nat.Prime 610891 := by norm_num
theorem hc1610891 : (K28Cubic.c1 : ZMod 610891) ≠ 0 := by decide
theorem hpExp610891 : ¬ 610891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610913 : Nat.Prime 610913 := by norm_num
theorem hc1610913 : (K28Cubic.c1 : ZMod 610913) ≠ 0 := by decide
theorem hpExp610913 : ¬ 610913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610921 : Nat.Prime 610921 := by norm_num
theorem hc1610921 : (K28Cubic.c1 : ZMod 610921) ≠ 0 := by decide
theorem hpExp610921 : ¬ 610921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610933 : Nat.Prime 610933 := by norm_num
theorem hc1610933 : (K28Cubic.c1 : ZMod 610933) ≠ 0 := by decide
theorem hpExp610933 : ¬ 610933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610957 : Nat.Prime 610957 := by norm_num
theorem hc1610957 : (K28Cubic.c1 : ZMod 610957) ≠ 0 := by decide
theorem hpExp610957 : ¬ 610957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610969 : Nat.Prime 610969 := by norm_num
theorem hc1610969 : (K28Cubic.c1 : ZMod 610969) ≠ 0 := by decide
theorem hpExp610969 : ¬ 610969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp610993 : Nat.Prime 610993 := by norm_num
theorem hc1610993 : (K28Cubic.c1 : ZMod 610993) ≠ 0 := by decide
theorem hpExp610993 : ¬ 610993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 610993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611011 : Nat.Prime 611011 := by norm_num
theorem hc1611011 : (K28Cubic.c1 : ZMod 611011) ≠ 0 := by decide
theorem hpExp611011 : ¬ 611011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611069 : Nat.Prime 611069 := by norm_num
theorem hc1611069 : (K28Cubic.c1 : ZMod 611069) ≠ 0 := by decide
theorem hpExp611069 : ¬ 611069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611071 : Nat.Prime 611071 := by norm_num
theorem hc1611071 : (K28Cubic.c1 : ZMod 611071) ≠ 0 := by decide
theorem hpExp611071 : ¬ 611071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611081 : Nat.Prime 611081 := by norm_num
theorem hc1611081 : (K28Cubic.c1 : ZMod 611081) ≠ 0 := by decide
theorem hpExp611081 : ¬ 611081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611101 : Nat.Prime 611101 := by norm_num
theorem hc1611101 : (K28Cubic.c1 : ZMod 611101) ≠ 0 := by decide
theorem hpExp611101 : ¬ 611101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611113 : Nat.Prime 611113 := by norm_num
theorem hc1611113 : (K28Cubic.c1 : ZMod 611113) ≠ 0 := by decide
theorem hpExp611113 : ¬ 611113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611213 : Nat.Prime 611213 := by norm_num
theorem hc1611213 : (K28Cubic.c1 : ZMod 611213) ≠ 0 := by decide
theorem hpExp611213 : ¬ 611213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611257 : Nat.Prime 611257 := by norm_num
theorem hc1611257 : (K28Cubic.c1 : ZMod 611257) ≠ 0 := by decide
theorem hpExp611257 : ¬ 611257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611323 : Nat.Prime 611323 := by norm_num
theorem hc1611323 : (K28Cubic.c1 : ZMod 611323) ≠ 0 := by decide
theorem hpExp611323 : ¬ 611323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611333 : Nat.Prime 611333 := by norm_num
theorem hc1611333 : (K28Cubic.c1 : ZMod 611333) ≠ 0 := by decide
theorem hpExp611333 : ¬ 611333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611389 : Nat.Prime 611389 := by norm_num
theorem hc1611389 : (K28Cubic.c1 : ZMod 611389) ≠ 0 := by decide
theorem hpExp611389 : ¬ 611389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611393 : Nat.Prime 611393 := by norm_num
theorem hc1611393 : (K28Cubic.c1 : ZMod 611393) ≠ 0 := by decide
theorem hpExp611393 : ¬ 611393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611411 : Nat.Prime 611411 := by norm_num
theorem hc1611411 : (K28Cubic.c1 : ZMod 611411) ≠ 0 := by decide
theorem hpExp611411 : ¬ 611411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611419 : Nat.Prime 611419 := by norm_num
theorem hc1611419 : (K28Cubic.c1 : ZMod 611419) ≠ 0 := by decide
theorem hpExp611419 : ¬ 611419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611441 : Nat.Prime 611441 := by norm_num
theorem hc1611441 : (K28Cubic.c1 : ZMod 611441) ≠ 0 := by decide
theorem hpExp611441 : ¬ 611441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611453 : Nat.Prime 611453 := by norm_num
theorem hc1611453 : (K28Cubic.c1 : ZMod 611453) ≠ 0 := by decide
theorem hpExp611453 : ¬ 611453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611459 : Nat.Prime 611459 := by norm_num
theorem hc1611459 : (K28Cubic.c1 : ZMod 611459) ≠ 0 := by decide
theorem hpExp611459 : ¬ 611459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611467 : Nat.Prime 611467 := by norm_num
theorem hc1611467 : (K28Cubic.c1 : ZMod 611467) ≠ 0 := by decide
theorem hpExp611467 : ¬ 611467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611483 : Nat.Prime 611483 := by norm_num
theorem hc1611483 : (K28Cubic.c1 : ZMod 611483) ≠ 0 := by decide
theorem hpExp611483 : ¬ 611483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611531 : Nat.Prime 611531 := by norm_num
theorem hc1611531 : (K28Cubic.c1 : ZMod 611531) ≠ 0 := by decide
theorem hpExp611531 : ¬ 611531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611549 : Nat.Prime 611549 := by norm_num
theorem hc1611549 : (K28Cubic.c1 : ZMod 611549) ≠ 0 := by decide
theorem hpExp611549 : ¬ 611549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611551 : Nat.Prime 611551 := by norm_num
theorem hc1611551 : (K28Cubic.c1 : ZMod 611551) ≠ 0 := by decide
theorem hpExp611551 : ¬ 611551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611557 : Nat.Prime 611557 := by norm_num
theorem hc1611557 : (K28Cubic.c1 : ZMod 611557) ≠ 0 := by decide
theorem hpExp611557 : ¬ 611557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611561 : Nat.Prime 611561 := by norm_num
theorem hc1611561 : (K28Cubic.c1 : ZMod 611561) ≠ 0 := by decide
theorem hpExp611561 : ¬ 611561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611603 : Nat.Prime 611603 := by norm_num
theorem hc1611603 : (K28Cubic.c1 : ZMod 611603) ≠ 0 := by decide
theorem hpExp611603 : ¬ 611603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611641 : Nat.Prime 611641 := by norm_num
theorem hc1611641 : (K28Cubic.c1 : ZMod 611641) ≠ 0 := by decide
theorem hpExp611641 : ¬ 611641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611657 : Nat.Prime 611657 := by norm_num
theorem hc1611657 : (K28Cubic.c1 : ZMod 611657) ≠ 0 := by decide
theorem hpExp611657 : ¬ 611657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611693 : Nat.Prime 611693 := by norm_num
theorem hc1611693 : (K28Cubic.c1 : ZMod 611693) ≠ 0 := by decide
theorem hpExp611693 : ¬ 611693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611707 : Nat.Prime 611707 := by norm_num
theorem hc1611707 : (K28Cubic.c1 : ZMod 611707) ≠ 0 := by decide
theorem hpExp611707 : ¬ 611707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611729 : Nat.Prime 611729 := by norm_num
theorem hc1611729 : (K28Cubic.c1 : ZMod 611729) ≠ 0 := by decide
theorem hpExp611729 : ¬ 611729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611753 : Nat.Prime 611753 := by norm_num
theorem hc1611753 : (K28Cubic.c1 : ZMod 611753) ≠ 0 := by decide
theorem hpExp611753 : ¬ 611753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611801 : Nat.Prime 611801 := by norm_num
theorem hc1611801 : (K28Cubic.c1 : ZMod 611801) ≠ 0 := by decide
theorem hpExp611801 : ¬ 611801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611803 : Nat.Prime 611803 := by norm_num
theorem hc1611803 : (K28Cubic.c1 : ZMod 611803) ≠ 0 := by decide
theorem hpExp611803 : ¬ 611803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611827 : Nat.Prime 611827 := by norm_num
theorem hc1611827 : (K28Cubic.c1 : ZMod 611827) ≠ 0 := by decide
theorem hpExp611827 : ¬ 611827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611833 : Nat.Prime 611833 := by norm_num
theorem hc1611833 : (K28Cubic.c1 : ZMod 611833) ≠ 0 := by decide
theorem hpExp611833 : ¬ 611833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611879 : Nat.Prime 611879 := by norm_num
theorem hc1611879 : (K28Cubic.c1 : ZMod 611879) ≠ 0 := by decide
theorem hpExp611879 : ¬ 611879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611887 : Nat.Prime 611887 := by norm_num
theorem hc1611887 : (K28Cubic.c1 : ZMod 611887) ≠ 0 := by decide
theorem hpExp611887 : ¬ 611887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611903 : Nat.Prime 611903 := by norm_num
theorem hc1611903 : (K28Cubic.c1 : ZMod 611903) ≠ 0 := by decide
theorem hpExp611903 : ¬ 611903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611921 : Nat.Prime 611921 := by norm_num
theorem hc1611921 : (K28Cubic.c1 : ZMod 611921) ≠ 0 := by decide
theorem hpExp611921 : ¬ 611921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611939 : Nat.Prime 611939 := by norm_num
theorem hc1611939 : (K28Cubic.c1 : ZMod 611939) ≠ 0 := by decide
theorem hpExp611939 : ¬ 611939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611957 : Nat.Prime 611957 := by norm_num
theorem hc1611957 : (K28Cubic.c1 : ZMod 611957) ≠ 0 := by decide
theorem hpExp611957 : ¬ 611957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611969 : Nat.Prime 611969 := by norm_num
theorem hc1611969 : (K28Cubic.c1 : ZMod 611969) ≠ 0 := by decide
theorem hpExp611969 : ¬ 611969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611977 : Nat.Prime 611977 := by norm_num
theorem hc1611977 : (K28Cubic.c1 : ZMod 611977) ≠ 0 := by decide
theorem hpExp611977 : ¬ 611977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611993 : Nat.Prime 611993 := by norm_num
theorem hc1611993 : (K28Cubic.c1 : ZMod 611993) ≠ 0 := by decide
theorem hpExp611993 : ¬ 611993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp611999 : Nat.Prime 611999 := by norm_num
theorem hc1611999 : (K28Cubic.c1 : ZMod 611999) ≠ 0 := by decide
theorem hpExp611999 : ¬ 611999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 611999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612023 : Nat.Prime 612023 := by norm_num
theorem hc1612023 : (K28Cubic.c1 : ZMod 612023) ≠ 0 := by decide
theorem hpExp612023 : ¬ 612023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612037 : Nat.Prime 612037 := by norm_num
theorem hc1612037 : (K28Cubic.c1 : ZMod 612037) ≠ 0 := by decide
theorem hpExp612037 : ¬ 612037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612041 : Nat.Prime 612041 := by norm_num
theorem hc1612041 : (K28Cubic.c1 : ZMod 612041) ≠ 0 := by decide
theorem hpExp612041 : ¬ 612041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612049 : Nat.Prime 612049 := by norm_num
theorem hc1612049 : (K28Cubic.c1 : ZMod 612049) ≠ 0 := by decide
theorem hpExp612049 : ¬ 612049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612061 : Nat.Prime 612061 := by norm_num
theorem hc1612061 : (K28Cubic.c1 : ZMod 612061) ≠ 0 := by decide
theorem hpExp612061 : ¬ 612061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612071 : Nat.Prime 612071 := by norm_num
theorem hc1612071 : (K28Cubic.c1 : ZMod 612071) ≠ 0 := by decide
theorem hpExp612071 : ¬ 612071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612083 : Nat.Prime 612083 := by norm_num
theorem hc1612083 : (K28Cubic.c1 : ZMod 612083) ≠ 0 := by decide
theorem hpExp612083 : ¬ 612083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612113 : Nat.Prime 612113 := by norm_num
theorem hc1612113 : (K28Cubic.c1 : ZMod 612113) ≠ 0 := by decide
theorem hpExp612113 : ¬ 612113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612133 : Nat.Prime 612133 := by norm_num
theorem hc1612133 : (K28Cubic.c1 : ZMod 612133) ≠ 0 := by decide
theorem hpExp612133 : ¬ 612133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612137 : Nat.Prime 612137 := by norm_num
theorem hc1612137 : (K28Cubic.c1 : ZMod 612137) ≠ 0 := by decide
theorem hpExp612137 : ¬ 612137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612173 : Nat.Prime 612173 := by norm_num
theorem hc1612173 : (K28Cubic.c1 : ZMod 612173) ≠ 0 := by decide
theorem hpExp612173 : ¬ 612173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612181 : Nat.Prime 612181 := by norm_num
theorem hc1612181 : (K28Cubic.c1 : ZMod 612181) ≠ 0 := by decide
theorem hpExp612181 : ¬ 612181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612217 : Nat.Prime 612217 := by norm_num
theorem hc1612217 : (K28Cubic.c1 : ZMod 612217) ≠ 0 := by decide
theorem hpExp612217 : ¬ 612217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612223 : Nat.Prime 612223 := by norm_num
theorem hc1612223 : (K28Cubic.c1 : ZMod 612223) ≠ 0 := by decide
theorem hpExp612223 : ¬ 612223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612263 : Nat.Prime 612263 := by norm_num
theorem hc1612263 : (K28Cubic.c1 : ZMod 612263) ≠ 0 := by decide
theorem hpExp612263 : ¬ 612263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612301 : Nat.Prime 612301 := by norm_num
theorem hc1612301 : (K28Cubic.c1 : ZMod 612301) ≠ 0 := by decide
theorem hpExp612301 : ¬ 612301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612307 : Nat.Prime 612307 := by norm_num
theorem hc1612307 : (K28Cubic.c1 : ZMod 612307) ≠ 0 := by decide
theorem hpExp612307 : ¬ 612307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp612317 : Nat.Prime 612317 := by norm_num
theorem hc1612317 : (K28Cubic.c1 : ZMod 612317) ≠ 0 := by decide
theorem hpExp612317 : ¬ 612317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 612317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block49664

/-- Raw-root certificates 49664 through 49919; original columns are stored explicitly. -/
def cert49664 : Fin 256 → RootCert := ![
  { original := ⟨49681, by norm_num⟩, p := 609107, hp := Block49664.hp609107, r := 214809, t := 138306, hrt := by decide, hc1 := Block49664.hc1609107, hpExp := Block49664.hpExp609107, ht := by decide },
  { original := ⟨49682, by norm_num⟩, p := 609113, hp := Block49664.hp609113, r := 36166, t := 92249, hrt := by decide, hc1 := Block49664.hc1609113, hpExp := Block49664.hpExp609113, ht := by decide },
  { original := ⟨49683, by norm_num⟩, p := 609143, hp := Block49664.hp609143, r := 44382, t := 272263, hrt := by decide, hc1 := Block49664.hc1609143, hpExp := Block49664.hpExp609143, ht := by decide },
  { original := ⟨49684, by norm_num⟩, p := 609143, hp := Block49664.hp609143, r := 238090, t := 347109, hrt := by decide, hc1 := Block49664.hc1609143, hpExp := Block49664.hpExp609143, ht := by decide },
  { original := ⟨49685, by norm_num⟩, p := 609143, hp := Block49664.hp609143, r := 365575, t := 598914, hrt := by decide, hc1 := Block49664.hc1609143, hpExp := Block49664.hpExp609143, ht := by decide },
  { original := ⟨49686, by norm_num⟩, p := 609149, hp := Block49664.hp609149, r := 382876, t := 397353, hrt := by decide, hc1 := Block49664.hc1609149, hpExp := Block49664.hpExp609149, ht := by decide },
  { original := ⟨49687, by norm_num⟩, p := 609163, hp := Block49664.hp609163, r := 478706, t := 192748, hrt := by decide, hc1 := Block49664.hc1609163, hpExp := Block49664.hpExp609163, ht := by decide },
  { original := ⟨49688, by norm_num⟩, p := 609179, hp := Block49664.hp609179, r := 74135, t := 402305, hrt := by decide, hc1 := Block49664.hc1609179, hpExp := Block49664.hpExp609179, ht := by decide },
  { original := ⟨49689, by norm_num⟩, p := 609209, hp := Block49664.hp609209, r := 26493, t := 150282, hrt := by decide, hc1 := Block49664.hc1609209, hpExp := Block49664.hpExp609209, ht := by decide },
  { original := ⟨49690, by norm_num⟩, p := 609209, hp := Block49664.hp609209, r := 56433, t := 59762, hrt := by decide, hc1 := Block49664.hc1609209, hpExp := Block49664.hpExp609209, ht := by decide },
  { original := ⟨49691, by norm_num⟩, p := 609209, hp := Block49664.hp609209, r := 155095, t := 399165, hrt := by decide, hc1 := Block49664.hc1609209, hpExp := Block49664.hpExp609209, ht := by decide },
  { original := ⟨49692, by norm_num⟩, p := 609221, hp := Block49664.hp609221, r := 285549, t := 483193, hrt := by decide, hc1 := Block49664.hc1609221, hpExp := Block49664.hpExp609221, ht := by decide },
  { original := ⟨49693, by norm_num⟩, p := 609227, hp := Block49664.hp609227, r := 559917, t := 36558, hrt := by decide, hc1 := Block49664.hc1609227, hpExp := Block49664.hpExp609227, ht := by decide },
  { original := ⟨49694, by norm_num⟩, p := 609241, hp := Block49664.hp609241, r := 305404, t := 58418, hrt := by decide, hc1 := Block49664.hc1609241, hpExp := Block49664.hpExp609241, ht := by decide },
  { original := ⟨49695, by norm_num⟩, p := 609241, hp := Block49664.hp609241, r := 322787, t := 416329, hrt := by decide, hc1 := Block49664.hc1609241, hpExp := Block49664.hpExp609241, ht := by decide },
  { original := ⟨49696, by norm_num⟩, p := 609241, hp := Block49664.hp609241, r := 594492, t := 134494, hrt := by decide, hc1 := Block49664.hc1609241, hpExp := Block49664.hpExp609241, ht := by decide },
  { original := ⟨49697, by norm_num⟩, p := 609269, hp := Block49664.hp609269, r := 309140, t := 594487, hrt := by decide, hc1 := Block49664.hc1609269, hpExp := Block49664.hpExp609269, ht := by decide },
  { original := ⟨49698, by norm_num⟩, p := 609277, hp := Block49664.hp609277, r := 91475, t := 55428, hrt := by decide, hc1 := Block49664.hc1609277, hpExp := Block49664.hpExp609277, ht := by decide },
  { original := ⟨49699, by norm_num⟩, p := 609289, hp := Block49664.hp609289, r := 224608, t := 398535, hrt := by decide, hc1 := Block49664.hc1609289, hpExp := Block49664.hpExp609289, ht := by decide },
  { original := ⟨49700, by norm_num⟩, p := 609289, hp := Block49664.hp609289, r := 244920, t := 378861, hrt := by decide, hc1 := Block49664.hc1609289, hpExp := Block49664.hpExp609289, ht := by decide },
  { original := ⟨49701, by norm_num⟩, p := 609289, hp := Block49664.hp609289, r := 493801, t := 441182, hrt := by decide, hc1 := Block49664.hc1609289, hpExp := Block49664.hpExp609289, ht := by decide },
  { original := ⟨49702, by norm_num⟩, p := 609313, hp := Block49664.hp609313, r := 292499, t := 160791, hrt := by decide, hc1 := Block49664.hc1609313, hpExp := Block49664.hpExp609313, ht := by decide },
  { original := ⟨49703, by norm_num⟩, p := 609337, hp := Block49664.hp609337, r := 79056, t := 278504, hrt := by decide, hc1 := Block49664.hc1609337, hpExp := Block49664.hpExp609337, ht := by decide },
  { original := ⟨49704, by norm_num⟩, p := 609337, hp := Block49664.hp609337, r := 203147, t := 329584, hrt := by decide, hc1 := Block49664.hc1609337, hpExp := Block49664.hpExp609337, ht := by decide },
  { original := ⟨49705, by norm_num⟩, p := 609337, hp := Block49664.hp609337, r := 345101, t := 1249, hrt := by decide, hc1 := Block49664.hc1609337, hpExp := Block49664.hpExp609337, ht := by decide },
  { original := ⟨49706, by norm_num⟩, p := 609373, hp := Block49664.hp609373, r := 530003, t := 386873, hrt := by decide, hc1 := Block49664.hc1609373, hpExp := Block49664.hpExp609373, ht := by decide },
  { original := ⟨49707, by norm_num⟩, p := 609379, hp := Block49664.hp609379, r := 36278, t := 383792, hrt := by decide, hc1 := Block49664.hc1609379, hpExp := Block49664.hpExp609379, ht := by decide },
  { original := ⟨49708, by norm_num⟩, p := 609391, hp := Block49664.hp609391, r := 415180, t := 234692, hrt := by decide, hc1 := Block49664.hc1609391, hpExp := Block49664.hpExp609391, ht := by decide },
  { original := ⟨49709, by norm_num⟩, p := 609407, hp := Block49664.hp609407, r := 4781, t := 251736, hrt := by decide, hc1 := Block49664.hc1609407, hpExp := Block49664.hpExp609407, ht := by decide },
  { original := ⟨49710, by norm_num⟩, p := 609407, hp := Block49664.hp609407, r := 144167, t := 21058, hrt := by decide, hc1 := Block49664.hc1609407, hpExp := Block49664.hpExp609407, ht := by decide },
  { original := ⟨49711, by norm_num⟩, p := 609407, hp := Block49664.hp609407, r := 560582, t := 336613, hrt := by decide, hc1 := Block49664.hc1609407, hpExp := Block49664.hpExp609407, ht := by decide },
  { original := ⟨49712, by norm_num⟩, p := 609421, hp := Block49664.hp609421, r := 380172, t := 58161, hrt := by decide, hc1 := Block49664.hc1609421, hpExp := Block49664.hpExp609421, ht := by decide },
  { original := ⟨49713, by norm_num⟩, p := 609437, hp := Block49664.hp609437, r := 70820, t := 605612, hrt := by decide, hc1 := Block49664.hc1609437, hpExp := Block49664.hpExp609437, ht := by decide },
  { original := ⟨49714, by norm_num⟩, p := 609443, hp := Block49664.hp609443, r := 219867, t := 476553, hrt := by decide, hc1 := Block49664.hc1609443, hpExp := Block49664.hpExp609443, ht := by decide },
  { original := ⟨49715, by norm_num⟩, p := 609461, hp := Block49664.hp609461, r := 283690, t := 514899, hrt := by decide, hc1 := Block49664.hc1609461, hpExp := Block49664.hpExp609461, ht := by decide },
  { original := ⟨49716, by norm_num⟩, p := 609487, hp := Block49664.hp609487, r := 71343, t := 283761, hrt := by decide, hc1 := Block49664.hc1609487, hpExp := Block49664.hpExp609487, ht := by decide },
  { original := ⟨49717, by norm_num⟩, p := 609487, hp := Block49664.hp609487, r := 266046, t := 448386, hrt := by decide, hc1 := Block49664.hc1609487, hpExp := Block49664.hpExp609487, ht := by decide },
  { original := ⟨49718, by norm_num⟩, p := 609487, hp := Block49664.hp609487, r := 535113, t := 486827, hrt := by decide, hc1 := Block49664.hc1609487, hpExp := Block49664.hpExp609487, ht := by decide },
  { original := ⟨49719, by norm_num⟩, p := 609503, hp := Block49664.hp609503, r := 202990, t := 244366, hrt := by decide, hc1 := Block49664.hc1609503, hpExp := Block49664.hpExp609503, ht := by decide },
  { original := ⟨49720, by norm_num⟩, p := 609509, hp := Block49664.hp609509, r := 105148, t := 331528, hrt := by decide, hc1 := Block49664.hc1609509, hpExp := Block49664.hpExp609509, ht := by decide },
  { original := ⟨49721, by norm_num⟩, p := 609527, hp := Block49664.hp609527, r := 172824, t := 129504, hrt := by decide, hc1 := Block49664.hc1609527, hpExp := Block49664.hpExp609527, ht := by decide },
  { original := ⟨49722, by norm_num⟩, p := 609527, hp := Block49664.hp609527, r := 215664, t := 312750, hrt := by decide, hc1 := Block49664.hc1609527, hpExp := Block49664.hpExp609527, ht := by decide },
  { original := ⟨49723, by norm_num⟩, p := 609527, hp := Block49664.hp609527, r := 300821, t := 167273, hrt := by decide, hc1 := Block49664.hc1609527, hpExp := Block49664.hpExp609527, ht := by decide },
  { original := ⟨49724, by norm_num⟩, p := 609571, hp := Block49664.hp609571, r := 107942, t := 118961, hrt := by decide, hc1 := Block49664.hc1609571, hpExp := Block49664.hpExp609571, ht := by decide },
  { original := ⟨49725, by norm_num⟩, p := 609593, hp := Block49664.hp609593, r := 74683, t := 161253, hrt := by decide, hc1 := Block49664.hc1609593, hpExp := Block49664.hpExp609593, ht := by decide },
  { original := ⟨49726, by norm_num⟩, p := 609593, hp := Block49664.hp609593, r := 287045, t := 478307, hrt := by decide, hc1 := Block49664.hc1609593, hpExp := Block49664.hpExp609593, ht := by decide },
  { original := ⟨49727, by norm_num⟩, p := 609593, hp := Block49664.hp609593, r := 396092, t := 579626, hrt := by decide, hc1 := Block49664.hc1609593, hpExp := Block49664.hpExp609593, ht := by decide },
  { original := ⟨49728, by norm_num⟩, p := 609601, hp := Block49664.hp609601, r := 377339, t := 128108, hrt := by decide, hc1 := Block49664.hc1609601, hpExp := Block49664.hpExp609601, ht := by decide },
  { original := ⟨49729, by norm_num⟩, p := 609607, hp := Block49664.hp609607, r := 370753, t := 81246, hrt := by decide, hc1 := Block49664.hc1609607, hpExp := Block49664.hpExp609607, ht := by decide },
  { original := ⟨49730, by norm_num⟩, p := 609617, hp := Block49664.hp609617, r := 290556, t := 318821, hrt := by decide, hc1 := Block49664.hc1609617, hpExp := Block49664.hpExp609617, ht := by decide },
  { original := ⟨49731, by norm_num⟩, p := 609617, hp := Block49664.hp609617, r := 295763, t := 553179, hrt := by decide, hc1 := Block49664.hc1609617, hpExp := Block49664.hpExp609617, ht := by decide },
  { original := ⟨49732, by norm_num⟩, p := 609617, hp := Block49664.hp609617, r := 399640, t := 347234, hrt := by decide, hc1 := Block49664.hc1609617, hpExp := Block49664.hpExp609617, ht := by decide },
  { original := ⟨49733, by norm_num⟩, p := 609619, hp := Block49664.hp609619, r := 300559, t := 490846, hrt := by decide, hc1 := Block49664.hc1609619, hpExp := Block49664.hpExp609619, ht := by decide },
  { original := ⟨49734, by norm_num⟩, p := 609641, hp := Block49664.hp609641, r := 296331, t := 372183, hrt := by decide, hc1 := Block49664.hc1609641, hpExp := Block49664.hpExp609641, ht := by decide },
  { original := ⟨49735, by norm_num⟩, p := 609673, hp := Block49664.hp609673, r := 184161, t := 343682, hrt := by decide, hc1 := Block49664.hc1609673, hpExp := Block49664.hpExp609673, ht := by decide },
  { original := ⟨49736, by norm_num⟩, p := 609673, hp := Block49664.hp609673, r := 197008, t := 608494, hrt := by decide, hc1 := Block49664.hc1609673, hpExp := Block49664.hpExp609673, ht := by decide },
  { original := ⟨49737, by norm_num⟩, p := 609673, hp := Block49664.hp609673, r := 377709, t := 267170, hrt := by decide, hc1 := Block49664.hc1609673, hpExp := Block49664.hpExp609673, ht := by decide },
  { original := ⟨49738, by norm_num⟩, p := 609683, hp := Block49664.hp609683, r := 89143, t := 5320, hrt := by decide, hc1 := Block49664.hc1609683, hpExp := Block49664.hpExp609683, ht := by decide },
  { original := ⟨49739, by norm_num⟩, p := 609683, hp := Block49664.hp609683, r := 95767, t := 48323, hrt := by decide, hc1 := Block49664.hc1609683, hpExp := Block49664.hpExp609683, ht := by decide },
  { original := ⟨49740, by norm_num⟩, p := 609683, hp := Block49664.hp609683, r := 218052, t := 556040, hrt := by decide, hc1 := Block49664.hc1609683, hpExp := Block49664.hpExp609683, ht := by decide },
  { original := ⟨49741, by norm_num⟩, p := 609701, hp := Block49664.hp609701, r := 499811, t := 305038, hrt := by decide, hc1 := Block49664.hc1609701, hpExp := Block49664.hpExp609701, ht := by decide },
  { original := ⟨49742, by norm_num⟩, p := 609743, hp := Block49664.hp609743, r := 295832, t := 291702, hrt := by decide, hc1 := Block49664.hc1609743, hpExp := Block49664.hpExp609743, ht := by decide },
  { original := ⟨49743, by norm_num⟩, p := 609743, hp := Block49664.hp609743, r := 316022, t := 457208, hrt := by decide, hc1 := Block49664.hc1609743, hpExp := Block49664.hpExp609743, ht := by decide },
  { original := ⟨49744, by norm_num⟩, p := 609743, hp := Block49664.hp609743, r := 390834, t := 470576, hrt := by decide, hc1 := Block49664.hc1609743, hpExp := Block49664.hpExp609743, ht := by decide },
  { original := ⟨49745, by norm_num⟩, p := 609751, hp := Block49664.hp609751, r := 415481, t := 442763, hrt := by decide, hc1 := Block49664.hc1609751, hpExp := Block49664.hpExp609751, ht := by decide },
  { original := ⟨49746, by norm_num⟩, p := 609757, hp := Block49664.hp609757, r := 517418, t := 257267, hrt := by decide, hc1 := Block49664.hc1609757, hpExp := Block49664.hpExp609757, ht := by decide },
  { original := ⟨49747, by norm_num⟩, p := 609781, hp := Block49664.hp609781, r := 323623, t := 131070, hrt := by decide, hc1 := Block49664.hc1609781, hpExp := Block49664.hpExp609781, ht := by decide },
  { original := ⟨49748, by norm_num⟩, p := 609781, hp := Block49664.hp609781, r := 336089, t := 406780, hrt := by decide, hc1 := Block49664.hc1609781, hpExp := Block49664.hpExp609781, ht := by decide },
  { original := ⟨49749, by norm_num⟩, p := 609781, hp := Block49664.hp609781, r := 604362, t := 71931, hrt := by decide, hc1 := Block49664.hc1609781, hpExp := Block49664.hpExp609781, ht := by decide },
  { original := ⟨49750, by norm_num⟩, p := 609803, hp := Block49664.hp609803, r := 515158, t := 7573, hrt := by decide, hc1 := Block49664.hc1609803, hpExp := Block49664.hpExp609803, ht := by decide },
  { original := ⟨49751, by norm_num⟩, p := 609809, hp := Block49664.hp609809, r := 241987, t := 374358, hrt := by decide, hc1 := Block49664.hc1609809, hpExp := Block49664.hpExp609809, ht := by decide },
  { original := ⟨49752, by norm_num⟩, p := 609809, hp := Block49664.hp609809, r := 250685, t := 21706, hrt := by decide, hc1 := Block49664.hc1609809, hpExp := Block49664.hpExp609809, ht := by decide },
  { original := ⟨49753, by norm_num⟩, p := 609809, hp := Block49664.hp609809, r := 515584, t := 213745, hrt := by decide, hc1 := Block49664.hc1609809, hpExp := Block49664.hpExp609809, ht := by decide },
  { original := ⟨49754, by norm_num⟩, p := 609821, hp := Block49664.hp609821, r := 110860, t := 398907, hrt := by decide, hc1 := Block49664.hc1609821, hpExp := Block49664.hpExp609821, ht := by decide },
  { original := ⟨49755, by norm_num⟩, p := 609859, hp := Block49664.hp609859, r := 146963, t := 272309, hrt := by decide, hc1 := Block49664.hc1609859, hpExp := Block49664.hpExp609859, ht := by decide },
  { original := ⟨49756, by norm_num⟩, p := 609887, hp := Block49664.hp609887, r := 461228, t := 161520, hrt := by decide, hc1 := Block49664.hc1609887, hpExp := Block49664.hpExp609887, ht := by decide },
  { original := ⟨49757, by norm_num⟩, p := 609907, hp := Block49664.hp609907, r := 441609, t := 12772, hrt := by decide, hc1 := Block49664.hc1609907, hpExp := Block49664.hpExp609907, ht := by decide },
  { original := ⟨49758, by norm_num⟩, p := 609913, hp := Block49664.hp609913, r := 252586, t := 54453, hrt := by decide, hc1 := Block49664.hc1609913, hpExp := Block49664.hpExp609913, ht := by decide },
  { original := ⟨49759, by norm_num⟩, p := 609913, hp := Block49664.hp609913, r := 468779, t := 441153, hrt := by decide, hc1 := Block49664.hc1609913, hpExp := Block49664.hpExp609913, ht := by decide },
  { original := ⟨49760, by norm_num⟩, p := 609913, hp := Block49664.hp609913, r := 504977, t := 114307, hrt := by decide, hc1 := Block49664.hc1609913, hpExp := Block49664.hpExp609913, ht := by decide },
  { original := ⟨49761, by norm_num⟩, p := 609923, hp := Block49664.hp609923, r := 284234, t := 537164, hrt := by decide, hc1 := Block49664.hc1609923, hpExp := Block49664.hpExp609923, ht := by decide },
  { original := ⟨49762, by norm_num⟩, p := 609929, hp := Block49664.hp609929, r := 135820, t := 505500, hrt := by decide, hc1 := Block49664.hc1609929, hpExp := Block49664.hpExp609929, ht := by decide },
  { original := ⟨49763, by norm_num⟩, p := 609929, hp := Block49664.hp609929, r := 177780, t := 149786, hrt := by decide, hc1 := Block49664.hc1609929, hpExp := Block49664.hpExp609929, ht := by decide },
  { original := ⟨49764, by norm_num⟩, p := 609929, hp := Block49664.hp609929, r := 273607, t := 564572, hrt := by decide, hc1 := Block49664.hc1609929, hpExp := Block49664.hpExp609929, ht := by decide },
  { original := ⟨49765, by norm_num⟩, p := 609979, hp := Block49664.hp609979, r := 571882, t := 103860, hrt := by decide, hc1 := Block49664.hc1609979, hpExp := Block49664.hpExp609979, ht := by decide },
  { original := ⟨49766, by norm_num⟩, p := 609989, hp := Block49664.hp609989, r := 526604, t := 208240, hrt := by decide, hc1 := Block49664.hc1609989, hpExp := Block49664.hpExp609989, ht := by decide },
  { original := ⟨49767, by norm_num⟩, p := 609991, hp := Block49664.hp609991, r := 602356, t := 151295, hrt := by decide, hc1 := Block49664.hc1609991, hpExp := Block49664.hpExp609991, ht := by decide },
  { original := ⟨49768, by norm_num⟩, p := 610031, hp := Block49664.hp610031, r := 586212, t := 533497, hrt := by decide, hc1 := Block49664.hc1610031, hpExp := Block49664.hpExp610031, ht := by decide },
  { original := ⟨49769, by norm_num⟩, p := 610063, hp := Block49664.hp610063, r := 339558, t := 170652, hrt := by decide, hc1 := Block49664.hc1610063, hpExp := Block49664.hpExp610063, ht := by decide },
  { original := ⟨49770, by norm_num⟩, p := 610081, hp := Block49664.hp610081, r := 75601, t := 67451, hrt := by decide, hc1 := Block49664.hc1610081, hpExp := Block49664.hpExp610081, ht := by decide },
  { original := ⟨49771, by norm_num⟩, p := 610081, hp := Block49664.hp610081, r := 83810, t := 16717, hrt := by decide, hc1 := Block49664.hc1610081, hpExp := Block49664.hpExp610081, ht := by decide },
  { original := ⟨49772, by norm_num⟩, p := 610081, hp := Block49664.hp610081, r := 114191, t := 525913, hrt := by decide, hc1 := Block49664.hc1610081, hpExp := Block49664.hpExp610081, ht := by decide },
  { original := ⟨49773, by norm_num⟩, p := 610163, hp := Block49664.hp610163, r := 242803, t := 522861, hrt := by decide, hc1 := Block49664.hc1610163, hpExp := Block49664.hpExp610163, ht := by decide },
  { original := ⟨49774, by norm_num⟩, p := 610163, hp := Block49664.hp610163, r := 372993, t := 189781, hrt := by decide, hc1 := Block49664.hc1610163, hpExp := Block49664.hpExp610163, ht := by decide },
  { original := ⟨49775, by norm_num⟩, p := 610163, hp := Block49664.hp610163, r := 455866, t := 507684, hrt := by decide, hc1 := Block49664.hc1610163, hpExp := Block49664.hpExp610163, ht := by decide },
  { original := ⟨49776, by norm_num⟩, p := 610187, hp := Block49664.hp610187, r := 54826, t := 346469, hrt := by decide, hc1 := Block49664.hc1610187, hpExp := Block49664.hpExp610187, ht := by decide },
  { original := ⟨49777, by norm_num⟩, p := 610199, hp := Block49664.hp610199, r := 374798, t := 269441, hrt := by decide, hc1 := Block49664.hc1610199, hpExp := Block49664.hpExp610199, ht := by decide },
  { original := ⟨49778, by norm_num⟩, p := 610219, hp := Block49664.hp610219, r := 248741, t := 56157, hrt := by decide, hc1 := Block49664.hc1610219, hpExp := Block49664.hpExp610219, ht := by decide },
  { original := ⟨49779, by norm_num⟩, p := 610219, hp := Block49664.hp610219, r := 285788, t := 59599, hrt := by decide, hc1 := Block49664.hc1610219, hpExp := Block49664.hpExp610219, ht := by decide },
  { original := ⟨49780, by norm_num⟩, p := 610219, hp := Block49664.hp610219, r := 337028, t := 494463, hrt := by decide, hc1 := Block49664.hc1610219, hpExp := Block49664.hpExp610219, ht := by decide },
  { original := ⟨49781, by norm_num⟩, p := 610271, hp := Block49664.hp610271, r := 66272, t := 59189, hrt := by decide, hc1 := Block49664.hc1610271, hpExp := Block49664.hpExp610271, ht := by decide },
  { original := ⟨49782, by norm_num⟩, p := 610279, hp := Block49664.hp610279, r := 30449, t := 167513, hrt := by decide, hc1 := Block49664.hc1610279, hpExp := Block49664.hpExp610279, ht := by decide },
  { original := ⟨49783, by norm_num⟩, p := 610279, hp := Block49664.hp610279, r := 111811, t := 221203, hrt := by decide, hc1 := Block49664.hc1610279, hpExp := Block49664.hpExp610279, ht := by decide },
  { original := ⟨49784, by norm_num⟩, p := 610279, hp := Block49664.hp610279, r := 369017, t := 221563, hrt := by decide, hc1 := Block49664.hc1610279, hpExp := Block49664.hpExp610279, ht := by decide },
  { original := ⟨49785, by norm_num⟩, p := 610289, hp := Block49664.hp610289, r := 83459, t := 24424, hrt := by decide, hc1 := Block49664.hc1610289, hpExp := Block49664.hpExp610289, ht := by decide },
  { original := ⟨49786, by norm_num⟩, p := 610301, hp := Block49664.hp610301, r := 231096, t := 242195, hrt := by decide, hc1 := Block49664.hc1610301, hpExp := Block49664.hpExp610301, ht := by decide },
  { original := ⟨49787, by norm_num⟩, p := 610327, hp := Block49664.hp610327, r := 341848, t := 515142, hrt := by decide, hc1 := Block49664.hc1610327, hpExp := Block49664.hpExp610327, ht := by decide },
  { original := ⟨49788, by norm_num⟩, p := 610331, hp := Block49664.hp610331, r := 546233, t := 377887, hrt := by decide, hc1 := Block49664.hc1610331, hpExp := Block49664.hpExp610331, ht := by decide },
  { original := ⟨49789, by norm_num⟩, p := 610339, hp := Block49664.hp610339, r := 354941, t := 3305, hrt := by decide, hc1 := Block49664.hc1610339, hpExp := Block49664.hpExp610339, ht := by decide },
  { original := ⟨49790, by norm_num⟩, p := 610391, hp := Block49664.hp610391, r := 117225, t := 566660, hrt := by decide, hc1 := Block49664.hc1610391, hpExp := Block49664.hpExp610391, ht := by decide },
  { original := ⟨49791, by norm_num⟩, p := 610409, hp := Block49664.hp610409, r := 387600, t := 79132, hrt := by decide, hc1 := Block49664.hc1610409, hpExp := Block49664.hpExp610409, ht := by decide },
  { original := ⟨49792, by norm_num⟩, p := 610439, hp := Block49664.hp610439, r := 329253, t := 393115, hrt := by decide, hc1 := Block49664.hc1610439, hpExp := Block49664.hpExp610439, ht := by decide },
  { original := ⟨49793, by norm_num⟩, p := 610439, hp := Block49664.hp610439, r := 359776, t := 417825, hrt := by decide, hc1 := Block49664.hc1610439, hpExp := Block49664.hpExp610439, ht := by decide },
  { original := ⟨49794, by norm_num⟩, p := 610439, hp := Block49664.hp610439, r := 464389, t := 409938, hrt := by decide, hc1 := Block49664.hc1610439, hpExp := Block49664.hpExp610439, ht := by decide },
  { original := ⟨49795, by norm_num⟩, p := 610457, hp := Block49664.hp610457, r := 117522, t := 275360, hrt := by decide, hc1 := Block49664.hc1610457, hpExp := Block49664.hpExp610457, ht := by decide },
  { original := ⟨49796, by norm_num⟩, p := 610469, hp := Block49664.hp610469, r := 220947, t := 477416, hrt := by decide, hc1 := Block49664.hc1610469, hpExp := Block49664.hpExp610469, ht := by decide },
  { original := ⟨49797, by norm_num⟩, p := 610469, hp := Block49664.hp610469, r := 534204, t := 494713, hrt := by decide, hc1 := Block49664.hc1610469, hpExp := Block49664.hpExp610469, ht := by decide },
  { original := ⟨49798, by norm_num⟩, p := 610469, hp := Block49664.hp610469, r := 575407, t := 248809, hrt := by decide, hc1 := Block49664.hc1610469, hpExp := Block49664.hpExp610469, ht := by decide },
  { original := ⟨49799, by norm_num⟩, p := 610501, hp := Block49664.hp610501, r := 511836, t := 376705, hrt := by decide, hc1 := Block49664.hc1610501, hpExp := Block49664.hpExp610501, ht := by decide },
  { original := ⟨49800, by norm_num⟩, p := 610567, hp := Block49664.hp610567, r := 537003, t := 431627, hrt := by decide, hc1 := Block49664.hc1610567, hpExp := Block49664.hpExp610567, ht := by decide },
  { original := ⟨49801, by norm_num⟩, p := 610579, hp := Block49664.hp610579, r := 451859, t := 41431, hrt := by decide, hc1 := Block49664.hc1610579, hpExp := Block49664.hpExp610579, ht := by decide },
  { original := ⟨49802, by norm_num⟩, p := 610583, hp := Block49664.hp610583, r := 5796, t := 476003, hrt := by decide, hc1 := Block49664.hc1610583, hpExp := Block49664.hpExp610583, ht := by decide },
  { original := ⟨49803, by norm_num⟩, p := 610583, hp := Block49664.hp610583, r := 101678, t := 392721, hrt := by decide, hc1 := Block49664.hc1610583, hpExp := Block49664.hpExp610583, ht := by decide },
  { original := ⟨49804, by norm_num⟩, p := 610583, hp := Block49664.hp610583, r := 351779, t := 352442, hrt := by decide, hc1 := Block49664.hc1610583, hpExp := Block49664.hpExp610583, ht := by decide },
  { original := ⟨49805, by norm_num⟩, p := 610619, hp := Block49664.hp610619, r := 5504, t := 380901, hrt := by decide, hc1 := Block49664.hc1610619, hpExp := Block49664.hpExp610619, ht := by decide },
  { original := ⟨49806, by norm_num⟩, p := 610619, hp := Block49664.hp610619, r := 300215, t := 211765, hrt := by decide, hc1 := Block49664.hc1610619, hpExp := Block49664.hpExp610619, ht := by decide },
  { original := ⟨49807, by norm_num⟩, p := 610619, hp := Block49664.hp610619, r := 384095, t := 17953, hrt := by decide, hc1 := Block49664.hc1610619, hpExp := Block49664.hpExp610619, ht := by decide },
  { original := ⟨49808, by norm_num⟩, p := 610651, hp := Block49664.hp610651, r := 152499, t := 46259, hrt := by decide, hc1 := Block49664.hc1610651, hpExp := Block49664.hpExp610651, ht := by decide },
  { original := ⟨49809, by norm_num⟩, p := 610651, hp := Block49664.hp610651, r := 228907, t := 219791, hrt := by decide, hc1 := Block49664.hc1610651, hpExp := Block49664.hpExp610651, ht := by decide },
  { original := ⟨49810, by norm_num⟩, p := 610651, hp := Block49664.hp610651, r := 579778, t := 344601, hrt := by decide, hc1 := Block49664.hc1610651, hpExp := Block49664.hpExp610651, ht := by decide },
  { original := ⟨49811, by norm_num⟩, p := 610661, hp := Block49664.hp610661, r := 70557, t := 328129, hrt := by decide, hc1 := Block49664.hc1610661, hpExp := Block49664.hpExp610661, ht := by decide },
  { original := ⟨49812, by norm_num⟩, p := 610661, hp := Block49664.hp610661, r := 218230, t := 108172, hrt := by decide, hc1 := Block49664.hc1610661, hpExp := Block49664.hpExp610661, ht := by decide },
  { original := ⟨49813, by norm_num⟩, p := 610661, hp := Block49664.hp610661, r := 259358, t := 174360, hrt := by decide, hc1 := Block49664.hc1610661, hpExp := Block49664.hpExp610661, ht := by decide },
  { original := ⟨49814, by norm_num⟩, p := 610667, hp := Block49664.hp610667, r := 333338, t := 507601, hrt := by decide, hc1 := Block49664.hc1610667, hpExp := Block49664.hpExp610667, ht := by decide },
  { original := ⟨49815, by norm_num⟩, p := 610699, hp := Block49664.hp610699, r := 184776, t := 298777, hrt := by decide, hc1 := Block49664.hc1610699, hpExp := Block49664.hpExp610699, ht := by decide },
  { original := ⟨49816, by norm_num⟩, p := 610703, hp := Block49664.hp610703, r := 416278, t := 594509, hrt := by decide, hc1 := Block49664.hc1610703, hpExp := Block49664.hpExp610703, ht := by decide },
  { original := ⟨49817, by norm_num⟩, p := 610721, hp := Block49664.hp610721, r := 405412, t := 120947, hrt := by decide, hc1 := Block49664.hc1610721, hpExp := Block49664.hpExp610721, ht := by decide },
  { original := ⟨49818, by norm_num⟩, p := 610733, hp := Block49664.hp610733, r := 433408, t := 520189, hrt := by decide, hc1 := Block49664.hc1610733, hpExp := Block49664.hpExp610733, ht := by decide },
  { original := ⟨49819, by norm_num⟩, p := 610739, hp := Block49664.hp610739, r := 260292, t := 573307, hrt := by decide, hc1 := Block49664.hc1610739, hpExp := Block49664.hpExp610739, ht := by decide },
  { original := ⟨49820, by norm_num⟩, p := 610781, hp := Block49664.hp610781, r := 357685, t := 198826, hrt := by decide, hc1 := Block49664.hc1610781, hpExp := Block49664.hpExp610781, ht := by decide },
  { original := ⟨49821, by norm_num⟩, p := 610787, hp := Block49664.hp610787, r := 95166, t := 569268, hrt := by decide, hc1 := Block49664.hc1610787, hpExp := Block49664.hpExp610787, ht := by decide },
  { original := ⟨49822, by norm_num⟩, p := 610787, hp := Block49664.hp610787, r := 107005, t := 436658, hrt := by decide, hc1 := Block49664.hc1610787, hpExp := Block49664.hpExp610787, ht := by decide },
  { original := ⟨49823, by norm_num⟩, p := 610787, hp := Block49664.hp610787, r := 233040, t := 215648, hrt := by decide, hc1 := Block49664.hc1610787, hpExp := Block49664.hpExp610787, ht := by decide },
  { original := ⟨49824, by norm_num⟩, p := 610801, hp := Block49664.hp610801, r := 228884, t := 208166, hrt := by decide, hc1 := Block49664.hc1610801, hpExp := Block49664.hpExp610801, ht := by decide },
  { original := ⟨49825, by norm_num⟩, p := 610817, hp := Block49664.hp610817, r := 83698, t := 414947, hrt := by decide, hc1 := Block49664.hc1610817, hpExp := Block49664.hpExp610817, ht := by decide },
  { original := ⟨49826, by norm_num⟩, p := 610837, hp := Block49664.hp610837, r := 63196, t := 339257, hrt := by decide, hc1 := Block49664.hc1610837, hpExp := Block49664.hpExp610837, ht := by decide },
  { original := ⟨49827, by norm_num⟩, p := 610837, hp := Block49664.hp610837, r := 383593, t := 580367, hrt := by decide, hc1 := Block49664.hc1610837, hpExp := Block49664.hpExp610837, ht := by decide },
  { original := ⟨49828, by norm_num⟩, p := 610837, hp := Block49664.hp610837, r := 522207, t := 302050, hrt := by decide, hc1 := Block49664.hc1610837, hpExp := Block49664.hpExp610837, ht := by decide },
  { original := ⟨49829, by norm_num⟩, p := 610843, hp := Block49664.hp610843, r := 139341, t := 243289, hrt := by decide, hc1 := Block49664.hc1610843, hpExp := Block49664.hpExp610843, ht := by decide },
  { original := ⟨49830, by norm_num⟩, p := 610847, hp := Block49664.hp610847, r := 453369, t := 58503, hrt := by decide, hc1 := Block49664.hc1610847, hpExp := Block49664.hpExp610847, ht := by decide },
  { original := ⟨49831, by norm_num⟩, p := 610849, hp := Block49664.hp610849, r := 88283, t := 182588, hrt := by decide, hc1 := Block49664.hc1610849, hpExp := Block49664.hpExp610849, ht := by decide },
  { original := ⟨49832, by norm_num⟩, p := 610879, hp := Block49664.hp610879, r := 268700, t := 164319, hrt := by decide, hc1 := Block49664.hc1610879, hpExp := Block49664.hpExp610879, ht := by decide },
  { original := ⟨49833, by norm_num⟩, p := 610879, hp := Block49664.hp610879, r := 453340, t := 311898, hrt := by decide, hc1 := Block49664.hc1610879, hpExp := Block49664.hpExp610879, ht := by decide },
  { original := ⟨49834, by norm_num⟩, p := 610879, hp := Block49664.hp610879, r := 564638, t := 134662, hrt := by decide, hc1 := Block49664.hc1610879, hpExp := Block49664.hpExp610879, ht := by decide },
  { original := ⟨49835, by norm_num⟩, p := 610891, hp := Block49664.hp610891, r := 243224, t := 382432, hrt := by decide, hc1 := Block49664.hc1610891, hpExp := Block49664.hpExp610891, ht := by decide },
  { original := ⟨49836, by norm_num⟩, p := 610913, hp := Block49664.hp610913, r := 184703, t := 322318, hrt := by decide, hc1 := Block49664.hc1610913, hpExp := Block49664.hpExp610913, ht := by decide },
  { original := ⟨49837, by norm_num⟩, p := 610921, hp := Block49664.hp610921, r := 448249, t := 603241, hrt := by decide, hc1 := Block49664.hc1610921, hpExp := Block49664.hpExp610921, ht := by decide },
  { original := ⟨49838, by norm_num⟩, p := 610933, hp := Block49664.hp610933, r := 229896, t := 581664, hrt := by decide, hc1 := Block49664.hc1610933, hpExp := Block49664.hpExp610933, ht := by decide },
  { original := ⟨49839, by norm_num⟩, p := 610957, hp := Block49664.hp610957, r := 326405, t := 524082, hrt := by decide, hc1 := Block49664.hc1610957, hpExp := Block49664.hpExp610957, ht := by decide },
  { original := ⟨49840, by norm_num⟩, p := 610969, hp := Block49664.hp610969, r := 103378, t := 567729, hrt := by decide, hc1 := Block49664.hc1610969, hpExp := Block49664.hpExp610969, ht := by decide },
  { original := ⟨49841, by norm_num⟩, p := 610993, hp := Block49664.hp610993, r := 218154, t := 450363, hrt := by decide, hc1 := Block49664.hc1610993, hpExp := Block49664.hpExp610993, ht := by decide },
  { original := ⟨49842, by norm_num⟩, p := 611011, hp := Block49664.hp611011, r := 508096, t := 406083, hrt := by decide, hc1 := Block49664.hc1611011, hpExp := Block49664.hpExp611011, ht := by decide },
  { original := ⟨49843, by norm_num⟩, p := 611069, hp := Block49664.hp611069, r := 581573, t := 58512, hrt := by decide, hc1 := Block49664.hc1611069, hpExp := Block49664.hpExp611069, ht := by decide },
  { original := ⟨49844, by norm_num⟩, p := 611071, hp := Block49664.hp611071, r := 539520, t := 359351, hrt := by decide, hc1 := Block49664.hc1611071, hpExp := Block49664.hpExp611071, ht := by decide },
  { original := ⟨49845, by norm_num⟩, p := 611081, hp := Block49664.hp611081, r := 444435, t := 154245, hrt := by decide, hc1 := Block49664.hc1611081, hpExp := Block49664.hpExp611081, ht := by decide },
  { original := ⟨49846, by norm_num⟩, p := 611101, hp := Block49664.hp611101, r := 154836, t := 324416, hrt := by decide, hc1 := Block49664.hc1611101, hpExp := Block49664.hpExp611101, ht := by decide },
  { original := ⟨49847, by norm_num⟩, p := 611113, hp := Block49664.hp611113, r := 84202, t := 576850, hrt := by decide, hc1 := Block49664.hc1611113, hpExp := Block49664.hpExp611113, ht := by decide },
  { original := ⟨49848, by norm_num⟩, p := 611213, hp := Block49664.hp611213, r := 75079, t := 124228, hrt := by decide, hc1 := Block49664.hc1611213, hpExp := Block49664.hpExp611213, ht := by decide },
  { original := ⟨49849, by norm_num⟩, p := 611257, hp := Block49664.hp611257, r := 92159, t := 410598, hrt := by decide, hc1 := Block49664.hc1611257, hpExp := Block49664.hpExp611257, ht := by decide },
  { original := ⟨49850, by norm_num⟩, p := 611323, hp := Block49664.hp611323, r := 297963, t := 19214, hrt := by decide, hc1 := Block49664.hc1611323, hpExp := Block49664.hpExp611323, ht := by decide },
  { original := ⟨49851, by norm_num⟩, p := 611333, hp := Block49664.hp611333, r := 318006, t := 493964, hrt := by decide, hc1 := Block49664.hc1611333, hpExp := Block49664.hpExp611333, ht := by decide },
  { original := ⟨49852, by norm_num⟩, p := 611389, hp := Block49664.hp611389, r := 28629, t := 55114, hrt := by decide, hc1 := Block49664.hc1611389, hpExp := Block49664.hpExp611389, ht := by decide },
  { original := ⟨49853, by norm_num⟩, p := 611393, hp := Block49664.hp611393, r := 432584, t := 30479, hrt := by decide, hc1 := Block49664.hc1611393, hpExp := Block49664.hpExp611393, ht := by decide },
  { original := ⟨49854, by norm_num⟩, p := 611411, hp := Block49664.hp611411, r := 102899, t := 170622, hrt := by decide, hc1 := Block49664.hc1611411, hpExp := Block49664.hpExp611411, ht := by decide },
  { original := ⟨49855, by norm_num⟩, p := 611411, hp := Block49664.hp611411, r := 460177, t := 356313, hrt := by decide, hc1 := Block49664.hc1611411, hpExp := Block49664.hpExp611411, ht := by decide },
  { original := ⟨49856, by norm_num⟩, p := 611411, hp := Block49664.hp611411, r := 586535, t := 84476, hrt := by decide, hc1 := Block49664.hc1611411, hpExp := Block49664.hpExp611411, ht := by decide },
  { original := ⟨49857, by norm_num⟩, p := 611419, hp := Block49664.hp611419, r := 85433, t := 324891, hrt := by decide, hc1 := Block49664.hc1611419, hpExp := Block49664.hpExp611419, ht := by decide },
  { original := ⟨49858, by norm_num⟩, p := 611441, hp := Block49664.hp611441, r := 59035, t := 580992, hrt := by decide, hc1 := Block49664.hc1611441, hpExp := Block49664.hpExp611441, ht := by decide },
  { original := ⟨49859, by norm_num⟩, p := 611453, hp := Block49664.hp611453, r := 258037, t := 7886, hrt := by decide, hc1 := Block49664.hc1611453, hpExp := Block49664.hpExp611453, ht := by decide },
  { original := ⟨49860, by norm_num⟩, p := 611453, hp := Block49664.hp611453, r := 557425, t := 60372, hrt := by decide, hc1 := Block49664.hc1611453, hpExp := Block49664.hpExp611453, ht := by decide },
  { original := ⟨49861, by norm_num⟩, p := 611453, hp := Block49664.hp611453, r := 608759, t := 543195, hrt := by decide, hc1 := Block49664.hc1611453, hpExp := Block49664.hpExp611453, ht := by decide },
  { original := ⟨49862, by norm_num⟩, p := 611459, hp := Block49664.hp611459, r := 80993, t := 372632, hrt := by decide, hc1 := Block49664.hc1611459, hpExp := Block49664.hpExp611459, ht := by decide },
  { original := ⟨49863, by norm_num⟩, p := 611467, hp := Block49664.hp611467, r := 502713, t := 548554, hrt := by decide, hc1 := Block49664.hc1611467, hpExp := Block49664.hpExp611467, ht := by decide },
  { original := ⟨49864, by norm_num⟩, p := 611483, hp := Block49664.hp611483, r := 471913, t := 458885, hrt := by decide, hc1 := Block49664.hc1611483, hpExp := Block49664.hpExp611483, ht := by decide },
  { original := ⟨49865, by norm_num⟩, p := 611531, hp := Block49664.hp611531, r := 113463, t := 402856, hrt := by decide, hc1 := Block49664.hc1611531, hpExp := Block49664.hpExp611531, ht := by decide },
  { original := ⟨49866, by norm_num⟩, p := 611549, hp := Block49664.hp611549, r := 128743, t := 471974, hrt := by decide, hc1 := Block49664.hc1611549, hpExp := Block49664.hpExp611549, ht := by decide },
  { original := ⟨49867, by norm_num⟩, p := 611551, hp := Block49664.hp611551, r := 165010, t := 28746, hrt := by decide, hc1 := Block49664.hc1611551, hpExp := Block49664.hpExp611551, ht := by decide },
  { original := ⟨49868, by norm_num⟩, p := 611551, hp := Block49664.hp611551, r := 201600, t := 340553, hrt := by decide, hc1 := Block49664.hc1611551, hpExp := Block49664.hpExp611551, ht := by decide },
  { original := ⟨49869, by norm_num⟩, p := 611551, hp := Block49664.hp611551, r := 554904, t := 242252, hrt := by decide, hc1 := Block49664.hc1611551, hpExp := Block49664.hpExp611551, ht := by decide },
  { original := ⟨49870, by norm_num⟩, p := 611557, hp := Block49664.hp611557, r := 45447, t := 149487, hrt := by decide, hc1 := Block49664.hc1611557, hpExp := Block49664.hpExp611557, ht := by decide },
  { original := ⟨49871, by norm_num⟩, p := 611557, hp := Block49664.hp611557, r := 299104, t := 128151, hrt := by decide, hc1 := Block49664.hc1611557, hpExp := Block49664.hpExp611557, ht := by decide },
  { original := ⟨49872, by norm_num⟩, p := 611557, hp := Block49664.hp611557, r := 474898, t := 333919, hrt := by decide, hc1 := Block49664.hc1611557, hpExp := Block49664.hpExp611557, ht := by decide },
  { original := ⟨49873, by norm_num⟩, p := 611561, hp := Block49664.hp611561, r := 101826, t := 566075, hrt := by decide, hc1 := Block49664.hc1611561, hpExp := Block49664.hpExp611561, ht := by decide },
  { original := ⟨49874, by norm_num⟩, p := 611603, hp := Block49664.hp611603, r := 459252, t := 124026, hrt := by decide, hc1 := Block49664.hc1611603, hpExp := Block49664.hpExp611603, ht := by decide },
  { original := ⟨49875, by norm_num⟩, p := 611641, hp := Block49664.hp611641, r := 211696, t := 198515, hrt := by decide, hc1 := Block49664.hc1611641, hpExp := Block49664.hpExp611641, ht := by decide },
  { original := ⟨49876, by norm_num⟩, p := 611657, hp := Block49664.hp611657, r := 243868, t := 317486, hrt := by decide, hc1 := Block49664.hc1611657, hpExp := Block49664.hpExp611657, ht := by decide },
  { original := ⟨49877, by norm_num⟩, p := 611693, hp := Block49664.hp611693, r := 540474, t := 269680, hrt := by decide, hc1 := Block49664.hc1611693, hpExp := Block49664.hpExp611693, ht := by decide },
  { original := ⟨49878, by norm_num⟩, p := 611707, hp := Block49664.hp611707, r := 517751, t := 301842, hrt := by decide, hc1 := Block49664.hc1611707, hpExp := Block49664.hpExp611707, ht := by decide },
  { original := ⟨49879, by norm_num⟩, p := 611729, hp := Block49664.hp611729, r := 153665, t := 353691, hrt := by decide, hc1 := Block49664.hc1611729, hpExp := Block49664.hpExp611729, ht := by decide },
  { original := ⟨49880, by norm_num⟩, p := 611729, hp := Block49664.hp611729, r := 317866, t := 69329, hrt := by decide, hc1 := Block49664.hc1611729, hpExp := Block49664.hpExp611729, ht := by decide },
  { original := ⟨49881, by norm_num⟩, p := 611729, hp := Block49664.hp611729, r := 580996, t := 188709, hrt := by decide, hc1 := Block49664.hc1611729, hpExp := Block49664.hpExp611729, ht := by decide },
  { original := ⟨49882, by norm_num⟩, p := 611753, hp := Block49664.hp611753, r := 476252, t := 430517, hrt := by decide, hc1 := Block49664.hc1611753, hpExp := Block49664.hpExp611753, ht := by decide },
  { original := ⟨49883, by norm_num⟩, p := 611753, hp := Block49664.hp611753, r := 593127, t := 342893, hrt := by decide, hc1 := Block49664.hc1611753, hpExp := Block49664.hpExp611753, ht := by decide },
  { original := ⟨49884, by norm_num⟩, p := 611753, hp := Block49664.hp611753, r := 603571, t := 450096, hrt := by decide, hc1 := Block49664.hc1611753, hpExp := Block49664.hpExp611753, ht := by decide },
  { original := ⟨49885, by norm_num⟩, p := 611801, hp := Block49664.hp611801, r := 129170, t := 413616, hrt := by decide, hc1 := Block49664.hc1611801, hpExp := Block49664.hpExp611801, ht := by decide },
  { original := ⟨49886, by norm_num⟩, p := 611803, hp := Block49664.hp611803, r := 128185, t := 576638, hrt := by decide, hc1 := Block49664.hc1611803, hpExp := Block49664.hpExp611803, ht := by decide },
  { original := ⟨49887, by norm_num⟩, p := 611803, hp := Block49664.hp611803, r := 377244, t := 458707, hrt := by decide, hc1 := Block49664.hc1611803, hpExp := Block49664.hpExp611803, ht := by decide },
  { original := ⟨49888, by norm_num⟩, p := 611803, hp := Block49664.hp611803, r := 423166, t := 188261, hrt := by decide, hc1 := Block49664.hc1611803, hpExp := Block49664.hpExp611803, ht := by decide },
  { original := ⟨49889, by norm_num⟩, p := 611827, hp := Block49664.hp611827, r := 59188, t := 493851, hrt := by decide, hc1 := Block49664.hc1611827, hpExp := Block49664.hpExp611827, ht := by decide },
  { original := ⟨49890, by norm_num⟩, p := 611827, hp := Block49664.hp611827, r := 215334, t := 502374, hrt := by decide, hc1 := Block49664.hc1611827, hpExp := Block49664.hpExp611827, ht := by decide },
  { original := ⟨49891, by norm_num⟩, p := 611827, hp := Block49664.hp611827, r := 400939, t := 227429, hrt := by decide, hc1 := Block49664.hc1611827, hpExp := Block49664.hpExp611827, ht := by decide },
  { original := ⟨49892, by norm_num⟩, p := 611833, hp := Block49664.hp611833, r := 276835, t := 585830, hrt := by decide, hc1 := Block49664.hc1611833, hpExp := Block49664.hpExp611833, ht := by decide },
  { original := ⟨49893, by norm_num⟩, p := 611879, hp := Block49664.hp611879, r := 400801, t := 31546, hrt := by decide, hc1 := Block49664.hc1611879, hpExp := Block49664.hpExp611879, ht := by decide },
  { original := ⟨49894, by norm_num⟩, p := 611887, hp := Block49664.hp611887, r := 134109, t := 165765, hrt := by decide, hc1 := Block49664.hc1611887, hpExp := Block49664.hpExp611887, ht := by decide },
  { original := ⟨49895, by norm_num⟩, p := 611887, hp := Block49664.hp611887, r := 143965, t := 173385, hrt := by decide, hc1 := Block49664.hc1611887, hpExp := Block49664.hpExp611887, ht := by decide },
  { original := ⟨49896, by norm_num⟩, p := 611887, hp := Block49664.hp611887, r := 343456, t := 272737, hrt := by decide, hc1 := Block49664.hc1611887, hpExp := Block49664.hpExp611887, ht := by decide },
  { original := ⟨49897, by norm_num⟩, p := 611903, hp := Block49664.hp611903, r := 26704, t := 364261, hrt := by decide, hc1 := Block49664.hc1611903, hpExp := Block49664.hpExp611903, ht := by decide },
  { original := ⟨49898, by norm_num⟩, p := 611921, hp := Block49664.hp611921, r := 439329, t := 401463, hrt := by decide, hc1 := Block49664.hc1611921, hpExp := Block49664.hpExp611921, ht := by decide },
  { original := ⟨49899, by norm_num⟩, p := 611939, hp := Block49664.hp611939, r := 502121, t := 253755, hrt := by decide, hc1 := Block49664.hc1611939, hpExp := Block49664.hpExp611939, ht := by decide },
  { original := ⟨49900, by norm_num⟩, p := 611957, hp := Block49664.hp611957, r := 153291, t := 552692, hrt := by decide, hc1 := Block49664.hc1611957, hpExp := Block49664.hpExp611957, ht := by decide },
  { original := ⟨49901, by norm_num⟩, p := 611957, hp := Block49664.hp611957, r := 231106, t := 230471, hrt := by decide, hc1 := Block49664.hc1611957, hpExp := Block49664.hpExp611957, ht := by decide },
  { original := ⟨49902, by norm_num⟩, p := 611957, hp := Block49664.hp611957, r := 587384, t := 440751, hrt := by decide, hc1 := Block49664.hc1611957, hpExp := Block49664.hpExp611957, ht := by decide },
  { original := ⟨49903, by norm_num⟩, p := 611969, hp := Block49664.hp611969, r := 544382, t := 568038, hrt := by decide, hc1 := Block49664.hc1611969, hpExp := Block49664.hpExp611969, ht := by decide },
  { original := ⟨49904, by norm_num⟩, p := 611977, hp := Block49664.hp611977, r := 312999, t := 118863, hrt := by decide, hc1 := Block49664.hc1611977, hpExp := Block49664.hpExp611977, ht := by decide },
  { original := ⟨49905, by norm_num⟩, p := 611993, hp := Block49664.hp611993, r := 123269, t := 331233, hrt := by decide, hc1 := Block49664.hc1611993, hpExp := Block49664.hpExp611993, ht := by decide },
  { original := ⟨49906, by norm_num⟩, p := 611999, hp := Block49664.hp611999, r := 306696, t := 9906, hrt := by decide, hc1 := Block49664.hc1611999, hpExp := Block49664.hpExp611999, ht := by decide },
  { original := ⟨49907, by norm_num⟩, p := 612023, hp := Block49664.hp612023, r := 43190, t := 222238, hrt := by decide, hc1 := Block49664.hc1612023, hpExp := Block49664.hpExp612023, ht := by decide },
  { original := ⟨49908, by norm_num⟩, p := 612023, hp := Block49664.hp612023, r := 243255, t := 512229, hrt := by decide, hc1 := Block49664.hc1612023, hpExp := Block49664.hpExp612023, ht := by decide },
  { original := ⟨49909, by norm_num⟩, p := 612023, hp := Block49664.hp612023, r := 361858, t := 489579, hrt := by decide, hc1 := Block49664.hc1612023, hpExp := Block49664.hpExp612023, ht := by decide },
  { original := ⟨49910, by norm_num⟩, p := 612037, hp := Block49664.hp612037, r := 212935, t := 513808, hrt := by decide, hc1 := Block49664.hc1612037, hpExp := Block49664.hpExp612037, ht := by decide },
  { original := ⟨49911, by norm_num⟩, p := 612037, hp := Block49664.hp612037, r := 477013, t := 160702, hrt := by decide, hc1 := Block49664.hc1612037, hpExp := Block49664.hpExp612037, ht := by decide },
  { original := ⟨49912, by norm_num⟩, p := 612037, hp := Block49664.hp612037, r := 556062, t := 549564, hrt := by decide, hc1 := Block49664.hc1612037, hpExp := Block49664.hpExp612037, ht := by decide },
  { original := ⟨49913, by norm_num⟩, p := 612041, hp := Block49664.hp612041, r := 52248, t := 177782, hrt := by decide, hc1 := Block49664.hc1612041, hpExp := Block49664.hpExp612041, ht := by decide },
  { original := ⟨49914, by norm_num⟩, p := 612049, hp := Block49664.hp612049, r := 421657, t := 440238, hrt := by decide, hc1 := Block49664.hc1612049, hpExp := Block49664.hpExp612049, ht := by decide },
  { original := ⟨49915, by norm_num⟩, p := 612061, hp := Block49664.hp612061, r := 599468, t := 60828, hrt := by decide, hc1 := Block49664.hc1612061, hpExp := Block49664.hpExp612061, ht := by decide },
  { original := ⟨49916, by norm_num⟩, p := 612071, hp := Block49664.hp612071, r := 90312, t := 39343, hrt := by decide, hc1 := Block49664.hc1612071, hpExp := Block49664.hpExp612071, ht := by decide },
  { original := ⟨49917, by norm_num⟩, p := 612083, hp := Block49664.hp612083, r := 6098, t := 209154, hrt := by decide, hc1 := Block49664.hc1612083, hpExp := Block49664.hpExp612083, ht := by decide },
  { original := ⟨49918, by norm_num⟩, p := 612113, hp := Block49664.hp612113, r := 185757, t := 286968, hrt := by decide, hc1 := Block49664.hc1612113, hpExp := Block49664.hpExp612113, ht := by decide },
  { original := ⟨49919, by norm_num⟩, p := 612113, hp := Block49664.hp612113, r := 290117, t := 17023, hrt := by decide, hc1 := Block49664.hc1612113, hpExp := Block49664.hpExp612113, ht := by decide },
  { original := ⟨49920, by norm_num⟩, p := 612113, hp := Block49664.hp612113, r := 306557, t := 308122, hrt := by decide, hc1 := Block49664.hc1612113, hpExp := Block49664.hpExp612113, ht := by decide },
  { original := ⟨49921, by norm_num⟩, p := 612133, hp := Block49664.hp612133, r := 227930, t := 82823, hrt := by decide, hc1 := Block49664.hc1612133, hpExp := Block49664.hpExp612133, ht := by decide },
  { original := ⟨49922, by norm_num⟩, p := 612137, hp := Block49664.hp612137, r := 995, t := 484581, hrt := by decide, hc1 := Block49664.hc1612137, hpExp := Block49664.hpExp612137, ht := by decide },
  { original := ⟨49923, by norm_num⟩, p := 612137, hp := Block49664.hp612137, r := 361320, t := 91814, hrt := by decide, hc1 := Block49664.hc1612137, hpExp := Block49664.hpExp612137, ht := by decide },
  { original := ⟨49924, by norm_num⟩, p := 612137, hp := Block49664.hp612137, r := 400816, t := 35742, hrt := by decide, hc1 := Block49664.hc1612137, hpExp := Block49664.hpExp612137, ht := by decide },
  { original := ⟨49925, by norm_num⟩, p := 612173, hp := Block49664.hp612173, r := 87663, t := 376420, hrt := by decide, hc1 := Block49664.hc1612173, hpExp := Block49664.hpExp612173, ht := by decide },
  { original := ⟨49926, by norm_num⟩, p := 612181, hp := Block49664.hp612181, r := 278031, t := 139485, hrt := by decide, hc1 := Block49664.hc1612181, hpExp := Block49664.hpExp612181, ht := by decide },
  { original := ⟨49927, by norm_num⟩, p := 612217, hp := Block49664.hp612217, r := 133890, t := 563210, hrt := by decide, hc1 := Block49664.hc1612217, hpExp := Block49664.hpExp612217, ht := by decide },
  { original := ⟨49928, by norm_num⟩, p := 612217, hp := Block49664.hp612217, r := 230344, t := 554803, hrt := by decide, hc1 := Block49664.hc1612217, hpExp := Block49664.hpExp612217, ht := by decide },
  { original := ⟨49929, by norm_num⟩, p := 612217, hp := Block49664.hp612217, r := 418226, t := 106421, hrt := by decide, hc1 := Block49664.hc1612217, hpExp := Block49664.hpExp612217, ht := by decide },
  { original := ⟨49930, by norm_num⟩, p := 612223, hp := Block49664.hp612223, r := 198536, t := 612156, hrt := by decide, hc1 := Block49664.hc1612223, hpExp := Block49664.hpExp612223, ht := by decide },
  { original := ⟨49931, by norm_num⟩, p := 612263, hp := Block49664.hp612263, r := 4072, t := 280710, hrt := by decide, hc1 := Block49664.hc1612263, hpExp := Block49664.hpExp612263, ht := by decide },
  { original := ⟨49932, by norm_num⟩, p := 612301, hp := Block49664.hp612301, r := 55180, t := 157588, hrt := by decide, hc1 := Block49664.hc1612301, hpExp := Block49664.hpExp612301, ht := by decide },
  { original := ⟨49933, by norm_num⟩, p := 612307, hp := Block49664.hp612307, r := 365233, t := 36693, hrt := by decide, hc1 := Block49664.hc1612307, hpExp := Block49664.hpExp612307, ht := by decide },
  { original := ⟨49934, by norm_num⟩, p := 612317, hp := Block49664.hp612317, r := 204800, t := 227139, hrt := by decide, hc1 := Block49664.hc1612317, hpExp := Block49664.hpExp612317, ht := by decide },
  { original := ⟨49935, by norm_num⟩, p := 612317, hp := Block49664.hp612317, r := 220804, t := 321589, hrt := by decide, hc1 := Block49664.hc1612317, hpExp := Block49664.hpExp612317, ht := by decide },
  { original := ⟨49936, by norm_num⟩, p := 612317, hp := Block49664.hp612317, r := 492160, t := 63589, hrt := by decide, hc1 := Block49664.hc1612317, hpExp := Block49664.hpExp612317, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime49664 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert49664 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert49664_original : CertSeq 49664 cert49664 := by intro i; fin_cases i <;> rfl

theorem cert49664_rawRoot (i : Fin 256) : rawEval (cert49664 i).p (cert49664 i).r = 0 := by
  exact cert_rawRoot (cert49664 i)

@[simp] theorem prime49664_absNorm (i : Fin 256) :
    (prime49664 i).asIdeal.absNorm = (cert49664 i).p := by
  simp [prime49664]

@[simp] theorem prime49664_inertiaDeg (i : Fin 256) :
    (prime49664 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime49664]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert49664_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert49664_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49664_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime49664_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
