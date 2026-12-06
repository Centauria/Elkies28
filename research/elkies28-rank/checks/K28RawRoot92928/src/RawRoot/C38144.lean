import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block38144
theorem hp457117 : Nat.Prime 457117 := by norm_num
theorem hc1457117 : (K28Cubic.c1 : ZMod 457117) ≠ 0 := by decide
theorem hpExp457117 : ¬ 457117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457151 : Nat.Prime 457151 := by norm_num
theorem hc1457151 : (K28Cubic.c1 : ZMod 457151) ≠ 0 := by decide
theorem hpExp457151 : ¬ 457151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457153 : Nat.Prime 457153 := by norm_num
theorem hc1457153 : (K28Cubic.c1 : ZMod 457153) ≠ 0 := by decide
theorem hpExp457153 : ¬ 457153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457183 : Nat.Prime 457183 := by norm_num
theorem hc1457183 : (K28Cubic.c1 : ZMod 457183) ≠ 0 := by decide
theorem hpExp457183 : ¬ 457183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457189 : Nat.Prime 457189 := by norm_num
theorem hc1457189 : (K28Cubic.c1 : ZMod 457189) ≠ 0 := by decide
theorem hpExp457189 : ¬ 457189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457201 : Nat.Prime 457201 := by norm_num
theorem hc1457201 : (K28Cubic.c1 : ZMod 457201) ≠ 0 := by decide
theorem hpExp457201 : ¬ 457201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457229 : Nat.Prime 457229 := by norm_num
theorem hc1457229 : (K28Cubic.c1 : ZMod 457229) ≠ 0 := by decide
theorem hpExp457229 : ¬ 457229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457241 : Nat.Prime 457241 := by norm_num
theorem hc1457241 : (K28Cubic.c1 : ZMod 457241) ≠ 0 := by decide
theorem hpExp457241 : ¬ 457241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457253 : Nat.Prime 457253 := by norm_num
theorem hc1457253 : (K28Cubic.c1 : ZMod 457253) ≠ 0 := by decide
theorem hpExp457253 : ¬ 457253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457267 : Nat.Prime 457267 := by norm_num
theorem hc1457267 : (K28Cubic.c1 : ZMod 457267) ≠ 0 := by decide
theorem hpExp457267 : ¬ 457267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457271 : Nat.Prime 457271 := by norm_num
theorem hc1457271 : (K28Cubic.c1 : ZMod 457271) ≠ 0 := by decide
theorem hpExp457271 : ¬ 457271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457277 : Nat.Prime 457277 := by norm_num
theorem hc1457277 : (K28Cubic.c1 : ZMod 457277) ≠ 0 := by decide
theorem hpExp457277 : ¬ 457277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457279 : Nat.Prime 457279 := by norm_num
theorem hc1457279 : (K28Cubic.c1 : ZMod 457279) ≠ 0 := by decide
theorem hpExp457279 : ¬ 457279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457307 : Nat.Prime 457307 := by norm_num
theorem hc1457307 : (K28Cubic.c1 : ZMod 457307) ≠ 0 := by decide
theorem hpExp457307 : ¬ 457307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457339 : Nat.Prime 457339 := by norm_num
theorem hc1457339 : (K28Cubic.c1 : ZMod 457339) ≠ 0 := by decide
theorem hpExp457339 : ¬ 457339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457363 : Nat.Prime 457363 := by norm_num
theorem hc1457363 : (K28Cubic.c1 : ZMod 457363) ≠ 0 := by decide
theorem hpExp457363 : ¬ 457363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457367 : Nat.Prime 457367 := by norm_num
theorem hc1457367 : (K28Cubic.c1 : ZMod 457367) ≠ 0 := by decide
theorem hpExp457367 : ¬ 457367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457393 : Nat.Prime 457393 := by norm_num
theorem hc1457393 : (K28Cubic.c1 : ZMod 457393) ≠ 0 := by decide
theorem hpExp457393 : ¬ 457393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457399 : Nat.Prime 457399 := by norm_num
theorem hc1457399 : (K28Cubic.c1 : ZMod 457399) ≠ 0 := by decide
theorem hpExp457399 : ¬ 457399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457411 : Nat.Prime 457411 := by norm_num
theorem hc1457411 : (K28Cubic.c1 : ZMod 457411) ≠ 0 := by decide
theorem hpExp457411 : ¬ 457411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457433 : Nat.Prime 457433 := by norm_num
theorem hc1457433 : (K28Cubic.c1 : ZMod 457433) ≠ 0 := by decide
theorem hpExp457433 : ¬ 457433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457459 : Nat.Prime 457459 := by norm_num
theorem hc1457459 : (K28Cubic.c1 : ZMod 457459) ≠ 0 := by decide
theorem hpExp457459 : ¬ 457459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457469 : Nat.Prime 457469 := by norm_num
theorem hc1457469 : (K28Cubic.c1 : ZMod 457469) ≠ 0 := by decide
theorem hpExp457469 : ¬ 457469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457507 : Nat.Prime 457507 := by norm_num
theorem hc1457507 : (K28Cubic.c1 : ZMod 457507) ≠ 0 := by decide
theorem hpExp457507 : ¬ 457507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457511 : Nat.Prime 457511 := by norm_num
theorem hc1457511 : (K28Cubic.c1 : ZMod 457511) ≠ 0 := by decide
theorem hpExp457511 : ¬ 457511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457517 : Nat.Prime 457517 := by norm_num
theorem hc1457517 : (K28Cubic.c1 : ZMod 457517) ≠ 0 := by decide
theorem hpExp457517 : ¬ 457517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457547 : Nat.Prime 457547 := by norm_num
theorem hc1457547 : (K28Cubic.c1 : ZMod 457547) ≠ 0 := by decide
theorem hpExp457547 : ¬ 457547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457553 : Nat.Prime 457553 := by norm_num
theorem hc1457553 : (K28Cubic.c1 : ZMod 457553) ≠ 0 := by decide
theorem hpExp457553 : ¬ 457553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457571 : Nat.Prime 457571 := by norm_num
theorem hc1457571 : (K28Cubic.c1 : ZMod 457571) ≠ 0 := by decide
theorem hpExp457571 : ¬ 457571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457607 : Nat.Prime 457607 := by norm_num
theorem hc1457607 : (K28Cubic.c1 : ZMod 457607) ≠ 0 := by decide
theorem hpExp457607 : ¬ 457607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457621 : Nat.Prime 457621 := by norm_num
theorem hc1457621 : (K28Cubic.c1 : ZMod 457621) ≠ 0 := by decide
theorem hpExp457621 : ¬ 457621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457643 : Nat.Prime 457643 := by norm_num
theorem hc1457643 : (K28Cubic.c1 : ZMod 457643) ≠ 0 := by decide
theorem hpExp457643 : ¬ 457643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457661 : Nat.Prime 457661 := by norm_num
theorem hc1457661 : (K28Cubic.c1 : ZMod 457661) ≠ 0 := by decide
theorem hpExp457661 : ¬ 457661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457679 : Nat.Prime 457679 := by norm_num
theorem hc1457679 : (K28Cubic.c1 : ZMod 457679) ≠ 0 := by decide
theorem hpExp457679 : ¬ 457679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457687 : Nat.Prime 457687 := by norm_num
theorem hc1457687 : (K28Cubic.c1 : ZMod 457687) ≠ 0 := by decide
theorem hpExp457687 : ¬ 457687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457697 : Nat.Prime 457697 := by norm_num
theorem hc1457697 : (K28Cubic.c1 : ZMod 457697) ≠ 0 := by decide
theorem hpExp457697 : ¬ 457697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457711 : Nat.Prime 457711 := by norm_num
theorem hc1457711 : (K28Cubic.c1 : ZMod 457711) ≠ 0 := by decide
theorem hpExp457711 : ¬ 457711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457739 : Nat.Prime 457739 := by norm_num
theorem hc1457739 : (K28Cubic.c1 : ZMod 457739) ≠ 0 := by decide
theorem hpExp457739 : ¬ 457739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457757 : Nat.Prime 457757 := by norm_num
theorem hc1457757 : (K28Cubic.c1 : ZMod 457757) ≠ 0 := by decide
theorem hpExp457757 : ¬ 457757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457789 : Nat.Prime 457789 := by norm_num
theorem hc1457789 : (K28Cubic.c1 : ZMod 457789) ≠ 0 := by decide
theorem hpExp457789 : ¬ 457789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457799 : Nat.Prime 457799 := by norm_num
theorem hc1457799 : (K28Cubic.c1 : ZMod 457799) ≠ 0 := by decide
theorem hpExp457799 : ¬ 457799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457813 : Nat.Prime 457813 := by norm_num
theorem hc1457813 : (K28Cubic.c1 : ZMod 457813) ≠ 0 := by decide
theorem hpExp457813 : ¬ 457813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457817 : Nat.Prime 457817 := by norm_num
theorem hc1457817 : (K28Cubic.c1 : ZMod 457817) ≠ 0 := by decide
theorem hpExp457817 : ¬ 457817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457889 : Nat.Prime 457889 := by norm_num
theorem hc1457889 : (K28Cubic.c1 : ZMod 457889) ≠ 0 := by decide
theorem hpExp457889 : ¬ 457889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457913 : Nat.Prime 457913 := by norm_num
theorem hc1457913 : (K28Cubic.c1 : ZMod 457913) ≠ 0 := by decide
theorem hpExp457913 : ¬ 457913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457943 : Nat.Prime 457943 := by norm_num
theorem hc1457943 : (K28Cubic.c1 : ZMod 457943) ≠ 0 := by decide
theorem hpExp457943 : ¬ 457943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457979 : Nat.Prime 457979 := by norm_num
theorem hc1457979 : (K28Cubic.c1 : ZMod 457979) ≠ 0 := by decide
theorem hpExp457979 : ¬ 457979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp457981 : Nat.Prime 457981 := by norm_num
theorem hc1457981 : (K28Cubic.c1 : ZMod 457981) ≠ 0 := by decide
theorem hpExp457981 : ¬ 457981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458009 : Nat.Prime 458009 := by norm_num
theorem hc1458009 : (K28Cubic.c1 : ZMod 458009) ≠ 0 := by decide
theorem hpExp458009 : ¬ 458009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458027 : Nat.Prime 458027 := by norm_num
theorem hc1458027 : (K28Cubic.c1 : ZMod 458027) ≠ 0 := by decide
theorem hpExp458027 : ¬ 458027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458047 : Nat.Prime 458047 := by norm_num
theorem hc1458047 : (K28Cubic.c1 : ZMod 458047) ≠ 0 := by decide
theorem hpExp458047 : ¬ 458047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458069 : Nat.Prime 458069 := by norm_num
theorem hc1458069 : (K28Cubic.c1 : ZMod 458069) ≠ 0 := by decide
theorem hpExp458069 : ¬ 458069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458179 : Nat.Prime 458179 := by norm_num
theorem hc1458179 : (K28Cubic.c1 : ZMod 458179) ≠ 0 := by decide
theorem hpExp458179 : ¬ 458179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458189 : Nat.Prime 458189 := by norm_num
theorem hc1458189 : (K28Cubic.c1 : ZMod 458189) ≠ 0 := by decide
theorem hpExp458189 : ¬ 458189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458191 : Nat.Prime 458191 := by norm_num
theorem hc1458191 : (K28Cubic.c1 : ZMod 458191) ≠ 0 := by decide
theorem hpExp458191 : ¬ 458191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458197 : Nat.Prime 458197 := by norm_num
theorem hc1458197 : (K28Cubic.c1 : ZMod 458197) ≠ 0 := by decide
theorem hpExp458197 : ¬ 458197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458207 : Nat.Prime 458207 := by norm_num
theorem hc1458207 : (K28Cubic.c1 : ZMod 458207) ≠ 0 := by decide
theorem hpExp458207 : ¬ 458207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458317 : Nat.Prime 458317 := by norm_num
theorem hc1458317 : (K28Cubic.c1 : ZMod 458317) ≠ 0 := by decide
theorem hpExp458317 : ¬ 458317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458323 : Nat.Prime 458323 := by norm_num
theorem hc1458323 : (K28Cubic.c1 : ZMod 458323) ≠ 0 := by decide
theorem hpExp458323 : ¬ 458323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458327 : Nat.Prime 458327 := by norm_num
theorem hc1458327 : (K28Cubic.c1 : ZMod 458327) ≠ 0 := by decide
theorem hpExp458327 : ¬ 458327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458357 : Nat.Prime 458357 := by norm_num
theorem hc1458357 : (K28Cubic.c1 : ZMod 458357) ≠ 0 := by decide
theorem hpExp458357 : ¬ 458357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458377 : Nat.Prime 458377 := by norm_num
theorem hc1458377 : (K28Cubic.c1 : ZMod 458377) ≠ 0 := by decide
theorem hpExp458377 : ¬ 458377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458399 : Nat.Prime 458399 := by norm_num
theorem hc1458399 : (K28Cubic.c1 : ZMod 458399) ≠ 0 := by decide
theorem hpExp458399 : ¬ 458399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458449 : Nat.Prime 458449 := by norm_num
theorem hc1458449 : (K28Cubic.c1 : ZMod 458449) ≠ 0 := by decide
theorem hpExp458449 : ¬ 458449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458477 : Nat.Prime 458477 := by norm_num
theorem hc1458477 : (K28Cubic.c1 : ZMod 458477) ≠ 0 := by decide
theorem hpExp458477 : ¬ 458477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458501 : Nat.Prime 458501 := by norm_num
theorem hc1458501 : (K28Cubic.c1 : ZMod 458501) ≠ 0 := by decide
theorem hpExp458501 : ¬ 458501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458531 : Nat.Prime 458531 := by norm_num
theorem hc1458531 : (K28Cubic.c1 : ZMod 458531) ≠ 0 := by decide
theorem hpExp458531 : ¬ 458531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458533 : Nat.Prime 458533 := by norm_num
theorem hc1458533 : (K28Cubic.c1 : ZMod 458533) ≠ 0 := by decide
theorem hpExp458533 : ¬ 458533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458543 : Nat.Prime 458543 := by norm_num
theorem hc1458543 : (K28Cubic.c1 : ZMod 458543) ≠ 0 := by decide
theorem hpExp458543 : ¬ 458543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458573 : Nat.Prime 458573 := by norm_num
theorem hc1458573 : (K28Cubic.c1 : ZMod 458573) ≠ 0 := by decide
theorem hpExp458573 : ¬ 458573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458599 : Nat.Prime 458599 := by norm_num
theorem hc1458599 : (K28Cubic.c1 : ZMod 458599) ≠ 0 := by decide
theorem hpExp458599 : ¬ 458599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458651 : Nat.Prime 458651 := by norm_num
theorem hc1458651 : (K28Cubic.c1 : ZMod 458651) ≠ 0 := by decide
theorem hpExp458651 : ¬ 458651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458663 : Nat.Prime 458663 := by norm_num
theorem hc1458663 : (K28Cubic.c1 : ZMod 458663) ≠ 0 := by decide
theorem hpExp458663 : ¬ 458663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458683 : Nat.Prime 458683 := by norm_num
theorem hc1458683 : (K28Cubic.c1 : ZMod 458683) ≠ 0 := by decide
theorem hpExp458683 : ¬ 458683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458719 : Nat.Prime 458719 := by norm_num
theorem hc1458719 : (K28Cubic.c1 : ZMod 458719) ≠ 0 := by decide
theorem hpExp458719 : ¬ 458719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458747 : Nat.Prime 458747 := by norm_num
theorem hc1458747 : (K28Cubic.c1 : ZMod 458747) ≠ 0 := by decide
theorem hpExp458747 : ¬ 458747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458791 : Nat.Prime 458791 := by norm_num
theorem hc1458791 : (K28Cubic.c1 : ZMod 458791) ≠ 0 := by decide
theorem hpExp458791 : ¬ 458791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458807 : Nat.Prime 458807 := by norm_num
theorem hc1458807 : (K28Cubic.c1 : ZMod 458807) ≠ 0 := by decide
theorem hpExp458807 : ¬ 458807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458819 : Nat.Prime 458819 := by norm_num
theorem hc1458819 : (K28Cubic.c1 : ZMod 458819) ≠ 0 := by decide
theorem hpExp458819 : ¬ 458819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458849 : Nat.Prime 458849 := by norm_num
theorem hc1458849 : (K28Cubic.c1 : ZMod 458849) ≠ 0 := by decide
theorem hpExp458849 : ¬ 458849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458863 : Nat.Prime 458863 := by norm_num
theorem hc1458863 : (K28Cubic.c1 : ZMod 458863) ≠ 0 := by decide
theorem hpExp458863 : ¬ 458863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458879 : Nat.Prime 458879 := by norm_num
theorem hc1458879 : (K28Cubic.c1 : ZMod 458879) ≠ 0 := by decide
theorem hpExp458879 : ¬ 458879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458897 : Nat.Prime 458897 := by norm_num
theorem hc1458897 : (K28Cubic.c1 : ZMod 458897) ≠ 0 := by decide
theorem hpExp458897 : ¬ 458897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458917 : Nat.Prime 458917 := by norm_num
theorem hc1458917 : (K28Cubic.c1 : ZMod 458917) ≠ 0 := by decide
theorem hpExp458917 : ¬ 458917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458929 : Nat.Prime 458929 := by norm_num
theorem hc1458929 : (K28Cubic.c1 : ZMod 458929) ≠ 0 := by decide
theorem hpExp458929 : ¬ 458929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458947 : Nat.Prime 458947 := by norm_num
theorem hc1458947 : (K28Cubic.c1 : ZMod 458947) ≠ 0 := by decide
theorem hpExp458947 : ¬ 458947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458971 : Nat.Prime 458971 := by norm_num
theorem hc1458971 : (K28Cubic.c1 : ZMod 458971) ≠ 0 := by decide
theorem hpExp458971 : ¬ 458971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp458987 : Nat.Prime 458987 := by norm_num
theorem hc1458987 : (K28Cubic.c1 : ZMod 458987) ≠ 0 := by decide
theorem hpExp458987 : ¬ 458987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 458987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459007 : Nat.Prime 459007 := by norm_num
theorem hc1459007 : (K28Cubic.c1 : ZMod 459007) ≠ 0 := by decide
theorem hpExp459007 : ¬ 459007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459013 : Nat.Prime 459013 := by norm_num
theorem hc1459013 : (K28Cubic.c1 : ZMod 459013) ≠ 0 := by decide
theorem hpExp459013 : ¬ 459013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459023 : Nat.Prime 459023 := by norm_num
theorem hc1459023 : (K28Cubic.c1 : ZMod 459023) ≠ 0 := by decide
theorem hpExp459023 : ¬ 459023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459047 : Nat.Prime 459047 := by norm_num
theorem hc1459047 : (K28Cubic.c1 : ZMod 459047) ≠ 0 := by decide
theorem hpExp459047 : ¬ 459047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459089 : Nat.Prime 459089 := by norm_num
theorem hc1459089 : (K28Cubic.c1 : ZMod 459089) ≠ 0 := by decide
theorem hpExp459089 : ¬ 459089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459091 : Nat.Prime 459091 := by norm_num
theorem hc1459091 : (K28Cubic.c1 : ZMod 459091) ≠ 0 := by decide
theorem hpExp459091 : ¬ 459091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459127 : Nat.Prime 459127 := by norm_num
theorem hc1459127 : (K28Cubic.c1 : ZMod 459127) ≠ 0 := by decide
theorem hpExp459127 : ¬ 459127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459167 : Nat.Prime 459167 := by norm_num
theorem hc1459167 : (K28Cubic.c1 : ZMod 459167) ≠ 0 := by decide
theorem hpExp459167 : ¬ 459167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459169 : Nat.Prime 459169 := by norm_num
theorem hc1459169 : (K28Cubic.c1 : ZMod 459169) ≠ 0 := by decide
theorem hpExp459169 : ¬ 459169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459181 : Nat.Prime 459181 := by norm_num
theorem hc1459181 : (K28Cubic.c1 : ZMod 459181) ≠ 0 := by decide
theorem hpExp459181 : ¬ 459181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459209 : Nat.Prime 459209 := by norm_num
theorem hc1459209 : (K28Cubic.c1 : ZMod 459209) ≠ 0 := by decide
theorem hpExp459209 : ¬ 459209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459223 : Nat.Prime 459223 := by norm_num
theorem hc1459223 : (K28Cubic.c1 : ZMod 459223) ≠ 0 := by decide
theorem hpExp459223 : ¬ 459223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459233 : Nat.Prime 459233 := by norm_num
theorem hc1459233 : (K28Cubic.c1 : ZMod 459233) ≠ 0 := by decide
theorem hpExp459233 : ¬ 459233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459301 : Nat.Prime 459301 := by norm_num
theorem hc1459301 : (K28Cubic.c1 : ZMod 459301) ≠ 0 := by decide
theorem hpExp459301 : ¬ 459301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459337 : Nat.Prime 459337 := by norm_num
theorem hc1459337 : (K28Cubic.c1 : ZMod 459337) ≠ 0 := by decide
theorem hpExp459337 : ¬ 459337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459341 : Nat.Prime 459341 := by norm_num
theorem hc1459341 : (K28Cubic.c1 : ZMod 459341) ≠ 0 := by decide
theorem hpExp459341 : ¬ 459341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459343 : Nat.Prime 459343 := by norm_num
theorem hc1459343 : (K28Cubic.c1 : ZMod 459343) ≠ 0 := by decide
theorem hpExp459343 : ¬ 459343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459353 : Nat.Prime 459353 := by norm_num
theorem hc1459353 : (K28Cubic.c1 : ZMod 459353) ≠ 0 := by decide
theorem hpExp459353 : ¬ 459353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459377 : Nat.Prime 459377 := by norm_num
theorem hc1459377 : (K28Cubic.c1 : ZMod 459377) ≠ 0 := by decide
theorem hpExp459377 : ¬ 459377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459383 : Nat.Prime 459383 := by norm_num
theorem hc1459383 : (K28Cubic.c1 : ZMod 459383) ≠ 0 := by decide
theorem hpExp459383 : ¬ 459383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459421 : Nat.Prime 459421 := by norm_num
theorem hc1459421 : (K28Cubic.c1 : ZMod 459421) ≠ 0 := by decide
theorem hpExp459421 : ¬ 459421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459427 : Nat.Prime 459427 := by norm_num
theorem hc1459427 : (K28Cubic.c1 : ZMod 459427) ≠ 0 := by decide
theorem hpExp459427 : ¬ 459427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459443 : Nat.Prime 459443 := by norm_num
theorem hc1459443 : (K28Cubic.c1 : ZMod 459443) ≠ 0 := by decide
theorem hpExp459443 : ¬ 459443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459463 : Nat.Prime 459463 := by norm_num
theorem hc1459463 : (K28Cubic.c1 : ZMod 459463) ≠ 0 := by decide
theorem hpExp459463 : ¬ 459463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459467 : Nat.Prime 459467 := by norm_num
theorem hc1459467 : (K28Cubic.c1 : ZMod 459467) ≠ 0 := by decide
theorem hpExp459467 : ¬ 459467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459469 : Nat.Prime 459469 := by norm_num
theorem hc1459469 : (K28Cubic.c1 : ZMod 459469) ≠ 0 := by decide
theorem hpExp459469 : ¬ 459469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459479 : Nat.Prime 459479 := by norm_num
theorem hc1459479 : (K28Cubic.c1 : ZMod 459479) ≠ 0 := by decide
theorem hpExp459479 : ¬ 459479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459509 : Nat.Prime 459509 := by norm_num
theorem hc1459509 : (K28Cubic.c1 : ZMod 459509) ≠ 0 := by decide
theorem hpExp459509 : ¬ 459509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459521 : Nat.Prime 459521 := by norm_num
theorem hc1459521 : (K28Cubic.c1 : ZMod 459521) ≠ 0 := by decide
theorem hpExp459521 : ¬ 459521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459523 : Nat.Prime 459523 := by norm_num
theorem hc1459523 : (K28Cubic.c1 : ZMod 459523) ≠ 0 := by decide
theorem hpExp459523 : ¬ 459523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459593 : Nat.Prime 459593 := by norm_num
theorem hc1459593 : (K28Cubic.c1 : ZMod 459593) ≠ 0 := by decide
theorem hpExp459593 : ¬ 459593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459607 : Nat.Prime 459607 := by norm_num
theorem hc1459607 : (K28Cubic.c1 : ZMod 459607) ≠ 0 := by decide
theorem hpExp459607 : ¬ 459607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459611 : Nat.Prime 459611 := by norm_num
theorem hc1459611 : (K28Cubic.c1 : ZMod 459611) ≠ 0 := by decide
theorem hpExp459611 : ¬ 459611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459623 : Nat.Prime 459623 := by norm_num
theorem hc1459623 : (K28Cubic.c1 : ZMod 459623) ≠ 0 := by decide
theorem hpExp459623 : ¬ 459623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459631 : Nat.Prime 459631 := by norm_num
theorem hc1459631 : (K28Cubic.c1 : ZMod 459631) ≠ 0 := by decide
theorem hpExp459631 : ¬ 459631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459647 : Nat.Prime 459647 := by norm_num
theorem hc1459647 : (K28Cubic.c1 : ZMod 459647) ≠ 0 := by decide
theorem hpExp459647 : ¬ 459647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459649 : Nat.Prime 459649 := by norm_num
theorem hc1459649 : (K28Cubic.c1 : ZMod 459649) ≠ 0 := by decide
theorem hpExp459649 : ¬ 459649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459671 : Nat.Prime 459671 := by norm_num
theorem hc1459671 : (K28Cubic.c1 : ZMod 459671) ≠ 0 := by decide
theorem hpExp459671 : ¬ 459671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459677 : Nat.Prime 459677 := by norm_num
theorem hc1459677 : (K28Cubic.c1 : ZMod 459677) ≠ 0 := by decide
theorem hpExp459677 : ¬ 459677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459703 : Nat.Prime 459703 := by norm_num
theorem hc1459703 : (K28Cubic.c1 : ZMod 459703) ≠ 0 := by decide
theorem hpExp459703 : ¬ 459703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459763 : Nat.Prime 459763 := by norm_num
theorem hc1459763 : (K28Cubic.c1 : ZMod 459763) ≠ 0 := by decide
theorem hpExp459763 : ¬ 459763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459803 : Nat.Prime 459803 := by norm_num
theorem hc1459803 : (K28Cubic.c1 : ZMod 459803) ≠ 0 := by decide
theorem hpExp459803 : ¬ 459803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459817 : Nat.Prime 459817 := by norm_num
theorem hc1459817 : (K28Cubic.c1 : ZMod 459817) ≠ 0 := by decide
theorem hpExp459817 : ¬ 459817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459841 : Nat.Prime 459841 := by norm_num
theorem hc1459841 : (K28Cubic.c1 : ZMod 459841) ≠ 0 := by decide
theorem hpExp459841 : ¬ 459841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459913 : Nat.Prime 459913 := by norm_num
theorem hc1459913 : (K28Cubic.c1 : ZMod 459913) ≠ 0 := by decide
theorem hpExp459913 : ¬ 459913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459923 : Nat.Prime 459923 := by norm_num
theorem hc1459923 : (K28Cubic.c1 : ZMod 459923) ≠ 0 := by decide
theorem hpExp459923 : ¬ 459923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459937 : Nat.Prime 459937 := by norm_num
theorem hc1459937 : (K28Cubic.c1 : ZMod 459937) ≠ 0 := by decide
theorem hpExp459937 : ¬ 459937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp459961 : Nat.Prime 459961 := by norm_num
theorem hc1459961 : (K28Cubic.c1 : ZMod 459961) ≠ 0 := by decide
theorem hpExp459961 : ¬ 459961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 459961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460039 : Nat.Prime 460039 := by norm_num
theorem hc1460039 : (K28Cubic.c1 : ZMod 460039) ≠ 0 := by decide
theorem hpExp460039 : ¬ 460039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460051 : Nat.Prime 460051 := by norm_num
theorem hc1460051 : (K28Cubic.c1 : ZMod 460051) ≠ 0 := by decide
theorem hpExp460051 : ¬ 460051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460063 : Nat.Prime 460063 := by norm_num
theorem hc1460063 : (K28Cubic.c1 : ZMod 460063) ≠ 0 := by decide
theorem hpExp460063 : ¬ 460063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460079 : Nat.Prime 460079 := by norm_num
theorem hc1460079 : (K28Cubic.c1 : ZMod 460079) ≠ 0 := by decide
theorem hpExp460079 : ¬ 460079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460087 : Nat.Prime 460087 := by norm_num
theorem hc1460087 : (K28Cubic.c1 : ZMod 460087) ≠ 0 := by decide
theorem hpExp460087 : ¬ 460087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460091 : Nat.Prime 460091 := by norm_num
theorem hc1460091 : (K28Cubic.c1 : ZMod 460091) ≠ 0 := by decide
theorem hpExp460091 : ¬ 460091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460111 : Nat.Prime 460111 := by norm_num
theorem hc1460111 : (K28Cubic.c1 : ZMod 460111) ≠ 0 := by decide
theorem hpExp460111 : ¬ 460111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460147 : Nat.Prime 460147 := by norm_num
theorem hc1460147 : (K28Cubic.c1 : ZMod 460147) ≠ 0 := by decide
theorem hpExp460147 : ¬ 460147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460171 : Nat.Prime 460171 := by norm_num
theorem hc1460171 : (K28Cubic.c1 : ZMod 460171) ≠ 0 := by decide
theorem hpExp460171 : ¬ 460171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460181 : Nat.Prime 460181 := by norm_num
theorem hc1460181 : (K28Cubic.c1 : ZMod 460181) ≠ 0 := by decide
theorem hpExp460181 : ¬ 460181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460189 : Nat.Prime 460189 := by norm_num
theorem hc1460189 : (K28Cubic.c1 : ZMod 460189) ≠ 0 := by decide
theorem hpExp460189 : ¬ 460189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460211 : Nat.Prime 460211 := by norm_num
theorem hc1460211 : (K28Cubic.c1 : ZMod 460211) ≠ 0 := by decide
theorem hpExp460211 : ¬ 460211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460231 : Nat.Prime 460231 := by norm_num
theorem hc1460231 : (K28Cubic.c1 : ZMod 460231) ≠ 0 := by decide
theorem hpExp460231 : ¬ 460231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460267 : Nat.Prime 460267 := by norm_num
theorem hc1460267 : (K28Cubic.c1 : ZMod 460267) ≠ 0 := by decide
theorem hpExp460267 : ¬ 460267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460289 : Nat.Prime 460289 := by norm_num
theorem hc1460289 : (K28Cubic.c1 : ZMod 460289) ≠ 0 := by decide
theorem hpExp460289 : ¬ 460289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460301 : Nat.Prime 460301 := by norm_num
theorem hc1460301 : (K28Cubic.c1 : ZMod 460301) ≠ 0 := by decide
theorem hpExp460301 : ¬ 460301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460349 : Nat.Prime 460349 := by norm_num
theorem hc1460349 : (K28Cubic.c1 : ZMod 460349) ≠ 0 := by decide
theorem hpExp460349 : ¬ 460349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460373 : Nat.Prime 460373 := by norm_num
theorem hc1460373 : (K28Cubic.c1 : ZMod 460373) ≠ 0 := by decide
theorem hpExp460373 : ¬ 460373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460403 : Nat.Prime 460403 := by norm_num
theorem hc1460403 : (K28Cubic.c1 : ZMod 460403) ≠ 0 := by decide
theorem hpExp460403 : ¬ 460403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460409 : Nat.Prime 460409 := by norm_num
theorem hc1460409 : (K28Cubic.c1 : ZMod 460409) ≠ 0 := by decide
theorem hpExp460409 : ¬ 460409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460463 : Nat.Prime 460463 := by norm_num
theorem hc1460463 : (K28Cubic.c1 : ZMod 460463) ≠ 0 := by decide
theorem hpExp460463 : ¬ 460463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460477 : Nat.Prime 460477 := by norm_num
theorem hc1460477 : (K28Cubic.c1 : ZMod 460477) ≠ 0 := by decide
theorem hpExp460477 : ¬ 460477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460543 : Nat.Prime 460543 := by norm_num
theorem hc1460543 : (K28Cubic.c1 : ZMod 460543) ≠ 0 := by decide
theorem hpExp460543 : ¬ 460543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460589 : Nat.Prime 460589 := by norm_num
theorem hc1460589 : (K28Cubic.c1 : ZMod 460589) ≠ 0 := by decide
theorem hpExp460589 : ¬ 460589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp460619 : Nat.Prime 460619 := by norm_num
theorem hc1460619 : (K28Cubic.c1 : ZMod 460619) ≠ 0 := by decide
theorem hpExp460619 : ¬ 460619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 460619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block38144

/-- Raw-root certificates 38144 through 38399; original columns are stored explicitly. -/
def cert38144 : Fin 256 → RootCert := ![
  { original := ⟨38161, by norm_num⟩, p := 457117, hp := Block38144.hp457117, r := 405654, t := 300017, hrt := by decide, hc1 := Block38144.hc1457117, hpExp := Block38144.hpExp457117, ht := by decide },
  { original := ⟨38162, by norm_num⟩, p := 457151, hp := Block38144.hp457151, r := 258648, t := 106027, hrt := by decide, hc1 := Block38144.hc1457151, hpExp := Block38144.hpExp457151, ht := by decide },
  { original := ⟨38163, by norm_num⟩, p := 457151, hp := Block38144.hp457151, r := 349971, t := 131878, hrt := by decide, hc1 := Block38144.hc1457151, hpExp := Block38144.hpExp457151, ht := by decide },
  { original := ⟨38164, by norm_num⟩, p := 457151, hp := Block38144.hp457151, r := 376057, t := 219246, hrt := by decide, hc1 := Block38144.hc1457151, hpExp := Block38144.hpExp457151, ht := by decide },
  { original := ⟨38165, by norm_num⟩, p := 457153, hp := Block38144.hp457153, r := 259406, t := 407601, hrt := by decide, hc1 := Block38144.hc1457153, hpExp := Block38144.hpExp457153, ht := by decide },
  { original := ⟨38166, by norm_num⟩, p := 457183, hp := Block38144.hp457183, r := 161291, t := 265209, hrt := by decide, hc1 := Block38144.hc1457183, hpExp := Block38144.hpExp457183, ht := by decide },
  { original := ⟨38167, by norm_num⟩, p := 457189, hp := Block38144.hp457189, r := 52510, t := 29419, hrt := by decide, hc1 := Block38144.hc1457189, hpExp := Block38144.hpExp457189, ht := by decide },
  { original := ⟨38168, by norm_num⟩, p := 457189, hp := Block38144.hp457189, r := 424643, t := 61042, hrt := by decide, hc1 := Block38144.hc1457189, hpExp := Block38144.hpExp457189, ht := by decide },
  { original := ⟨38169, by norm_num⟩, p := 457189, hp := Block38144.hp457189, r := 435064, t := 366728, hrt := by decide, hc1 := Block38144.hc1457189, hpExp := Block38144.hpExp457189, ht := by decide },
  { original := ⟨38170, by norm_num⟩, p := 457201, hp := Block38144.hp457201, r := 272014, t := 395323, hrt := by decide, hc1 := Block38144.hc1457201, hpExp := Block38144.hpExp457201, ht := by decide },
  { original := ⟨38171, by norm_num⟩, p := 457229, hp := Block38144.hp457229, r := 33075, t := 185704, hrt := by decide, hc1 := Block38144.hc1457229, hpExp := Block38144.hpExp457229, ht := by decide },
  { original := ⟨38172, by norm_num⟩, p := 457229, hp := Block38144.hp457229, r := 156789, t := 424283, hrt := by decide, hc1 := Block38144.hc1457229, hpExp := Block38144.hpExp457229, ht := by decide },
  { original := ⟨38173, by norm_num⟩, p := 457229, hp := Block38144.hp457229, r := 317025, t := 304471, hrt := by decide, hc1 := Block38144.hc1457229, hpExp := Block38144.hpExp457229, ht := by decide },
  { original := ⟨38174, by norm_num⟩, p := 457241, hp := Block38144.hp457241, r := 290210, t := 217231, hrt := by decide, hc1 := Block38144.hc1457241, hpExp := Block38144.hpExp457241, ht := by decide },
  { original := ⟨38175, by norm_num⟩, p := 457253, hp := Block38144.hp457253, r := 318195, t := 353135, hrt := by decide, hc1 := Block38144.hc1457253, hpExp := Block38144.hpExp457253, ht := by decide },
  { original := ⟨38176, by norm_num⟩, p := 457267, hp := Block38144.hp457267, r := 239550, t := 216765, hrt := by decide, hc1 := Block38144.hc1457267, hpExp := Block38144.hpExp457267, ht := by decide },
  { original := ⟨38177, by norm_num⟩, p := 457271, hp := Block38144.hp457271, r := 33896, t := 205838, hrt := by decide, hc1 := Block38144.hc1457271, hpExp := Block38144.hpExp457271, ht := by decide },
  { original := ⟨38178, by norm_num⟩, p := 457271, hp := Block38144.hp457271, r := 49260, t := 137276, hrt := by decide, hc1 := Block38144.hc1457271, hpExp := Block38144.hpExp457271, ht := by decide },
  { original := ⟨38179, by norm_num⟩, p := 457271, hp := Block38144.hp457271, r := 72675, t := 114157, hrt := by decide, hc1 := Block38144.hc1457271, hpExp := Block38144.hpExp457271, ht := by decide },
  { original := ⟨38180, by norm_num⟩, p := 457277, hp := Block38144.hp457277, r := 275115, t := 335659, hrt := by decide, hc1 := Block38144.hc1457277, hpExp := Block38144.hpExp457277, ht := by decide },
  { original := ⟨38181, by norm_num⟩, p := 457279, hp := Block38144.hp457279, r := 295835, t := 15359, hrt := by decide, hc1 := Block38144.hc1457279, hpExp := Block38144.hpExp457279, ht := by decide },
  { original := ⟨38182, by norm_num⟩, p := 457307, hp := Block38144.hp457307, r := 19300, t := 276848, hrt := by decide, hc1 := Block38144.hc1457307, hpExp := Block38144.hpExp457307, ht := by decide },
  { original := ⟨38183, by norm_num⟩, p := 457339, hp := Block38144.hp457339, r := 387838, t := 193755, hrt := by decide, hc1 := Block38144.hc1457339, hpExp := Block38144.hpExp457339, ht := by decide },
  { original := ⟨38184, by norm_num⟩, p := 457363, hp := Block38144.hp457363, r := 8225, t := 424403, hrt := by decide, hc1 := Block38144.hc1457363, hpExp := Block38144.hpExp457363, ht := by decide },
  { original := ⟨38185, by norm_num⟩, p := 457363, hp := Block38144.hp457363, r := 221525, t := 148713, hrt := by decide, hc1 := Block38144.hc1457363, hpExp := Block38144.hpExp457363, ht := by decide },
  { original := ⟨38186, by norm_num⟩, p := 457363, hp := Block38144.hp457363, r := 301834, t := 341610, hrt := by decide, hc1 := Block38144.hc1457363, hpExp := Block38144.hpExp457363, ht := by decide },
  { original := ⟨38187, by norm_num⟩, p := 457367, hp := Block38144.hp457367, r := 216522, t := 29432, hrt := by decide, hc1 := Block38144.hc1457367, hpExp := Block38144.hpExp457367, ht := by decide },
  { original := ⟨38188, by norm_num⟩, p := 457393, hp := Block38144.hp457393, r := 149030, t := 334529, hrt := by decide, hc1 := Block38144.hc1457393, hpExp := Block38144.hpExp457393, ht := by decide },
  { original := ⟨38189, by norm_num⟩, p := 457393, hp := Block38144.hp457393, r := 211533, t := 74257, hrt := by decide, hc1 := Block38144.hc1457393, hpExp := Block38144.hpExp457393, ht := by decide },
  { original := ⟨38190, by norm_num⟩, p := 457393, hp := Block38144.hp457393, r := 226469, t := 48607, hrt := by decide, hc1 := Block38144.hc1457393, hpExp := Block38144.hpExp457393, ht := by decide },
  { original := ⟨38191, by norm_num⟩, p := 457399, hp := Block38144.hp457399, r := 335495, t := 91776, hrt := by decide, hc1 := Block38144.hc1457399, hpExp := Block38144.hpExp457399, ht := by decide },
  { original := ⟨38192, by norm_num⟩, p := 457411, hp := Block38144.hp457411, r := 265285, t := 235381, hrt := by decide, hc1 := Block38144.hc1457411, hpExp := Block38144.hpExp457411, ht := by decide },
  { original := ⟨38193, by norm_num⟩, p := 457411, hp := Block38144.hp457411, r := 350462, t := 190553, hrt := by decide, hc1 := Block38144.hc1457411, hpExp := Block38144.hpExp457411, ht := by decide },
  { original := ⟨38194, by norm_num⟩, p := 457411, hp := Block38144.hp457411, r := 407464, t := 31477, hrt := by decide, hc1 := Block38144.hc1457411, hpExp := Block38144.hpExp457411, ht := by decide },
  { original := ⟨38195, by norm_num⟩, p := 457433, hp := Block38144.hp457433, r := 253862, t := 31977, hrt := by decide, hc1 := Block38144.hc1457433, hpExp := Block38144.hpExp457433, ht := by decide },
  { original := ⟨38196, by norm_num⟩, p := 457459, hp := Block38144.hp457459, r := 23362, t := 299325, hrt := by decide, hc1 := Block38144.hc1457459, hpExp := Block38144.hpExp457459, ht := by decide },
  { original := ⟨38197, by norm_num⟩, p := 457469, hp := Block38144.hp457469, r := 138045, t := 132927, hrt := by decide, hc1 := Block38144.hc1457469, hpExp := Block38144.hpExp457469, ht := by decide },
  { original := ⟨38198, by norm_num⟩, p := 457507, hp := Block38144.hp457507, r := 271522, t := 174995, hrt := by decide, hc1 := Block38144.hc1457507, hpExp := Block38144.hpExp457507, ht := by decide },
  { original := ⟨38199, by norm_num⟩, p := 457511, hp := Block38144.hp457511, r := 271639, t := 212351, hrt := by decide, hc1 := Block38144.hc1457511, hpExp := Block38144.hpExp457511, ht := by decide },
  { original := ⟨38200, by norm_num⟩, p := 457517, hp := Block38144.hp457517, r := 131896, t := 244973, hrt := by decide, hc1 := Block38144.hc1457517, hpExp := Block38144.hpExp457517, ht := by decide },
  { original := ⟨38201, by norm_num⟩, p := 457547, hp := Block38144.hp457547, r := 438000, t := 376231, hrt := by decide, hc1 := Block38144.hc1457547, hpExp := Block38144.hpExp457547, ht := by decide },
  { original := ⟨38202, by norm_num⟩, p := 457553, hp := Block38144.hp457553, r := 19659, t := 454191, hrt := by decide, hc1 := Block38144.hc1457553, hpExp := Block38144.hpExp457553, ht := by decide },
  { original := ⟨38203, by norm_num⟩, p := 457553, hp := Block38144.hp457553, r := 318090, t := 340199, hrt := by decide, hc1 := Block38144.hc1457553, hpExp := Block38144.hpExp457553, ht := by decide },
  { original := ⟨38204, by norm_num⟩, p := 457553, hp := Block38144.hp457553, r := 353625, t := 120716, hrt := by decide, hc1 := Block38144.hc1457553, hpExp := Block38144.hpExp457553, ht := by decide },
  { original := ⟨38205, by norm_num⟩, p := 457571, hp := Block38144.hp457571, r := 30311, t := 248623, hrt := by decide, hc1 := Block38144.hc1457571, hpExp := Block38144.hpExp457571, ht := by decide },
  { original := ⟨38206, by norm_num⟩, p := 457607, hp := Block38144.hp457607, r := 245664, t := 200786, hrt := by decide, hc1 := Block38144.hc1457607, hpExp := Block38144.hpExp457607, ht := by decide },
  { original := ⟨38207, by norm_num⟩, p := 457607, hp := Block38144.hp457607, r := 261851, t := 219130, hrt := by decide, hc1 := Block38144.hc1457607, hpExp := Block38144.hpExp457607, ht := by decide },
  { original := ⟨38208, by norm_num⟩, p := 457607, hp := Block38144.hp457607, r := 380417, t := 37691, hrt := by decide, hc1 := Block38144.hc1457607, hpExp := Block38144.hpExp457607, ht := by decide },
  { original := ⟨38209, by norm_num⟩, p := 457621, hp := Block38144.hp457621, r := 187655, t := 372612, hrt := by decide, hc1 := Block38144.hc1457621, hpExp := Block38144.hpExp457621, ht := by decide },
  { original := ⟨38210, by norm_num⟩, p := 457643, hp := Block38144.hp457643, r := 405180, t := 328360, hrt := by decide, hc1 := Block38144.hc1457643, hpExp := Block38144.hpExp457643, ht := by decide },
  { original := ⟨38211, by norm_num⟩, p := 457661, hp := Block38144.hp457661, r := 352050, t := 309926, hrt := by decide, hc1 := Block38144.hc1457661, hpExp := Block38144.hpExp457661, ht := by decide },
  { original := ⟨38212, by norm_num⟩, p := 457679, hp := Block38144.hp457679, r := 169855, t := 20722, hrt := by decide, hc1 := Block38144.hc1457679, hpExp := Block38144.hpExp457679, ht := by decide },
  { original := ⟨38213, by norm_num⟩, p := 457679, hp := Block38144.hp457679, r := 283613, t := 236515, hrt := by decide, hc1 := Block38144.hc1457679, hpExp := Block38144.hpExp457679, ht := by decide },
  { original := ⟨38214, by norm_num⟩, p := 457679, hp := Block38144.hp457679, r := 319416, t := 200442, hrt := by decide, hc1 := Block38144.hc1457679, hpExp := Block38144.hpExp457679, ht := by decide },
  { original := ⟨38215, by norm_num⟩, p := 457687, hp := Block38144.hp457687, r := 262140, t := 61046, hrt := by decide, hc1 := Block38144.hc1457687, hpExp := Block38144.hpExp457687, ht := by decide },
  { original := ⟨38216, by norm_num⟩, p := 457697, hp := Block38144.hp457697, r := 48471, t := 324290, hrt := by decide, hc1 := Block38144.hc1457697, hpExp := Block38144.hpExp457697, ht := by decide },
  { original := ⟨38217, by norm_num⟩, p := 457697, hp := Block38144.hp457697, r := 80095, t := 280226, hrt := by decide, hc1 := Block38144.hc1457697, hpExp := Block38144.hpExp457697, ht := by decide },
  { original := ⟨38218, by norm_num⟩, p := 457697, hp := Block38144.hp457697, r := 355583, t := 310878, hrt := by decide, hc1 := Block38144.hc1457697, hpExp := Block38144.hpExp457697, ht := by decide },
  { original := ⟨38219, by norm_num⟩, p := 457711, hp := Block38144.hp457711, r := 339644, t := 405219, hrt := by decide, hc1 := Block38144.hc1457711, hpExp := Block38144.hpExp457711, ht := by decide },
  { original := ⟨38220, by norm_num⟩, p := 457739, hp := Block38144.hp457739, r := 156624, t := 95678, hrt := by decide, hc1 := Block38144.hc1457739, hpExp := Block38144.hpExp457739, ht := by decide },
  { original := ⟨38221, by norm_num⟩, p := 457739, hp := Block38144.hp457739, r := 433331, t := 302084, hrt := by decide, hc1 := Block38144.hc1457739, hpExp := Block38144.hpExp457739, ht := by decide },
  { original := ⟨38222, by norm_num⟩, p := 457739, hp := Block38144.hp457739, r := 452326, t := 59977, hrt := by decide, hc1 := Block38144.hc1457739, hpExp := Block38144.hpExp457739, ht := by decide },
  { original := ⟨38223, by norm_num⟩, p := 457757, hp := Block38144.hp457757, r := 42783, t := 346594, hrt := by decide, hc1 := Block38144.hc1457757, hpExp := Block38144.hpExp457757, ht := by decide },
  { original := ⟨38224, by norm_num⟩, p := 457757, hp := Block38144.hp457757, r := 45524, t := 140800, hrt := by decide, hc1 := Block38144.hc1457757, hpExp := Block38144.hpExp457757, ht := by decide },
  { original := ⟨38225, by norm_num⟩, p := 457757, hp := Block38144.hp457757, r := 454727, t := 428120, hrt := by decide, hc1 := Block38144.hc1457757, hpExp := Block38144.hpExp457757, ht := by decide },
  { original := ⟨38226, by norm_num⟩, p := 457789, hp := Block38144.hp457789, r := 231281, t := 363662, hrt := by decide, hc1 := Block38144.hc1457789, hpExp := Block38144.hpExp457789, ht := by decide },
  { original := ⟨38227, by norm_num⟩, p := 457799, hp := Block38144.hp457799, r := 92244, t := 408769, hrt := by decide, hc1 := Block38144.hc1457799, hpExp := Block38144.hpExp457799, ht := by decide },
  { original := ⟨38228, by norm_num⟩, p := 457799, hp := Block38144.hp457799, r := 222110, t := 309370, hrt := by decide, hc1 := Block38144.hc1457799, hpExp := Block38144.hpExp457799, ht := by decide },
  { original := ⟨38229, by norm_num⟩, p := 457799, hp := Block38144.hp457799, r := 363547, t := 197459, hrt := by decide, hc1 := Block38144.hc1457799, hpExp := Block38144.hpExp457799, ht := by decide },
  { original := ⟨38230, by norm_num⟩, p := 457813, hp := Block38144.hp457813, r := 14110, t := 399223, hrt := by decide, hc1 := Block38144.hc1457813, hpExp := Block38144.hpExp457813, ht := by decide },
  { original := ⟨38231, by norm_num⟩, p := 457817, hp := Block38144.hp457817, r := 109505, t := 95252, hrt := by decide, hc1 := Block38144.hc1457817, hpExp := Block38144.hpExp457817, ht := by decide },
  { original := ⟨38232, by norm_num⟩, p := 457889, hp := Block38144.hp457889, r := 122712, t := 398129, hrt := by decide, hc1 := Block38144.hc1457889, hpExp := Block38144.hpExp457889, ht := by decide },
  { original := ⟨38233, by norm_num⟩, p := 457913, hp := Block38144.hp457913, r := 419460, t := 185725, hrt := by decide, hc1 := Block38144.hc1457913, hpExp := Block38144.hpExp457913, ht := by decide },
  { original := ⟨38234, by norm_num⟩, p := 457943, hp := Block38144.hp457943, r := 139569, t := 293757, hrt := by decide, hc1 := Block38144.hc1457943, hpExp := Block38144.hpExp457943, ht := by decide },
  { original := ⟨38235, by norm_num⟩, p := 457979, hp := Block38144.hp457979, r := 176294, t := 38251, hrt := by decide, hc1 := Block38144.hc1457979, hpExp := Block38144.hpExp457979, ht := by decide },
  { original := ⟨38236, by norm_num⟩, p := 457981, hp := Block38144.hp457981, r := 335752, t := 309853, hrt := by decide, hc1 := Block38144.hc1457981, hpExp := Block38144.hpExp457981, ht := by decide },
  { original := ⟨38237, by norm_num⟩, p := 458009, hp := Block38144.hp458009, r := 82012, t := 65796, hrt := by decide, hc1 := Block38144.hc1458009, hpExp := Block38144.hpExp458009, ht := by decide },
  { original := ⟨38238, by norm_num⟩, p := 458009, hp := Block38144.hp458009, r := 90636, t := 357525, hrt := by decide, hc1 := Block38144.hc1458009, hpExp := Block38144.hpExp458009, ht := by decide },
  { original := ⟨38239, by norm_num⟩, p := 458009, hp := Block38144.hp458009, r := 172627, t := 34688, hrt := by decide, hc1 := Block38144.hc1458009, hpExp := Block38144.hpExp458009, ht := by decide },
  { original := ⟨38240, by norm_num⟩, p := 458027, hp := Block38144.hp458027, r := 34043, t := 419441, hrt := by decide, hc1 := Block38144.hc1458027, hpExp := Block38144.hpExp458027, ht := by decide },
  { original := ⟨38241, by norm_num⟩, p := 458047, hp := Block38144.hp458047, r := 164803, t := 439633, hrt := by decide, hc1 := Block38144.hc1458047, hpExp := Block38144.hpExp458047, ht := by decide },
  { original := ⟨38242, by norm_num⟩, p := 458069, hp := Block38144.hp458069, r := 350667, t := 255375, hrt := by decide, hc1 := Block38144.hc1458069, hpExp := Block38144.hpExp458069, ht := by decide },
  { original := ⟨38243, by norm_num⟩, p := 458179, hp := Block38144.hp458179, r := 204955, t := 286607, hrt := by decide, hc1 := Block38144.hc1458179, hpExp := Block38144.hpExp458179, ht := by decide },
  { original := ⟨38244, by norm_num⟩, p := 458189, hp := Block38144.hp458189, r := 212954, t := 395945, hrt := by decide, hc1 := Block38144.hc1458189, hpExp := Block38144.hpExp458189, ht := by decide },
  { original := ⟨38245, by norm_num⟩, p := 458189, hp := Block38144.hp458189, r := 237312, t := 400974, hrt := by decide, hc1 := Block38144.hc1458189, hpExp := Block38144.hpExp458189, ht := by decide },
  { original := ⟨38246, by norm_num⟩, p := 458189, hp := Block38144.hp458189, r := 448344, t := 119459, hrt := by decide, hc1 := Block38144.hc1458189, hpExp := Block38144.hpExp458189, ht := by decide },
  { original := ⟨38247, by norm_num⟩, p := 458191, hp := Block38144.hp458191, r := 100433, t := 436255, hrt := by decide, hc1 := Block38144.hc1458191, hpExp := Block38144.hpExp458191, ht := by decide },
  { original := ⟨38248, by norm_num⟩, p := 458197, hp := Block38144.hp458197, r := 398310, t := 279265, hrt := by decide, hc1 := Block38144.hc1458197, hpExp := Block38144.hpExp458197, ht := by decide },
  { original := ⟨38249, by norm_num⟩, p := 458207, hp := Block38144.hp458207, r := 206711, t := 448015, hrt := by decide, hc1 := Block38144.hc1458207, hpExp := Block38144.hpExp458207, ht := by decide },
  { original := ⟨38250, by norm_num⟩, p := 458317, hp := Block38144.hp458317, r := 2677, t := 96967, hrt := by decide, hc1 := Block38144.hc1458317, hpExp := Block38144.hpExp458317, ht := by decide },
  { original := ⟨38251, by norm_num⟩, p := 458323, hp := Block38144.hp458323, r := 355603, t := 195211, hrt := by decide, hc1 := Block38144.hc1458323, hpExp := Block38144.hpExp458323, ht := by decide },
  { original := ⟨38252, by norm_num⟩, p := 458327, hp := Block38144.hp458327, r := 70845, t := 89821, hrt := by decide, hc1 := Block38144.hc1458327, hpExp := Block38144.hpExp458327, ht := by decide },
  { original := ⟨38253, by norm_num⟩, p := 458357, hp := Block38144.hp458357, r := 193912, t := 58405, hrt := by decide, hc1 := Block38144.hc1458357, hpExp := Block38144.hpExp458357, ht := by decide },
  { original := ⟨38254, by norm_num⟩, p := 458377, hp := Block38144.hp458377, r := 17205, t := 428641, hrt := by decide, hc1 := Block38144.hc1458377, hpExp := Block38144.hpExp458377, ht := by decide },
  { original := ⟨38255, by norm_num⟩, p := 458377, hp := Block38144.hp458377, r := 115531, t := 105542, hrt := by decide, hc1 := Block38144.hc1458377, hpExp := Block38144.hpExp458377, ht := by decide },
  { original := ⟨38256, by norm_num⟩, p := 458377, hp := Block38144.hp458377, r := 250204, t := 382571, hrt := by decide, hc1 := Block38144.hc1458377, hpExp := Block38144.hpExp458377, ht := by decide },
  { original := ⟨38257, by norm_num⟩, p := 458399, hp := Block38144.hp458399, r := 91006, t := 442694, hrt := by decide, hc1 := Block38144.hc1458399, hpExp := Block38144.hpExp458399, ht := by decide },
  { original := ⟨38258, by norm_num⟩, p := 458449, hp := Block38144.hp458449, r := 156531, t := 87882, hrt := by decide, hc1 := Block38144.hc1458449, hpExp := Block38144.hpExp458449, ht := by decide },
  { original := ⟨38259, by norm_num⟩, p := 458477, hp := Block38144.hp458477, r := 30002, t := 139695, hrt := by decide, hc1 := Block38144.hc1458477, hpExp := Block38144.hpExp458477, ht := by decide },
  { original := ⟨38260, by norm_num⟩, p := 458477, hp := Block38144.hp458477, r := 33041, t := 154563, hrt := by decide, hc1 := Block38144.hc1458477, hpExp := Block38144.hpExp458477, ht := by decide },
  { original := ⟨38261, by norm_num⟩, p := 458477, hp := Block38144.hp458477, r := 291821, t := 164219, hrt := by decide, hc1 := Block38144.hc1458477, hpExp := Block38144.hpExp458477, ht := by decide },
  { original := ⟨38262, by norm_num⟩, p := 458501, hp := Block38144.hp458501, r := 202098, t := 90223, hrt := by decide, hc1 := Block38144.hc1458501, hpExp := Block38144.hpExp458501, ht := by decide },
  { original := ⟨38263, by norm_num⟩, p := 458531, hp := Block38144.hp458531, r := 418398, t := 415436, hrt := by decide, hc1 := Block38144.hc1458531, hpExp := Block38144.hpExp458531, ht := by decide },
  { original := ⟨38264, by norm_num⟩, p := 458533, hp := Block38144.hp458533, r := 165434, t := 369073, hrt := by decide, hc1 := Block38144.hc1458533, hpExp := Block38144.hpExp458533, ht := by decide },
  { original := ⟨38265, by norm_num⟩, p := 458543, hp := Block38144.hp458543, r := 53079, t := 298430, hrt := by decide, hc1 := Block38144.hc1458543, hpExp := Block38144.hpExp458543, ht := by decide },
  { original := ⟨38266, by norm_num⟩, p := 458573, hp := Block38144.hp458573, r := 123708, t := 309398, hrt := by decide, hc1 := Block38144.hc1458573, hpExp := Block38144.hpExp458573, ht := by decide },
  { original := ⟨38267, by norm_num⟩, p := 458599, hp := Block38144.hp458599, r := 179317, t := 431064, hrt := by decide, hc1 := Block38144.hc1458599, hpExp := Block38144.hpExp458599, ht := by decide },
  { original := ⟨38268, by norm_num⟩, p := 458599, hp := Block38144.hp458599, r := 311440, t := 428296, hrt := by decide, hc1 := Block38144.hc1458599, hpExp := Block38144.hpExp458599, ht := by decide },
  { original := ⟨38269, by norm_num⟩, p := 458599, hp := Block38144.hp458599, r := 360391, t := 57838, hrt := by decide, hc1 := Block38144.hc1458599, hpExp := Block38144.hpExp458599, ht := by decide },
  { original := ⟨38270, by norm_num⟩, p := 458651, hp := Block38144.hp458651, r := 291384, t := 15052, hrt := by decide, hc1 := Block38144.hc1458651, hpExp := Block38144.hpExp458651, ht := by decide },
  { original := ⟨38271, by norm_num⟩, p := 458663, hp := Block38144.hp458663, r := 172974, t := 26733, hrt := by decide, hc1 := Block38144.hc1458663, hpExp := Block38144.hpExp458663, ht := by decide },
  { original := ⟨38272, by norm_num⟩, p := 458683, hp := Block38144.hp458683, r := 364015, t := 150455, hrt := by decide, hc1 := Block38144.hc1458683, hpExp := Block38144.hpExp458683, ht := by decide },
  { original := ⟨38273, by norm_num⟩, p := 458719, hp := Block38144.hp458719, r := 50960, t := 172618, hrt := by decide, hc1 := Block38144.hc1458719, hpExp := Block38144.hpExp458719, ht := by decide },
  { original := ⟨38274, by norm_num⟩, p := 458747, hp := Block38144.hp458747, r := 389672, t := 39437, hrt := by decide, hc1 := Block38144.hc1458747, hpExp := Block38144.hpExp458747, ht := by decide },
  { original := ⟨38275, by norm_num⟩, p := 458791, hp := Block38144.hp458791, r := 97693, t := 295687, hrt := by decide, hc1 := Block38144.hc1458791, hpExp := Block38144.hpExp458791, ht := by decide },
  { original := ⟨38276, by norm_num⟩, p := 458791, hp := Block38144.hp458791, r := 236029, t := 166393, hrt := by decide, hc1 := Block38144.hc1458791, hpExp := Block38144.hpExp458791, ht := by decide },
  { original := ⟨38277, by norm_num⟩, p := 458791, hp := Block38144.hp458791, r := 422964, t := 455502, hrt := by decide, hc1 := Block38144.hc1458791, hpExp := Block38144.hpExp458791, ht := by decide },
  { original := ⟨38278, by norm_num⟩, p := 458807, hp := Block38144.hp458807, r := 39428, t := 113901, hrt := by decide, hc1 := Block38144.hc1458807, hpExp := Block38144.hpExp458807, ht := by decide },
  { original := ⟨38279, by norm_num⟩, p := 458807, hp := Block38144.hp458807, r := 368480, t := 46525, hrt := by decide, hc1 := Block38144.hc1458807, hpExp := Block38144.hpExp458807, ht := by decide },
  { original := ⟨38280, by norm_num⟩, p := 458807, hp := Block38144.hp458807, r := 442210, t := 298381, hrt := by decide, hc1 := Block38144.hc1458807, hpExp := Block38144.hpExp458807, ht := by decide },
  { original := ⟨38281, by norm_num⟩, p := 458819, hp := Block38144.hp458819, r := 1073, t := 263870, hrt := by decide, hc1 := Block38144.hc1458819, hpExp := Block38144.hpExp458819, ht := by decide },
  { original := ⟨38282, by norm_num⟩, p := 458819, hp := Block38144.hp458819, r := 136011, t := 335354, hrt := by decide, hc1 := Block38144.hc1458819, hpExp := Block38144.hpExp458819, ht := by decide },
  { original := ⟨38283, by norm_num⟩, p := 458819, hp := Block38144.hp458819, r := 458437, t := 318414, hrt := by decide, hc1 := Block38144.hc1458819, hpExp := Block38144.hpExp458819, ht := by decide },
  { original := ⟨38284, by norm_num⟩, p := 458849, hp := Block38144.hp458849, r := 18631, t := 261036, hrt := by decide, hc1 := Block38144.hc1458849, hpExp := Block38144.hpExp458849, ht := by decide },
  { original := ⟨38285, by norm_num⟩, p := 458863, hp := Block38144.hp458863, r := 355055, t := 131403, hrt := by decide, hc1 := Block38144.hc1458863, hpExp := Block38144.hpExp458863, ht := by decide },
  { original := ⟨38286, by norm_num⟩, p := 458879, hp := Block38144.hp458879, r := 82461, t := 53065, hrt := by decide, hc1 := Block38144.hc1458879, hpExp := Block38144.hpExp458879, ht := by decide },
  { original := ⟨38287, by norm_num⟩, p := 458897, hp := Block38144.hp458897, r := 107972, t := 255896, hrt := by decide, hc1 := Block38144.hc1458897, hpExp := Block38144.hpExp458897, ht := by decide },
  { original := ⟨38288, by norm_num⟩, p := 458897, hp := Block38144.hp458897, r := 185625, t := 366481, hrt := by decide, hc1 := Block38144.hc1458897, hpExp := Block38144.hpExp458897, ht := by decide },
  { original := ⟨38289, by norm_num⟩, p := 458897, hp := Block38144.hp458897, r := 372594, t := 295417, hrt := by decide, hc1 := Block38144.hc1458897, hpExp := Block38144.hpExp458897, ht := by decide },
  { original := ⟨38290, by norm_num⟩, p := 458917, hp := Block38144.hp458917, r := 412479, t := 135265, hrt := by decide, hc1 := Block38144.hc1458917, hpExp := Block38144.hpExp458917, ht := by decide },
  { original := ⟨38291, by norm_num⟩, p := 458929, hp := Block38144.hp458929, r := 291610, t := 236138, hrt := by decide, hc1 := Block38144.hc1458929, hpExp := Block38144.hpExp458929, ht := by decide },
  { original := ⟨38292, by norm_num⟩, p := 458947, hp := Block38144.hp458947, r := 259751, t := 455246, hrt := by decide, hc1 := Block38144.hc1458947, hpExp := Block38144.hpExp458947, ht := by decide },
  { original := ⟨38293, by norm_num⟩, p := 458971, hp := Block38144.hp458971, r := 346818, t := 325100, hrt := by decide, hc1 := Block38144.hc1458971, hpExp := Block38144.hpExp458971, ht := by decide },
  { original := ⟨38294, by norm_num⟩, p := 458987, hp := Block38144.hp458987, r := 35207, t := 7763, hrt := by decide, hc1 := Block38144.hc1458987, hpExp := Block38144.hpExp458987, ht := by decide },
  { original := ⟨38295, by norm_num⟩, p := 459007, hp := Block38144.hp459007, r := 26023, t := 221514, hrt := by decide, hc1 := Block38144.hc1459007, hpExp := Block38144.hpExp459007, ht := by decide },
  { original := ⟨38296, by norm_num⟩, p := 459013, hp := Block38144.hp459013, r := 75766, t := 192193, hrt := by decide, hc1 := Block38144.hc1459013, hpExp := Block38144.hpExp459013, ht := by decide },
  { original := ⟨38297, by norm_num⟩, p := 459013, hp := Block38144.hp459013, r := 252950, t := 148039, hrt := by decide, hc1 := Block38144.hc1459013, hpExp := Block38144.hpExp459013, ht := by decide },
  { original := ⟨38298, by norm_num⟩, p := 459013, hp := Block38144.hp459013, r := 366408, t := 118781, hrt := by decide, hc1 := Block38144.hc1459013, hpExp := Block38144.hpExp459013, ht := by decide },
  { original := ⟨38299, by norm_num⟩, p := 459023, hp := Block38144.hp459023, r := 282963, t := 143392, hrt := by decide, hc1 := Block38144.hc1459023, hpExp := Block38144.hpExp459023, ht := by decide },
  { original := ⟨38300, by norm_num⟩, p := 459047, hp := Block38144.hp459047, r := 257169, t := 216964, hrt := by decide, hc1 := Block38144.hc1459047, hpExp := Block38144.hpExp459047, ht := by decide },
  { original := ⟨38301, by norm_num⟩, p := 459089, hp := Block38144.hp459089, r := 209255, t := 319979, hrt := by decide, hc1 := Block38144.hc1459089, hpExp := Block38144.hpExp459089, ht := by decide },
  { original := ⟨38302, by norm_num⟩, p := 459089, hp := Block38144.hp459089, r := 375765, t := 308879, hrt := by decide, hc1 := Block38144.hc1459089, hpExp := Block38144.hpExp459089, ht := by decide },
  { original := ⟨38303, by norm_num⟩, p := 459089, hp := Block38144.hp459089, r := 408190, t := 289320, hrt := by decide, hc1 := Block38144.hc1459089, hpExp := Block38144.hpExp459089, ht := by decide },
  { original := ⟨38304, by norm_num⟩, p := 459091, hp := Block38144.hp459091, r := 18836, t := 343871, hrt := by decide, hc1 := Block38144.hc1459091, hpExp := Block38144.hpExp459091, ht := by decide },
  { original := ⟨38305, by norm_num⟩, p := 459091, hp := Block38144.hp459091, r := 28207, t := 418972, hrt := by decide, hc1 := Block38144.hc1459091, hpExp := Block38144.hpExp459091, ht := by decide },
  { original := ⟨38306, by norm_num⟩, p := 459091, hp := Block38144.hp459091, r := 285470, t := 155339, hrt := by decide, hc1 := Block38144.hc1459091, hpExp := Block38144.hpExp459091, ht := by decide },
  { original := ⟨38307, by norm_num⟩, p := 459127, hp := Block38144.hp459127, r := 174784, t := 147273, hrt := by decide, hc1 := Block38144.hc1459127, hpExp := Block38144.hpExp459127, ht := by decide },
  { original := ⟨38308, by norm_num⟩, p := 459167, hp := Block38144.hp459167, r := 177164, t := 77512, hrt := by decide, hc1 := Block38144.hc1459167, hpExp := Block38144.hpExp459167, ht := by decide },
  { original := ⟨38309, by norm_num⟩, p := 459167, hp := Block38144.hp459167, r := 249818, t := 415087, hrt := by decide, hc1 := Block38144.hc1459167, hpExp := Block38144.hpExp459167, ht := by decide },
  { original := ⟨38310, by norm_num⟩, p := 459167, hp := Block38144.hp459167, r := 355687, t := 425735, hrt := by decide, hc1 := Block38144.hc1459167, hpExp := Block38144.hpExp459167, ht := by decide },
  { original := ⟨38311, by norm_num⟩, p := 459169, hp := Block38144.hp459169, r := 289981, t := 72501, hrt := by decide, hc1 := Block38144.hc1459169, hpExp := Block38144.hpExp459169, ht := by decide },
  { original := ⟨38312, by norm_num⟩, p := 459181, hp := Block38144.hp459181, r := 214063, t := 142276, hrt := by decide, hc1 := Block38144.hc1459181, hpExp := Block38144.hpExp459181, ht := by decide },
  { original := ⟨38313, by norm_num⟩, p := 459209, hp := Block38144.hp459209, r := 398186, t := 351183, hrt := by decide, hc1 := Block38144.hc1459209, hpExp := Block38144.hpExp459209, ht := by decide },
  { original := ⟨38314, by norm_num⟩, p := 459223, hp := Block38144.hp459223, r := 25675, t := 428415, hrt := by decide, hc1 := Block38144.hc1459223, hpExp := Block38144.hpExp459223, ht := by decide },
  { original := ⟨38315, by norm_num⟩, p := 459223, hp := Block38144.hp459223, r := 26332, t := 301790, hrt := by decide, hc1 := Block38144.hc1459223, hpExp := Block38144.hpExp459223, ht := by decide },
  { original := ⟨38316, by norm_num⟩, p := 459223, hp := Block38144.hp459223, r := 293421, t := 188241, hrt := by decide, hc1 := Block38144.hc1459223, hpExp := Block38144.hpExp459223, ht := by decide },
  { original := ⟨38317, by norm_num⟩, p := 459233, hp := Block38144.hp459233, r := 32827, t := 436493, hrt := by decide, hc1 := Block38144.hc1459233, hpExp := Block38144.hpExp459233, ht := by decide },
  { original := ⟨38318, by norm_num⟩, p := 459301, hp := Block38144.hp459301, r := 85770, t := 70309, hrt := by decide, hc1 := Block38144.hc1459301, hpExp := Block38144.hpExp459301, ht := by decide },
  { original := ⟨38319, by norm_num⟩, p := 459301, hp := Block38144.hp459301, r := 213499, t := 334380, hrt := by decide, hc1 := Block38144.hc1459301, hpExp := Block38144.hpExp459301, ht := by decide },
  { original := ⟨38320, by norm_num⟩, p := 459301, hp := Block38144.hp459301, r := 318543, t := 54612, hrt := by decide, hc1 := Block38144.hc1459301, hpExp := Block38144.hpExp459301, ht := by decide },
  { original := ⟨38321, by norm_num⟩, p := 459337, hp := Block38144.hp459337, r := 292672, t := 231411, hrt := by decide, hc1 := Block38144.hc1459337, hpExp := Block38144.hpExp459337, ht := by decide },
  { original := ⟨38322, by norm_num⟩, p := 459341, hp := Block38144.hp459341, r := 401495, t := 400542, hrt := by decide, hc1 := Block38144.hc1459341, hpExp := Block38144.hpExp459341, ht := by decide },
  { original := ⟨38323, by norm_num⟩, p := 459343, hp := Block38144.hp459343, r := 445053, t := 76826, hrt := by decide, hc1 := Block38144.hc1459343, hpExp := Block38144.hpExp459343, ht := by decide },
  { original := ⟨38324, by norm_num⟩, p := 459353, hp := Block38144.hp459353, r := 451228, t := 338673, hrt := by decide, hc1 := Block38144.hc1459353, hpExp := Block38144.hpExp459353, ht := by decide },
  { original := ⟨38325, by norm_num⟩, p := 459377, hp := Block38144.hp459377, r := 168096, t := 55259, hrt := by decide, hc1 := Block38144.hc1459377, hpExp := Block38144.hpExp459377, ht := by decide },
  { original := ⟨38326, by norm_num⟩, p := 459377, hp := Block38144.hp459377, r := 389417, t := 316660, hrt := by decide, hc1 := Block38144.hc1459377, hpExp := Block38144.hpExp459377, ht := by decide },
  { original := ⟨38327, by norm_num⟩, p := 459377, hp := Block38144.hp459377, r := 399664, t := 87458, hrt := by decide, hc1 := Block38144.hc1459377, hpExp := Block38144.hpExp459377, ht := by decide },
  { original := ⟨38328, by norm_num⟩, p := 459383, hp := Block38144.hp459383, r := 188605, t := 210464, hrt := by decide, hc1 := Block38144.hc1459383, hpExp := Block38144.hpExp459383, ht := by decide },
  { original := ⟨38329, by norm_num⟩, p := 459383, hp := Block38144.hp459383, r := 302958, t := 148881, hrt := by decide, hc1 := Block38144.hc1459383, hpExp := Block38144.hpExp459383, ht := by decide },
  { original := ⟨38330, by norm_num⟩, p := 459383, hp := Block38144.hp459383, r := 388246, t := 100038, hrt := by decide, hc1 := Block38144.hc1459383, hpExp := Block38144.hpExp459383, ht := by decide },
  { original := ⟨38331, by norm_num⟩, p := 459421, hp := Block38144.hp459421, r := 388194, t := 339863, hrt := by decide, hc1 := Block38144.hc1459421, hpExp := Block38144.hpExp459421, ht := by decide },
  { original := ⟨38332, by norm_num⟩, p := 459427, hp := Block38144.hp459427, r := 305104, t := 319349, hrt := by decide, hc1 := Block38144.hc1459427, hpExp := Block38144.hpExp459427, ht := by decide },
  { original := ⟨38333, by norm_num⟩, p := 459427, hp := Block38144.hp459427, r := 320345, t := 132669, hrt := by decide, hc1 := Block38144.hc1459427, hpExp := Block38144.hpExp459427, ht := by decide },
  { original := ⟨38334, by norm_num⟩, p := 459427, hp := Block38144.hp459427, r := 441466, t := 7409, hrt := by decide, hc1 := Block38144.hc1459427, hpExp := Block38144.hpExp459427, ht := by decide },
  { original := ⟨38335, by norm_num⟩, p := 459443, hp := Block38144.hp459443, r := 291232, t := 454834, hrt := by decide, hc1 := Block38144.hc1459443, hpExp := Block38144.hpExp459443, ht := by decide },
  { original := ⟨38336, by norm_num⟩, p := 459463, hp := Block38144.hp459463, r := 226702, t := 369198, hrt := by decide, hc1 := Block38144.hc1459463, hpExp := Block38144.hpExp459463, ht := by decide },
  { original := ⟨38337, by norm_num⟩, p := 459463, hp := Block38144.hp459463, r := 309020, t := 132305, hrt := by decide, hc1 := Block38144.hc1459463, hpExp := Block38144.hpExp459463, ht := by decide },
  { original := ⟨38338, by norm_num⟩, p := 459463, hp := Block38144.hp459463, r := 374902, t := 417423, hrt := by decide, hc1 := Block38144.hc1459463, hpExp := Block38144.hpExp459463, ht := by decide },
  { original := ⟨38339, by norm_num⟩, p := 459467, hp := Block38144.hp459467, r := 397106, t := 132492, hrt := by decide, hc1 := Block38144.hc1459467, hpExp := Block38144.hpExp459467, ht := by decide },
  { original := ⟨38340, by norm_num⟩, p := 459469, hp := Block38144.hp459469, r := 184624, t := 226335, hrt := by decide, hc1 := Block38144.hc1459469, hpExp := Block38144.hpExp459469, ht := by decide },
  { original := ⟨38341, by norm_num⟩, p := 459469, hp := Block38144.hp459469, r := 315277, t := 432231, hrt := by decide, hc1 := Block38144.hc1459469, hpExp := Block38144.hpExp459469, ht := by decide },
  { original := ⟨38342, by norm_num⟩, p := 459469, hp := Block38144.hp459469, r := 397804, t := 260372, hrt := by decide, hc1 := Block38144.hc1459469, hpExp := Block38144.hpExp459469, ht := by decide },
  { original := ⟨38343, by norm_num⟩, p := 459479, hp := Block38144.hp459479, r := 200583, t := 63943, hrt := by decide, hc1 := Block38144.hc1459479, hpExp := Block38144.hpExp459479, ht := by decide },
  { original := ⟨38344, by norm_num⟩, p := 459479, hp := Block38144.hp459479, r := 207492, t := 101967, hrt := by decide, hc1 := Block38144.hc1459479, hpExp := Block38144.hpExp459479, ht := by decide },
  { original := ⟨38345, by norm_num⟩, p := 459479, hp := Block38144.hp459479, r := 404545, t := 293569, hrt := by decide, hc1 := Block38144.hc1459479, hpExp := Block38144.hpExp459479, ht := by decide },
  { original := ⟨38346, by norm_num⟩, p := 459509, hp := Block38144.hp459509, r := 144546, t := 45403, hrt := by decide, hc1 := Block38144.hc1459509, hpExp := Block38144.hpExp459509, ht := by decide },
  { original := ⟨38347, by norm_num⟩, p := 459521, hp := Block38144.hp459521, r := 37076, t := 202926, hrt := by decide, hc1 := Block38144.hc1459521, hpExp := Block38144.hpExp459521, ht := by decide },
  { original := ⟨38348, by norm_num⟩, p := 459523, hp := Block38144.hp459523, r := 440732, t := 365642, hrt := by decide, hc1 := Block38144.hc1459523, hpExp := Block38144.hpExp459523, ht := by decide },
  { original := ⟨38349, by norm_num⟩, p := 459593, hp := Block38144.hp459593, r := 36814, t := 444752, hrt := by decide, hc1 := Block38144.hc1459593, hpExp := Block38144.hpExp459593, ht := by decide },
  { original := ⟨38350, by norm_num⟩, p := 459607, hp := Block38144.hp459607, r := 339394, t := 167552, hrt := by decide, hc1 := Block38144.hc1459607, hpExp := Block38144.hpExp459607, ht := by decide },
  { original := ⟨38351, by norm_num⟩, p := 459611, hp := Block38144.hp459611, r := 111687, t := 228680, hrt := by decide, hc1 := Block38144.hc1459611, hpExp := Block38144.hpExp459611, ht := by decide },
  { original := ⟨38352, by norm_num⟩, p := 459611, hp := Block38144.hp459611, r := 276017, t := 26, hrt := by decide, hc1 := Block38144.hc1459611, hpExp := Block38144.hpExp459611, ht := by decide },
  { original := ⟨38353, by norm_num⟩, p := 459611, hp := Block38144.hp459611, r := 383514, t := 230905, hrt := by decide, hc1 := Block38144.hc1459611, hpExp := Block38144.hpExp459611, ht := by decide },
  { original := ⟨38354, by norm_num⟩, p := 459623, hp := Block38144.hp459623, r := 65842, t := 40621, hrt := by decide, hc1 := Block38144.hc1459623, hpExp := Block38144.hpExp459623, ht := by decide },
  { original := ⟨38355, by norm_num⟩, p := 459631, hp := Block38144.hp459631, r := 63182, t := 328409, hrt := by decide, hc1 := Block38144.hc1459631, hpExp := Block38144.hpExp459631, ht := by decide },
  { original := ⟨38356, by norm_num⟩, p := 459647, hp := Block38144.hp459647, r := 36366, t := 279532, hrt := by decide, hc1 := Block38144.hc1459647, hpExp := Block38144.hpExp459647, ht := by decide },
  { original := ⟨38357, by norm_num⟩, p := 459649, hp := Block38144.hp459649, r := 282117, t := 146299, hrt := by decide, hc1 := Block38144.hc1459649, hpExp := Block38144.hpExp459649, ht := by decide },
  { original := ⟨38358, by norm_num⟩, p := 459649, hp := Block38144.hp459649, r := 319934, t := 118886, hrt := by decide, hc1 := Block38144.hc1459649, hpExp := Block38144.hpExp459649, ht := by decide },
  { original := ⟨38359, by norm_num⟩, p := 459649, hp := Block38144.hp459649, r := 416212, t := 194464, hrt := by decide, hc1 := Block38144.hc1459649, hpExp := Block38144.hpExp459649, ht := by decide },
  { original := ⟨38360, by norm_num⟩, p := 459671, hp := Block38144.hp459671, r := 261639, t := 271717, hrt := by decide, hc1 := Block38144.hc1459671, hpExp := Block38144.hpExp459671, ht := by decide },
  { original := ⟨38361, by norm_num⟩, p := 459677, hp := Block38144.hp459677, r := 79423, t := 154434, hrt := by decide, hc1 := Block38144.hc1459677, hpExp := Block38144.hpExp459677, ht := by decide },
  { original := ⟨38362, by norm_num⟩, p := 459703, hp := Block38144.hp459703, r := 407535, t := 171163, hrt := by decide, hc1 := Block38144.hc1459703, hpExp := Block38144.hpExp459703, ht := by decide },
  { original := ⟨38363, by norm_num⟩, p := 459763, hp := Block38144.hp459763, r := 231121, t := 47709, hrt := by decide, hc1 := Block38144.hc1459763, hpExp := Block38144.hpExp459763, ht := by decide },
  { original := ⟨38364, by norm_num⟩, p := 459803, hp := Block38144.hp459803, r := 212848, t := 22069, hrt := by decide, hc1 := Block38144.hc1459803, hpExp := Block38144.hpExp459803, ht := by decide },
  { original := ⟨38365, by norm_num⟩, p := 459817, hp := Block38144.hp459817, r := 78111, t := 137891, hrt := by decide, hc1 := Block38144.hc1459817, hpExp := Block38144.hpExp459817, ht := by decide },
  { original := ⟨38366, by norm_num⟩, p := 459817, hp := Block38144.hp459817, r := 85684, t := 61969, hrt := by decide, hc1 := Block38144.hc1459817, hpExp := Block38144.hpExp459817, ht := by decide },
  { original := ⟨38367, by norm_num⟩, p := 459817, hp := Block38144.hp459817, r := 249082, t := 259957, hrt := by decide, hc1 := Block38144.hc1459817, hpExp := Block38144.hpExp459817, ht := by decide },
  { original := ⟨38368, by norm_num⟩, p := 459841, hp := Block38144.hp459841, r := 324552, t := 419234, hrt := by decide, hc1 := Block38144.hc1459841, hpExp := Block38144.hpExp459841, ht := by decide },
  { original := ⟨38369, by norm_num⟩, p := 459913, hp := Block38144.hp459913, r := 228306, t := 143497, hrt := by decide, hc1 := Block38144.hc1459913, hpExp := Block38144.hpExp459913, ht := by decide },
  { original := ⟨38370, by norm_num⟩, p := 459923, hp := Block38144.hp459923, r := 358838, t := 178786, hrt := by decide, hc1 := Block38144.hc1459923, hpExp := Block38144.hpExp459923, ht := by decide },
  { original := ⟨38371, by norm_num⟩, p := 459937, hp := Block38144.hp459937, r := 258527, t := 197923, hrt := by decide, hc1 := Block38144.hc1459937, hpExp := Block38144.hpExp459937, ht := by decide },
  { original := ⟨38372, by norm_num⟩, p := 459961, hp := Block38144.hp459961, r := 123377, t := 355354, hrt := by decide, hc1 := Block38144.hc1459961, hpExp := Block38144.hpExp459961, ht := by decide },
  { original := ⟨38373, by norm_num⟩, p := 460039, hp := Block38144.hp460039, r := 433579, t := 200318, hrt := by decide, hc1 := Block38144.hc1460039, hpExp := Block38144.hpExp460039, ht := by decide },
  { original := ⟨38374, by norm_num⟩, p := 460051, hp := Block38144.hp460051, r := 64970, t := 280409, hrt := by decide, hc1 := Block38144.hc1460051, hpExp := Block38144.hpExp460051, ht := by decide },
  { original := ⟨38375, by norm_num⟩, p := 460051, hp := Block38144.hp460051, r := 117941, t := 415675, hrt := by decide, hc1 := Block38144.hc1460051, hpExp := Block38144.hpExp460051, ht := by decide },
  { original := ⟨38376, by norm_num⟩, p := 460051, hp := Block38144.hp460051, r := 151038, t := 224018, hrt := by decide, hc1 := Block38144.hc1460051, hpExp := Block38144.hpExp460051, ht := by decide },
  { original := ⟨38377, by norm_num⟩, p := 460063, hp := Block38144.hp460063, r := 324443, t := 218158, hrt := by decide, hc1 := Block38144.hc1460063, hpExp := Block38144.hpExp460063, ht := by decide },
  { original := ⟨38378, by norm_num⟩, p := 460063, hp := Block38144.hp460063, r := 362216, t := 27530, hrt := by decide, hc1 := Block38144.hc1460063, hpExp := Block38144.hpExp460063, ht := by decide },
  { original := ⟨38379, by norm_num⟩, p := 460063, hp := Block38144.hp460063, r := 419120, t := 214375, hrt := by decide, hc1 := Block38144.hc1460063, hpExp := Block38144.hpExp460063, ht := by decide },
  { original := ⟨38380, by norm_num⟩, p := 460079, hp := Block38144.hp460079, r := 89011, t := 240828, hrt := by decide, hc1 := Block38144.hc1460079, hpExp := Block38144.hpExp460079, ht := by decide },
  { original := ⟨38381, by norm_num⟩, p := 460079, hp := Block38144.hp460079, r := 334007, t := 51703, hrt := by decide, hc1 := Block38144.hc1460079, hpExp := Block38144.hpExp460079, ht := by decide },
  { original := ⟨38382, by norm_num⟩, p := 460079, hp := Block38144.hp460079, r := 357036, t := 167548, hrt := by decide, hc1 := Block38144.hc1460079, hpExp := Block38144.hpExp460079, ht := by decide },
  { original := ⟨38383, by norm_num⟩, p := 460087, hp := Block38144.hp460087, r := 95420, t := 405206, hrt := by decide, hc1 := Block38144.hc1460087, hpExp := Block38144.hpExp460087, ht := by decide },
  { original := ⟨38384, by norm_num⟩, p := 460087, hp := Block38144.hp460087, r := 362318, t := 104392, hrt := by decide, hc1 := Block38144.hc1460087, hpExp := Block38144.hpExp460087, ht := by decide },
  { original := ⟨38385, by norm_num⟩, p := 460087, hp := Block38144.hp460087, r := 415329, t := 410576, hrt := by decide, hc1 := Block38144.hc1460087, hpExp := Block38144.hpExp460087, ht := by decide },
  { original := ⟨38386, by norm_num⟩, p := 460091, hp := Block38144.hp460091, r := 76782, t := 282862, hrt := by decide, hc1 := Block38144.hc1460091, hpExp := Block38144.hpExp460091, ht := by decide },
  { original := ⟨38387, by norm_num⟩, p := 460111, hp := Block38144.hp460111, r := 93925, t := 246680, hrt := by decide, hc1 := Block38144.hc1460111, hpExp := Block38144.hpExp460111, ht := by decide },
  { original := ⟨38388, by norm_num⟩, p := 460147, hp := Block38144.hp460147, r := 247671, t := 91258, hrt := by decide, hc1 := Block38144.hc1460147, hpExp := Block38144.hpExp460147, ht := by decide },
  { original := ⟨38389, by norm_num⟩, p := 460171, hp := Block38144.hp460171, r := 99712, t := 303184, hrt := by decide, hc1 := Block38144.hc1460171, hpExp := Block38144.hpExp460171, ht := by decide },
  { original := ⟨38390, by norm_num⟩, p := 460181, hp := Block38144.hp460181, r := 2046, t := 245058, hrt := by decide, hc1 := Block38144.hc1460181, hpExp := Block38144.hpExp460181, ht := by decide },
  { original := ⟨38391, by norm_num⟩, p := 460189, hp := Block38144.hp460189, r := 127482, t := 248570, hrt := by decide, hc1 := Block38144.hc1460189, hpExp := Block38144.hpExp460189, ht := by decide },
  { original := ⟨38392, by norm_num⟩, p := 460211, hp := Block38144.hp460211, r := 228137, t := 39057, hrt := by decide, hc1 := Block38144.hc1460211, hpExp := Block38144.hpExp460211, ht := by decide },
  { original := ⟨38393, by norm_num⟩, p := 460231, hp := Block38144.hp460231, r := 22009, t := 40263, hrt := by decide, hc1 := Block38144.hc1460231, hpExp := Block38144.hpExp460231, ht := by decide },
  { original := ⟨38394, by norm_num⟩, p := 460267, hp := Block38144.hp460267, r := 56031, t := 278353, hrt := by decide, hc1 := Block38144.hc1460267, hpExp := Block38144.hpExp460267, ht := by decide },
  { original := ⟨38395, by norm_num⟩, p := 460289, hp := Block38144.hp460289, r := 79233, t := 350151, hrt := by decide, hc1 := Block38144.hc1460289, hpExp := Block38144.hpExp460289, ht := by decide },
  { original := ⟨38396, by norm_num⟩, p := 460289, hp := Block38144.hp460289, r := 111899, t := 405279, hrt := by decide, hc1 := Block38144.hc1460289, hpExp := Block38144.hpExp460289, ht := by decide },
  { original := ⟨38397, by norm_num⟩, p := 460289, hp := Block38144.hp460289, r := 276920, t := 165148, hrt := by decide, hc1 := Block38144.hc1460289, hpExp := Block38144.hpExp460289, ht := by decide },
  { original := ⟨38398, by norm_num⟩, p := 460301, hp := Block38144.hp460301, r := 233376, t := 113091, hrt := by decide, hc1 := Block38144.hc1460301, hpExp := Block38144.hpExp460301, ht := by decide },
  { original := ⟨38399, by norm_num⟩, p := 460349, hp := Block38144.hp460349, r := 88949, t := 369225, hrt := by decide, hc1 := Block38144.hc1460349, hpExp := Block38144.hpExp460349, ht := by decide },
  { original := ⟨38400, by norm_num⟩, p := 460373, hp := Block38144.hp460373, r := 349324, t := 9060, hrt := by decide, hc1 := Block38144.hc1460373, hpExp := Block38144.hpExp460373, ht := by decide },
  { original := ⟨38401, by norm_num⟩, p := 460403, hp := Block38144.hp460403, r := 265879, t := 418698, hrt := by decide, hc1 := Block38144.hc1460403, hpExp := Block38144.hpExp460403, ht := by decide },
  { original := ⟨38402, by norm_num⟩, p := 460403, hp := Block38144.hp460403, r := 360514, t := 202799, hrt := by decide, hc1 := Block38144.hc1460403, hpExp := Block38144.hpExp460403, ht := by decide },
  { original := ⟨38403, by norm_num⟩, p := 460403, hp := Block38144.hp460403, r := 405901, t := 299309, hrt := by decide, hc1 := Block38144.hc1460403, hpExp := Block38144.hpExp460403, ht := by decide },
  { original := ⟨38404, by norm_num⟩, p := 460409, hp := Block38144.hp460409, r := 15205, t := 146510, hrt := by decide, hc1 := Block38144.hc1460409, hpExp := Block38144.hpExp460409, ht := by decide },
  { original := ⟨38405, by norm_num⟩, p := 460409, hp := Block38144.hp460409, r := 64062, t := 52832, hrt := by decide, hc1 := Block38144.hc1460409, hpExp := Block38144.hpExp460409, ht := by decide },
  { original := ⟨38406, by norm_num⟩, p := 460409, hp := Block38144.hp460409, r := 411410, t := 261067, hrt := by decide, hc1 := Block38144.hc1460409, hpExp := Block38144.hpExp460409, ht := by decide },
  { original := ⟨38407, by norm_num⟩, p := 460463, hp := Block38144.hp460463, r := 413552, t := 446842, hrt := by decide, hc1 := Block38144.hc1460463, hpExp := Block38144.hpExp460463, ht := by decide },
  { original := ⟨38408, by norm_num⟩, p := 460477, hp := Block38144.hp460477, r := 8847, t := 122001, hrt := by decide, hc1 := Block38144.hc1460477, hpExp := Block38144.hpExp460477, ht := by decide },
  { original := ⟨38409, by norm_num⟩, p := 460477, hp := Block38144.hp460477, r := 110657, t := 146311, hrt := by decide, hc1 := Block38144.hc1460477, hpExp := Block38144.hpExp460477, ht := by decide },
  { original := ⟨38410, by norm_num⟩, p := 460477, hp := Block38144.hp460477, r := 330727, t := 192165, hrt := by decide, hc1 := Block38144.hc1460477, hpExp := Block38144.hpExp460477, ht := by decide },
  { original := ⟨38411, by norm_num⟩, p := 460543, hp := Block38144.hp460543, r := 2684, t := 262520, hrt := by decide, hc1 := Block38144.hc1460543, hpExp := Block38144.hpExp460543, ht := by decide },
  { original := ⟨38412, by norm_num⟩, p := 460543, hp := Block38144.hp460543, r := 54934, t := 437200, hrt := by decide, hc1 := Block38144.hc1460543, hpExp := Block38144.hpExp460543, ht := by decide },
  { original := ⟨38413, by norm_num⟩, p := 460543, hp := Block38144.hp460543, r := 289089, t := 221366, hrt := by decide, hc1 := Block38144.hc1460543, hpExp := Block38144.hpExp460543, ht := by decide },
  { original := ⟨38414, by norm_num⟩, p := 460589, hp := Block38144.hp460589, r := 356839, t := 293949, hrt := by decide, hc1 := Block38144.hc1460589, hpExp := Block38144.hpExp460589, ht := by decide },
  { original := ⟨38415, by norm_num⟩, p := 460619, hp := Block38144.hp460619, r := 229414, t := 58523, hrt := by decide, hc1 := Block38144.hc1460619, hpExp := Block38144.hpExp460619, ht := by decide },
  { original := ⟨38416, by norm_num⟩, p := 460619, hp := Block38144.hp460619, r := 395417, t := 72818, hrt := by decide, hc1 := Block38144.hc1460619, hpExp := Block38144.hpExp460619, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime38144 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert38144 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert38144_original : CertSeq 38144 cert38144 := by intro i; fin_cases i <;> rfl

theorem cert38144_rawRoot (i : Fin 256) : rawEval (cert38144 i).p (cert38144 i).r = 0 := by
  exact cert_rawRoot (cert38144 i)

@[simp] theorem prime38144_absNorm (i : Fin 256) :
    (prime38144 i).asIdeal.absNorm = (cert38144 i).p := by
  simp [prime38144]

@[simp] theorem prime38144_inertiaDeg (i : Fin 256) :
    (prime38144 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime38144]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert38144_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert38144_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38144_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime38144_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
