import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block30208
theorem hp353711 : Nat.Prime 353711 := by norm_num
theorem hc1353711 : (K28Cubic.c1 : ZMod 353711) ≠ 0 := by decide
theorem hpExp353711 : ¬ 353711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353737 : Nat.Prime 353737 := by norm_num
theorem hc1353737 : (K28Cubic.c1 : ZMod 353737) ≠ 0 := by decide
theorem hpExp353737 : ¬ 353737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353747 : Nat.Prime 353747 := by norm_num
theorem hc1353747 : (K28Cubic.c1 : ZMod 353747) ≠ 0 := by decide
theorem hpExp353747 : ¬ 353747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353767 : Nat.Prime 353767 := by norm_num
theorem hc1353767 : (K28Cubic.c1 : ZMod 353767) ≠ 0 := by decide
theorem hpExp353767 : ¬ 353767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353777 : Nat.Prime 353777 := by norm_num
theorem hc1353777 : (K28Cubic.c1 : ZMod 353777) ≠ 0 := by decide
theorem hpExp353777 : ¬ 353777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353783 : Nat.Prime 353783 := by norm_num
theorem hc1353783 : (K28Cubic.c1 : ZMod 353783) ≠ 0 := by decide
theorem hpExp353783 : ¬ 353783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353797 : Nat.Prime 353797 := by norm_num
theorem hc1353797 : (K28Cubic.c1 : ZMod 353797) ≠ 0 := by decide
theorem hpExp353797 : ¬ 353797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353807 : Nat.Prime 353807 := by norm_num
theorem hc1353807 : (K28Cubic.c1 : ZMod 353807) ≠ 0 := by decide
theorem hpExp353807 : ¬ 353807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353833 : Nat.Prime 353833 := by norm_num
theorem hc1353833 : (K28Cubic.c1 : ZMod 353833) ≠ 0 := by decide
theorem hpExp353833 : ¬ 353833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353879 : Nat.Prime 353879 := by norm_num
theorem hc1353879 : (K28Cubic.c1 : ZMod 353879) ≠ 0 := by decide
theorem hpExp353879 : ¬ 353879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353891 : Nat.Prime 353891 := by norm_num
theorem hc1353891 : (K28Cubic.c1 : ZMod 353891) ≠ 0 := by decide
theorem hpExp353891 : ¬ 353891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353897 : Nat.Prime 353897 := by norm_num
theorem hc1353897 : (K28Cubic.c1 : ZMod 353897) ≠ 0 := by decide
theorem hpExp353897 : ¬ 353897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353917 : Nat.Prime 353917 := by norm_num
theorem hc1353917 : (K28Cubic.c1 : ZMod 353917) ≠ 0 := by decide
theorem hpExp353917 : ¬ 353917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353929 : Nat.Prime 353929 := by norm_num
theorem hc1353929 : (K28Cubic.c1 : ZMod 353929) ≠ 0 := by decide
theorem hpExp353929 : ¬ 353929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353939 : Nat.Prime 353939 := by norm_num
theorem hc1353939 : (K28Cubic.c1 : ZMod 353939) ≠ 0 := by decide
theorem hpExp353939 : ¬ 353939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp353963 : Nat.Prime 353963 := by norm_num
theorem hc1353963 : (K28Cubic.c1 : ZMod 353963) ≠ 0 := by decide
theorem hpExp353963 : ¬ 353963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354001 : Nat.Prime 354001 := by norm_num
theorem hc1354001 : (K28Cubic.c1 : ZMod 354001) ≠ 0 := by decide
theorem hpExp354001 : ¬ 354001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354017 : Nat.Prime 354017 := by norm_num
theorem hc1354017 : (K28Cubic.c1 : ZMod 354017) ≠ 0 := by decide
theorem hpExp354017 : ¬ 354017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354031 : Nat.Prime 354031 := by norm_num
theorem hc1354031 : (K28Cubic.c1 : ZMod 354031) ≠ 0 := by decide
theorem hpExp354031 : ¬ 354031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354041 : Nat.Prime 354041 := by norm_num
theorem hc1354041 : (K28Cubic.c1 : ZMod 354041) ≠ 0 := by decide
theorem hpExp354041 : ¬ 354041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354047 : Nat.Prime 354047 := by norm_num
theorem hc1354047 : (K28Cubic.c1 : ZMod 354047) ≠ 0 := by decide
theorem hpExp354047 : ¬ 354047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354073 : Nat.Prime 354073 := by norm_num
theorem hc1354073 : (K28Cubic.c1 : ZMod 354073) ≠ 0 := by decide
theorem hpExp354073 : ¬ 354073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354091 : Nat.Prime 354091 := by norm_num
theorem hc1354091 : (K28Cubic.c1 : ZMod 354091) ≠ 0 := by decide
theorem hpExp354091 : ¬ 354091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354097 : Nat.Prime 354097 := by norm_num
theorem hc1354097 : (K28Cubic.c1 : ZMod 354097) ≠ 0 := by decide
theorem hpExp354097 : ¬ 354097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354121 : Nat.Prime 354121 := by norm_num
theorem hc1354121 : (K28Cubic.c1 : ZMod 354121) ≠ 0 := by decide
theorem hpExp354121 : ¬ 354121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354149 : Nat.Prime 354149 := by norm_num
theorem hc1354149 : (K28Cubic.c1 : ZMod 354149) ≠ 0 := by decide
theorem hpExp354149 : ¬ 354149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354163 : Nat.Prime 354163 := by norm_num
theorem hc1354163 : (K28Cubic.c1 : ZMod 354163) ≠ 0 := by decide
theorem hpExp354163 : ¬ 354163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354209 : Nat.Prime 354209 := by norm_num
theorem hc1354209 : (K28Cubic.c1 : ZMod 354209) ≠ 0 := by decide
theorem hpExp354209 : ¬ 354209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354247 : Nat.Prime 354247 := by norm_num
theorem hc1354247 : (K28Cubic.c1 : ZMod 354247) ≠ 0 := by decide
theorem hpExp354247 : ¬ 354247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354251 : Nat.Prime 354251 := by norm_num
theorem hc1354251 : (K28Cubic.c1 : ZMod 354251) ≠ 0 := by decide
theorem hpExp354251 : ¬ 354251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354253 : Nat.Prime 354253 := by norm_num
theorem hc1354253 : (K28Cubic.c1 : ZMod 354253) ≠ 0 := by decide
theorem hpExp354253 : ¬ 354253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354257 : Nat.Prime 354257 := by norm_num
theorem hc1354257 : (K28Cubic.c1 : ZMod 354257) ≠ 0 := by decide
theorem hpExp354257 : ¬ 354257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354271 : Nat.Prime 354271 := by norm_num
theorem hc1354271 : (K28Cubic.c1 : ZMod 354271) ≠ 0 := by decide
theorem hpExp354271 : ¬ 354271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354301 : Nat.Prime 354301 := by norm_num
theorem hc1354301 : (K28Cubic.c1 : ZMod 354301) ≠ 0 := by decide
theorem hpExp354301 : ¬ 354301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354307 : Nat.Prime 354307 := by norm_num
theorem hc1354307 : (K28Cubic.c1 : ZMod 354307) ≠ 0 := by decide
theorem hpExp354307 : ¬ 354307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354317 : Nat.Prime 354317 := by norm_num
theorem hc1354317 : (K28Cubic.c1 : ZMod 354317) ≠ 0 := by decide
theorem hpExp354317 : ¬ 354317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354323 : Nat.Prime 354323 := by norm_num
theorem hc1354323 : (K28Cubic.c1 : ZMod 354323) ≠ 0 := by decide
theorem hpExp354323 : ¬ 354323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354329 : Nat.Prime 354329 := by norm_num
theorem hc1354329 : (K28Cubic.c1 : ZMod 354329) ≠ 0 := by decide
theorem hpExp354329 : ¬ 354329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354353 : Nat.Prime 354353 := by norm_num
theorem hc1354353 : (K28Cubic.c1 : ZMod 354353) ≠ 0 := by decide
theorem hpExp354353 : ¬ 354353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354373 : Nat.Prime 354373 := by norm_num
theorem hc1354373 : (K28Cubic.c1 : ZMod 354373) ≠ 0 := by decide
theorem hpExp354373 : ¬ 354373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354377 : Nat.Prime 354377 := by norm_num
theorem hc1354377 : (K28Cubic.c1 : ZMod 354377) ≠ 0 := by decide
theorem hpExp354377 : ¬ 354377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354383 : Nat.Prime 354383 := by norm_num
theorem hc1354383 : (K28Cubic.c1 : ZMod 354383) ≠ 0 := by decide
theorem hpExp354383 : ¬ 354383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354391 : Nat.Prime 354391 := by norm_num
theorem hc1354391 : (K28Cubic.c1 : ZMod 354391) ≠ 0 := by decide
theorem hpExp354391 : ¬ 354391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354401 : Nat.Prime 354401 := by norm_num
theorem hc1354401 : (K28Cubic.c1 : ZMod 354401) ≠ 0 := by decide
theorem hpExp354401 : ¬ 354401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354421 : Nat.Prime 354421 := by norm_num
theorem hc1354421 : (K28Cubic.c1 : ZMod 354421) ≠ 0 := by decide
theorem hpExp354421 : ¬ 354421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354439 : Nat.Prime 354439 := by norm_num
theorem hc1354439 : (K28Cubic.c1 : ZMod 354439) ≠ 0 := by decide
theorem hpExp354439 : ¬ 354439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354463 : Nat.Prime 354463 := by norm_num
theorem hc1354463 : (K28Cubic.c1 : ZMod 354463) ≠ 0 := by decide
theorem hpExp354463 : ¬ 354463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354469 : Nat.Prime 354469 := by norm_num
theorem hc1354469 : (K28Cubic.c1 : ZMod 354469) ≠ 0 := by decide
theorem hpExp354469 : ¬ 354469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354479 : Nat.Prime 354479 := by norm_num
theorem hc1354479 : (K28Cubic.c1 : ZMod 354479) ≠ 0 := by decide
theorem hpExp354479 : ¬ 354479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354539 : Nat.Prime 354539 := by norm_num
theorem hc1354539 : (K28Cubic.c1 : ZMod 354539) ≠ 0 := by decide
theorem hpExp354539 : ¬ 354539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354551 : Nat.Prime 354551 := by norm_num
theorem hc1354551 : (K28Cubic.c1 : ZMod 354551) ≠ 0 := by decide
theorem hpExp354551 : ¬ 354551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354587 : Nat.Prime 354587 := by norm_num
theorem hc1354587 : (K28Cubic.c1 : ZMod 354587) ≠ 0 := by decide
theorem hpExp354587 : ¬ 354587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354647 : Nat.Prime 354647 := by norm_num
theorem hc1354647 : (K28Cubic.c1 : ZMod 354647) ≠ 0 := by decide
theorem hpExp354647 : ¬ 354647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354677 : Nat.Prime 354677 := by norm_num
theorem hc1354677 : (K28Cubic.c1 : ZMod 354677) ≠ 0 := by decide
theorem hpExp354677 : ¬ 354677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354703 : Nat.Prime 354703 := by norm_num
theorem hc1354703 : (K28Cubic.c1 : ZMod 354703) ≠ 0 := by decide
theorem hpExp354703 : ¬ 354703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354727 : Nat.Prime 354727 := by norm_num
theorem hc1354727 : (K28Cubic.c1 : ZMod 354727) ≠ 0 := by decide
theorem hpExp354727 : ¬ 354727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354743 : Nat.Prime 354743 := by norm_num
theorem hc1354743 : (K28Cubic.c1 : ZMod 354743) ≠ 0 := by decide
theorem hpExp354743 : ¬ 354743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354751 : Nat.Prime 354751 := by norm_num
theorem hc1354751 : (K28Cubic.c1 : ZMod 354751) ≠ 0 := by decide
theorem hpExp354751 : ¬ 354751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354763 : Nat.Prime 354763 := by norm_num
theorem hc1354763 : (K28Cubic.c1 : ZMod 354763) ≠ 0 := by decide
theorem hpExp354763 : ¬ 354763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354791 : Nat.Prime 354791 := by norm_num
theorem hc1354791 : (K28Cubic.c1 : ZMod 354791) ≠ 0 := by decide
theorem hpExp354791 : ¬ 354791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354799 : Nat.Prime 354799 := by norm_num
theorem hc1354799 : (K28Cubic.c1 : ZMod 354799) ≠ 0 := by decide
theorem hpExp354799 : ¬ 354799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354829 : Nat.Prime 354829 := by norm_num
theorem hc1354829 : (K28Cubic.c1 : ZMod 354829) ≠ 0 := by decide
theorem hpExp354829 : ¬ 354829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354839 : Nat.Prime 354839 := by norm_num
theorem hc1354839 : (K28Cubic.c1 : ZMod 354839) ≠ 0 := by decide
theorem hpExp354839 : ¬ 354839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354883 : Nat.Prime 354883 := by norm_num
theorem hc1354883 : (K28Cubic.c1 : ZMod 354883) ≠ 0 := by decide
theorem hpExp354883 : ¬ 354883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354911 : Nat.Prime 354911 := by norm_num
theorem hc1354911 : (K28Cubic.c1 : ZMod 354911) ≠ 0 := by decide
theorem hpExp354911 : ¬ 354911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354961 : Nat.Prime 354961 := by norm_num
theorem hc1354961 : (K28Cubic.c1 : ZMod 354961) ≠ 0 := by decide
theorem hpExp354961 : ¬ 354961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354973 : Nat.Prime 354973 := by norm_num
theorem hc1354973 : (K28Cubic.c1 : ZMod 354973) ≠ 0 := by decide
theorem hpExp354973 : ¬ 354973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354979 : Nat.Prime 354979 := by norm_num
theorem hc1354979 : (K28Cubic.c1 : ZMod 354979) ≠ 0 := by decide
theorem hpExp354979 : ¬ 354979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354983 : Nat.Prime 354983 := by norm_num
theorem hc1354983 : (K28Cubic.c1 : ZMod 354983) ≠ 0 := by decide
theorem hpExp354983 : ¬ 354983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp354997 : Nat.Prime 354997 := by norm_num
theorem hc1354997 : (K28Cubic.c1 : ZMod 354997) ≠ 0 := by decide
theorem hpExp354997 : ¬ 354997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 354997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355007 : Nat.Prime 355007 := by norm_num
theorem hc1355007 : (K28Cubic.c1 : ZMod 355007) ≠ 0 := by decide
theorem hpExp355007 : ¬ 355007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355009 : Nat.Prime 355009 := by norm_num
theorem hc1355009 : (K28Cubic.c1 : ZMod 355009) ≠ 0 := by decide
theorem hpExp355009 : ¬ 355009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355037 : Nat.Prime 355037 := by norm_num
theorem hc1355037 : (K28Cubic.c1 : ZMod 355037) ≠ 0 := by decide
theorem hpExp355037 : ¬ 355037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355039 : Nat.Prime 355039 := by norm_num
theorem hc1355039 : (K28Cubic.c1 : ZMod 355039) ≠ 0 := by decide
theorem hpExp355039 : ¬ 355039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355057 : Nat.Prime 355057 := by norm_num
theorem hc1355057 : (K28Cubic.c1 : ZMod 355057) ≠ 0 := by decide
theorem hpExp355057 : ¬ 355057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355087 : Nat.Prime 355087 := by norm_num
theorem hc1355087 : (K28Cubic.c1 : ZMod 355087) ≠ 0 := by decide
theorem hpExp355087 : ¬ 355087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355093 : Nat.Prime 355093 := by norm_num
theorem hc1355093 : (K28Cubic.c1 : ZMod 355093) ≠ 0 := by decide
theorem hpExp355093 : ¬ 355093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355109 : Nat.Prime 355109 := by norm_num
theorem hc1355109 : (K28Cubic.c1 : ZMod 355109) ≠ 0 := by decide
theorem hpExp355109 : ¬ 355109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355127 : Nat.Prime 355127 := by norm_num
theorem hc1355127 : (K28Cubic.c1 : ZMod 355127) ≠ 0 := by decide
theorem hpExp355127 : ¬ 355127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355171 : Nat.Prime 355171 := by norm_num
theorem hc1355171 : (K28Cubic.c1 : ZMod 355171) ≠ 0 := by decide
theorem hpExp355171 : ¬ 355171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355193 : Nat.Prime 355193 := by norm_num
theorem hc1355193 : (K28Cubic.c1 : ZMod 355193) ≠ 0 := by decide
theorem hpExp355193 : ¬ 355193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355211 : Nat.Prime 355211 := by norm_num
theorem hc1355211 : (K28Cubic.c1 : ZMod 355211) ≠ 0 := by decide
theorem hpExp355211 : ¬ 355211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355261 : Nat.Prime 355261 := by norm_num
theorem hc1355261 : (K28Cubic.c1 : ZMod 355261) ≠ 0 := by decide
theorem hpExp355261 : ¬ 355261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355321 : Nat.Prime 355321 := by norm_num
theorem hc1355321 : (K28Cubic.c1 : ZMod 355321) ≠ 0 := by decide
theorem hpExp355321 : ¬ 355321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355339 : Nat.Prime 355339 := by norm_num
theorem hc1355339 : (K28Cubic.c1 : ZMod 355339) ≠ 0 := by decide
theorem hpExp355339 : ¬ 355339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355363 : Nat.Prime 355363 := by norm_num
theorem hc1355363 : (K28Cubic.c1 : ZMod 355363) ≠ 0 := by decide
theorem hpExp355363 : ¬ 355363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355379 : Nat.Prime 355379 := by norm_num
theorem hc1355379 : (K28Cubic.c1 : ZMod 355379) ≠ 0 := by decide
theorem hpExp355379 : ¬ 355379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355441 : Nat.Prime 355441 := by norm_num
theorem hc1355441 : (K28Cubic.c1 : ZMod 355441) ≠ 0 := by decide
theorem hpExp355441 : ¬ 355441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355457 : Nat.Prime 355457 := by norm_num
theorem hc1355457 : (K28Cubic.c1 : ZMod 355457) ≠ 0 := by decide
theorem hpExp355457 : ¬ 355457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355463 : Nat.Prime 355463 := by norm_num
theorem hc1355463 : (K28Cubic.c1 : ZMod 355463) ≠ 0 := by decide
theorem hpExp355463 : ¬ 355463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355483 : Nat.Prime 355483 := by norm_num
theorem hc1355483 : (K28Cubic.c1 : ZMod 355483) ≠ 0 := by decide
theorem hpExp355483 : ¬ 355483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355499 : Nat.Prime 355499 := by norm_num
theorem hc1355499 : (K28Cubic.c1 : ZMod 355499) ≠ 0 := by decide
theorem hpExp355499 : ¬ 355499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355501 : Nat.Prime 355501 := by norm_num
theorem hc1355501 : (K28Cubic.c1 : ZMod 355501) ≠ 0 := by decide
theorem hpExp355501 : ¬ 355501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355507 : Nat.Prime 355507 := by norm_num
theorem hc1355507 : (K28Cubic.c1 : ZMod 355507) ≠ 0 := by decide
theorem hpExp355507 : ¬ 355507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355513 : Nat.Prime 355513 := by norm_num
theorem hc1355513 : (K28Cubic.c1 : ZMod 355513) ≠ 0 := by decide
theorem hpExp355513 : ¬ 355513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355519 : Nat.Prime 355519 := by norm_num
theorem hc1355519 : (K28Cubic.c1 : ZMod 355519) ≠ 0 := by decide
theorem hpExp355519 : ¬ 355519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355529 : Nat.Prime 355529 := by norm_num
theorem hc1355529 : (K28Cubic.c1 : ZMod 355529) ≠ 0 := by decide
theorem hpExp355529 : ¬ 355529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355541 : Nat.Prime 355541 := by norm_num
theorem hc1355541 : (K28Cubic.c1 : ZMod 355541) ≠ 0 := by decide
theorem hpExp355541 : ¬ 355541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355549 : Nat.Prime 355549 := by norm_num
theorem hc1355549 : (K28Cubic.c1 : ZMod 355549) ≠ 0 := by decide
theorem hpExp355549 : ¬ 355549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355559 : Nat.Prime 355559 := by norm_num
theorem hc1355559 : (K28Cubic.c1 : ZMod 355559) ≠ 0 := by decide
theorem hpExp355559 : ¬ 355559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355571 : Nat.Prime 355571 := by norm_num
theorem hc1355571 : (K28Cubic.c1 : ZMod 355571) ≠ 0 := by decide
theorem hpExp355571 : ¬ 355571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355591 : Nat.Prime 355591 := by norm_num
theorem hc1355591 : (K28Cubic.c1 : ZMod 355591) ≠ 0 := by decide
theorem hpExp355591 : ¬ 355591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355609 : Nat.Prime 355609 := by norm_num
theorem hc1355609 : (K28Cubic.c1 : ZMod 355609) ≠ 0 := by decide
theorem hpExp355609 : ¬ 355609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355633 : Nat.Prime 355633 := by norm_num
theorem hc1355633 : (K28Cubic.c1 : ZMod 355633) ≠ 0 := by decide
theorem hpExp355633 : ¬ 355633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355643 : Nat.Prime 355643 := by norm_num
theorem hc1355643 : (K28Cubic.c1 : ZMod 355643) ≠ 0 := by decide
theorem hpExp355643 : ¬ 355643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355651 : Nat.Prime 355651 := by norm_num
theorem hc1355651 : (K28Cubic.c1 : ZMod 355651) ≠ 0 := by decide
theorem hpExp355651 : ¬ 355651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355679 : Nat.Prime 355679 := by norm_num
theorem hc1355679 : (K28Cubic.c1 : ZMod 355679) ≠ 0 := by decide
theorem hpExp355679 : ¬ 355679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355697 : Nat.Prime 355697 := by norm_num
theorem hc1355697 : (K28Cubic.c1 : ZMod 355697) ≠ 0 := by decide
theorem hpExp355697 : ¬ 355697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355721 : Nat.Prime 355721 := by norm_num
theorem hc1355721 : (K28Cubic.c1 : ZMod 355721) ≠ 0 := by decide
theorem hpExp355721 : ¬ 355721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355723 : Nat.Prime 355723 := by norm_num
theorem hc1355723 : (K28Cubic.c1 : ZMod 355723) ≠ 0 := by decide
theorem hpExp355723 : ¬ 355723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355763 : Nat.Prime 355763 := by norm_num
theorem hc1355763 : (K28Cubic.c1 : ZMod 355763) ≠ 0 := by decide
theorem hpExp355763 : ¬ 355763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355777 : Nat.Prime 355777 := by norm_num
theorem hc1355777 : (K28Cubic.c1 : ZMod 355777) ≠ 0 := by decide
theorem hpExp355777 : ¬ 355777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355783 : Nat.Prime 355783 := by norm_num
theorem hc1355783 : (K28Cubic.c1 : ZMod 355783) ≠ 0 := by decide
theorem hpExp355783 : ¬ 355783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355799 : Nat.Prime 355799 := by norm_num
theorem hc1355799 : (K28Cubic.c1 : ZMod 355799) ≠ 0 := by decide
theorem hpExp355799 : ¬ 355799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355811 : Nat.Prime 355811 := by norm_num
theorem hc1355811 : (K28Cubic.c1 : ZMod 355811) ≠ 0 := by decide
theorem hpExp355811 : ¬ 355811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355819 : Nat.Prime 355819 := by norm_num
theorem hc1355819 : (K28Cubic.c1 : ZMod 355819) ≠ 0 := by decide
theorem hpExp355819 : ¬ 355819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355841 : Nat.Prime 355841 := by norm_num
theorem hc1355841 : (K28Cubic.c1 : ZMod 355841) ≠ 0 := by decide
theorem hpExp355841 : ¬ 355841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355847 : Nat.Prime 355847 := by norm_num
theorem hc1355847 : (K28Cubic.c1 : ZMod 355847) ≠ 0 := by decide
theorem hpExp355847 : ¬ 355847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355853 : Nat.Prime 355853 := by norm_num
theorem hc1355853 : (K28Cubic.c1 : ZMod 355853) ≠ 0 := by decide
theorem hpExp355853 : ¬ 355853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355891 : Nat.Prime 355891 := by norm_num
theorem hc1355891 : (K28Cubic.c1 : ZMod 355891) ≠ 0 := by decide
theorem hpExp355891 : ¬ 355891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355909 : Nat.Prime 355909 := by norm_num
theorem hc1355909 : (K28Cubic.c1 : ZMod 355909) ≠ 0 := by decide
theorem hpExp355909 : ¬ 355909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355913 : Nat.Prime 355913 := by norm_num
theorem hc1355913 : (K28Cubic.c1 : ZMod 355913) ≠ 0 := by decide
theorem hpExp355913 : ¬ 355913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355967 : Nat.Prime 355967 := by norm_num
theorem hc1355967 : (K28Cubic.c1 : ZMod 355967) ≠ 0 := by decide
theorem hpExp355967 : ¬ 355967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp355969 : Nat.Prime 355969 := by norm_num
theorem hc1355969 : (K28Cubic.c1 : ZMod 355969) ≠ 0 := by decide
theorem hpExp355969 : ¬ 355969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 355969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356077 : Nat.Prime 356077 := by norm_num
theorem hc1356077 : (K28Cubic.c1 : ZMod 356077) ≠ 0 := by decide
theorem hpExp356077 : ¬ 356077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356093 : Nat.Prime 356093 := by norm_num
theorem hc1356093 : (K28Cubic.c1 : ZMod 356093) ≠ 0 := by decide
theorem hpExp356093 : ¬ 356093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356101 : Nat.Prime 356101 := by norm_num
theorem hc1356101 : (K28Cubic.c1 : ZMod 356101) ≠ 0 := by decide
theorem hpExp356101 : ¬ 356101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356113 : Nat.Prime 356113 := by norm_num
theorem hc1356113 : (K28Cubic.c1 : ZMod 356113) ≠ 0 := by decide
theorem hpExp356113 : ¬ 356113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356123 : Nat.Prime 356123 := by norm_num
theorem hc1356123 : (K28Cubic.c1 : ZMod 356123) ≠ 0 := by decide
theorem hpExp356123 : ¬ 356123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356129 : Nat.Prime 356129 := by norm_num
theorem hc1356129 : (K28Cubic.c1 : ZMod 356129) ≠ 0 := by decide
theorem hpExp356129 : ¬ 356129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356137 : Nat.Prime 356137 := by norm_num
theorem hc1356137 : (K28Cubic.c1 : ZMod 356137) ≠ 0 := by decide
theorem hpExp356137 : ¬ 356137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356141 : Nat.Prime 356141 := by norm_num
theorem hc1356141 : (K28Cubic.c1 : ZMod 356141) ≠ 0 := by decide
theorem hpExp356141 : ¬ 356141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356143 : Nat.Prime 356143 := by norm_num
theorem hc1356143 : (K28Cubic.c1 : ZMod 356143) ≠ 0 := by decide
theorem hpExp356143 : ¬ 356143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356171 : Nat.Prime 356171 := by norm_num
theorem hc1356171 : (K28Cubic.c1 : ZMod 356171) ≠ 0 := by decide
theorem hpExp356171 : ¬ 356171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356197 : Nat.Prime 356197 := by norm_num
theorem hc1356197 : (K28Cubic.c1 : ZMod 356197) ≠ 0 := by decide
theorem hpExp356197 : ¬ 356197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356219 : Nat.Prime 356219 := by norm_num
theorem hc1356219 : (K28Cubic.c1 : ZMod 356219) ≠ 0 := by decide
theorem hpExp356219 : ¬ 356219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356261 : Nat.Prime 356261 := by norm_num
theorem hc1356261 : (K28Cubic.c1 : ZMod 356261) ≠ 0 := by decide
theorem hpExp356261 : ¬ 356261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356287 : Nat.Prime 356287 := by norm_num
theorem hc1356287 : (K28Cubic.c1 : ZMod 356287) ≠ 0 := by decide
theorem hpExp356287 : ¬ 356287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356311 : Nat.Prime 356311 := by norm_num
theorem hc1356311 : (K28Cubic.c1 : ZMod 356311) ≠ 0 := by decide
theorem hpExp356311 : ¬ 356311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356327 : Nat.Prime 356327 := by norm_num
theorem hc1356327 : (K28Cubic.c1 : ZMod 356327) ≠ 0 := by decide
theorem hpExp356327 : ¬ 356327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356333 : Nat.Prime 356333 := by norm_num
theorem hc1356333 : (K28Cubic.c1 : ZMod 356333) ≠ 0 := by decide
theorem hpExp356333 : ¬ 356333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356387 : Nat.Prime 356387 := by norm_num
theorem hc1356387 : (K28Cubic.c1 : ZMod 356387) ≠ 0 := by decide
theorem hpExp356387 : ¬ 356387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356399 : Nat.Prime 356399 := by norm_num
theorem hc1356399 : (K28Cubic.c1 : ZMod 356399) ≠ 0 := by decide
theorem hpExp356399 : ¬ 356399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356441 : Nat.Prime 356441 := by norm_num
theorem hc1356441 : (K28Cubic.c1 : ZMod 356441) ≠ 0 := by decide
theorem hpExp356441 : ¬ 356441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356449 : Nat.Prime 356449 := by norm_num
theorem hc1356449 : (K28Cubic.c1 : ZMod 356449) ≠ 0 := by decide
theorem hpExp356449 : ¬ 356449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356453 : Nat.Prime 356453 := by norm_num
theorem hc1356453 : (K28Cubic.c1 : ZMod 356453) ≠ 0 := by decide
theorem hpExp356453 : ¬ 356453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356467 : Nat.Prime 356467 := by norm_num
theorem hc1356467 : (K28Cubic.c1 : ZMod 356467) ≠ 0 := by decide
theorem hpExp356467 : ¬ 356467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356501 : Nat.Prime 356501 := by norm_num
theorem hc1356501 : (K28Cubic.c1 : ZMod 356501) ≠ 0 := by decide
theorem hpExp356501 : ¬ 356501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356509 : Nat.Prime 356509 := by norm_num
theorem hc1356509 : (K28Cubic.c1 : ZMod 356509) ≠ 0 := by decide
theorem hpExp356509 : ¬ 356509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356533 : Nat.Prime 356533 := by norm_num
theorem hc1356533 : (K28Cubic.c1 : ZMod 356533) ≠ 0 := by decide
theorem hpExp356533 : ¬ 356533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356549 : Nat.Prime 356549 := by norm_num
theorem hc1356549 : (K28Cubic.c1 : ZMod 356549) ≠ 0 := by decide
theorem hpExp356549 : ¬ 356549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356563 : Nat.Prime 356563 := by norm_num
theorem hc1356563 : (K28Cubic.c1 : ZMod 356563) ≠ 0 := by decide
theorem hpExp356563 : ¬ 356563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356579 : Nat.Prime 356579 := by norm_num
theorem hc1356579 : (K28Cubic.c1 : ZMod 356579) ≠ 0 := by decide
theorem hpExp356579 : ¬ 356579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356621 : Nat.Prime 356621 := by norm_num
theorem hc1356621 : (K28Cubic.c1 : ZMod 356621) ≠ 0 := by decide
theorem hpExp356621 : ¬ 356621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356663 : Nat.Prime 356663 := by norm_num
theorem hc1356663 : (K28Cubic.c1 : ZMod 356663) ≠ 0 := by decide
theorem hpExp356663 : ¬ 356663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356693 : Nat.Prime 356693 := by norm_num
theorem hc1356693 : (K28Cubic.c1 : ZMod 356693) ≠ 0 := by decide
theorem hpExp356693 : ¬ 356693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356803 : Nat.Prime 356803 := by norm_num
theorem hc1356803 : (K28Cubic.c1 : ZMod 356803) ≠ 0 := by decide
theorem hpExp356803 : ¬ 356803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356819 : Nat.Prime 356819 := by norm_num
theorem hc1356819 : (K28Cubic.c1 : ZMod 356819) ≠ 0 := by decide
theorem hpExp356819 : ¬ 356819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356821 : Nat.Prime 356821 := by norm_num
theorem hc1356821 : (K28Cubic.c1 : ZMod 356821) ≠ 0 := by decide
theorem hpExp356821 : ¬ 356821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356831 : Nat.Prime 356831 := by norm_num
theorem hc1356831 : (K28Cubic.c1 : ZMod 356831) ≠ 0 := by decide
theorem hpExp356831 : ¬ 356831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356869 : Nat.Prime 356869 := by norm_num
theorem hc1356869 : (K28Cubic.c1 : ZMod 356869) ≠ 0 := by decide
theorem hpExp356869 : ¬ 356869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356893 : Nat.Prime 356893 := by norm_num
theorem hc1356893 : (K28Cubic.c1 : ZMod 356893) ≠ 0 := by decide
theorem hpExp356893 : ¬ 356893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356933 : Nat.Prime 356933 := by norm_num
theorem hc1356933 : (K28Cubic.c1 : ZMod 356933) ≠ 0 := by decide
theorem hpExp356933 : ¬ 356933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356947 : Nat.Prime 356947 := by norm_num
theorem hc1356947 : (K28Cubic.c1 : ZMod 356947) ≠ 0 := by decide
theorem hpExp356947 : ¬ 356947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356959 : Nat.Prime 356959 := by norm_num
theorem hc1356959 : (K28Cubic.c1 : ZMod 356959) ≠ 0 := by decide
theorem hpExp356959 : ¬ 356959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356969 : Nat.Prime 356969 := by norm_num
theorem hc1356969 : (K28Cubic.c1 : ZMod 356969) ≠ 0 := by decide
theorem hpExp356969 : ¬ 356969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356977 : Nat.Prime 356977 := by norm_num
theorem hc1356977 : (K28Cubic.c1 : ZMod 356977) ≠ 0 := by decide
theorem hpExp356977 : ¬ 356977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356989 : Nat.Prime 356989 := by norm_num
theorem hc1356989 : (K28Cubic.c1 : ZMod 356989) ≠ 0 := by decide
theorem hpExp356989 : ¬ 356989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp356999 : Nat.Prime 356999 := by norm_num
theorem hc1356999 : (K28Cubic.c1 : ZMod 356999) ≠ 0 := by decide
theorem hpExp356999 : ¬ 356999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 356999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357031 : Nat.Prime 357031 := by norm_num
theorem hc1357031 : (K28Cubic.c1 : ZMod 357031) ≠ 0 := by decide
theorem hpExp357031 : ¬ 357031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357073 : Nat.Prime 357073 := by norm_num
theorem hc1357073 : (K28Cubic.c1 : ZMod 357073) ≠ 0 := by decide
theorem hpExp357073 : ¬ 357073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp357079 : Nat.Prime 357079 := by norm_num
theorem hc1357079 : (K28Cubic.c1 : ZMod 357079) ≠ 0 := by decide
theorem hpExp357079 : ¬ 357079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 357079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block30208

/-- Raw-root certificates 30208 through 30463; original columns are stored explicitly. -/
def cert30208 : Fin 256 → RootCert := ![
  { original := ⟨30225, by norm_num⟩, p := 353711, hp := Block30208.hp353711, r := 114809, t := 72862, hrt := by decide, hc1 := Block30208.hc1353711, hpExp := Block30208.hpExp353711, ht := by decide },
  { original := ⟨30226, by norm_num⟩, p := 353737, hp := Block30208.hp353737, r := 275332, t := 322886, hrt := by decide, hc1 := Block30208.hc1353737, hpExp := Block30208.hpExp353737, ht := by decide },
  { original := ⟨30227, by norm_num⟩, p := 353747, hp := Block30208.hp353747, r := 352699, t := 278424, hrt := by decide, hc1 := Block30208.hc1353747, hpExp := Block30208.hpExp353747, ht := by decide },
  { original := ⟨30228, by norm_num⟩, p := 353767, hp := Block30208.hp353767, r := 127468, t := 169150, hrt := by decide, hc1 := Block30208.hc1353767, hpExp := Block30208.hpExp353767, ht := by decide },
  { original := ⟨30229, by norm_num⟩, p := 353777, hp := Block30208.hp353777, r := 85137, t := 323910, hrt := by decide, hc1 := Block30208.hc1353777, hpExp := Block30208.hpExp353777, ht := by decide },
  { original := ⟨30230, by norm_num⟩, p := 353777, hp := Block30208.hp353777, r := 197226, t := 2100, hrt := by decide, hc1 := Block30208.hc1353777, hpExp := Block30208.hpExp353777, ht := by decide },
  { original := ⟨30231, by norm_num⟩, p := 353777, hp := Block30208.hp353777, r := 219495, t := 27767, hrt := by decide, hc1 := Block30208.hc1353777, hpExp := Block30208.hpExp353777, ht := by decide },
  { original := ⟨30232, by norm_num⟩, p := 353783, hp := Block30208.hp353783, r := 322911, t := 213983, hrt := by decide, hc1 := Block30208.hc1353783, hpExp := Block30208.hpExp353783, ht := by decide },
  { original := ⟨30233, by norm_num⟩, p := 353797, hp := Block30208.hp353797, r := 250843, t := 192423, hrt := by decide, hc1 := Block30208.hc1353797, hpExp := Block30208.hpExp353797, ht := by decide },
  { original := ⟨30234, by norm_num⟩, p := 353807, hp := Block30208.hp353807, r := 41964, t := 267854, hrt := by decide, hc1 := Block30208.hc1353807, hpExp := Block30208.hpExp353807, ht := by decide },
  { original := ⟨30235, by norm_num⟩, p := 353833, hp := Block30208.hp353833, r := 271011, t := 45248, hrt := by decide, hc1 := Block30208.hc1353833, hpExp := Block30208.hpExp353833, ht := by decide },
  { original := ⟨30236, by norm_num⟩, p := 353879, hp := Block30208.hp353879, r := 45881, t := 190606, hrt := by decide, hc1 := Block30208.hc1353879, hpExp := Block30208.hpExp353879, ht := by decide },
  { original := ⟨30237, by norm_num⟩, p := 353891, hp := Block30208.hp353891, r := 5631, t := 134675, hrt := by decide, hc1 := Block30208.hc1353891, hpExp := Block30208.hpExp353891, ht := by decide },
  { original := ⟨30238, by norm_num⟩, p := 353891, hp := Block30208.hp353891, r := 261969, t := 328033, hrt := by decide, hc1 := Block30208.hc1353891, hpExp := Block30208.hpExp353891, ht := by decide },
  { original := ⟨30239, by norm_num⟩, p := 353891, hp := Block30208.hp353891, r := 299085, t := 245074, hrt := by decide, hc1 := Block30208.hc1353891, hpExp := Block30208.hpExp353891, ht := by decide },
  { original := ⟨30240, by norm_num⟩, p := 353897, hp := Block30208.hp353897, r := 180889, t := 330764, hrt := by decide, hc1 := Block30208.hc1353897, hpExp := Block30208.hpExp353897, ht := by decide },
  { original := ⟨30241, by norm_num⟩, p := 353917, hp := Block30208.hp353917, r := 98523, t := 243474, hrt := by decide, hc1 := Block30208.hc1353917, hpExp := Block30208.hpExp353917, ht := by decide },
  { original := ⟨30242, by norm_num⟩, p := 353929, hp := Block30208.hp353929, r := 172357, t := 260999, hrt := by decide, hc1 := Block30208.hc1353929, hpExp := Block30208.hpExp353929, ht := by decide },
  { original := ⟨30243, by norm_num⟩, p := 353939, hp := Block30208.hp353939, r := 24241, t := 24702, hrt := by decide, hc1 := Block30208.hc1353939, hpExp := Block30208.hpExp353939, ht := by decide },
  { original := ⟨30244, by norm_num⟩, p := 353939, hp := Block30208.hp353939, r := 28675, t := 16801, hrt := by decide, hc1 := Block30208.hc1353939, hpExp := Block30208.hpExp353939, ht := by decide },
  { original := ⟨30245, by norm_num⟩, p := 353939, hp := Block30208.hp353939, r := 219169, t := 312436, hrt := by decide, hc1 := Block30208.hc1353939, hpExp := Block30208.hpExp353939, ht := by decide },
  { original := ⟨30246, by norm_num⟩, p := 353963, hp := Block30208.hp353963, r := 12488, t := 227268, hrt := by decide, hc1 := Block30208.hc1353963, hpExp := Block30208.hpExp353963, ht := by decide },
  { original := ⟨30247, by norm_num⟩, p := 353963, hp := Block30208.hp353963, r := 82872, t := 55354, hrt := by decide, hc1 := Block30208.hc1353963, hpExp := Block30208.hpExp353963, ht := by decide },
  { original := ⟨30248, by norm_num⟩, p := 353963, hp := Block30208.hp353963, r := 291055, t := 71341, hrt := by decide, hc1 := Block30208.hc1353963, hpExp := Block30208.hpExp353963, ht := by decide },
  { original := ⟨30249, by norm_num⟩, p := 354001, hp := Block30208.hp354001, r := 8312, t := 34179, hrt := by decide, hc1 := Block30208.hc1354001, hpExp := Block30208.hpExp354001, ht := by decide },
  { original := ⟨30250, by norm_num⟩, p := 354017, hp := Block30208.hp354017, r := 326896, t := 273866, hrt := by decide, hc1 := Block30208.hc1354017, hpExp := Block30208.hpExp354017, ht := by decide },
  { original := ⟨30251, by norm_num⟩, p := 354031, hp := Block30208.hp354031, r := 251451, t := 284884, hrt := by decide, hc1 := Block30208.hc1354031, hpExp := Block30208.hpExp354031, ht := by decide },
  { original := ⟨30252, by norm_num⟩, p := 354041, hp := Block30208.hp354041, r := 177135, t := 102257, hrt := by decide, hc1 := Block30208.hc1354041, hpExp := Block30208.hpExp354041, ht := by decide },
  { original := ⟨30253, by norm_num⟩, p := 354041, hp := Block30208.hp354041, r := 206710, t := 309450, hrt := by decide, hc1 := Block30208.hc1354041, hpExp := Block30208.hpExp354041, ht := by decide },
  { original := ⟨30254, by norm_num⟩, p := 354041, hp := Block30208.hp354041, r := 306598, t := 296375, hrt := by decide, hc1 := Block30208.hc1354041, hpExp := Block30208.hpExp354041, ht := by decide },
  { original := ⟨30255, by norm_num⟩, p := 354047, hp := Block30208.hp354047, r := 103899, t := 175095, hrt := by decide, hc1 := Block30208.hc1354047, hpExp := Block30208.hpExp354047, ht := by decide },
  { original := ⟨30256, by norm_num⟩, p := 354047, hp := Block30208.hp354047, r := 261636, t := 159526, hrt := by decide, hc1 := Block30208.hc1354047, hpExp := Block30208.hpExp354047, ht := by decide },
  { original := ⟨30257, by norm_num⟩, p := 354047, hp := Block30208.hp354047, r := 313965, t := 19426, hrt := by decide, hc1 := Block30208.hc1354047, hpExp := Block30208.hpExp354047, ht := by decide },
  { original := ⟨30258, by norm_num⟩, p := 354073, hp := Block30208.hp354073, r := 13367, t := 268703, hrt := by decide, hc1 := Block30208.hc1354073, hpExp := Block30208.hpExp354073, ht := by decide },
  { original := ⟨30259, by norm_num⟩, p := 354091, hp := Block30208.hp354091, r := 62948, t := 332676, hrt := by decide, hc1 := Block30208.hc1354091, hpExp := Block30208.hpExp354091, ht := by decide },
  { original := ⟨30260, by norm_num⟩, p := 354091, hp := Block30208.hp354091, r := 197031, t := 736, hrt := by decide, hc1 := Block30208.hc1354091, hpExp := Block30208.hpExp354091, ht := by decide },
  { original := ⟨30261, by norm_num⟩, p := 354091, hp := Block30208.hp354091, r := 261832, t := 20679, hrt := by decide, hc1 := Block30208.hc1354091, hpExp := Block30208.hpExp354091, ht := by decide },
  { original := ⟨30262, by norm_num⟩, p := 354097, hp := Block30208.hp354097, r := 166697, t := 121635, hrt := by decide, hc1 := Block30208.hc1354097, hpExp := Block30208.hpExp354097, ht := by decide },
  { original := ⟨30263, by norm_num⟩, p := 354121, hp := Block30208.hp354121, r := 152465, t := 300995, hrt := by decide, hc1 := Block30208.hc1354121, hpExp := Block30208.hpExp354121, ht := by decide },
  { original := ⟨30264, by norm_num⟩, p := 354149, hp := Block30208.hp354149, r := 129782, t := 63471, hrt := by decide, hc1 := Block30208.hc1354149, hpExp := Block30208.hpExp354149, ht := by decide },
  { original := ⟨30265, by norm_num⟩, p := 354163, hp := Block30208.hp354163, r := 36184, t := 56717, hrt := by decide, hc1 := Block30208.hc1354163, hpExp := Block30208.hpExp354163, ht := by decide },
  { original := ⟨30266, by norm_num⟩, p := 354209, hp := Block30208.hp354209, r := 321546, t := 301062, hrt := by decide, hc1 := Block30208.hc1354209, hpExp := Block30208.hpExp354209, ht := by decide },
  { original := ⟨30267, by norm_num⟩, p := 354247, hp := Block30208.hp354247, r := 331714, t := 239739, hrt := by decide, hc1 := Block30208.hc1354247, hpExp := Block30208.hpExp354247, ht := by decide },
  { original := ⟨30268, by norm_num⟩, p := 354251, hp := Block30208.hp354251, r := 255785, t := 258858, hrt := by decide, hc1 := Block30208.hc1354251, hpExp := Block30208.hpExp354251, ht := by decide },
  { original := ⟨30269, by norm_num⟩, p := 354253, hp := Block30208.hp354253, r := 100812, t := 282841, hrt := by decide, hc1 := Block30208.hc1354253, hpExp := Block30208.hpExp354253, ht := by decide },
  { original := ⟨30270, by norm_num⟩, p := 354253, hp := Block30208.hp354253, r := 247131, t := 64775, hrt := by decide, hc1 := Block30208.hc1354253, hpExp := Block30208.hpExp354253, ht := by decide },
  { original := ⟨30271, by norm_num⟩, p := 354253, hp := Block30208.hp354253, r := 275851, t := 6637, hrt := by decide, hc1 := Block30208.hc1354253, hpExp := Block30208.hpExp354253, ht := by decide },
  { original := ⟨30272, by norm_num⟩, p := 354257, hp := Block30208.hp354257, r := 313314, t := 239743, hrt := by decide, hc1 := Block30208.hc1354257, hpExp := Block30208.hpExp354257, ht := by decide },
  { original := ⟨30273, by norm_num⟩, p := 354271, hp := Block30208.hp354271, r := 214066, t := 36214, hrt := by decide, hc1 := Block30208.hc1354271, hpExp := Block30208.hpExp354271, ht := by decide },
  { original := ⟨30274, by norm_num⟩, p := 354301, hp := Block30208.hp354301, r := 94288, t := 282431, hrt := by decide, hc1 := Block30208.hc1354301, hpExp := Block30208.hpExp354301, ht := by decide },
  { original := ⟨30275, by norm_num⟩, p := 354307, hp := Block30208.hp354307, r := 158091, t := 267999, hrt := by decide, hc1 := Block30208.hc1354307, hpExp := Block30208.hpExp354307, ht := by decide },
  { original := ⟨30276, by norm_num⟩, p := 354317, hp := Block30208.hp354317, r := 110718, t := 180026, hrt := by decide, hc1 := Block30208.hc1354317, hpExp := Block30208.hpExp354317, ht := by decide },
  { original := ⟨30277, by norm_num⟩, p := 354323, hp := Block30208.hp354323, r := 339962, t := 344247, hrt := by decide, hc1 := Block30208.hc1354323, hpExp := Block30208.hpExp354323, ht := by decide },
  { original := ⟨30278, by norm_num⟩, p := 354329, hp := Block30208.hp354329, r := 7623, t := 138647, hrt := by decide, hc1 := Block30208.hc1354329, hpExp := Block30208.hpExp354329, ht := by decide },
  { original := ⟨30279, by norm_num⟩, p := 354353, hp := Block30208.hp354353, r := 144132, t := 227007, hrt := by decide, hc1 := Block30208.hc1354353, hpExp := Block30208.hpExp354353, ht := by decide },
  { original := ⟨30280, by norm_num⟩, p := 354373, hp := Block30208.hp354373, r := 133060, t := 262395, hrt := by decide, hc1 := Block30208.hc1354373, hpExp := Block30208.hpExp354373, ht := by decide },
  { original := ⟨30281, by norm_num⟩, p := 354377, hp := Block30208.hp354377, r := 136569, t := 248603, hrt := by decide, hc1 := Block30208.hc1354377, hpExp := Block30208.hpExp354377, ht := by decide },
  { original := ⟨30282, by norm_num⟩, p := 354377, hp := Block30208.hp354377, r := 160257, t := 132125, hrt := by decide, hc1 := Block30208.hc1354377, hpExp := Block30208.hpExp354377, ht := by decide },
  { original := ⟨30283, by norm_num⟩, p := 354377, hp := Block30208.hp354377, r := 279013, t := 328026, hrt := by decide, hc1 := Block30208.hc1354377, hpExp := Block30208.hpExp354377, ht := by decide },
  { original := ⟨30284, by norm_num⟩, p := 354383, hp := Block30208.hp354383, r := 145968, t := 145313, hrt := by decide, hc1 := Block30208.hc1354383, hpExp := Block30208.hpExp354383, ht := by decide },
  { original := ⟨30285, by norm_num⟩, p := 354391, hp := Block30208.hp354391, r := 61194, t := 338184, hrt := by decide, hc1 := Block30208.hc1354391, hpExp := Block30208.hpExp354391, ht := by decide },
  { original := ⟨30286, by norm_num⟩, p := 354401, hp := Block30208.hp354401, r := 152258, t := 352372, hrt := by decide, hc1 := Block30208.hc1354401, hpExp := Block30208.hpExp354401, ht := by decide },
  { original := ⟨30287, by norm_num⟩, p := 354401, hp := Block30208.hp354401, r := 205538, t := 190818, hrt := by decide, hc1 := Block30208.hc1354401, hpExp := Block30208.hpExp354401, ht := by decide },
  { original := ⟨30288, by norm_num⟩, p := 354401, hp := Block30208.hp354401, r := 241101, t := 165612, hrt := by decide, hc1 := Block30208.hc1354401, hpExp := Block30208.hpExp354401, ht := by decide },
  { original := ⟨30289, by norm_num⟩, p := 354421, hp := Block30208.hp354421, r := 195373, t := 127895, hrt := by decide, hc1 := Block30208.hc1354421, hpExp := Block30208.hpExp354421, ht := by decide },
  { original := ⟨30290, by norm_num⟩, p := 354439, hp := Block30208.hp354439, r := 322909, t := 101800, hrt := by decide, hc1 := Block30208.hc1354439, hpExp := Block30208.hpExp354439, ht := by decide },
  { original := ⟨30291, by norm_num⟩, p := 354463, hp := Block30208.hp354463, r := 310277, t := 316907, hrt := by decide, hc1 := Block30208.hc1354463, hpExp := Block30208.hpExp354463, ht := by decide },
  { original := ⟨30292, by norm_num⟩, p := 354469, hp := Block30208.hp354469, r := 149501, t := 270746, hrt := by decide, hc1 := Block30208.hc1354469, hpExp := Block30208.hpExp354469, ht := by decide },
  { original := ⟨30293, by norm_num⟩, p := 354479, hp := Block30208.hp354479, r := 2271, t := 259300, hrt := by decide, hc1 := Block30208.hc1354479, hpExp := Block30208.hpExp354479, ht := by decide },
  { original := ⟨30294, by norm_num⟩, p := 354479, hp := Block30208.hp354479, r := 73824, t := 92779, hrt := by decide, hc1 := Block30208.hc1354479, hpExp := Block30208.hpExp354479, ht := by decide },
  { original := ⟨30295, by norm_num⟩, p := 354479, hp := Block30208.hp354479, r := 187033, t := 2400, hrt := by decide, hc1 := Block30208.hc1354479, hpExp := Block30208.hpExp354479, ht := by decide },
  { original := ⟨30296, by norm_num⟩, p := 354539, hp := Block30208.hp354539, r := 1592, t := 183621, hrt := by decide, hc1 := Block30208.hc1354539, hpExp := Block30208.hpExp354539, ht := by decide },
  { original := ⟨30297, by norm_num⟩, p := 354539, hp := Block30208.hp354539, r := 10914, t := 346008, hrt := by decide, hc1 := Block30208.hc1354539, hpExp := Block30208.hpExp354539, ht := by decide },
  { original := ⟨30298, by norm_num⟩, p := 354539, hp := Block30208.hp354539, r := 155395, t := 179449, hrt := by decide, hc1 := Block30208.hc1354539, hpExp := Block30208.hpExp354539, ht := by decide },
  { original := ⟨30299, by norm_num⟩, p := 354551, hp := Block30208.hp354551, r := 294084, t := 70199, hrt := by decide, hc1 := Block30208.hc1354551, hpExp := Block30208.hpExp354551, ht := by decide },
  { original := ⟨30300, by norm_num⟩, p := 354587, hp := Block30208.hp354587, r := 53685, t := 127774, hrt := by decide, hc1 := Block30208.hc1354587, hpExp := Block30208.hpExp354587, ht := by decide },
  { original := ⟨30301, by norm_num⟩, p := 354587, hp := Block30208.hp354587, r := 194693, t := 26240, hrt := by decide, hc1 := Block30208.hc1354587, hpExp := Block30208.hpExp354587, ht := by decide },
  { original := ⟨30302, by norm_num⟩, p := 354587, hp := Block30208.hp354587, r := 354547, t := 200573, hrt := by decide, hc1 := Block30208.hc1354587, hpExp := Block30208.hpExp354587, ht := by decide },
  { original := ⟨30303, by norm_num⟩, p := 354647, hp := Block30208.hp354647, r := 62051, t := 288567, hrt := by decide, hc1 := Block30208.hc1354647, hpExp := Block30208.hpExp354647, ht := by decide },
  { original := ⟨30304, by norm_num⟩, p := 354677, hp := Block30208.hp354677, r := 289609, t := 126848, hrt := by decide, hc1 := Block30208.hc1354677, hpExp := Block30208.hpExp354677, ht := by decide },
  { original := ⟨30305, by norm_num⟩, p := 354703, hp := Block30208.hp354703, r := 173847, t := 202665, hrt := by decide, hc1 := Block30208.hc1354703, hpExp := Block30208.hpExp354703, ht := by decide },
  { original := ⟨30306, by norm_num⟩, p := 354727, hp := Block30208.hp354727, r := 107828, t := 72619, hrt := by decide, hc1 := Block30208.hc1354727, hpExp := Block30208.hpExp354727, ht := by decide },
  { original := ⟨30307, by norm_num⟩, p := 354727, hp := Block30208.hp354727, r := 264419, t := 302427, hrt := by decide, hc1 := Block30208.hc1354727, hpExp := Block30208.hpExp354727, ht := by decide },
  { original := ⟨30308, by norm_num⟩, p := 354727, hp := Block30208.hp354727, r := 345279, t := 334408, hrt := by decide, hc1 := Block30208.hc1354727, hpExp := Block30208.hpExp354727, ht := by decide },
  { original := ⟨30309, by norm_num⟩, p := 354743, hp := Block30208.hp354743, r := 135195, t := 308153, hrt := by decide, hc1 := Block30208.hc1354743, hpExp := Block30208.hpExp354743, ht := by decide },
  { original := ⟨30310, by norm_num⟩, p := 354751, hp := Block30208.hp354751, r := 340691, t := 315827, hrt := by decide, hc1 := Block30208.hc1354751, hpExp := Block30208.hpExp354751, ht := by decide },
  { original := ⟨30311, by norm_num⟩, p := 354763, hp := Block30208.hp354763, r := 96041, t := 51219, hrt := by decide, hc1 := Block30208.hc1354763, hpExp := Block30208.hpExp354763, ht := by decide },
  { original := ⟨30312, by norm_num⟩, p := 354763, hp := Block30208.hp354763, r := 97263, t := 233423, hrt := by decide, hc1 := Block30208.hc1354763, hpExp := Block30208.hpExp354763, ht := by decide },
  { original := ⟨30313, by norm_num⟩, p := 354763, hp := Block30208.hp354763, r := 170312, t := 70121, hrt := by decide, hc1 := Block30208.hc1354763, hpExp := Block30208.hpExp354763, ht := by decide },
  { original := ⟨30314, by norm_num⟩, p := 354791, hp := Block30208.hp354791, r := 8538, t := 351483, hrt := by decide, hc1 := Block30208.hc1354791, hpExp := Block30208.hpExp354791, ht := by decide },
  { original := ⟨30315, by norm_num⟩, p := 354791, hp := Block30208.hp354791, r := 191077, t := 300572, hrt := by decide, hc1 := Block30208.hc1354791, hpExp := Block30208.hpExp354791, ht := by decide },
  { original := ⟨30316, by norm_num⟩, p := 354791, hp := Block30208.hp354791, r := 283895, t := 57527, hrt := by decide, hc1 := Block30208.hc1354791, hpExp := Block30208.hpExp354791, ht := by decide },
  { original := ⟨30317, by norm_num⟩, p := 354799, hp := Block30208.hp354799, r := 176937, t := 61871, hrt := by decide, hc1 := Block30208.hc1354799, hpExp := Block30208.hpExp354799, ht := by decide },
  { original := ⟨30318, by norm_num⟩, p := 354829, hp := Block30208.hp354829, r := 244893, t := 273541, hrt := by decide, hc1 := Block30208.hc1354829, hpExp := Block30208.hpExp354829, ht := by decide },
  { original := ⟨30319, by norm_num⟩, p := 354839, hp := Block30208.hp354839, r := 336928, t := 178402, hrt := by decide, hc1 := Block30208.hc1354839, hpExp := Block30208.hpExp354839, ht := by decide },
  { original := ⟨30320, by norm_num⟩, p := 354883, hp := Block30208.hp354883, r := 19250, t := 40321, hrt := by decide, hc1 := Block30208.hc1354883, hpExp := Block30208.hpExp354883, ht := by decide },
  { original := ⟨30321, by norm_num⟩, p := 354883, hp := Block30208.hp354883, r := 134126, t := 46008, hrt := by decide, hc1 := Block30208.hc1354883, hpExp := Block30208.hpExp354883, ht := by decide },
  { original := ⟨30322, by norm_num⟩, p := 354883, hp := Block30208.hp354883, r := 160608, t := 268554, hrt := by decide, hc1 := Block30208.hc1354883, hpExp := Block30208.hpExp354883, ht := by decide },
  { original := ⟨30323, by norm_num⟩, p := 354911, hp := Block30208.hp354911, r := 123236, t := 278485, hrt := by decide, hc1 := Block30208.hc1354911, hpExp := Block30208.hpExp354911, ht := by decide },
  { original := ⟨30324, by norm_num⟩, p := 354961, hp := Block30208.hp354961, r := 31976, t := 8252, hrt := by decide, hc1 := Block30208.hc1354961, hpExp := Block30208.hpExp354961, ht := by decide },
  { original := ⟨30325, by norm_num⟩, p := 354973, hp := Block30208.hp354973, r := 298928, t := 284016, hrt := by decide, hc1 := Block30208.hc1354973, hpExp := Block30208.hpExp354973, ht := by decide },
  { original := ⟨30326, by norm_num⟩, p := 354979, hp := Block30208.hp354979, r := 124989, t := 229321, hrt := by decide, hc1 := Block30208.hc1354979, hpExp := Block30208.hpExp354979, ht := by decide },
  { original := ⟨30327, by norm_num⟩, p := 354983, hp := Block30208.hp354983, r := 128486, t := 155200, hrt := by decide, hc1 := Block30208.hc1354983, hpExp := Block30208.hpExp354983, ht := by decide },
  { original := ⟨30328, by norm_num⟩, p := 354983, hp := Block30208.hp354983, r := 282482, t := 72122, hrt := by decide, hc1 := Block30208.hc1354983, hpExp := Block30208.hpExp354983, ht := by decide },
  { original := ⟨30329, by norm_num⟩, p := 354983, hp := Block30208.hp354983, r := 346774, t := 127661, hrt := by decide, hc1 := Block30208.hc1354983, hpExp := Block30208.hpExp354983, ht := by decide },
  { original := ⟨30330, by norm_num⟩, p := 354997, hp := Block30208.hp354997, r := 30914, t := 285798, hrt := by decide, hc1 := Block30208.hc1354997, hpExp := Block30208.hpExp354997, ht := by decide },
  { original := ⟨30331, by norm_num⟩, p := 355007, hp := Block30208.hp355007, r := 45235, t := 184428, hrt := by decide, hc1 := Block30208.hc1355007, hpExp := Block30208.hpExp355007, ht := by decide },
  { original := ⟨30332, by norm_num⟩, p := 355007, hp := Block30208.hp355007, r := 86793, t := 11232, hrt := by decide, hc1 := Block30208.hc1355007, hpExp := Block30208.hpExp355007, ht := by decide },
  { original := ⟨30333, by norm_num⟩, p := 355007, hp := Block30208.hp355007, r := 330432, t := 159347, hrt := by decide, hc1 := Block30208.hc1355007, hpExp := Block30208.hpExp355007, ht := by decide },
  { original := ⟨30334, by norm_num⟩, p := 355009, hp := Block30208.hp355009, r := 27341, t := 128978, hrt := by decide, hc1 := Block30208.hc1355009, hpExp := Block30208.hpExp355009, ht := by decide },
  { original := ⟨30335, by norm_num⟩, p := 355009, hp := Block30208.hp355009, r := 128225, t := 184583, hrt := by decide, hc1 := Block30208.hc1355009, hpExp := Block30208.hpExp355009, ht := by decide },
  { original := ⟨30336, by norm_num⟩, p := 355009, hp := Block30208.hp355009, r := 315098, t := 41448, hrt := by decide, hc1 := Block30208.hc1355009, hpExp := Block30208.hpExp355009, ht := by decide },
  { original := ⟨30337, by norm_num⟩, p := 355037, hp := Block30208.hp355037, r := 340121, t := 327903, hrt := by decide, hc1 := Block30208.hc1355037, hpExp := Block30208.hpExp355037, ht := by decide },
  { original := ⟨30338, by norm_num⟩, p := 355039, hp := Block30208.hp355039, r := 46384, t := 78711, hrt := by decide, hc1 := Block30208.hc1355039, hpExp := Block30208.hpExp355039, ht := by decide },
  { original := ⟨30339, by norm_num⟩, p := 355057, hp := Block30208.hp355057, r := 149343, t := 139923, hrt := by decide, hc1 := Block30208.hc1355057, hpExp := Block30208.hpExp355057, ht := by decide },
  { original := ⟨30340, by norm_num⟩, p := 355087, hp := Block30208.hp355087, r := 331762, t := 67169, hrt := by decide, hc1 := Block30208.hc1355087, hpExp := Block30208.hpExp355087, ht := by decide },
  { original := ⟨30341, by norm_num⟩, p := 355093, hp := Block30208.hp355093, r := 82112, t := 128760, hrt := by decide, hc1 := Block30208.hc1355093, hpExp := Block30208.hpExp355093, ht := by decide },
  { original := ⟨30342, by norm_num⟩, p := 355109, hp := Block30208.hp355109, r := 165783, t := 32847, hrt := by decide, hc1 := Block30208.hc1355109, hpExp := Block30208.hpExp355109, ht := by decide },
  { original := ⟨30343, by norm_num⟩, p := 355109, hp := Block30208.hp355109, r := 254514, t := 234406, hrt := by decide, hc1 := Block30208.hc1355109, hpExp := Block30208.hpExp355109, ht := by decide },
  { original := ⟨30344, by norm_num⟩, p := 355109, hp := Block30208.hp355109, r := 321855, t := 87856, hrt := by decide, hc1 := Block30208.hc1355109, hpExp := Block30208.hpExp355109, ht := by decide },
  { original := ⟨30345, by norm_num⟩, p := 355127, hp := Block30208.hp355127, r := 26669, t := 89746, hrt := by decide, hc1 := Block30208.hc1355127, hpExp := Block30208.hpExp355127, ht := by decide },
  { original := ⟨30346, by norm_num⟩, p := 355171, hp := Block30208.hp355171, r := 41831, t := 239188, hrt := by decide, hc1 := Block30208.hc1355171, hpExp := Block30208.hpExp355171, ht := by decide },
  { original := ⟨30347, by norm_num⟩, p := 355171, hp := Block30208.hp355171, r := 253111, t := 28601, hrt := by decide, hc1 := Block30208.hc1355171, hpExp := Block30208.hpExp355171, ht := by decide },
  { original := ⟨30348, by norm_num⟩, p := 355171, hp := Block30208.hp355171, r := 321694, t := 87382, hrt := by decide, hc1 := Block30208.hc1355171, hpExp := Block30208.hpExp355171, ht := by decide },
  { original := ⟨30349, by norm_num⟩, p := 355193, hp := Block30208.hp355193, r := 217740, t := 165379, hrt := by decide, hc1 := Block30208.hc1355193, hpExp := Block30208.hpExp355193, ht := by decide },
  { original := ⟨30350, by norm_num⟩, p := 355211, hp := Block30208.hp355211, r := 136384, t := 16682, hrt := by decide, hc1 := Block30208.hc1355211, hpExp := Block30208.hpExp355211, ht := by decide },
  { original := ⟨30351, by norm_num⟩, p := 355211, hp := Block30208.hp355211, r := 142258, t := 106802, hrt := by decide, hc1 := Block30208.hc1355211, hpExp := Block30208.hpExp355211, ht := by decide },
  { original := ⟨30352, by norm_num⟩, p := 355211, hp := Block30208.hp355211, r := 160215, t := 231727, hrt := by decide, hc1 := Block30208.hc1355211, hpExp := Block30208.hpExp355211, ht := by decide },
  { original := ⟨30353, by norm_num⟩, p := 355261, hp := Block30208.hp355261, r := 173105, t := 91095, hrt := by decide, hc1 := Block30208.hc1355261, hpExp := Block30208.hpExp355261, ht := by decide },
  { original := ⟨30354, by norm_num⟩, p := 355321, hp := Block30208.hp355321, r := 172439, t := 297935, hrt := by decide, hc1 := Block30208.hc1355321, hpExp := Block30208.hpExp355321, ht := by decide },
  { original := ⟨30355, by norm_num⟩, p := 355321, hp := Block30208.hp355321, r := 188607, t := 47906, hrt := by decide, hc1 := Block30208.hc1355321, hpExp := Block30208.hpExp355321, ht := by decide },
  { original := ⟨30356, by norm_num⟩, p := 355321, hp := Block30208.hp355321, r := 281988, t := 9480, hrt := by decide, hc1 := Block30208.hc1355321, hpExp := Block30208.hpExp355321, ht := by decide },
  { original := ⟨30357, by norm_num⟩, p := 355339, hp := Block30208.hp355339, r := 243211, t := 341, hrt := by decide, hc1 := Block30208.hc1355339, hpExp := Block30208.hpExp355339, ht := by decide },
  { original := ⟨30358, by norm_num⟩, p := 355363, hp := Block30208.hp355363, r := 163180, t := 10616, hrt := by decide, hc1 := Block30208.hc1355363, hpExp := Block30208.hpExp355363, ht := by decide },
  { original := ⟨30359, by norm_num⟩, p := 355379, hp := Block30208.hp355379, r := 253409, t := 201540, hrt := by decide, hc1 := Block30208.hc1355379, hpExp := Block30208.hpExp355379, ht := by decide },
  { original := ⟨30360, by norm_num⟩, p := 355441, hp := Block30208.hp355441, r := 148062, t := 102012, hrt := by decide, hc1 := Block30208.hc1355441, hpExp := Block30208.hpExp355441, ht := by decide },
  { original := ⟨30361, by norm_num⟩, p := 355457, hp := Block30208.hp355457, r := 183306, t := 14815, hrt := by decide, hc1 := Block30208.hc1355457, hpExp := Block30208.hpExp355457, ht := by decide },
  { original := ⟨30362, by norm_num⟩, p := 355463, hp := Block30208.hp355463, r := 199133, t := 71579, hrt := by decide, hc1 := Block30208.hc1355463, hpExp := Block30208.hpExp355463, ht := by decide },
  { original := ⟨30363, by norm_num⟩, p := 355483, hp := Block30208.hp355483, r := 331960, t := 236296, hrt := by decide, hc1 := Block30208.hc1355483, hpExp := Block30208.hpExp355483, ht := by decide },
  { original := ⟨30364, by norm_num⟩, p := 355499, hp := Block30208.hp355499, r := 153834, t := 228953, hrt := by decide, hc1 := Block30208.hc1355499, hpExp := Block30208.hpExp355499, ht := by decide },
  { original := ⟨30365, by norm_num⟩, p := 355501, hp := Block30208.hp355501, r := 212503, t := 7648, hrt := by decide, hc1 := Block30208.hc1355501, hpExp := Block30208.hpExp355501, ht := by decide },
  { original := ⟨30366, by norm_num⟩, p := 355507, hp := Block30208.hp355507, r := 221179, t := 298591, hrt := by decide, hc1 := Block30208.hc1355507, hpExp := Block30208.hpExp355507, ht := by decide },
  { original := ⟨30367, by norm_num⟩, p := 355513, hp := Block30208.hp355513, r := 243796, t := 226452, hrt := by decide, hc1 := Block30208.hc1355513, hpExp := Block30208.hpExp355513, ht := by decide },
  { original := ⟨30368, by norm_num⟩, p := 355519, hp := Block30208.hp355519, r := 317996, t := 214283, hrt := by decide, hc1 := Block30208.hc1355519, hpExp := Block30208.hpExp355519, ht := by decide },
  { original := ⟨30369, by norm_num⟩, p := 355529, hp := Block30208.hp355529, r := 94632, t := 246977, hrt := by decide, hc1 := Block30208.hc1355529, hpExp := Block30208.hpExp355529, ht := by decide },
  { original := ⟨30370, by norm_num⟩, p := 355541, hp := Block30208.hp355541, r := 80061, t := 97421, hrt := by decide, hc1 := Block30208.hc1355541, hpExp := Block30208.hpExp355541, ht := by decide },
  { original := ⟨30371, by norm_num⟩, p := 355541, hp := Block30208.hp355541, r := 86124, t := 277872, hrt := by decide, hc1 := Block30208.hc1355541, hpExp := Block30208.hpExp355541, ht := by decide },
  { original := ⟨30372, by norm_num⟩, p := 355541, hp := Block30208.hp355541, r := 276217, t := 335789, hrt := by decide, hc1 := Block30208.hc1355541, hpExp := Block30208.hpExp355541, ht := by decide },
  { original := ⟨30373, by norm_num⟩, p := 355549, hp := Block30208.hp355549, r := 281436, t := 172104, hrt := by decide, hc1 := Block30208.hc1355549, hpExp := Block30208.hpExp355549, ht := by decide },
  { original := ⟨30374, by norm_num⟩, p := 355559, hp := Block30208.hp355559, r := 176600, t := 35499, hrt := by decide, hc1 := Block30208.hc1355559, hpExp := Block30208.hpExp355559, ht := by decide },
  { original := ⟨30375, by norm_num⟩, p := 355571, hp := Block30208.hp355571, r := 229917, t := 174316, hrt := by decide, hc1 := Block30208.hc1355571, hpExp := Block30208.hpExp355571, ht := by decide },
  { original := ⟨30376, by norm_num⟩, p := 355591, hp := Block30208.hp355591, r := 263573, t := 343532, hrt := by decide, hc1 := Block30208.hc1355591, hpExp := Block30208.hpExp355591, ht := by decide },
  { original := ⟨30377, by norm_num⟩, p := 355591, hp := Block30208.hp355591, r := 289698, t := 136412, hrt := by decide, hc1 := Block30208.hc1355591, hpExp := Block30208.hpExp355591, ht := by decide },
  { original := ⟨30378, by norm_num⟩, p := 355591, hp := Block30208.hp355591, r := 328607, t := 231238, hrt := by decide, hc1 := Block30208.hc1355591, hpExp := Block30208.hpExp355591, ht := by decide },
  { original := ⟨30379, by norm_num⟩, p := 355609, hp := Block30208.hp355609, r := 35542, t := 31239, hrt := by decide, hc1 := Block30208.hc1355609, hpExp := Block30208.hpExp355609, ht := by decide },
  { original := ⟨30380, by norm_num⟩, p := 355633, hp := Block30208.hp355633, r := 289624, t := 125339, hrt := by decide, hc1 := Block30208.hc1355633, hpExp := Block30208.hpExp355633, ht := by decide },
  { original := ⟨30381, by norm_num⟩, p := 355643, hp := Block30208.hp355643, r := 134213, t := 237775, hrt := by decide, hc1 := Block30208.hc1355643, hpExp := Block30208.hpExp355643, ht := by decide },
  { original := ⟨30382, by norm_num⟩, p := 355651, hp := Block30208.hp355651, r := 92677, t := 140327, hrt := by decide, hc1 := Block30208.hc1355651, hpExp := Block30208.hpExp355651, ht := by decide },
  { original := ⟨30383, by norm_num⟩, p := 355679, hp := Block30208.hp355679, r := 299646, t := 42597, hrt := by decide, hc1 := Block30208.hc1355679, hpExp := Block30208.hpExp355679, ht := by decide },
  { original := ⟨30384, by norm_num⟩, p := 355697, hp := Block30208.hp355697, r := 92264, t := 19511, hrt := by decide, hc1 := Block30208.hc1355697, hpExp := Block30208.hpExp355697, ht := by decide },
  { original := ⟨30385, by norm_num⟩, p := 355721, hp := Block30208.hp355721, r := 155881, t := 231144, hrt := by decide, hc1 := Block30208.hc1355721, hpExp := Block30208.hpExp355721, ht := by decide },
  { original := ⟨30386, by norm_num⟩, p := 355721, hp := Block30208.hp355721, r := 323502, t := 135081, hrt := by decide, hc1 := Block30208.hc1355721, hpExp := Block30208.hpExp355721, ht := by decide },
  { original := ⟨30387, by norm_num⟩, p := 355721, hp := Block30208.hp355721, r := 334888, t := 345217, hrt := by decide, hc1 := Block30208.hc1355721, hpExp := Block30208.hpExp355721, ht := by decide },
  { original := ⟨30388, by norm_num⟩, p := 355723, hp := Block30208.hp355723, r := 330000, t := 310731, hrt := by decide, hc1 := Block30208.hc1355723, hpExp := Block30208.hpExp355723, ht := by decide },
  { original := ⟨30389, by norm_num⟩, p := 355763, hp := Block30208.hp355763, r := 172144, t := 340232, hrt := by decide, hc1 := Block30208.hc1355763, hpExp := Block30208.hpExp355763, ht := by decide },
  { original := ⟨30390, by norm_num⟩, p := 355777, hp := Block30208.hp355777, r := 143684, t := 338283, hrt := by decide, hc1 := Block30208.hc1355777, hpExp := Block30208.hpExp355777, ht := by decide },
  { original := ⟨30391, by norm_num⟩, p := 355777, hp := Block30208.hp355777, r := 195506, t := 119934, hrt := by decide, hc1 := Block30208.hc1355777, hpExp := Block30208.hpExp355777, ht := by decide },
  { original := ⟨30392, by norm_num⟩, p := 355777, hp := Block30208.hp355777, r := 240907, t := 253337, hrt := by decide, hc1 := Block30208.hc1355777, hpExp := Block30208.hpExp355777, ht := by decide },
  { original := ⟨30393, by norm_num⟩, p := 355783, hp := Block30208.hp355783, r := 276077, t := 298850, hrt := by decide, hc1 := Block30208.hc1355783, hpExp := Block30208.hpExp355783, ht := by decide },
  { original := ⟨30394, by norm_num⟩, p := 355799, hp := Block30208.hp355799, r := 222195, t := 317220, hrt := by decide, hc1 := Block30208.hc1355799, hpExp := Block30208.hpExp355799, ht := by decide },
  { original := ⟨30395, by norm_num⟩, p := 355811, hp := Block30208.hp355811, r := 299004, t := 118841, hrt := by decide, hc1 := Block30208.hc1355811, hpExp := Block30208.hpExp355811, ht := by decide },
  { original := ⟨30396, by norm_num⟩, p := 355819, hp := Block30208.hp355819, r := 19048, t := 217809, hrt := by decide, hc1 := Block30208.hc1355819, hpExp := Block30208.hpExp355819, ht := by decide },
  { original := ⟨30397, by norm_num⟩, p := 355841, hp := Block30208.hp355841, r := 41884, t := 115069, hrt := by decide, hc1 := Block30208.hc1355841, hpExp := Block30208.hpExp355841, ht := by decide },
  { original := ⟨30398, by norm_num⟩, p := 355847, hp := Block30208.hp355847, r := 142438, t := 322840, hrt := by decide, hc1 := Block30208.hc1355847, hpExp := Block30208.hpExp355847, ht := by decide },
  { original := ⟨30399, by norm_num⟩, p := 355853, hp := Block30208.hp355853, r := 150843, t := 88503, hrt := by decide, hc1 := Block30208.hc1355853, hpExp := Block30208.hpExp355853, ht := by decide },
  { original := ⟨30400, by norm_num⟩, p := 355853, hp := Block30208.hp355853, r := 175879, t := 272264, hrt := by decide, hc1 := Block30208.hc1355853, hpExp := Block30208.hpExp355853, ht := by decide },
  { original := ⟨30401, by norm_num⟩, p := 355853, hp := Block30208.hp355853, r := 286070, t := 350939, hrt := by decide, hc1 := Block30208.hc1355853, hpExp := Block30208.hpExp355853, ht := by decide },
  { original := ⟨30402, by norm_num⟩, p := 355891, hp := Block30208.hp355891, r := 308343, t := 99233, hrt := by decide, hc1 := Block30208.hc1355891, hpExp := Block30208.hpExp355891, ht := by decide },
  { original := ⟨30403, by norm_num⟩, p := 355909, hp := Block30208.hp355909, r := 250023, t := 22682, hrt := by decide, hc1 := Block30208.hc1355909, hpExp := Block30208.hpExp355909, ht := by decide },
  { original := ⟨30404, by norm_num⟩, p := 355913, hp := Block30208.hp355913, r := 45185, t := 63649, hrt := by decide, hc1 := Block30208.hc1355913, hpExp := Block30208.hpExp355913, ht := by decide },
  { original := ⟨30405, by norm_num⟩, p := 355913, hp := Block30208.hp355913, r := 106956, t := 135005, hrt := by decide, hc1 := Block30208.hc1355913, hpExp := Block30208.hpExp355913, ht := by decide },
  { original := ⟨30406, by norm_num⟩, p := 355913, hp := Block30208.hp355913, r := 295638, t := 157259, hrt := by decide, hc1 := Block30208.hc1355913, hpExp := Block30208.hpExp355913, ht := by decide },
  { original := ⟨30407, by norm_num⟩, p := 355967, hp := Block30208.hp355967, r := 289743, t := 83460, hrt := by decide, hc1 := Block30208.hc1355967, hpExp := Block30208.hpExp355967, ht := by decide },
  { original := ⟨30408, by norm_num⟩, p := 355969, hp := Block30208.hp355969, r := 84192, t := 217664, hrt := by decide, hc1 := Block30208.hc1355969, hpExp := Block30208.hpExp355969, ht := by decide },
  { original := ⟨30409, by norm_num⟩, p := 356077, hp := Block30208.hp356077, r := 182916, t := 303355, hrt := by decide, hc1 := Block30208.hc1356077, hpExp := Block30208.hpExp356077, ht := by decide },
  { original := ⟨30410, by norm_num⟩, p := 356093, hp := Block30208.hp356093, r := 1946, t := 24726, hrt := by decide, hc1 := Block30208.hc1356093, hpExp := Block30208.hpExp356093, ht := by decide },
  { original := ⟨30411, by norm_num⟩, p := 356093, hp := Block30208.hp356093, r := 12167, t := 72960, hrt := by decide, hc1 := Block30208.hc1356093, hpExp := Block30208.hpExp356093, ht := by decide },
  { original := ⟨30412, by norm_num⟩, p := 356093, hp := Block30208.hp356093, r := 242312, t := 258407, hrt := by decide, hc1 := Block30208.hc1356093, hpExp := Block30208.hpExp356093, ht := by decide },
  { original := ⟨30413, by norm_num⟩, p := 356101, hp := Block30208.hp356101, r := 320065, t := 223374, hrt := by decide, hc1 := Block30208.hc1356101, hpExp := Block30208.hpExp356101, ht := by decide },
  { original := ⟨30414, by norm_num⟩, p := 356113, hp := Block30208.hp356113, r := 238199, t := 95583, hrt := by decide, hc1 := Block30208.hc1356113, hpExp := Block30208.hpExp356113, ht := by decide },
  { original := ⟨30415, by norm_num⟩, p := 356123, hp := Block30208.hp356123, r := 324432, t := 83831, hrt := by decide, hc1 := Block30208.hc1356123, hpExp := Block30208.hpExp356123, ht := by decide },
  { original := ⟨30416, by norm_num⟩, p := 356129, hp := Block30208.hp356129, r := 17989, t := 264379, hrt := by decide, hc1 := Block30208.hc1356129, hpExp := Block30208.hpExp356129, ht := by decide },
  { original := ⟨30417, by norm_num⟩, p := 356129, hp := Block30208.hp356129, r := 62090, t := 157123, hrt := by decide, hc1 := Block30208.hc1356129, hpExp := Block30208.hpExp356129, ht := by decide },
  { original := ⟨30418, by norm_num⟩, p := 356129, hp := Block30208.hp356129, r := 124940, t := 290756, hrt := by decide, hc1 := Block30208.hc1356129, hpExp := Block30208.hpExp356129, ht := by decide },
  { original := ⟨30419, by norm_num⟩, p := 356137, hp := Block30208.hp356137, r := 52666, t := 321569, hrt := by decide, hc1 := Block30208.hc1356137, hpExp := Block30208.hpExp356137, ht := by decide },
  { original := ⟨30420, by norm_num⟩, p := 356137, hp := Block30208.hp356137, r := 130623, t := 333338, hrt := by decide, hc1 := Block30208.hc1356137, hpExp := Block30208.hpExp356137, ht := by decide },
  { original := ⟨30421, by norm_num⟩, p := 356137, hp := Block30208.hp356137, r := 165605, t := 57367, hrt := by decide, hc1 := Block30208.hc1356137, hpExp := Block30208.hpExp356137, ht := by decide },
  { original := ⟨30422, by norm_num⟩, p := 356141, hp := Block30208.hp356141, r := 308478, t := 242187, hrt := by decide, hc1 := Block30208.hc1356141, hpExp := Block30208.hpExp356141, ht := by decide },
  { original := ⟨30423, by norm_num⟩, p := 356143, hp := Block30208.hp356143, r := 123059, t := 226076, hrt := by decide, hc1 := Block30208.hc1356143, hpExp := Block30208.hpExp356143, ht := by decide },
  { original := ⟨30424, by norm_num⟩, p := 356143, hp := Block30208.hp356143, r := 156273, t := 212391, hrt := by decide, hc1 := Block30208.hc1356143, hpExp := Block30208.hpExp356143, ht := by decide },
  { original := ⟨30425, by norm_num⟩, p := 356143, hp := Block30208.hp356143, r := 263889, t := 273819, hrt := by decide, hc1 := Block30208.hc1356143, hpExp := Block30208.hpExp356143, ht := by decide },
  { original := ⟨30426, by norm_num⟩, p := 356171, hp := Block30208.hp356171, r := 213682, t := 26429, hrt := by decide, hc1 := Block30208.hc1356171, hpExp := Block30208.hpExp356171, ht := by decide },
  { original := ⟨30427, by norm_num⟩, p := 356197, hp := Block30208.hp356197, r := 66667, t := 317868, hrt := by decide, hc1 := Block30208.hc1356197, hpExp := Block30208.hpExp356197, ht := by decide },
  { original := ⟨30428, by norm_num⟩, p := 356197, hp := Block30208.hp356197, r := 123109, t := 247871, hrt := by decide, hc1 := Block30208.hc1356197, hpExp := Block30208.hpExp356197, ht := by decide },
  { original := ⟨30429, by norm_num⟩, p := 356197, hp := Block30208.hp356197, r := 348797, t := 146655, hrt := by decide, hc1 := Block30208.hc1356197, hpExp := Block30208.hpExp356197, ht := by decide },
  { original := ⟨30430, by norm_num⟩, p := 356219, hp := Block30208.hp356219, r := 164495, t := 279643, hrt := by decide, hc1 := Block30208.hc1356219, hpExp := Block30208.hpExp356219, ht := by decide },
  { original := ⟨30431, by norm_num⟩, p := 356261, hp := Block30208.hp356261, r := 288172, t := 326254, hrt := by decide, hc1 := Block30208.hc1356261, hpExp := Block30208.hpExp356261, ht := by decide },
  { original := ⟨30432, by norm_num⟩, p := 356287, hp := Block30208.hp356287, r := 136050, t := 121752, hrt := by decide, hc1 := Block30208.hc1356287, hpExp := Block30208.hpExp356287, ht := by decide },
  { original := ⟨30433, by norm_num⟩, p := 356311, hp := Block30208.hp356311, r := 132352, t := 19562, hrt := by decide, hc1 := Block30208.hc1356311, hpExp := Block30208.hpExp356311, ht := by decide },
  { original := ⟨30434, by norm_num⟩, p := 356327, hp := Block30208.hp356327, r := 56325, t := 295610, hrt := by decide, hc1 := Block30208.hc1356327, hpExp := Block30208.hpExp356327, ht := by decide },
  { original := ⟨30435, by norm_num⟩, p := 356327, hp := Block30208.hp356327, r := 209038, t := 340792, hrt := by decide, hc1 := Block30208.hc1356327, hpExp := Block30208.hpExp356327, ht := by decide },
  { original := ⟨30436, by norm_num⟩, p := 356327, hp := Block30208.hp356327, r := 347861, t := 76252, hrt := by decide, hc1 := Block30208.hc1356327, hpExp := Block30208.hpExp356327, ht := by decide },
  { original := ⟨30437, by norm_num⟩, p := 356333, hp := Block30208.hp356333, r := 345037, t := 31206, hrt := by decide, hc1 := Block30208.hc1356333, hpExp := Block30208.hpExp356333, ht := by decide },
  { original := ⟨30438, by norm_num⟩, p := 356387, hp := Block30208.hp356387, r := 139776, t := 119695, hrt := by decide, hc1 := Block30208.hc1356387, hpExp := Block30208.hpExp356387, ht := by decide },
  { original := ⟨30439, by norm_num⟩, p := 356399, hp := Block30208.hp356399, r := 35633, t := 312846, hrt := by decide, hc1 := Block30208.hc1356399, hpExp := Block30208.hpExp356399, ht := by decide },
  { original := ⟨30440, by norm_num⟩, p := 356399, hp := Block30208.hp356399, r := 93284, t := 53633, hrt := by decide, hc1 := Block30208.hc1356399, hpExp := Block30208.hpExp356399, ht := by decide },
  { original := ⟨30441, by norm_num⟩, p := 356399, hp := Block30208.hp356399, r := 350936, t := 346319, hrt := by decide, hc1 := Block30208.hc1356399, hpExp := Block30208.hpExp356399, ht := by decide },
  { original := ⟨30442, by norm_num⟩, p := 356441, hp := Block30208.hp356441, r := 27309, t := 224020, hrt := by decide, hc1 := Block30208.hc1356441, hpExp := Block30208.hpExp356441, ht := by decide },
  { original := ⟨30443, by norm_num⟩, p := 356449, hp := Block30208.hp356449, r := 35994, t := 304729, hrt := by decide, hc1 := Block30208.hc1356449, hpExp := Block30208.hpExp356449, ht := by decide },
  { original := ⟨30444, by norm_num⟩, p := 356453, hp := Block30208.hp356453, r := 41719, t := 158438, hrt := by decide, hc1 := Block30208.hc1356453, hpExp := Block30208.hpExp356453, ht := by decide },
  { original := ⟨30445, by norm_num⟩, p := 356453, hp := Block30208.hp356453, r := 137070, t := 47330, hrt := by decide, hc1 := Block30208.hc1356453, hpExp := Block30208.hpExp356453, ht := by decide },
  { original := ⟨30446, by norm_num⟩, p := 356453, hp := Block30208.hp356453, r := 328423, t := 150685, hrt := by decide, hc1 := Block30208.hc1356453, hpExp := Block30208.hpExp356453, ht := by decide },
  { original := ⟨30447, by norm_num⟩, p := 356467, hp := Block30208.hp356467, r := 227339, t := 21532, hrt := by decide, hc1 := Block30208.hc1356467, hpExp := Block30208.hpExp356467, ht := by decide },
  { original := ⟨30448, by norm_num⟩, p := 356501, hp := Block30208.hp356501, r := 324954, t := 7881, hrt := by decide, hc1 := Block30208.hc1356501, hpExp := Block30208.hpExp356501, ht := by decide },
  { original := ⟨30449, by norm_num⟩, p := 356509, hp := Block30208.hp356509, r := 200959, t := 41410, hrt := by decide, hc1 := Block30208.hc1356509, hpExp := Block30208.hpExp356509, ht := by decide },
  { original := ⟨30450, by norm_num⟩, p := 356533, hp := Block30208.hp356533, r := 49338, t := 215218, hrt := by decide, hc1 := Block30208.hc1356533, hpExp := Block30208.hpExp356533, ht := by decide },
  { original := ⟨30451, by norm_num⟩, p := 356549, hp := Block30208.hp356549, r := 89183, t := 238520, hrt := by decide, hc1 := Block30208.hc1356549, hpExp := Block30208.hpExp356549, ht := by decide },
  { original := ⟨30452, by norm_num⟩, p := 356563, hp := Block30208.hp356563, r := 24934, t := 290723, hrt := by decide, hc1 := Block30208.hc1356563, hpExp := Block30208.hpExp356563, ht := by decide },
  { original := ⟨30453, by norm_num⟩, p := 356579, hp := Block30208.hp356579, r := 316888, t := 193361, hrt := by decide, hc1 := Block30208.hc1356579, hpExp := Block30208.hpExp356579, ht := by decide },
  { original := ⟨30454, by norm_num⟩, p := 356621, hp := Block30208.hp356621, r := 336555, t := 188433, hrt := by decide, hc1 := Block30208.hc1356621, hpExp := Block30208.hpExp356621, ht := by decide },
  { original := ⟨30455, by norm_num⟩, p := 356663, hp := Block30208.hp356663, r := 142867, t := 326173, hrt := by decide, hc1 := Block30208.hc1356663, hpExp := Block30208.hpExp356663, ht := by decide },
  { original := ⟨30456, by norm_num⟩, p := 356693, hp := Block30208.hp356693, r := 226198, t := 187644, hrt := by decide, hc1 := Block30208.hc1356693, hpExp := Block30208.hpExp356693, ht := by decide },
  { original := ⟨30457, by norm_num⟩, p := 356803, hp := Block30208.hp356803, r := 328244, t := 60820, hrt := by decide, hc1 := Block30208.hc1356803, hpExp := Block30208.hpExp356803, ht := by decide },
  { original := ⟨30458, by norm_num⟩, p := 356819, hp := Block30208.hp356819, r := 231084, t := 115904, hrt := by decide, hc1 := Block30208.hc1356819, hpExp := Block30208.hpExp356819, ht := by decide },
  { original := ⟨30459, by norm_num⟩, p := 356821, hp := Block30208.hp356821, r := 103213, t := 309756, hrt := by decide, hc1 := Block30208.hc1356821, hpExp := Block30208.hpExp356821, ht := by decide },
  { original := ⟨30460, by norm_num⟩, p := 356821, hp := Block30208.hp356821, r := 143429, t := 242830, hrt := by decide, hc1 := Block30208.hc1356821, hpExp := Block30208.hpExp356821, ht := by decide },
  { original := ⟨30461, by norm_num⟩, p := 356821, hp := Block30208.hp356821, r := 326603, t := 161056, hrt := by decide, hc1 := Block30208.hc1356821, hpExp := Block30208.hpExp356821, ht := by decide },
  { original := ⟨30462, by norm_num⟩, p := 356831, hp := Block30208.hp356831, r := 212851, t := 43904, hrt := by decide, hc1 := Block30208.hc1356831, hpExp := Block30208.hpExp356831, ht := by decide },
  { original := ⟨30463, by norm_num⟩, p := 356869, hp := Block30208.hp356869, r := 263602, t := 294860, hrt := by decide, hc1 := Block30208.hc1356869, hpExp := Block30208.hpExp356869, ht := by decide },
  { original := ⟨30464, by norm_num⟩, p := 356893, hp := Block30208.hp356893, r := 29149, t := 241599, hrt := by decide, hc1 := Block30208.hc1356893, hpExp := Block30208.hpExp356893, ht := by decide },
  { original := ⟨30465, by norm_num⟩, p := 356933, hp := Block30208.hp356933, r := 291884, t := 322879, hrt := by decide, hc1 := Block30208.hc1356933, hpExp := Block30208.hpExp356933, ht := by decide },
  { original := ⟨30466, by norm_num⟩, p := 356947, hp := Block30208.hp356947, r := 2567, t := 303682, hrt := by decide, hc1 := Block30208.hc1356947, hpExp := Block30208.hpExp356947, ht := by decide },
  { original := ⟨30467, by norm_num⟩, p := 356959, hp := Block30208.hp356959, r := 20552, t := 307199, hrt := by decide, hc1 := Block30208.hc1356959, hpExp := Block30208.hpExp356959, ht := by decide },
  { original := ⟨30468, by norm_num⟩, p := 356969, hp := Block30208.hp356969, r := 70570, t := 50015, hrt := by decide, hc1 := Block30208.hc1356969, hpExp := Block30208.hpExp356969, ht := by decide },
  { original := ⟨30469, by norm_num⟩, p := 356969, hp := Block30208.hp356969, r := 185899, t := 337803, hrt := by decide, hc1 := Block30208.hc1356969, hpExp := Block30208.hpExp356969, ht := by decide },
  { original := ⟨30470, by norm_num⟩, p := 356969, hp := Block30208.hp356969, r := 217078, t := 326120, hrt := by decide, hc1 := Block30208.hc1356969, hpExp := Block30208.hpExp356969, ht := by decide },
  { original := ⟨30471, by norm_num⟩, p := 356977, hp := Block30208.hp356977, r := 148561, t := 350773, hrt := by decide, hc1 := Block30208.hc1356977, hpExp := Block30208.hpExp356977, ht := by decide },
  { original := ⟨30472, by norm_num⟩, p := 356989, hp := Block30208.hp356989, r := 256317, t := 81652, hrt := by decide, hc1 := Block30208.hc1356989, hpExp := Block30208.hpExp356989, ht := by decide },
  { original := ⟨30473, by norm_num⟩, p := 356999, hp := Block30208.hp356999, r := 99635, t := 177317, hrt := by decide, hc1 := Block30208.hc1356999, hpExp := Block30208.hpExp356999, ht := by decide },
  { original := ⟨30474, by norm_num⟩, p := 356999, hp := Block30208.hp356999, r := 230501, t := 275915, hrt := by decide, hc1 := Block30208.hc1356999, hpExp := Block30208.hpExp356999, ht := by decide },
  { original := ⟨30475, by norm_num⟩, p := 356999, hp := Block30208.hp356999, r := 259383, t := 260766, hrt := by decide, hc1 := Block30208.hc1356999, hpExp := Block30208.hpExp356999, ht := by decide },
  { original := ⟨30476, by norm_num⟩, p := 357031, hp := Block30208.hp357031, r := 73799, t := 212356, hrt := by decide, hc1 := Block30208.hc1357031, hpExp := Block30208.hpExp357031, ht := by decide },
  { original := ⟨30477, by norm_num⟩, p := 357031, hp := Block30208.hp357031, r := 77896, t := 37335, hrt := by decide, hc1 := Block30208.hc1357031, hpExp := Block30208.hpExp357031, ht := by decide },
  { original := ⟨30478, by norm_num⟩, p := 357031, hp := Block30208.hp357031, r := 135348, t := 107340, hrt := by decide, hc1 := Block30208.hc1357031, hpExp := Block30208.hpExp357031, ht := by decide },
  { original := ⟨30479, by norm_num⟩, p := 357073, hp := Block30208.hp357073, r := 132656, t := 318818, hrt := by decide, hc1 := Block30208.hc1357073, hpExp := Block30208.hpExp357073, ht := by decide },
  { original := ⟨30480, by norm_num⟩, p := 357079, hp := Block30208.hp357079, r := 278039, t := 42895, hrt := by decide, hc1 := Block30208.hc1357079, hpExp := Block30208.hpExp357079, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime30208 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert30208 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert30208_original : CertSeq 30208 cert30208 := by intro i; fin_cases i <;> rfl

theorem cert30208_rawRoot (i : Fin 256) : rawEval (cert30208 i).p (cert30208 i).r = 0 := by
  exact cert_rawRoot (cert30208 i)

@[simp] theorem prime30208_absNorm (i : Fin 256) :
    (prime30208 i).asIdeal.absNorm = (cert30208 i).p := by
  simp [prime30208]

@[simp] theorem prime30208_inertiaDeg (i : Fin 256) :
    (prime30208 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime30208]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert30208_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert30208_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30208_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30208_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
