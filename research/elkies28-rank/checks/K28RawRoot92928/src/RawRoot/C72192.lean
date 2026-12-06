import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block72192
theorem hp914131 : Nat.Prime 914131 := by norm_num
theorem hc1914131 : (K28Cubic.c1 : ZMod 914131) ≠ 0 := by decide
theorem hpExp914131 : ¬ 914131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914161 : Nat.Prime 914161 := by norm_num
theorem hc1914161 : (K28Cubic.c1 : ZMod 914161) ≠ 0 := by decide
theorem hpExp914161 : ¬ 914161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914191 : Nat.Prime 914191 := by norm_num
theorem hc1914191 : (K28Cubic.c1 : ZMod 914191) ≠ 0 := by decide
theorem hpExp914191 : ¬ 914191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914213 : Nat.Prime 914213 := by norm_num
theorem hc1914213 : (K28Cubic.c1 : ZMod 914213) ≠ 0 := by decide
theorem hpExp914213 : ¬ 914213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914219 : Nat.Prime 914219 := by norm_num
theorem hc1914219 : (K28Cubic.c1 : ZMod 914219) ≠ 0 := by decide
theorem hpExp914219 : ¬ 914219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914237 : Nat.Prime 914237 := by norm_num
theorem hc1914237 : (K28Cubic.c1 : ZMod 914237) ≠ 0 := by decide
theorem hpExp914237 : ¬ 914237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914257 : Nat.Prime 914257 := by norm_num
theorem hc1914257 : (K28Cubic.c1 : ZMod 914257) ≠ 0 := by decide
theorem hpExp914257 : ¬ 914257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914269 : Nat.Prime 914269 := by norm_num
theorem hc1914269 : (K28Cubic.c1 : ZMod 914269) ≠ 0 := by decide
theorem hpExp914269 : ¬ 914269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914279 : Nat.Prime 914279 := by norm_num
theorem hc1914279 : (K28Cubic.c1 : ZMod 914279) ≠ 0 := by decide
theorem hpExp914279 : ¬ 914279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914293 : Nat.Prime 914293 := by norm_num
theorem hc1914293 : (K28Cubic.c1 : ZMod 914293) ≠ 0 := by decide
theorem hpExp914293 : ¬ 914293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914321 : Nat.Prime 914321 := by norm_num
theorem hc1914321 : (K28Cubic.c1 : ZMod 914321) ≠ 0 := by decide
theorem hpExp914321 : ¬ 914321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914327 : Nat.Prime 914327 := by norm_num
theorem hc1914327 : (K28Cubic.c1 : ZMod 914327) ≠ 0 := by decide
theorem hpExp914327 : ¬ 914327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914339 : Nat.Prime 914339 := by norm_num
theorem hc1914339 : (K28Cubic.c1 : ZMod 914339) ≠ 0 := by decide
theorem hpExp914339 : ¬ 914339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914351 : Nat.Prime 914351 := by norm_num
theorem hc1914351 : (K28Cubic.c1 : ZMod 914351) ≠ 0 := by decide
theorem hpExp914351 : ¬ 914351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914359 : Nat.Prime 914359 := by norm_num
theorem hc1914359 : (K28Cubic.c1 : ZMod 914359) ≠ 0 := by decide
theorem hpExp914359 : ¬ 914359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914363 : Nat.Prime 914363 := by norm_num
theorem hc1914363 : (K28Cubic.c1 : ZMod 914363) ≠ 0 := by decide
theorem hpExp914363 : ¬ 914363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914371 : Nat.Prime 914371 := by norm_num
theorem hc1914371 : (K28Cubic.c1 : ZMod 914371) ≠ 0 := by decide
theorem hpExp914371 : ¬ 914371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914429 : Nat.Prime 914429 := by norm_num
theorem hc1914429 : (K28Cubic.c1 : ZMod 914429) ≠ 0 := by decide
theorem hpExp914429 : ¬ 914429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914449 : Nat.Prime 914449 := by norm_num
theorem hc1914449 : (K28Cubic.c1 : ZMod 914449) ≠ 0 := by decide
theorem hpExp914449 : ¬ 914449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914461 : Nat.Prime 914461 := by norm_num
theorem hc1914461 : (K28Cubic.c1 : ZMod 914461) ≠ 0 := by decide
theorem hpExp914461 : ¬ 914461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914491 : Nat.Prime 914491 := by norm_num
theorem hc1914491 : (K28Cubic.c1 : ZMod 914491) ≠ 0 := by decide
theorem hpExp914491 : ¬ 914491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914519 : Nat.Prime 914519 := by norm_num
theorem hc1914519 : (K28Cubic.c1 : ZMod 914519) ≠ 0 := by decide
theorem hpExp914519 : ¬ 914519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914521 : Nat.Prime 914521 := by norm_num
theorem hc1914521 : (K28Cubic.c1 : ZMod 914521) ≠ 0 := by decide
theorem hpExp914521 : ¬ 914521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914569 : Nat.Prime 914569 := by norm_num
theorem hc1914569 : (K28Cubic.c1 : ZMod 914569) ≠ 0 := by decide
theorem hpExp914569 : ¬ 914569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914579 : Nat.Prime 914579 := by norm_num
theorem hc1914579 : (K28Cubic.c1 : ZMod 914579) ≠ 0 := by decide
theorem hpExp914579 : ¬ 914579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914591 : Nat.Prime 914591 := by norm_num
theorem hc1914591 : (K28Cubic.c1 : ZMod 914591) ≠ 0 := by decide
theorem hpExp914591 : ¬ 914591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914597 : Nat.Prime 914597 := by norm_num
theorem hc1914597 : (K28Cubic.c1 : ZMod 914597) ≠ 0 := by decide
theorem hpExp914597 : ¬ 914597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914657 : Nat.Prime 914657 := by norm_num
theorem hc1914657 : (K28Cubic.c1 : ZMod 914657) ≠ 0 := by decide
theorem hpExp914657 : ¬ 914657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914701 : Nat.Prime 914701 := by norm_num
theorem hc1914701 : (K28Cubic.c1 : ZMod 914701) ≠ 0 := by decide
theorem hpExp914701 : ¬ 914701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914713 : Nat.Prime 914713 := by norm_num
theorem hc1914713 : (K28Cubic.c1 : ZMod 914713) ≠ 0 := by decide
theorem hpExp914713 : ¬ 914713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914723 : Nat.Prime 914723 := by norm_num
theorem hc1914723 : (K28Cubic.c1 : ZMod 914723) ≠ 0 := by decide
theorem hpExp914723 : ¬ 914723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914777 : Nat.Prime 914777 := by norm_num
theorem hc1914777 : (K28Cubic.c1 : ZMod 914777) ≠ 0 := by decide
theorem hpExp914777 : ¬ 914777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914783 : Nat.Prime 914783 := by norm_num
theorem hc1914783 : (K28Cubic.c1 : ZMod 914783) ≠ 0 := by decide
theorem hpExp914783 : ¬ 914783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914789 : Nat.Prime 914789 := by norm_num
theorem hc1914789 : (K28Cubic.c1 : ZMod 914789) ≠ 0 := by decide
theorem hpExp914789 : ¬ 914789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914801 : Nat.Prime 914801 := by norm_num
theorem hc1914801 : (K28Cubic.c1 : ZMod 914801) ≠ 0 := by decide
theorem hpExp914801 : ¬ 914801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914813 : Nat.Prime 914813 := by norm_num
theorem hc1914813 : (K28Cubic.c1 : ZMod 914813) ≠ 0 := by decide
theorem hpExp914813 : ¬ 914813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914819 : Nat.Prime 914819 := by norm_num
theorem hc1914819 : (K28Cubic.c1 : ZMod 914819) ≠ 0 := by decide
theorem hpExp914819 : ¬ 914819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914843 : Nat.Prime 914843 := by norm_num
theorem hc1914843 : (K28Cubic.c1 : ZMod 914843) ≠ 0 := by decide
theorem hpExp914843 : ¬ 914843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914857 : Nat.Prime 914857 := by norm_num
theorem hc1914857 : (K28Cubic.c1 : ZMod 914857) ≠ 0 := by decide
theorem hpExp914857 : ¬ 914857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914861 : Nat.Prime 914861 := by norm_num
theorem hc1914861 : (K28Cubic.c1 : ZMod 914861) ≠ 0 := by decide
theorem hpExp914861 : ¬ 914861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914873 : Nat.Prime 914873 := by norm_num
theorem hc1914873 : (K28Cubic.c1 : ZMod 914873) ≠ 0 := by decide
theorem hpExp914873 : ¬ 914873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914891 : Nat.Prime 914891 := by norm_num
theorem hc1914891 : (K28Cubic.c1 : ZMod 914891) ≠ 0 := by decide
theorem hpExp914891 : ¬ 914891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914897 : Nat.Prime 914897 := by norm_num
theorem hc1914897 : (K28Cubic.c1 : ZMod 914897) ≠ 0 := by decide
theorem hpExp914897 : ¬ 914897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914951 : Nat.Prime 914951 := by norm_num
theorem hc1914951 : (K28Cubic.c1 : ZMod 914951) ≠ 0 := by decide
theorem hpExp914951 : ¬ 914951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914971 : Nat.Prime 914971 := by norm_num
theorem hc1914971 : (K28Cubic.c1 : ZMod 914971) ≠ 0 := by decide
theorem hpExp914971 : ¬ 914971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp914981 : Nat.Prime 914981 := by norm_num
theorem hc1914981 : (K28Cubic.c1 : ZMod 914981) ≠ 0 := by decide
theorem hpExp914981 : ¬ 914981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 914981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915017 : Nat.Prime 915017 := by norm_num
theorem hc1915017 : (K28Cubic.c1 : ZMod 915017) ≠ 0 := by decide
theorem hpExp915017 : ¬ 915017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915029 : Nat.Prime 915029 := by norm_num
theorem hc1915029 : (K28Cubic.c1 : ZMod 915029) ≠ 0 := by decide
theorem hpExp915029 : ¬ 915029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915041 : Nat.Prime 915041 := by norm_num
theorem hc1915041 : (K28Cubic.c1 : ZMod 915041) ≠ 0 := by decide
theorem hpExp915041 : ¬ 915041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915053 : Nat.Prime 915053 := by norm_num
theorem hc1915053 : (K28Cubic.c1 : ZMod 915053) ≠ 0 := by decide
theorem hpExp915053 : ¬ 915053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915067 : Nat.Prime 915067 := by norm_num
theorem hc1915067 : (K28Cubic.c1 : ZMod 915067) ≠ 0 := by decide
theorem hpExp915067 : ¬ 915067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915071 : Nat.Prime 915071 := by norm_num
theorem hc1915071 : (K28Cubic.c1 : ZMod 915071) ≠ 0 := by decide
theorem hpExp915071 : ¬ 915071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915143 : Nat.Prime 915143 := by norm_num
theorem hc1915143 : (K28Cubic.c1 : ZMod 915143) ≠ 0 := by decide
theorem hpExp915143 : ¬ 915143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915181 : Nat.Prime 915181 := by norm_num
theorem hc1915181 : (K28Cubic.c1 : ZMod 915181) ≠ 0 := by decide
theorem hpExp915181 : ¬ 915181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915197 : Nat.Prime 915197 := by norm_num
theorem hc1915197 : (K28Cubic.c1 : ZMod 915197) ≠ 0 := by decide
theorem hpExp915197 : ¬ 915197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915199 : Nat.Prime 915199 := by norm_num
theorem hc1915199 : (K28Cubic.c1 : ZMod 915199) ≠ 0 := by decide
theorem hpExp915199 : ¬ 915199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915203 : Nat.Prime 915203 := by norm_num
theorem hc1915203 : (K28Cubic.c1 : ZMod 915203) ≠ 0 := by decide
theorem hpExp915203 : ¬ 915203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915221 : Nat.Prime 915221 := by norm_num
theorem hc1915221 : (K28Cubic.c1 : ZMod 915221) ≠ 0 := by decide
theorem hpExp915221 : ¬ 915221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915223 : Nat.Prime 915223 := by norm_num
theorem hc1915223 : (K28Cubic.c1 : ZMod 915223) ≠ 0 := by decide
theorem hpExp915223 : ¬ 915223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915247 : Nat.Prime 915247 := by norm_num
theorem hc1915247 : (K28Cubic.c1 : ZMod 915247) ≠ 0 := by decide
theorem hpExp915247 : ¬ 915247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915251 : Nat.Prime 915251 := by norm_num
theorem hc1915251 : (K28Cubic.c1 : ZMod 915251) ≠ 0 := by decide
theorem hpExp915251 : ¬ 915251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915253 : Nat.Prime 915253 := by norm_num
theorem hc1915253 : (K28Cubic.c1 : ZMod 915253) ≠ 0 := by decide
theorem hpExp915253 : ¬ 915253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915259 : Nat.Prime 915259 := by norm_num
theorem hc1915259 : (K28Cubic.c1 : ZMod 915259) ≠ 0 := by decide
theorem hpExp915259 : ¬ 915259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915301 : Nat.Prime 915301 := by norm_num
theorem hc1915301 : (K28Cubic.c1 : ZMod 915301) ≠ 0 := by decide
theorem hpExp915301 : ¬ 915301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915311 : Nat.Prime 915311 := by norm_num
theorem hc1915311 : (K28Cubic.c1 : ZMod 915311) ≠ 0 := by decide
theorem hpExp915311 : ¬ 915311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915353 : Nat.Prime 915353 := by norm_num
theorem hc1915353 : (K28Cubic.c1 : ZMod 915353) ≠ 0 := by decide
theorem hpExp915353 : ¬ 915353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915367 : Nat.Prime 915367 := by norm_num
theorem hc1915367 : (K28Cubic.c1 : ZMod 915367) ≠ 0 := by decide
theorem hpExp915367 : ¬ 915367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915379 : Nat.Prime 915379 := by norm_num
theorem hc1915379 : (K28Cubic.c1 : ZMod 915379) ≠ 0 := by decide
theorem hpExp915379 : ¬ 915379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915437 : Nat.Prime 915437 := by norm_num
theorem hc1915437 : (K28Cubic.c1 : ZMod 915437) ≠ 0 := by decide
theorem hpExp915437 : ¬ 915437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915451 : Nat.Prime 915451 := by norm_num
theorem hc1915451 : (K28Cubic.c1 : ZMod 915451) ≠ 0 := by decide
theorem hpExp915451 : ¬ 915451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915479 : Nat.Prime 915479 := by norm_num
theorem hc1915479 : (K28Cubic.c1 : ZMod 915479) ≠ 0 := by decide
theorem hpExp915479 : ¬ 915479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915487 : Nat.Prime 915487 := by norm_num
theorem hc1915487 : (K28Cubic.c1 : ZMod 915487) ≠ 0 := by decide
theorem hpExp915487 : ¬ 915487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915527 : Nat.Prime 915527 := by norm_num
theorem hc1915527 : (K28Cubic.c1 : ZMod 915527) ≠ 0 := by decide
theorem hpExp915527 : ¬ 915527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915533 : Nat.Prime 915533 := by norm_num
theorem hc1915533 : (K28Cubic.c1 : ZMod 915533) ≠ 0 := by decide
theorem hpExp915533 : ¬ 915533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915547 : Nat.Prime 915547 := by norm_num
theorem hc1915547 : (K28Cubic.c1 : ZMod 915547) ≠ 0 := by decide
theorem hpExp915547 : ¬ 915547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915557 : Nat.Prime 915557 := by norm_num
theorem hc1915557 : (K28Cubic.c1 : ZMod 915557) ≠ 0 := by decide
theorem hpExp915557 : ¬ 915557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915587 : Nat.Prime 915587 := by norm_num
theorem hc1915587 : (K28Cubic.c1 : ZMod 915587) ≠ 0 := by decide
theorem hpExp915587 : ¬ 915587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915589 : Nat.Prime 915589 := by norm_num
theorem hc1915589 : (K28Cubic.c1 : ZMod 915589) ≠ 0 := by decide
theorem hpExp915589 : ¬ 915589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915601 : Nat.Prime 915601 := by norm_num
theorem hc1915601 : (K28Cubic.c1 : ZMod 915601) ≠ 0 := by decide
theorem hpExp915601 : ¬ 915601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915611 : Nat.Prime 915611 := by norm_num
theorem hc1915611 : (K28Cubic.c1 : ZMod 915611) ≠ 0 := by decide
theorem hpExp915611 : ¬ 915611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915623 : Nat.Prime 915623 := by norm_num
theorem hc1915623 : (K28Cubic.c1 : ZMod 915623) ≠ 0 := by decide
theorem hpExp915623 : ¬ 915623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915659 : Nat.Prime 915659 := by norm_num
theorem hc1915659 : (K28Cubic.c1 : ZMod 915659) ≠ 0 := by decide
theorem hpExp915659 : ¬ 915659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915697 : Nat.Prime 915697 := by norm_num
theorem hc1915697 : (K28Cubic.c1 : ZMod 915697) ≠ 0 := by decide
theorem hpExp915697 : ¬ 915697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915703 : Nat.Prime 915703 := by norm_num
theorem hc1915703 : (K28Cubic.c1 : ZMod 915703) ≠ 0 := by decide
theorem hpExp915703 : ¬ 915703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915731 : Nat.Prime 915731 := by norm_num
theorem hc1915731 : (K28Cubic.c1 : ZMod 915731) ≠ 0 := by decide
theorem hpExp915731 : ¬ 915731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915737 : Nat.Prime 915737 := by norm_num
theorem hc1915737 : (K28Cubic.c1 : ZMod 915737) ≠ 0 := by decide
theorem hpExp915737 : ¬ 915737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915757 : Nat.Prime 915757 := by norm_num
theorem hc1915757 : (K28Cubic.c1 : ZMod 915757) ≠ 0 := by decide
theorem hpExp915757 : ¬ 915757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915763 : Nat.Prime 915763 := by norm_num
theorem hc1915763 : (K28Cubic.c1 : ZMod 915763) ≠ 0 := by decide
theorem hpExp915763 : ¬ 915763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915769 : Nat.Prime 915769 := by norm_num
theorem hc1915769 : (K28Cubic.c1 : ZMod 915769) ≠ 0 := by decide
theorem hpExp915769 : ¬ 915769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915799 : Nat.Prime 915799 := by norm_num
theorem hc1915799 : (K28Cubic.c1 : ZMod 915799) ≠ 0 := by decide
theorem hpExp915799 : ¬ 915799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915839 : Nat.Prime 915839 := by norm_num
theorem hc1915839 : (K28Cubic.c1 : ZMod 915839) ≠ 0 := by decide
theorem hpExp915839 : ¬ 915839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915851 : Nat.Prime 915851 := by norm_num
theorem hc1915851 : (K28Cubic.c1 : ZMod 915851) ≠ 0 := by decide
theorem hpExp915851 : ¬ 915851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915869 : Nat.Prime 915869 := by norm_num
theorem hc1915869 : (K28Cubic.c1 : ZMod 915869) ≠ 0 := by decide
theorem hpExp915869 : ¬ 915869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915881 : Nat.Prime 915881 := by norm_num
theorem hc1915881 : (K28Cubic.c1 : ZMod 915881) ≠ 0 := by decide
theorem hpExp915881 : ¬ 915881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915917 : Nat.Prime 915917 := by norm_num
theorem hc1915917 : (K28Cubic.c1 : ZMod 915917) ≠ 0 := by decide
theorem hpExp915917 : ¬ 915917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915947 : Nat.Prime 915947 := by norm_num
theorem hc1915947 : (K28Cubic.c1 : ZMod 915947) ≠ 0 := by decide
theorem hpExp915947 : ¬ 915947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915949 : Nat.Prime 915949 := by norm_num
theorem hc1915949 : (K28Cubic.c1 : ZMod 915949) ≠ 0 := by decide
theorem hpExp915949 : ¬ 915949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915961 : Nat.Prime 915961 := by norm_num
theorem hc1915961 : (K28Cubic.c1 : ZMod 915961) ≠ 0 := by decide
theorem hpExp915961 : ¬ 915961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915973 : Nat.Prime 915973 := by norm_num
theorem hc1915973 : (K28Cubic.c1 : ZMod 915973) ≠ 0 := by decide
theorem hpExp915973 : ¬ 915973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp915991 : Nat.Prime 915991 := by norm_num
theorem hc1915991 : (K28Cubic.c1 : ZMod 915991) ≠ 0 := by decide
theorem hpExp915991 : ¬ 915991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 915991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916061 : Nat.Prime 916061 := by norm_num
theorem hc1916061 : (K28Cubic.c1 : ZMod 916061) ≠ 0 := by decide
theorem hpExp916061 : ¬ 916061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916073 : Nat.Prime 916073 := by norm_num
theorem hc1916073 : (K28Cubic.c1 : ZMod 916073) ≠ 0 := by decide
theorem hpExp916073 : ¬ 916073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916099 : Nat.Prime 916099 := by norm_num
theorem hc1916099 : (K28Cubic.c1 : ZMod 916099) ≠ 0 := by decide
theorem hpExp916099 : ¬ 916099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916103 : Nat.Prime 916103 := by norm_num
theorem hc1916103 : (K28Cubic.c1 : ZMod 916103) ≠ 0 := by decide
theorem hpExp916103 : ¬ 916103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916121 : Nat.Prime 916121 := by norm_num
theorem hc1916121 : (K28Cubic.c1 : ZMod 916121) ≠ 0 := by decide
theorem hpExp916121 : ¬ 916121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916127 : Nat.Prime 916127 := by norm_num
theorem hc1916127 : (K28Cubic.c1 : ZMod 916127) ≠ 0 := by decide
theorem hpExp916127 : ¬ 916127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916129 : Nat.Prime 916129 := by norm_num
theorem hc1916129 : (K28Cubic.c1 : ZMod 916129) ≠ 0 := by decide
theorem hpExp916129 : ¬ 916129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916141 : Nat.Prime 916141 := by norm_num
theorem hc1916141 : (K28Cubic.c1 : ZMod 916141) ≠ 0 := by decide
theorem hpExp916141 : ¬ 916141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916177 : Nat.Prime 916177 := by norm_num
theorem hc1916177 : (K28Cubic.c1 : ZMod 916177) ≠ 0 := by decide
theorem hpExp916177 : ¬ 916177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916183 : Nat.Prime 916183 := by norm_num
theorem hc1916183 : (K28Cubic.c1 : ZMod 916183) ≠ 0 := by decide
theorem hpExp916183 : ¬ 916183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916187 : Nat.Prime 916187 := by norm_num
theorem hc1916187 : (K28Cubic.c1 : ZMod 916187) ≠ 0 := by decide
theorem hpExp916187 : ¬ 916187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916189 : Nat.Prime 916189 := by norm_num
theorem hc1916189 : (K28Cubic.c1 : ZMod 916189) ≠ 0 := by decide
theorem hpExp916189 : ¬ 916189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916213 : Nat.Prime 916213 := by norm_num
theorem hc1916213 : (K28Cubic.c1 : ZMod 916213) ≠ 0 := by decide
theorem hpExp916213 : ¬ 916213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916217 : Nat.Prime 916217 := by norm_num
theorem hc1916217 : (K28Cubic.c1 : ZMod 916217) ≠ 0 := by decide
theorem hpExp916217 : ¬ 916217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916259 : Nat.Prime 916259 := by norm_num
theorem hc1916259 : (K28Cubic.c1 : ZMod 916259) ≠ 0 := by decide
theorem hpExp916259 : ¬ 916259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916291 : Nat.Prime 916291 := by norm_num
theorem hc1916291 : (K28Cubic.c1 : ZMod 916291) ≠ 0 := by decide
theorem hpExp916291 : ¬ 916291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916319 : Nat.Prime 916319 := by norm_num
theorem hc1916319 : (K28Cubic.c1 : ZMod 916319) ≠ 0 := by decide
theorem hpExp916319 : ¬ 916319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916337 : Nat.Prime 916337 := by norm_num
theorem hc1916337 : (K28Cubic.c1 : ZMod 916337) ≠ 0 := by decide
theorem hpExp916337 : ¬ 916337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916339 : Nat.Prime 916339 := by norm_num
theorem hc1916339 : (K28Cubic.c1 : ZMod 916339) ≠ 0 := by decide
theorem hpExp916339 : ¬ 916339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916387 : Nat.Prime 916387 := by norm_num
theorem hc1916387 : (K28Cubic.c1 : ZMod 916387) ≠ 0 := by decide
theorem hpExp916387 : ¬ 916387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916411 : Nat.Prime 916411 := by norm_num
theorem hc1916411 : (K28Cubic.c1 : ZMod 916411) ≠ 0 := by decide
theorem hpExp916411 : ¬ 916411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916417 : Nat.Prime 916417 := by norm_num
theorem hc1916417 : (K28Cubic.c1 : ZMod 916417) ≠ 0 := by decide
theorem hpExp916417 : ¬ 916417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916441 : Nat.Prime 916441 := by norm_num
theorem hc1916441 : (K28Cubic.c1 : ZMod 916441) ≠ 0 := by decide
theorem hpExp916441 : ¬ 916441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916451 : Nat.Prime 916451 := by norm_num
theorem hc1916451 : (K28Cubic.c1 : ZMod 916451) ≠ 0 := by decide
theorem hpExp916451 : ¬ 916451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916477 : Nat.Prime 916477 := by norm_num
theorem hc1916477 : (K28Cubic.c1 : ZMod 916477) ≠ 0 := by decide
theorem hpExp916477 : ¬ 916477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916507 : Nat.Prime 916507 := by norm_num
theorem hc1916507 : (K28Cubic.c1 : ZMod 916507) ≠ 0 := by decide
theorem hpExp916507 : ¬ 916507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916561 : Nat.Prime 916561 := by norm_num
theorem hc1916561 : (K28Cubic.c1 : ZMod 916561) ≠ 0 := by decide
theorem hpExp916561 : ¬ 916561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916571 : Nat.Prime 916571 := by norm_num
theorem hc1916571 : (K28Cubic.c1 : ZMod 916571) ≠ 0 := by decide
theorem hpExp916571 : ¬ 916571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916583 : Nat.Prime 916583 := by norm_num
theorem hc1916583 : (K28Cubic.c1 : ZMod 916583) ≠ 0 := by decide
theorem hpExp916583 : ¬ 916583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916613 : Nat.Prime 916613 := by norm_num
theorem hc1916613 : (K28Cubic.c1 : ZMod 916613) ≠ 0 := by decide
theorem hpExp916613 : ¬ 916613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916621 : Nat.Prime 916621 := by norm_num
theorem hc1916621 : (K28Cubic.c1 : ZMod 916621) ≠ 0 := by decide
theorem hpExp916621 : ¬ 916621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916649 : Nat.Prime 916649 := by norm_num
theorem hc1916649 : (K28Cubic.c1 : ZMod 916649) ≠ 0 := by decide
theorem hpExp916649 : ¬ 916649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916651 : Nat.Prime 916651 := by norm_num
theorem hc1916651 : (K28Cubic.c1 : ZMod 916651) ≠ 0 := by decide
theorem hpExp916651 : ¬ 916651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916679 : Nat.Prime 916679 := by norm_num
theorem hc1916679 : (K28Cubic.c1 : ZMod 916679) ≠ 0 := by decide
theorem hpExp916679 : ¬ 916679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916733 : Nat.Prime 916733 := by norm_num
theorem hc1916733 : (K28Cubic.c1 : ZMod 916733) ≠ 0 := by decide
theorem hpExp916733 : ¬ 916733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916781 : Nat.Prime 916781 := by norm_num
theorem hc1916781 : (K28Cubic.c1 : ZMod 916781) ≠ 0 := by decide
theorem hpExp916781 : ¬ 916781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916787 : Nat.Prime 916787 := by norm_num
theorem hc1916787 : (K28Cubic.c1 : ZMod 916787) ≠ 0 := by decide
theorem hpExp916787 : ¬ 916787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916837 : Nat.Prime 916837 := by norm_num
theorem hc1916837 : (K28Cubic.c1 : ZMod 916837) ≠ 0 := by decide
theorem hpExp916837 : ¬ 916837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916913 : Nat.Prime 916913 := by norm_num
theorem hc1916913 : (K28Cubic.c1 : ZMod 916913) ≠ 0 := by decide
theorem hpExp916913 : ¬ 916913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916931 : Nat.Prime 916931 := by norm_num
theorem hc1916931 : (K28Cubic.c1 : ZMod 916931) ≠ 0 := by decide
theorem hpExp916931 : ¬ 916931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916939 : Nat.Prime 916939 := by norm_num
theorem hc1916939 : (K28Cubic.c1 : ZMod 916939) ≠ 0 := by decide
theorem hpExp916939 : ¬ 916939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916973 : Nat.Prime 916973 := by norm_num
theorem hc1916973 : (K28Cubic.c1 : ZMod 916973) ≠ 0 := by decide
theorem hpExp916973 : ¬ 916973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp916999 : Nat.Prime 916999 := by norm_num
theorem hc1916999 : (K28Cubic.c1 : ZMod 916999) ≠ 0 := by decide
theorem hpExp916999 : ¬ 916999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 916999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917003 : Nat.Prime 917003 := by norm_num
theorem hc1917003 : (K28Cubic.c1 : ZMod 917003) ≠ 0 := by decide
theorem hpExp917003 : ¬ 917003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917039 : Nat.Prime 917039 := by norm_num
theorem hc1917039 : (K28Cubic.c1 : ZMod 917039) ≠ 0 := by decide
theorem hpExp917039 : ¬ 917039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917051 : Nat.Prime 917051 := by norm_num
theorem hc1917051 : (K28Cubic.c1 : ZMod 917051) ≠ 0 := by decide
theorem hpExp917051 : ¬ 917051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917053 : Nat.Prime 917053 := by norm_num
theorem hc1917053 : (K28Cubic.c1 : ZMod 917053) ≠ 0 := by decide
theorem hpExp917053 : ¬ 917053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917083 : Nat.Prime 917083 := by norm_num
theorem hc1917083 : (K28Cubic.c1 : ZMod 917083) ≠ 0 := by decide
theorem hpExp917083 : ¬ 917083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917089 : Nat.Prime 917089 := by norm_num
theorem hc1917089 : (K28Cubic.c1 : ZMod 917089) ≠ 0 := by decide
theorem hpExp917089 : ¬ 917089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917093 : Nat.Prime 917093 := by norm_num
theorem hc1917093 : (K28Cubic.c1 : ZMod 917093) ≠ 0 := by decide
theorem hpExp917093 : ¬ 917093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917113 : Nat.Prime 917113 := by norm_num
theorem hc1917113 : (K28Cubic.c1 : ZMod 917113) ≠ 0 := by decide
theorem hpExp917113 : ¬ 917113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917123 : Nat.Prime 917123 := by norm_num
theorem hc1917123 : (K28Cubic.c1 : ZMod 917123) ≠ 0 := by decide
theorem hpExp917123 : ¬ 917123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917159 : Nat.Prime 917159 := by norm_num
theorem hc1917159 : (K28Cubic.c1 : ZMod 917159) ≠ 0 := by decide
theorem hpExp917159 : ¬ 917159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917227 : Nat.Prime 917227 := by norm_num
theorem hc1917227 : (K28Cubic.c1 : ZMod 917227) ≠ 0 := by decide
theorem hpExp917227 : ¬ 917227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917239 : Nat.Prime 917239 := by norm_num
theorem hc1917239 : (K28Cubic.c1 : ZMod 917239) ≠ 0 := by decide
theorem hpExp917239 : ¬ 917239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917251 : Nat.Prime 917251 := by norm_num
theorem hc1917251 : (K28Cubic.c1 : ZMod 917251) ≠ 0 := by decide
theorem hpExp917251 : ¬ 917251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917317 : Nat.Prime 917317 := by norm_num
theorem hc1917317 : (K28Cubic.c1 : ZMod 917317) ≠ 0 := by decide
theorem hpExp917317 : ¬ 917317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917327 : Nat.Prime 917327 := by norm_num
theorem hc1917327 : (K28Cubic.c1 : ZMod 917327) ≠ 0 := by decide
theorem hpExp917327 : ¬ 917327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917333 : Nat.Prime 917333 := by norm_num
theorem hc1917333 : (K28Cubic.c1 : ZMod 917333) ≠ 0 := by decide
theorem hpExp917333 : ¬ 917333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917363 : Nat.Prime 917363 := by norm_num
theorem hc1917363 : (K28Cubic.c1 : ZMod 917363) ≠ 0 := by decide
theorem hpExp917363 : ¬ 917363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917407 : Nat.Prime 917407 := by norm_num
theorem hc1917407 : (K28Cubic.c1 : ZMod 917407) ≠ 0 := by decide
theorem hpExp917407 : ¬ 917407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917443 : Nat.Prime 917443 := by norm_num
theorem hc1917443 : (K28Cubic.c1 : ZMod 917443) ≠ 0 := by decide
theorem hpExp917443 : ¬ 917443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917461 : Nat.Prime 917461 := by norm_num
theorem hc1917461 : (K28Cubic.c1 : ZMod 917461) ≠ 0 := by decide
theorem hpExp917461 : ¬ 917461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917471 : Nat.Prime 917471 := by norm_num
theorem hc1917471 : (K28Cubic.c1 : ZMod 917471) ≠ 0 := by decide
theorem hpExp917471 : ¬ 917471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp917503 : Nat.Prime 917503 := by norm_num
theorem hc1917503 : (K28Cubic.c1 : ZMod 917503) ≠ 0 := by decide
theorem hpExp917503 : ¬ 917503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 917503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block72192

/-- Raw-root certificates 72192 through 72447; original columns are stored explicitly. -/
def cert72192 : Fin 256 → RootCert := ![
  { original := ⟨72209, by norm_num⟩, p := 914131, hp := Block72192.hp914131, r := 622892, t := 448265, hrt := by decide, hc1 := Block72192.hc1914131, hpExp := Block72192.hpExp914131, ht := by decide },
  { original := ⟨72210, by norm_num⟩, p := 914131, hp := Block72192.hp914131, r := 853525, t := 907663, hrt := by decide, hc1 := Block72192.hc1914131, hpExp := Block72192.hpExp914131, ht := by decide },
  { original := ⟨72211, by norm_num⟩, p := 914161, hp := Block72192.hp914161, r := 168662, t := 206931, hrt := by decide, hc1 := Block72192.hc1914161, hpExp := Block72192.hpExp914161, ht := by decide },
  { original := ⟨72212, by norm_num⟩, p := 914191, hp := Block72192.hp914191, r := 500236, t := 622606, hrt := by decide, hc1 := Block72192.hc1914191, hpExp := Block72192.hpExp914191, ht := by decide },
  { original := ⟨72213, by norm_num⟩, p := 914213, hp := Block72192.hp914213, r := 207853, t := 167423, hrt := by decide, hc1 := Block72192.hc1914213, hpExp := Block72192.hpExp914213, ht := by decide },
  { original := ⟨72214, by norm_num⟩, p := 914219, hp := Block72192.hp914219, r := 688651, t := 558580, hrt := by decide, hc1 := Block72192.hc1914219, hpExp := Block72192.hpExp914219, ht := by decide },
  { original := ⟨72215, by norm_num⟩, p := 914219, hp := Block72192.hp914219, r := 856838, t := 332744, hrt := by decide, hc1 := Block72192.hc1914219, hpExp := Block72192.hpExp914219, ht := by decide },
  { original := ⟨72216, by norm_num⟩, p := 914219, hp := Block72192.hp914219, r := 884063, t := 22895, hrt := by decide, hc1 := Block72192.hc1914219, hpExp := Block72192.hpExp914219, ht := by decide },
  { original := ⟨72217, by norm_num⟩, p := 914237, hp := Block72192.hp914237, r := 788621, t := 696850, hrt := by decide, hc1 := Block72192.hc1914237, hpExp := Block72192.hpExp914237, ht := by decide },
  { original := ⟨72218, by norm_num⟩, p := 914257, hp := Block72192.hp914257, r := 218063, t := 216662, hrt := by decide, hc1 := Block72192.hc1914257, hpExp := Block72192.hpExp914257, ht := by decide },
  { original := ⟨72219, by norm_num⟩, p := 914269, hp := Block72192.hp914269, r := 272857, t := 307642, hrt := by decide, hc1 := Block72192.hc1914269, hpExp := Block72192.hpExp914269, ht := by decide },
  { original := ⟨72220, by norm_num⟩, p := 914279, hp := Block72192.hp914279, r := 365209, t := 698532, hrt := by decide, hc1 := Block72192.hc1914279, hpExp := Block72192.hpExp914279, ht := by decide },
  { original := ⟨72221, by norm_num⟩, p := 914293, hp := Block72192.hp914293, r := 205342, t := 653078, hrt := by decide, hc1 := Block72192.hc1914293, hpExp := Block72192.hpExp914293, ht := by decide },
  { original := ⟨72222, by norm_num⟩, p := 914321, hp := Block72192.hp914321, r := 639930, t := 706969, hrt := by decide, hc1 := Block72192.hc1914321, hpExp := Block72192.hpExp914321, ht := by decide },
  { original := ⟨72223, by norm_num⟩, p := 914327, hp := Block72192.hp914327, r := 154124, t := 603654, hrt := by decide, hc1 := Block72192.hc1914327, hpExp := Block72192.hpExp914327, ht := by decide },
  { original := ⟨72224, by norm_num⟩, p := 914339, hp := Block72192.hp914339, r := 801160, t := 464817, hrt := by decide, hc1 := Block72192.hc1914339, hpExp := Block72192.hpExp914339, ht := by decide },
  { original := ⟨72225, by norm_num⟩, p := 914351, hp := Block72192.hp914351, r := 784673, t := 155162, hrt := by decide, hc1 := Block72192.hc1914351, hpExp := Block72192.hpExp914351, ht := by decide },
  { original := ⟨72226, by norm_num⟩, p := 914359, hp := Block72192.hp914359, r := 795188, t := 736673, hrt := by decide, hc1 := Block72192.hc1914359, hpExp := Block72192.hpExp914359, ht := by decide },
  { original := ⟨72227, by norm_num⟩, p := 914363, hp := Block72192.hp914363, r := 302711, t := 421617, hrt := by decide, hc1 := Block72192.hc1914363, hpExp := Block72192.hpExp914363, ht := by decide },
  { original := ⟨72228, by norm_num⟩, p := 914371, hp := Block72192.hp914371, r := 893176, t := 351492, hrt := by decide, hc1 := Block72192.hc1914371, hpExp := Block72192.hpExp914371, ht := by decide },
  { original := ⟨72229, by norm_num⟩, p := 914429, hp := Block72192.hp914429, r := 97125, t := 326149, hrt := by decide, hc1 := Block72192.hc1914429, hpExp := Block72192.hpExp914429, ht := by decide },
  { original := ⟨72230, by norm_num⟩, p := 914429, hp := Block72192.hp914429, r := 102446, t := 735661, hrt := by decide, hc1 := Block72192.hc1914429, hpExp := Block72192.hpExp914429, ht := by decide },
  { original := ⟨72231, by norm_num⟩, p := 914429, hp := Block72192.hp914429, r := 856386, t := 767048, hrt := by decide, hc1 := Block72192.hc1914429, hpExp := Block72192.hpExp914429, ht := by decide },
  { original := ⟨72232, by norm_num⟩, p := 914449, hp := Block72192.hp914449, r := 211282, t := 122956, hrt := by decide, hc1 := Block72192.hc1914449, hpExp := Block72192.hpExp914449, ht := by decide },
  { original := ⟨72233, by norm_num⟩, p := 914461, hp := Block72192.hp914461, r := 115306, t := 900358, hrt := by decide, hc1 := Block72192.hc1914461, hpExp := Block72192.hpExp914461, ht := by decide },
  { original := ⟨72234, by norm_num⟩, p := 914491, hp := Block72192.hp914491, r := 792094, t := 614983, hrt := by decide, hc1 := Block72192.hc1914491, hpExp := Block72192.hpExp914491, ht := by decide },
  { original := ⟨72235, by norm_num⟩, p := 914519, hp := Block72192.hp914519, r := 375409, t := 526936, hrt := by decide, hc1 := Block72192.hc1914519, hpExp := Block72192.hpExp914519, ht := by decide },
  { original := ⟨72236, by norm_num⟩, p := 914521, hp := Block72192.hp914521, r := 376421, t := 497469, hrt := by decide, hc1 := Block72192.hc1914521, hpExp := Block72192.hpExp914521, ht := by decide },
  { original := ⟨72237, by norm_num⟩, p := 914569, hp := Block72192.hp914569, r := 85649, t := 435395, hrt := by decide, hc1 := Block72192.hc1914569, hpExp := Block72192.hpExp914569, ht := by decide },
  { original := ⟨72238, by norm_num⟩, p := 914579, hp := Block72192.hp914579, r := 25560, t := 429609, hrt := by decide, hc1 := Block72192.hc1914579, hpExp := Block72192.hpExp914579, ht := by decide },
  { original := ⟨72239, by norm_num⟩, p := 914591, hp := Block72192.hp914591, r := 549394, t := 687102, hrt := by decide, hc1 := Block72192.hc1914591, hpExp := Block72192.hpExp914591, ht := by decide },
  { original := ⟨72240, by norm_num⟩, p := 914597, hp := Block72192.hp914597, r := 775845, t := 251510, hrt := by decide, hc1 := Block72192.hc1914597, hpExp := Block72192.hpExp914597, ht := by decide },
  { original := ⟨72241, by norm_num⟩, p := 914657, hp := Block72192.hp914657, r := 79509, t := 313426, hrt := by decide, hc1 := Block72192.hc1914657, hpExp := Block72192.hpExp914657, ht := by decide },
  { original := ⟨72242, by norm_num⟩, p := 914701, hp := Block72192.hp914701, r := 144090, t := 440246, hrt := by decide, hc1 := Block72192.hc1914701, hpExp := Block72192.hpExp914701, ht := by decide },
  { original := ⟨72243, by norm_num⟩, p := 914713, hp := Block72192.hp914713, r := 338868, t := 567534, hrt := by decide, hc1 := Block72192.hc1914713, hpExp := Block72192.hpExp914713, ht := by decide },
  { original := ⟨72244, by norm_num⟩, p := 914713, hp := Block72192.hp914713, r := 658079, t := 126891, hrt := by decide, hc1 := Block72192.hc1914713, hpExp := Block72192.hpExp914713, ht := by decide },
  { original := ⟨72245, by norm_num⟩, p := 914713, hp := Block72192.hp914713, r := 878917, t := 220288, hrt := by decide, hc1 := Block72192.hc1914713, hpExp := Block72192.hpExp914713, ht := by decide },
  { original := ⟨72246, by norm_num⟩, p := 914723, hp := Block72192.hp914723, r := 822952, t := 664011, hrt := by decide, hc1 := Block72192.hc1914723, hpExp := Block72192.hpExp914723, ht := by decide },
  { original := ⟨72247, by norm_num⟩, p := 914777, hp := Block72192.hp914777, r := 249762, t := 624667, hrt := by decide, hc1 := Block72192.hc1914777, hpExp := Block72192.hpExp914777, ht := by decide },
  { original := ⟨72248, by norm_num⟩, p := 914777, hp := Block72192.hp914777, r := 423082, t := 99811, hrt := by decide, hc1 := Block72192.hc1914777, hpExp := Block72192.hpExp914777, ht := by decide },
  { original := ⟨72249, by norm_num⟩, p := 914777, hp := Block72192.hp914777, r := 456308, t := 190299, hrt := by decide, hc1 := Block72192.hc1914777, hpExp := Block72192.hpExp914777, ht := by decide },
  { original := ⟨72250, by norm_num⟩, p := 914783, hp := Block72192.hp914783, r := 564525, t := 572961, hrt := by decide, hc1 := Block72192.hc1914783, hpExp := Block72192.hpExp914783, ht := by decide },
  { original := ⟨72251, by norm_num⟩, p := 914789, hp := Block72192.hp914789, r := 76484, t := 602999, hrt := by decide, hc1 := Block72192.hc1914789, hpExp := Block72192.hpExp914789, ht := by decide },
  { original := ⟨72252, by norm_num⟩, p := 914801, hp := Block72192.hp914801, r := 290451, t := 60903, hrt := by decide, hc1 := Block72192.hc1914801, hpExp := Block72192.hpExp914801, ht := by decide },
  { original := ⟨72253, by norm_num⟩, p := 914813, hp := Block72192.hp914813, r := 482287, t := 270514, hrt := by decide, hc1 := Block72192.hc1914813, hpExp := Block72192.hpExp914813, ht := by decide },
  { original := ⟨72254, by norm_num⟩, p := 914813, hp := Block72192.hp914813, r := 514165, t := 409709, hrt := by decide, hc1 := Block72192.hc1914813, hpExp := Block72192.hpExp914813, ht := by decide },
  { original := ⟨72255, by norm_num⟩, p := 914813, hp := Block72192.hp914813, r := 804469, t := 234590, hrt := by decide, hc1 := Block72192.hc1914813, hpExp := Block72192.hpExp914813, ht := by decide },
  { original := ⟨72256, by norm_num⟩, p := 914819, hp := Block72192.hp914819, r := 540912, t := 331214, hrt := by decide, hc1 := Block72192.hc1914819, hpExp := Block72192.hpExp914819, ht := by decide },
  { original := ⟨72257, by norm_num⟩, p := 914843, hp := Block72192.hp914843, r := 326054, t := 661963, hrt := by decide, hc1 := Block72192.hc1914843, hpExp := Block72192.hpExp914843, ht := by decide },
  { original := ⟨72258, by norm_num⟩, p := 914857, hp := Block72192.hp914857, r := 102489, t := 807353, hrt := by decide, hc1 := Block72192.hc1914857, hpExp := Block72192.hpExp914857, ht := by decide },
  { original := ⟨72259, by norm_num⟩, p := 914857, hp := Block72192.hp914857, r := 385256, t := 278122, hrt := by decide, hc1 := Block72192.hc1914857, hpExp := Block72192.hpExp914857, ht := by decide },
  { original := ⟨72260, by norm_num⟩, p := 914857, hp := Block72192.hp914857, r := 684301, t := 744239, hrt := by decide, hc1 := Block72192.hc1914857, hpExp := Block72192.hpExp914857, ht := by decide },
  { original := ⟨72261, by norm_num⟩, p := 914861, hp := Block72192.hp914861, r := 80887, t := 217011, hrt := by decide, hc1 := Block72192.hc1914861, hpExp := Block72192.hpExp914861, ht := by decide },
  { original := ⟨72262, by norm_num⟩, p := 914873, hp := Block72192.hp914873, r := 652438, t := 537577, hrt := by decide, hc1 := Block72192.hc1914873, hpExp := Block72192.hpExp914873, ht := by decide },
  { original := ⟨72263, by norm_num⟩, p := 914891, hp := Block72192.hp914891, r := 635165, t := 117044, hrt := by decide, hc1 := Block72192.hc1914891, hpExp := Block72192.hpExp914891, ht := by decide },
  { original := ⟨72264, by norm_num⟩, p := 914897, hp := Block72192.hp914897, r := 415904, t := 323449, hrt := by decide, hc1 := Block72192.hc1914897, hpExp := Block72192.hpExp914897, ht := by decide },
  { original := ⟨72265, by norm_num⟩, p := 914951, hp := Block72192.hp914951, r := 653845, t := 45297, hrt := by decide, hc1 := Block72192.hc1914951, hpExp := Block72192.hpExp914951, ht := by decide },
  { original := ⟨72266, by norm_num⟩, p := 914971, hp := Block72192.hp914971, r := 171524, t := 641099, hrt := by decide, hc1 := Block72192.hc1914971, hpExp := Block72192.hpExp914971, ht := by decide },
  { original := ⟨72267, by norm_num⟩, p := 914981, hp := Block72192.hp914981, r := 790913, t := 52229, hrt := by decide, hc1 := Block72192.hc1914981, hpExp := Block72192.hpExp914981, ht := by decide },
  { original := ⟨72268, by norm_num⟩, p := 915017, hp := Block72192.hp915017, r := 153581, t := 224681, hrt := by decide, hc1 := Block72192.hc1915017, hpExp := Block72192.hpExp915017, ht := by decide },
  { original := ⟨72269, by norm_num⟩, p := 915029, hp := Block72192.hp915029, r := 211689, t := 106167, hrt := by decide, hc1 := Block72192.hc1915029, hpExp := Block72192.hpExp915029, ht := by decide },
  { original := ⟨72270, by norm_num⟩, p := 915041, hp := Block72192.hp915041, r := 409715, t := 650898, hrt := by decide, hc1 := Block72192.hc1915041, hpExp := Block72192.hpExp915041, ht := by decide },
  { original := ⟨72271, by norm_num⟩, p := 915053, hp := Block72192.hp915053, r := 9849, t := 664003, hrt := by decide, hc1 := Block72192.hc1915053, hpExp := Block72192.hpExp915053, ht := by decide },
  { original := ⟨72272, by norm_num⟩, p := 915067, hp := Block72192.hp915067, r := 140692, t := 637255, hrt := by decide, hc1 := Block72192.hc1915067, hpExp := Block72192.hpExp915067, ht := by decide },
  { original := ⟨72273, by norm_num⟩, p := 915071, hp := Block72192.hp915071, r := 862369, t := 405273, hrt := by decide, hc1 := Block72192.hc1915071, hpExp := Block72192.hpExp915071, ht := by decide },
  { original := ⟨72274, by norm_num⟩, p := 915143, hp := Block72192.hp915143, r := 691422, t := 806260, hrt := by decide, hc1 := Block72192.hc1915143, hpExp := Block72192.hpExp915143, ht := by decide },
  { original := ⟨72275, by norm_num⟩, p := 915181, hp := Block72192.hp915181, r := 156740, t := 779293, hrt := by decide, hc1 := Block72192.hc1915181, hpExp := Block72192.hpExp915181, ht := by decide },
  { original := ⟨72276, by norm_num⟩, p := 915197, hp := Block72192.hp915197, r := 690520, t := 720395, hrt := by decide, hc1 := Block72192.hc1915197, hpExp := Block72192.hpExp915197, ht := by decide },
  { original := ⟨72277, by norm_num⟩, p := 915199, hp := Block72192.hp915199, r := 688485, t := 184933, hrt := by decide, hc1 := Block72192.hc1915199, hpExp := Block72192.hpExp915199, ht := by decide },
  { original := ⟨72278, by norm_num⟩, p := 915203, hp := Block72192.hp915203, r := 117298, t := 654586, hrt := by decide, hc1 := Block72192.hc1915203, hpExp := Block72192.hpExp915203, ht := by decide },
  { original := ⟨72279, by norm_num⟩, p := 915221, hp := Block72192.hp915221, r := 196393, t := 304256, hrt := by decide, hc1 := Block72192.hc1915221, hpExp := Block72192.hpExp915221, ht := by decide },
  { original := ⟨72280, by norm_num⟩, p := 915223, hp := Block72192.hp915223, r := 744716, t := 343013, hrt := by decide, hc1 := Block72192.hc1915223, hpExp := Block72192.hpExp915223, ht := by decide },
  { original := ⟨72281, by norm_num⟩, p := 915247, hp := Block72192.hp915247, r := 603103, t := 193438, hrt := by decide, hc1 := Block72192.hc1915247, hpExp := Block72192.hpExp915247, ht := by decide },
  { original := ⟨72282, by norm_num⟩, p := 915251, hp := Block72192.hp915251, r := 63011, t := 298465, hrt := by decide, hc1 := Block72192.hc1915251, hpExp := Block72192.hpExp915251, ht := by decide },
  { original := ⟨72283, by norm_num⟩, p := 915253, hp := Block72192.hp915253, r := 265853, t := 914953, hrt := by decide, hc1 := Block72192.hc1915253, hpExp := Block72192.hpExp915253, ht := by decide },
  { original := ⟨72284, by norm_num⟩, p := 915259, hp := Block72192.hp915259, r := 192214, t := 161746, hrt := by decide, hc1 := Block72192.hc1915259, hpExp := Block72192.hpExp915259, ht := by decide },
  { original := ⟨72285, by norm_num⟩, p := 915259, hp := Block72192.hp915259, r := 228910, t := 537342, hrt := by decide, hc1 := Block72192.hc1915259, hpExp := Block72192.hpExp915259, ht := by decide },
  { original := ⟨72286, by norm_num⟩, p := 915259, hp := Block72192.hp915259, r := 772981, t := 216171, hrt := by decide, hc1 := Block72192.hc1915259, hpExp := Block72192.hpExp915259, ht := by decide },
  { original := ⟨72287, by norm_num⟩, p := 915301, hp := Block72192.hp915301, r := 457576, t := 262538, hrt := by decide, hc1 := Block72192.hc1915301, hpExp := Block72192.hpExp915301, ht := by decide },
  { original := ⟨72288, by norm_num⟩, p := 915301, hp := Block72192.hp915301, r := 532551, t := 323202, hrt := by decide, hc1 := Block72192.hc1915301, hpExp := Block72192.hpExp915301, ht := by decide },
  { original := ⟨72289, by norm_num⟩, p := 915301, hp := Block72192.hp915301, r := 754947, t := 329561, hrt := by decide, hc1 := Block72192.hc1915301, hpExp := Block72192.hpExp915301, ht := by decide },
  { original := ⟨72290, by norm_num⟩, p := 915311, hp := Block72192.hp915311, r := 596067, t := 771390, hrt := by decide, hc1 := Block72192.hc1915311, hpExp := Block72192.hpExp915311, ht := by decide },
  { original := ⟨72291, by norm_num⟩, p := 915353, hp := Block72192.hp915353, r := 907462, t := 829546, hrt := by decide, hc1 := Block72192.hc1915353, hpExp := Block72192.hpExp915353, ht := by decide },
  { original := ⟨72292, by norm_num⟩, p := 915367, hp := Block72192.hp915367, r := 32781, t := 557569, hrt := by decide, hc1 := Block72192.hc1915367, hpExp := Block72192.hpExp915367, ht := by decide },
  { original := ⟨72293, by norm_num⟩, p := 915379, hp := Block72192.hp915379, r := 124660, t := 206500, hrt := by decide, hc1 := Block72192.hc1915379, hpExp := Block72192.hpExp915379, ht := by decide },
  { original := ⟨72294, by norm_num⟩, p := 915379, hp := Block72192.hp915379, r := 449421, t := 91567, hrt := by decide, hc1 := Block72192.hc1915379, hpExp := Block72192.hpExp915379, ht := by decide },
  { original := ⟨72295, by norm_num⟩, p := 915379, hp := Block72192.hp915379, r := 473279, t := 617312, hrt := by decide, hc1 := Block72192.hc1915379, hpExp := Block72192.hpExp915379, ht := by decide },
  { original := ⟨72296, by norm_num⟩, p := 915437, hp := Block72192.hp915437, r := 77113, t := 567124, hrt := by decide, hc1 := Block72192.hc1915437, hpExp := Block72192.hpExp915437, ht := by decide },
  { original := ⟨72297, by norm_num⟩, p := 915437, hp := Block72192.hp915437, r := 169122, t := 390506, hrt := by decide, hc1 := Block72192.hc1915437, hpExp := Block72192.hpExp915437, ht := by decide },
  { original := ⟨72298, by norm_num⟩, p := 915437, hp := Block72192.hp915437, r := 351967, t := 873244, hrt := by decide, hc1 := Block72192.hc1915437, hpExp := Block72192.hpExp915437, ht := by decide },
  { original := ⟨72299, by norm_num⟩, p := 915451, hp := Block72192.hp915451, r := 337584, t := 217550, hrt := by decide, hc1 := Block72192.hc1915451, hpExp := Block72192.hpExp915451, ht := by decide },
  { original := ⟨72300, by norm_num⟩, p := 915479, hp := Block72192.hp915479, r := 425184, t := 453547, hrt := by decide, hc1 := Block72192.hc1915479, hpExp := Block72192.hpExp915479, ht := by decide },
  { original := ⟨72301, by norm_num⟩, p := 915487, hp := Block72192.hp915487, r := 200368, t := 464801, hrt := by decide, hc1 := Block72192.hc1915487, hpExp := Block72192.hpExp915487, ht := by decide },
  { original := ⟨72302, by norm_num⟩, p := 915487, hp := Block72192.hp915487, r := 678338, t := 32799, hrt := by decide, hc1 := Block72192.hc1915487, hpExp := Block72192.hpExp915487, ht := by decide },
  { original := ⟨72303, by norm_num⟩, p := 915487, hp := Block72192.hp915487, r := 823887, t := 417887, hrt := by decide, hc1 := Block72192.hc1915487, hpExp := Block72192.hpExp915487, ht := by decide },
  { original := ⟨72304, by norm_num⟩, p := 915527, hp := Block72192.hp915527, r := 328697, t := 136709, hrt := by decide, hc1 := Block72192.hc1915527, hpExp := Block72192.hpExp915527, ht := by decide },
  { original := ⟨72305, by norm_num⟩, p := 915527, hp := Block72192.hp915527, r := 419445, t := 53899, hrt := by decide, hc1 := Block72192.hc1915527, hpExp := Block72192.hpExp915527, ht := by decide },
  { original := ⟨72306, by norm_num⟩, p := 915527, hp := Block72192.hp915527, r := 745897, t := 724919, hrt := by decide, hc1 := Block72192.hc1915527, hpExp := Block72192.hpExp915527, ht := by decide },
  { original := ⟨72307, by norm_num⟩, p := 915533, hp := Block72192.hp915533, r := 281243, t := 562846, hrt := by decide, hc1 := Block72192.hc1915533, hpExp := Block72192.hpExp915533, ht := by decide },
  { original := ⟨72308, by norm_num⟩, p := 915547, hp := Block72192.hp915547, r := 701517, t := 450922, hrt := by decide, hc1 := Block72192.hc1915547, hpExp := Block72192.hpExp915547, ht := by decide },
  { original := ⟨72309, by norm_num⟩, p := 915557, hp := Block72192.hp915557, r := 449371, t := 313000, hrt := by decide, hc1 := Block72192.hc1915557, hpExp := Block72192.hpExp915557, ht := by decide },
  { original := ⟨72310, by norm_num⟩, p := 915587, hp := Block72192.hp915587, r := 299629, t := 818863, hrt := by decide, hc1 := Block72192.hc1915587, hpExp := Block72192.hpExp915587, ht := by decide },
  { original := ⟨72311, by norm_num⟩, p := 915587, hp := Block72192.hp915587, r := 328968, t := 238741, hrt := by decide, hc1 := Block72192.hc1915587, hpExp := Block72192.hpExp915587, ht := by decide },
  { original := ⟨72312, by norm_num⟩, p := 915587, hp := Block72192.hp915587, r := 503671, t := 773570, hrt := by decide, hc1 := Block72192.hc1915587, hpExp := Block72192.hpExp915587, ht := by decide },
  { original := ⟨72313, by norm_num⟩, p := 915589, hp := Block72192.hp915589, r := 216796, t := 839676, hrt := by decide, hc1 := Block72192.hc1915589, hpExp := Block72192.hpExp915589, ht := by decide },
  { original := ⟨72314, by norm_num⟩, p := 915601, hp := Block72192.hp915601, r := 245893, t := 783359, hrt := by decide, hc1 := Block72192.hc1915601, hpExp := Block72192.hpExp915601, ht := by decide },
  { original := ⟨72315, by norm_num⟩, p := 915611, hp := Block72192.hp915611, r := 695571, t := 547337, hrt := by decide, hc1 := Block72192.hc1915611, hpExp := Block72192.hpExp915611, ht := by decide },
  { original := ⟨72316, by norm_num⟩, p := 915623, hp := Block72192.hp915623, r := 749866, t := 92113, hrt := by decide, hc1 := Block72192.hc1915623, hpExp := Block72192.hpExp915623, ht := by decide },
  { original := ⟨72317, by norm_num⟩, p := 915659, hp := Block72192.hp915659, r := 378051, t := 32969, hrt := by decide, hc1 := Block72192.hc1915659, hpExp := Block72192.hpExp915659, ht := by decide },
  { original := ⟨72318, by norm_num⟩, p := 915697, hp := Block72192.hp915697, r := 115769, t := 788818, hrt := by decide, hc1 := Block72192.hc1915697, hpExp := Block72192.hpExp915697, ht := by decide },
  { original := ⟨72319, by norm_num⟩, p := 915697, hp := Block72192.hp915697, r := 174344, t := 898552, hrt := by decide, hc1 := Block72192.hc1915697, hpExp := Block72192.hpExp915697, ht := by decide },
  { original := ⟨72320, by norm_num⟩, p := 915697, hp := Block72192.hp915697, r := 426676, t := 144024, hrt := by decide, hc1 := Block72192.hc1915697, hpExp := Block72192.hpExp915697, ht := by decide },
  { original := ⟨72321, by norm_num⟩, p := 915703, hp := Block72192.hp915703, r := 724789, t := 253328, hrt := by decide, hc1 := Block72192.hc1915703, hpExp := Block72192.hpExp915703, ht := by decide },
  { original := ⟨72322, by norm_num⟩, p := 915731, hp := Block72192.hp915731, r := 145900, t := 85654, hrt := by decide, hc1 := Block72192.hc1915731, hpExp := Block72192.hpExp915731, ht := by decide },
  { original := ⟨72323, by norm_num⟩, p := 915737, hp := Block72192.hp915737, r := 62091, t := 710202, hrt := by decide, hc1 := Block72192.hc1915737, hpExp := Block72192.hpExp915737, ht := by decide },
  { original := ⟨72324, by norm_num⟩, p := 915757, hp := Block72192.hp915757, r := 460141, t := 287609, hrt := by decide, hc1 := Block72192.hc1915757, hpExp := Block72192.hpExp915757, ht := by decide },
  { original := ⟨72325, by norm_num⟩, p := 915763, hp := Block72192.hp915763, r := 400525, t := 505756, hrt := by decide, hc1 := Block72192.hc1915763, hpExp := Block72192.hpExp915763, ht := by decide },
  { original := ⟨72326, by norm_num⟩, p := 915763, hp := Block72192.hp915763, r := 467616, t := 450683, hrt := by decide, hc1 := Block72192.hc1915763, hpExp := Block72192.hpExp915763, ht := by decide },
  { original := ⟨72327, by norm_num⟩, p := 915763, hp := Block72192.hp915763, r := 776869, t := 875087, hrt := by decide, hc1 := Block72192.hc1915763, hpExp := Block72192.hpExp915763, ht := by decide },
  { original := ⟨72328, by norm_num⟩, p := 915769, hp := Block72192.hp915769, r := 434902, t := 390116, hrt := by decide, hc1 := Block72192.hc1915769, hpExp := Block72192.hpExp915769, ht := by decide },
  { original := ⟨72329, by norm_num⟩, p := 915799, hp := Block72192.hp915799, r := 6626, t := 412833, hrt := by decide, hc1 := Block72192.hc1915799, hpExp := Block72192.hpExp915799, ht := by decide },
  { original := ⟨72330, by norm_num⟩, p := 915799, hp := Block72192.hp915799, r := 749232, t := 836073, hrt := by decide, hc1 := Block72192.hc1915799, hpExp := Block72192.hpExp915799, ht := by decide },
  { original := ⟨72331, by norm_num⟩, p := 915799, hp := Block72192.hp915799, r := 805602, t := 582692, hrt := by decide, hc1 := Block72192.hc1915799, hpExp := Block72192.hpExp915799, ht := by decide },
  { original := ⟨72332, by norm_num⟩, p := 915839, hp := Block72192.hp915839, r := 724831, t := 93564, hrt := by decide, hc1 := Block72192.hc1915839, hpExp := Block72192.hpExp915839, ht := by decide },
  { original := ⟨72333, by norm_num⟩, p := 915839, hp := Block72192.hp915839, r := 827685, t := 601783, hrt := by decide, hc1 := Block72192.hc1915839, hpExp := Block72192.hpExp915839, ht := by decide },
  { original := ⟨72334, by norm_num⟩, p := 915839, hp := Block72192.hp915839, r := 830595, t := 220492, hrt := by decide, hc1 := Block72192.hc1915839, hpExp := Block72192.hpExp915839, ht := by decide },
  { original := ⟨72335, by norm_num⟩, p := 915851, hp := Block72192.hp915851, r := 709174, t := 513183, hrt := by decide, hc1 := Block72192.hc1915851, hpExp := Block72192.hpExp915851, ht := by decide },
  { original := ⟨72336, by norm_num⟩, p := 915869, hp := Block72192.hp915869, r := 229248, t := 900783, hrt := by decide, hc1 := Block72192.hc1915869, hpExp := Block72192.hpExp915869, ht := by decide },
  { original := ⟨72337, by norm_num⟩, p := 915881, hp := Block72192.hp915881, r := 119111, t := 291442, hrt := by decide, hc1 := Block72192.hc1915881, hpExp := Block72192.hpExp915881, ht := by decide },
  { original := ⟨72338, by norm_num⟩, p := 915881, hp := Block72192.hp915881, r := 511741, t := 477260, hrt := by decide, hc1 := Block72192.hc1915881, hpExp := Block72192.hpExp915881, ht := by decide },
  { original := ⟨72339, by norm_num⟩, p := 915881, hp := Block72192.hp915881, r := 677536, t := 147179, hrt := by decide, hc1 := Block72192.hc1915881, hpExp := Block72192.hpExp915881, ht := by decide },
  { original := ⟨72340, by norm_num⟩, p := 915917, hp := Block72192.hp915917, r := 100315, t := 307703, hrt := by decide, hc1 := Block72192.hc1915917, hpExp := Block72192.hpExp915917, ht := by decide },
  { original := ⟨72341, by norm_num⟩, p := 915917, hp := Block72192.hp915917, r := 324703, t := 851928, hrt := by decide, hc1 := Block72192.hc1915917, hpExp := Block72192.hpExp915917, ht := by decide },
  { original := ⟨72342, by norm_num⟩, p := 915917, hp := Block72192.hp915917, r := 756335, t := 672203, hrt := by decide, hc1 := Block72192.hc1915917, hpExp := Block72192.hpExp915917, ht := by decide },
  { original := ⟨72343, by norm_num⟩, p := 915947, hp := Block72192.hp915947, r := 842594, t := 713296, hrt := by decide, hc1 := Block72192.hc1915947, hpExp := Block72192.hpExp915947, ht := by decide },
  { original := ⟨72344, by norm_num⟩, p := 915949, hp := Block72192.hp915949, r := 72164, t := 203106, hrt := by decide, hc1 := Block72192.hc1915949, hpExp := Block72192.hpExp915949, ht := by decide },
  { original := ⟨72345, by norm_num⟩, p := 915949, hp := Block72192.hp915949, r := 204064, t := 585699, hrt := by decide, hc1 := Block72192.hc1915949, hpExp := Block72192.hpExp915949, ht := by decide },
  { original := ⟨72346, by norm_num⟩, p := 915949, hp := Block72192.hp915949, r := 337366, t := 127144, hrt := by decide, hc1 := Block72192.hc1915949, hpExp := Block72192.hpExp915949, ht := by decide },
  { original := ⟨72347, by norm_num⟩, p := 915961, hp := Block72192.hp915961, r := 133292, t := 300089, hrt := by decide, hc1 := Block72192.hc1915961, hpExp := Block72192.hpExp915961, ht := by decide },
  { original := ⟨72348, by norm_num⟩, p := 915961, hp := Block72192.hp915961, r := 653378, t := 109481, hrt := by decide, hc1 := Block72192.hc1915961, hpExp := Block72192.hpExp915961, ht := by decide },
  { original := ⟨72349, by norm_num⟩, p := 915961, hp := Block72192.hp915961, r := 706570, t := 506391, hrt := by decide, hc1 := Block72192.hc1915961, hpExp := Block72192.hpExp915961, ht := by decide },
  { original := ⟨72350, by norm_num⟩, p := 915973, hp := Block72192.hp915973, r := 37158, t := 350960, hrt := by decide, hc1 := Block72192.hc1915973, hpExp := Block72192.hpExp915973, ht := by decide },
  { original := ⟨72351, by norm_num⟩, p := 915991, hp := Block72192.hp915991, r := 76708, t := 40892, hrt := by decide, hc1 := Block72192.hc1915991, hpExp := Block72192.hpExp915991, ht := by decide },
  { original := ⟨72352, by norm_num⟩, p := 916061, hp := Block72192.hp916061, r := 262936, t := 459731, hrt := by decide, hc1 := Block72192.hc1916061, hpExp := Block72192.hpExp916061, ht := by decide },
  { original := ⟨72353, by norm_num⟩, p := 916073, hp := Block72192.hp916073, r := 507463, t := 807838, hrt := by decide, hc1 := Block72192.hc1916073, hpExp := Block72192.hpExp916073, ht := by decide },
  { original := ⟨72354, by norm_num⟩, p := 916099, hp := Block72192.hp916099, r := 702066, t := 487924, hrt := by decide, hc1 := Block72192.hc1916099, hpExp := Block72192.hpExp916099, ht := by decide },
  { original := ⟨72355, by norm_num⟩, p := 916103, hp := Block72192.hp916103, r := 92759, t := 109686, hrt := by decide, hc1 := Block72192.hc1916103, hpExp := Block72192.hpExp916103, ht := by decide },
  { original := ⟨72356, by norm_num⟩, p := 916103, hp := Block72192.hp916103, r := 102698, t := 37777, hrt := by decide, hc1 := Block72192.hc1916103, hpExp := Block72192.hpExp916103, ht := by decide },
  { original := ⟨72357, by norm_num⟩, p := 916103, hp := Block72192.hp916103, r := 162431, t := 768640, hrt := by decide, hc1 := Block72192.hc1916103, hpExp := Block72192.hpExp916103, ht := by decide },
  { original := ⟨72358, by norm_num⟩, p := 916121, hp := Block72192.hp916121, r := 26878, t := 813100, hrt := by decide, hc1 := Block72192.hc1916121, hpExp := Block72192.hpExp916121, ht := by decide },
  { original := ⟨72359, by norm_num⟩, p := 916121, hp := Block72192.hp916121, r := 402015, t := 369852, hrt := by decide, hc1 := Block72192.hc1916121, hpExp := Block72192.hpExp916121, ht := by decide },
  { original := ⟨72360, by norm_num⟩, p := 916121, hp := Block72192.hp916121, r := 892278, t := 649290, hrt := by decide, hc1 := Block72192.hc1916121, hpExp := Block72192.hpExp916121, ht := by decide },
  { original := ⟨72361, by norm_num⟩, p := 916127, hp := Block72192.hp916127, r := 175092, t := 314553, hrt := by decide, hc1 := Block72192.hc1916127, hpExp := Block72192.hpExp916127, ht := by decide },
  { original := ⟨72362, by norm_num⟩, p := 916129, hp := Block72192.hp916129, r := 333356, t := 134224, hrt := by decide, hc1 := Block72192.hc1916129, hpExp := Block72192.hpExp916129, ht := by decide },
  { original := ⟨72363, by norm_num⟩, p := 916129, hp := Block72192.hp916129, r := 544697, t := 124674, hrt := by decide, hc1 := Block72192.hc1916129, hpExp := Block72192.hpExp916129, ht := by decide },
  { original := ⟨72364, by norm_num⟩, p := 916129, hp := Block72192.hp916129, r := 765133, t := 657231, hrt := by decide, hc1 := Block72192.hc1916129, hpExp := Block72192.hpExp916129, ht := by decide },
  { original := ⟨72365, by norm_num⟩, p := 916141, hp := Block72192.hp916141, r := 40757, t := 755193, hrt := by decide, hc1 := Block72192.hc1916141, hpExp := Block72192.hpExp916141, ht := by decide },
  { original := ⟨72366, by norm_num⟩, p := 916177, hp := Block72192.hp916177, r := 621614, t := 461895, hrt := by decide, hc1 := Block72192.hc1916177, hpExp := Block72192.hpExp916177, ht := by decide },
  { original := ⟨72367, by norm_num⟩, p := 916183, hp := Block72192.hp916183, r := 164907, t := 752149, hrt := by decide, hc1 := Block72192.hc1916183, hpExp := Block72192.hpExp916183, ht := by decide },
  { original := ⟨72368, by norm_num⟩, p := 916183, hp := Block72192.hp916183, r := 413381, t := 782757, hrt := by decide, hc1 := Block72192.hc1916183, hpExp := Block72192.hpExp916183, ht := by decide },
  { original := ⟨72369, by norm_num⟩, p := 916183, hp := Block72192.hp916183, r := 884365, t := 297460, hrt := by decide, hc1 := Block72192.hc1916183, hpExp := Block72192.hpExp916183, ht := by decide },
  { original := ⟨72370, by norm_num⟩, p := 916187, hp := Block72192.hp916187, r := 710698, t := 873719, hrt := by decide, hc1 := Block72192.hc1916187, hpExp := Block72192.hpExp916187, ht := by decide },
  { original := ⟨72371, by norm_num⟩, p := 916189, hp := Block72192.hp916189, r := 132223, t := 597575, hrt := by decide, hc1 := Block72192.hc1916189, hpExp := Block72192.hpExp916189, ht := by decide },
  { original := ⟨72372, by norm_num⟩, p := 916189, hp := Block72192.hp916189, r := 434318, t := 725884, hrt := by decide, hc1 := Block72192.hc1916189, hpExp := Block72192.hpExp916189, ht := by decide },
  { original := ⟨72373, by norm_num⟩, p := 916189, hp := Block72192.hp916189, r := 798948, t := 508919, hrt := by decide, hc1 := Block72192.hc1916189, hpExp := Block72192.hpExp916189, ht := by decide },
  { original := ⟨72374, by norm_num⟩, p := 916213, hp := Block72192.hp916213, r := 497801, t := 318763, hrt := by decide, hc1 := Block72192.hc1916213, hpExp := Block72192.hpExp916213, ht := by decide },
  { original := ⟨72375, by norm_num⟩, p := 916217, hp := Block72192.hp916217, r := 534007, t := 453262, hrt := by decide, hc1 := Block72192.hc1916217, hpExp := Block72192.hpExp916217, ht := by decide },
  { original := ⟨72376, by norm_num⟩, p := 916217, hp := Block72192.hp916217, r := 633956, t := 392889, hrt := by decide, hc1 := Block72192.hc1916217, hpExp := Block72192.hpExp916217, ht := by decide },
  { original := ⟨72377, by norm_num⟩, p := 916217, hp := Block72192.hp916217, r := 861282, t := 70066, hrt := by decide, hc1 := Block72192.hc1916217, hpExp := Block72192.hpExp916217, ht := by decide },
  { original := ⟨72378, by norm_num⟩, p := 916259, hp := Block72192.hp916259, r := 273642, t := 431206, hrt := by decide, hc1 := Block72192.hc1916259, hpExp := Block72192.hpExp916259, ht := by decide },
  { original := ⟨72379, by norm_num⟩, p := 916291, hp := Block72192.hp916291, r := 118666, t := 503955, hrt := by decide, hc1 := Block72192.hc1916291, hpExp := Block72192.hpExp916291, ht := by decide },
  { original := ⟨72380, by norm_num⟩, p := 916291, hp := Block72192.hp916291, r := 703387, t := 701128, hrt := by decide, hc1 := Block72192.hc1916291, hpExp := Block72192.hpExp916291, ht := by decide },
  { original := ⟨72381, by norm_num⟩, p := 916291, hp := Block72192.hp916291, r := 887416, t := 627499, hrt := by decide, hc1 := Block72192.hc1916291, hpExp := Block72192.hpExp916291, ht := by decide },
  { original := ⟨72382, by norm_num⟩, p := 916319, hp := Block72192.hp916319, r := 323888, t := 878415, hrt := by decide, hc1 := Block72192.hc1916319, hpExp := Block72192.hpExp916319, ht := by decide },
  { original := ⟨72383, by norm_num⟩, p := 916319, hp := Block72192.hp916319, r := 706936, t := 899538, hrt := by decide, hc1 := Block72192.hc1916319, hpExp := Block72192.hpExp916319, ht := by decide },
  { original := ⟨72384, by norm_num⟩, p := 916319, hp := Block72192.hp916319, r := 887999, t := 54685, hrt := by decide, hc1 := Block72192.hc1916319, hpExp := Block72192.hpExp916319, ht := by decide },
  { original := ⟨72385, by norm_num⟩, p := 916337, hp := Block72192.hp916337, r := 867596, t := 235050, hrt := by decide, hc1 := Block72192.hc1916337, hpExp := Block72192.hpExp916337, ht := by decide },
  { original := ⟨72386, by norm_num⟩, p := 916339, hp := Block72192.hp916339, r := 809057, t := 303668, hrt := by decide, hc1 := Block72192.hc1916339, hpExp := Block72192.hpExp916339, ht := by decide },
  { original := ⟨72387, by norm_num⟩, p := 916387, hp := Block72192.hp916387, r := 839773, t := 136763, hrt := by decide, hc1 := Block72192.hc1916387, hpExp := Block72192.hpExp916387, ht := by decide },
  { original := ⟨72388, by norm_num⟩, p := 916411, hp := Block72192.hp916411, r := 450112, t := 246778, hrt := by decide, hc1 := Block72192.hc1916411, hpExp := Block72192.hpExp916411, ht := by decide },
  { original := ⟨72389, by norm_num⟩, p := 916417, hp := Block72192.hp916417, r := 131744, t := 156627, hrt := by decide, hc1 := Block72192.hc1916417, hpExp := Block72192.hpExp916417, ht := by decide },
  { original := ⟨72390, by norm_num⟩, p := 916441, hp := Block72192.hp916441, r := 323235, t := 454926, hrt := by decide, hc1 := Block72192.hc1916441, hpExp := Block72192.hpExp916441, ht := by decide },
  { original := ⟨72391, by norm_num⟩, p := 916451, hp := Block72192.hp916451, r := 402263, t := 450405, hrt := by decide, hc1 := Block72192.hc1916451, hpExp := Block72192.hpExp916451, ht := by decide },
  { original := ⟨72392, by norm_num⟩, p := 916477, hp := Block72192.hp916477, r := 183795, t := 358803, hrt := by decide, hc1 := Block72192.hc1916477, hpExp := Block72192.hpExp916477, ht := by decide },
  { original := ⟨72393, by norm_num⟩, p := 916477, hp := Block72192.hp916477, r := 375558, t := 865377, hrt := by decide, hc1 := Block72192.hc1916477, hpExp := Block72192.hpExp916477, ht := by decide },
  { original := ⟨72394, by norm_num⟩, p := 916477, hp := Block72192.hp916477, r := 459271, t := 608774, hrt := by decide, hc1 := Block72192.hc1916477, hpExp := Block72192.hpExp916477, ht := by decide },
  { original := ⟨72395, by norm_num⟩, p := 916507, hp := Block72192.hp916507, r := 132202, t := 699649, hrt := by decide, hc1 := Block72192.hc1916507, hpExp := Block72192.hpExp916507, ht := by decide },
  { original := ⟨72396, by norm_num⟩, p := 916507, hp := Block72192.hp916507, r := 694728, t := 106853, hrt := by decide, hc1 := Block72192.hc1916507, hpExp := Block72192.hpExp916507, ht := by decide },
  { original := ⟨72397, by norm_num⟩, p := 916507, hp := Block72192.hp916507, r := 781131, t := 110005, hrt := by decide, hc1 := Block72192.hc1916507, hpExp := Block72192.hpExp916507, ht := by decide },
  { original := ⟨72398, by norm_num⟩, p := 916561, hp := Block72192.hp916561, r := 397090, t := 546157, hrt := by decide, hc1 := Block72192.hc1916561, hpExp := Block72192.hpExp916561, ht := by decide },
  { original := ⟨72399, by norm_num⟩, p := 916561, hp := Block72192.hp916561, r := 432780, t := 278904, hrt := by decide, hc1 := Block72192.hc1916561, hpExp := Block72192.hpExp916561, ht := by decide },
  { original := ⟨72400, by norm_num⟩, p := 916561, hp := Block72192.hp916561, r := 573136, t := 91500, hrt := by decide, hc1 := Block72192.hc1916561, hpExp := Block72192.hpExp916561, ht := by decide },
  { original := ⟨72401, by norm_num⟩, p := 916571, hp := Block72192.hp916571, r := 589543, t := 851730, hrt := by decide, hc1 := Block72192.hc1916571, hpExp := Block72192.hpExp916571, ht := by decide },
  { original := ⟨72402, by norm_num⟩, p := 916583, hp := Block72192.hp916583, r := 47730, t := 398796, hrt := by decide, hc1 := Block72192.hc1916583, hpExp := Block72192.hpExp916583, ht := by decide },
  { original := ⟨72403, by norm_num⟩, p := 916583, hp := Block72192.hp916583, r := 617605, t := 851304, hrt := by decide, hc1 := Block72192.hc1916583, hpExp := Block72192.hpExp916583, ht := by decide },
  { original := ⟨72404, by norm_num⟩, p := 916583, hp := Block72192.hp916583, r := 677497, t := 583066, hrt := by decide, hc1 := Block72192.hc1916583, hpExp := Block72192.hpExp916583, ht := by decide },
  { original := ⟨72405, by norm_num⟩, p := 916613, hp := Block72192.hp916613, r := 301047, t := 259679, hrt := by decide, hc1 := Block72192.hc1916613, hpExp := Block72192.hpExp916613, ht := by decide },
  { original := ⟨72406, by norm_num⟩, p := 916621, hp := Block72192.hp916621, r := 97476, t := 214643, hrt := by decide, hc1 := Block72192.hc1916621, hpExp := Block72192.hpExp916621, ht := by decide },
  { original := ⟨72407, by norm_num⟩, p := 916649, hp := Block72192.hp916649, r := 455691, t := 103362, hrt := by decide, hc1 := Block72192.hc1916649, hpExp := Block72192.hpExp916649, ht := by decide },
  { original := ⟨72408, by norm_num⟩, p := 916649, hp := Block72192.hp916649, r := 756081, t := 495826, hrt := by decide, hc1 := Block72192.hc1916649, hpExp := Block72192.hpExp916649, ht := by decide },
  { original := ⟨72409, by norm_num⟩, p := 916649, hp := Block72192.hp916649, r := 782602, t := 317461, hrt := by decide, hc1 := Block72192.hc1916649, hpExp := Block72192.hpExp916649, ht := by decide },
  { original := ⟨72410, by norm_num⟩, p := 916651, hp := Block72192.hp916651, r := 277266, t := 876382, hrt := by decide, hc1 := Block72192.hc1916651, hpExp := Block72192.hpExp916651, ht := by decide },
  { original := ⟨72411, by norm_num⟩, p := 916679, hp := Block72192.hp916679, r := 28472, t := 212317, hrt := by decide, hc1 := Block72192.hc1916679, hpExp := Block72192.hpExp916679, ht := by decide },
  { original := ⟨72412, by norm_num⟩, p := 916679, hp := Block72192.hp916679, r := 333355, t := 608579, hrt := by decide, hc1 := Block72192.hc1916679, hpExp := Block72192.hpExp916679, ht := by decide },
  { original := ⟨72413, by norm_num⟩, p := 916679, hp := Block72192.hp916679, r := 504338, t := 95783, hrt := by decide, hc1 := Block72192.hc1916679, hpExp := Block72192.hpExp916679, ht := by decide },
  { original := ⟨72414, by norm_num⟩, p := 916733, hp := Block72192.hp916733, r := 716026, t := 80756, hrt := by decide, hc1 := Block72192.hc1916733, hpExp := Block72192.hpExp916733, ht := by decide },
  { original := ⟨72415, by norm_num⟩, p := 916781, hp := Block72192.hp916781, r := 85193, t := 581651, hrt := by decide, hc1 := Block72192.hc1916781, hpExp := Block72192.hpExp916781, ht := by decide },
  { original := ⟨72416, by norm_num⟩, p := 916781, hp := Block72192.hp916781, r := 237342, t := 455700, hrt := by decide, hc1 := Block72192.hc1916781, hpExp := Block72192.hpExp916781, ht := by decide },
  { original := ⟨72417, by norm_num⟩, p := 916781, hp := Block72192.hp916781, r := 540156, t := 796211, hrt := by decide, hc1 := Block72192.hc1916781, hpExp := Block72192.hpExp916781, ht := by decide },
  { original := ⟨72418, by norm_num⟩, p := 916787, hp := Block72192.hp916787, r := 576233, t := 499217, hrt := by decide, hc1 := Block72192.hc1916787, hpExp := Block72192.hpExp916787, ht := by decide },
  { original := ⟨72419, by norm_num⟩, p := 916837, hp := Block72192.hp916837, r := 385853, t := 104094, hrt := by decide, hc1 := Block72192.hc1916837, hpExp := Block72192.hpExp916837, ht := by decide },
  { original := ⟨72420, by norm_num⟩, p := 916913, hp := Block72192.hp916913, r := 163363, t := 641263, hrt := by decide, hc1 := Block72192.hc1916913, hpExp := Block72192.hpExp916913, ht := by decide },
  { original := ⟨72421, by norm_num⟩, p := 916931, hp := Block72192.hp916931, r := 457721, t := 301907, hrt := by decide, hc1 := Block72192.hc1916931, hpExp := Block72192.hpExp916931, ht := by decide },
  { original := ⟨72422, by norm_num⟩, p := 916931, hp := Block72192.hp916931, r := 729165, t := 105367, hrt := by decide, hc1 := Block72192.hc1916931, hpExp := Block72192.hpExp916931, ht := by decide },
  { original := ⟨72423, by norm_num⟩, p := 916931, hp := Block72192.hp916931, r := 789049, t := 509657, hrt := by decide, hc1 := Block72192.hc1916931, hpExp := Block72192.hpExp916931, ht := by decide },
  { original := ⟨72424, by norm_num⟩, p := 916939, hp := Block72192.hp916939, r := 350368, t := 133017, hrt := by decide, hc1 := Block72192.hc1916939, hpExp := Block72192.hpExp916939, ht := by decide },
  { original := ⟨72425, by norm_num⟩, p := 916939, hp := Block72192.hp916939, r := 464045, t := 134827, hrt := by decide, hc1 := Block72192.hc1916939, hpExp := Block72192.hpExp916939, ht := by decide },
  { original := ⟨72426, by norm_num⟩, p := 916939, hp := Block72192.hp916939, r := 556290, t := 649095, hrt := by decide, hc1 := Block72192.hc1916939, hpExp := Block72192.hpExp916939, ht := by decide },
  { original := ⟨72427, by norm_num⟩, p := 916973, hp := Block72192.hp916973, r := 106453, t := 560578, hrt := by decide, hc1 := Block72192.hc1916973, hpExp := Block72192.hpExp916973, ht := by decide },
  { original := ⟨72428, by norm_num⟩, p := 916973, hp := Block72192.hp916973, r := 464226, t := 905449, hrt := by decide, hc1 := Block72192.hc1916973, hpExp := Block72192.hpExp916973, ht := by decide },
  { original := ⟨72429, by norm_num⟩, p := 916973, hp := Block72192.hp916973, r := 624563, t := 367919, hrt := by decide, hc1 := Block72192.hc1916973, hpExp := Block72192.hpExp916973, ht := by decide },
  { original := ⟨72430, by norm_num⟩, p := 916999, hp := Block72192.hp916999, r := 661565, t := 563911, hrt := by decide, hc1 := Block72192.hc1916999, hpExp := Block72192.hpExp916999, ht := by decide },
  { original := ⟨72431, by norm_num⟩, p := 917003, hp := Block72192.hp917003, r := 889341, t := 3575, hrt := by decide, hc1 := Block72192.hc1917003, hpExp := Block72192.hpExp917003, ht := by decide },
  { original := ⟨72432, by norm_num⟩, p := 917039, hp := Block72192.hp917039, r := 518082, t := 567732, hrt := by decide, hc1 := Block72192.hc1917039, hpExp := Block72192.hpExp917039, ht := by decide },
  { original := ⟨72433, by norm_num⟩, p := 917051, hp := Block72192.hp917051, r := 163480, t := 831320, hrt := by decide, hc1 := Block72192.hc1917051, hpExp := Block72192.hpExp917051, ht := by decide },
  { original := ⟨72434, by norm_num⟩, p := 917051, hp := Block72192.hp917051, r := 233446, t := 862920, hrt := by decide, hc1 := Block72192.hc1917051, hpExp := Block72192.hpExp917051, ht := by decide },
  { original := ⟨72435, by norm_num⟩, p := 917051, hp := Block72192.hp917051, r := 670572, t := 139862, hrt := by decide, hc1 := Block72192.hc1917051, hpExp := Block72192.hpExp917051, ht := by decide },
  { original := ⟨72436, by norm_num⟩, p := 917053, hp := Block72192.hp917053, r := 589261, t := 756522, hrt := by decide, hc1 := Block72192.hc1917053, hpExp := Block72192.hpExp917053, ht := by decide },
  { original := ⟨72437, by norm_num⟩, p := 917083, hp := Block72192.hp917083, r := 111498, t := 392708, hrt := by decide, hc1 := Block72192.hc1917083, hpExp := Block72192.hpExp917083, ht := by decide },
  { original := ⟨72438, by norm_num⟩, p := 917089, hp := Block72192.hp917089, r := 837335, t := 895685, hrt := by decide, hc1 := Block72192.hc1917089, hpExp := Block72192.hpExp917089, ht := by decide },
  { original := ⟨72439, by norm_num⟩, p := 917093, hp := Block72192.hp917093, r := 814072, t := 832666, hrt := by decide, hc1 := Block72192.hc1917093, hpExp := Block72192.hpExp917093, ht := by decide },
  { original := ⟨72440, by norm_num⟩, p := 917113, hp := Block72192.hp917113, r := 103663, t := 161106, hrt := by decide, hc1 := Block72192.hc1917113, hpExp := Block72192.hpExp917113, ht := by decide },
  { original := ⟨72441, by norm_num⟩, p := 917123, hp := Block72192.hp917123, r := 169906, t := 586453, hrt := by decide, hc1 := Block72192.hc1917123, hpExp := Block72192.hpExp917123, ht := by decide },
  { original := ⟨72442, by norm_num⟩, p := 917159, hp := Block72192.hp917159, r := 561392, t := 604337, hrt := by decide, hc1 := Block72192.hc1917159, hpExp := Block72192.hpExp917159, ht := by decide },
  { original := ⟨72443, by norm_num⟩, p := 917159, hp := Block72192.hp917159, r := 647478, t := 85741, hrt := by decide, hc1 := Block72192.hc1917159, hpExp := Block72192.hpExp917159, ht := by decide },
  { original := ⟨72444, by norm_num⟩, p := 917159, hp := Block72192.hp917159, r := 736580, t := 227081, hrt := by decide, hc1 := Block72192.hc1917159, hpExp := Block72192.hpExp917159, ht := by decide },
  { original := ⟨72445, by norm_num⟩, p := 917227, hp := Block72192.hp917227, r := 102732, t := 490156, hrt := by decide, hc1 := Block72192.hc1917227, hpExp := Block72192.hpExp917227, ht := by decide },
  { original := ⟨72446, by norm_num⟩, p := 917239, hp := Block72192.hp917239, r := 202389, t := 785406, hrt := by decide, hc1 := Block72192.hc1917239, hpExp := Block72192.hpExp917239, ht := by decide },
  { original := ⟨72447, by norm_num⟩, p := 917239, hp := Block72192.hp917239, r := 300727, t := 865443, hrt := by decide, hc1 := Block72192.hc1917239, hpExp := Block72192.hpExp917239, ht := by decide },
  { original := ⟨72448, by norm_num⟩, p := 917239, hp := Block72192.hp917239, r := 827897, t := 183629, hrt := by decide, hc1 := Block72192.hc1917239, hpExp := Block72192.hpExp917239, ht := by decide },
  { original := ⟨72449, by norm_num⟩, p := 917251, hp := Block72192.hp917251, r := 269063, t := 756541, hrt := by decide, hc1 := Block72192.hc1917251, hpExp := Block72192.hpExp917251, ht := by decide },
  { original := ⟨72450, by norm_num⟩, p := 917251, hp := Block72192.hp917251, r := 487363, t := 245584, hrt := by decide, hc1 := Block72192.hc1917251, hpExp := Block72192.hpExp917251, ht := by decide },
  { original := ⟨72451, by norm_num⟩, p := 917251, hp := Block72192.hp917251, r := 576166, t := 832377, hrt := by decide, hc1 := Block72192.hc1917251, hpExp := Block72192.hpExp917251, ht := by decide },
  { original := ⟨72452, by norm_num⟩, p := 917317, hp := Block72192.hp917317, r := 613301, t := 774312, hrt := by decide, hc1 := Block72192.hc1917317, hpExp := Block72192.hpExp917317, ht := by decide },
  { original := ⟨72453, by norm_num⟩, p := 917327, hp := Block72192.hp917327, r := 570304, t := 625996, hrt := by decide, hc1 := Block72192.hc1917327, hpExp := Block72192.hpExp917327, ht := by decide },
  { original := ⟨72454, by norm_num⟩, p := 917333, hp := Block72192.hp917333, r := 308065, t := 289071, hrt := by decide, hc1 := Block72192.hc1917333, hpExp := Block72192.hpExp917333, ht := by decide },
  { original := ⟨72455, by norm_num⟩, p := 917363, hp := Block72192.hp917363, r := 458543, t := 657180, hrt := by decide, hc1 := Block72192.hc1917363, hpExp := Block72192.hpExp917363, ht := by decide },
  { original := ⟨72456, by norm_num⟩, p := 917407, hp := Block72192.hp917407, r := 72672, t := 512177, hrt := by decide, hc1 := Block72192.hc1917407, hpExp := Block72192.hpExp917407, ht := by decide },
  { original := ⟨72457, by norm_num⟩, p := 917407, hp := Block72192.hp917407, r := 653339, t := 174531, hrt := by decide, hc1 := Block72192.hc1917407, hpExp := Block72192.hpExp917407, ht := by decide },
  { original := ⟨72458, by norm_num⟩, p := 917407, hp := Block72192.hp917407, r := 788749, t := 230699, hrt := by decide, hc1 := Block72192.hc1917407, hpExp := Block72192.hpExp917407, ht := by decide },
  { original := ⟨72459, by norm_num⟩, p := 917443, hp := Block72192.hp917443, r := 595800, t := 415856, hrt := by decide, hc1 := Block72192.hc1917443, hpExp := Block72192.hpExp917443, ht := by decide },
  { original := ⟨72460, by norm_num⟩, p := 917461, hp := Block72192.hp917461, r := 603403, t := 398403, hrt := by decide, hc1 := Block72192.hc1917461, hpExp := Block72192.hpExp917461, ht := by decide },
  { original := ⟨72461, by norm_num⟩, p := 917471, hp := Block72192.hp917471, r := 271549, t := 698647, hrt := by decide, hc1 := Block72192.hc1917471, hpExp := Block72192.hpExp917471, ht := by decide },
  { original := ⟨72462, by norm_num⟩, p := 917471, hp := Block72192.hp917471, r := 737534, t := 911068, hrt := by decide, hc1 := Block72192.hc1917471, hpExp := Block72192.hpExp917471, ht := by decide },
  { original := ⟨72463, by norm_num⟩, p := 917471, hp := Block72192.hp917471, r := 860902, t := 225227, hrt := by decide, hc1 := Block72192.hc1917471, hpExp := Block72192.hpExp917471, ht := by decide },
  { original := ⟨72464, by norm_num⟩, p := 917503, hp := Block72192.hp917503, r := 458577, t := 36063, hrt := by decide, hc1 := Block72192.hc1917503, hpExp := Block72192.hpExp917503, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime72192 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert72192 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert72192_original : CertSeq 72192 cert72192 := by intro i; fin_cases i <;> rfl

theorem cert72192_rawRoot (i : Fin 256) : rawEval (cert72192 i).p (cert72192 i).r = 0 := by
  exact cert_rawRoot (cert72192 i)

@[simp] theorem prime72192_absNorm (i : Fin 256) :
    (prime72192 i).asIdeal.absNorm = (cert72192 i).p := by
  simp [prime72192]

@[simp] theorem prime72192_inertiaDeg (i : Fin 256) :
    (prime72192 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime72192]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert72192_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert72192_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72192_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime72192_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
