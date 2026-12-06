import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block59648
theorem hp745001 : Nat.Prime 745001 := by norm_num
theorem hc1745001 : (K28Cubic.c1 : ZMod 745001) ≠ 0 := by decide
theorem hpExp745001 : ¬ 745001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745013 : Nat.Prime 745013 := by norm_num
theorem hc1745013 : (K28Cubic.c1 : ZMod 745013) ≠ 0 := by decide
theorem hpExp745013 : ¬ 745013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745027 : Nat.Prime 745027 := by norm_num
theorem hc1745027 : (K28Cubic.c1 : ZMod 745027) ≠ 0 := by decide
theorem hpExp745027 : ¬ 745027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745033 : Nat.Prime 745033 := by norm_num
theorem hc1745033 : (K28Cubic.c1 : ZMod 745033) ≠ 0 := by decide
theorem hpExp745033 : ¬ 745033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745051 : Nat.Prime 745051 := by norm_num
theorem hc1745051 : (K28Cubic.c1 : ZMod 745051) ≠ 0 := by decide
theorem hpExp745051 : ¬ 745051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745103 : Nat.Prime 745103 := by norm_num
theorem hc1745103 : (K28Cubic.c1 : ZMod 745103) ≠ 0 := by decide
theorem hpExp745103 : ¬ 745103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745133 : Nat.Prime 745133 := by norm_num
theorem hc1745133 : (K28Cubic.c1 : ZMod 745133) ≠ 0 := by decide
theorem hpExp745133 : ¬ 745133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745141 : Nat.Prime 745141 := by norm_num
theorem hc1745141 : (K28Cubic.c1 : ZMod 745141) ≠ 0 := by decide
theorem hpExp745141 : ¬ 745141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745181 : Nat.Prime 745181 := by norm_num
theorem hc1745181 : (K28Cubic.c1 : ZMod 745181) ≠ 0 := by decide
theorem hpExp745181 : ¬ 745181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745187 : Nat.Prime 745187 := by norm_num
theorem hc1745187 : (K28Cubic.c1 : ZMod 745187) ≠ 0 := by decide
theorem hpExp745187 : ¬ 745187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745189 : Nat.Prime 745189 := by norm_num
theorem hc1745189 : (K28Cubic.c1 : ZMod 745189) ≠ 0 := by decide
theorem hpExp745189 : ¬ 745189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745201 : Nat.Prime 745201 := by norm_num
theorem hc1745201 : (K28Cubic.c1 : ZMod 745201) ≠ 0 := by decide
theorem hpExp745201 : ¬ 745201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745231 : Nat.Prime 745231 := by norm_num
theorem hc1745231 : (K28Cubic.c1 : ZMod 745231) ≠ 0 := by decide
theorem hpExp745231 : ¬ 745231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745243 : Nat.Prime 745243 := by norm_num
theorem hc1745243 : (K28Cubic.c1 : ZMod 745243) ≠ 0 := by decide
theorem hpExp745243 : ¬ 745243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745273 : Nat.Prime 745273 := by norm_num
theorem hc1745273 : (K28Cubic.c1 : ZMod 745273) ≠ 0 := by decide
theorem hpExp745273 : ¬ 745273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745307 : Nat.Prime 745307 := by norm_num
theorem hc1745307 : (K28Cubic.c1 : ZMod 745307) ≠ 0 := by decide
theorem hpExp745307 : ¬ 745307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745337 : Nat.Prime 745337 := by norm_num
theorem hc1745337 : (K28Cubic.c1 : ZMod 745337) ≠ 0 := by decide
theorem hpExp745337 : ¬ 745337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745343 : Nat.Prime 745343 := by norm_num
theorem hc1745343 : (K28Cubic.c1 : ZMod 745343) ≠ 0 := by decide
theorem hpExp745343 : ¬ 745343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745357 : Nat.Prime 745357 := by norm_num
theorem hc1745357 : (K28Cubic.c1 : ZMod 745357) ≠ 0 := by decide
theorem hpExp745357 : ¬ 745357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745369 : Nat.Prime 745369 := by norm_num
theorem hc1745369 : (K28Cubic.c1 : ZMod 745369) ≠ 0 := by decide
theorem hpExp745369 : ¬ 745369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745379 : Nat.Prime 745379 := by norm_num
theorem hc1745379 : (K28Cubic.c1 : ZMod 745379) ≠ 0 := by decide
theorem hpExp745379 : ¬ 745379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745397 : Nat.Prime 745397 := by norm_num
theorem hc1745397 : (K28Cubic.c1 : ZMod 745397) ≠ 0 := by decide
theorem hpExp745397 : ¬ 745397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745471 : Nat.Prime 745471 := by norm_num
theorem hc1745471 : (K28Cubic.c1 : ZMod 745471) ≠ 0 := by decide
theorem hpExp745471 : ¬ 745471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745477 : Nat.Prime 745477 := by norm_num
theorem hc1745477 : (K28Cubic.c1 : ZMod 745477) ≠ 0 := by decide
theorem hpExp745477 : ¬ 745477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745517 : Nat.Prime 745517 := by norm_num
theorem hc1745517 : (K28Cubic.c1 : ZMod 745517) ≠ 0 := by decide
theorem hpExp745517 : ¬ 745517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745529 : Nat.Prime 745529 := by norm_num
theorem hc1745529 : (K28Cubic.c1 : ZMod 745529) ≠ 0 := by decide
theorem hpExp745529 : ¬ 745529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745573 : Nat.Prime 745573 := by norm_num
theorem hc1745573 : (K28Cubic.c1 : ZMod 745573) ≠ 0 := by decide
theorem hpExp745573 : ¬ 745573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745621 : Nat.Prime 745621 := by norm_num
theorem hc1745621 : (K28Cubic.c1 : ZMod 745621) ≠ 0 := by decide
theorem hpExp745621 : ¬ 745621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745631 : Nat.Prime 745631 := by norm_num
theorem hc1745631 : (K28Cubic.c1 : ZMod 745631) ≠ 0 := by decide
theorem hpExp745631 : ¬ 745631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745697 : Nat.Prime 745697 := by norm_num
theorem hc1745697 : (K28Cubic.c1 : ZMod 745697) ≠ 0 := by decide
theorem hpExp745697 : ¬ 745697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745711 : Nat.Prime 745711 := by norm_num
theorem hc1745711 : (K28Cubic.c1 : ZMod 745711) ≠ 0 := by decide
theorem hpExp745711 : ¬ 745711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745727 : Nat.Prime 745727 := by norm_num
theorem hc1745727 : (K28Cubic.c1 : ZMod 745727) ≠ 0 := by decide
theorem hpExp745727 : ¬ 745727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745733 : Nat.Prime 745733 := by norm_num
theorem hc1745733 : (K28Cubic.c1 : ZMod 745733) ≠ 0 := by decide
theorem hpExp745733 : ¬ 745733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745741 : Nat.Prime 745741 := by norm_num
theorem hc1745741 : (K28Cubic.c1 : ZMod 745741) ≠ 0 := by decide
theorem hpExp745741 : ¬ 745741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745751 : Nat.Prime 745751 := by norm_num
theorem hc1745751 : (K28Cubic.c1 : ZMod 745751) ≠ 0 := by decide
theorem hpExp745751 : ¬ 745751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745753 : Nat.Prime 745753 := by norm_num
theorem hc1745753 : (K28Cubic.c1 : ZMod 745753) ≠ 0 := by decide
theorem hpExp745753 : ¬ 745753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745757 : Nat.Prime 745757 := by norm_num
theorem hc1745757 : (K28Cubic.c1 : ZMod 745757) ≠ 0 := by decide
theorem hpExp745757 : ¬ 745757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745859 : Nat.Prime 745859 := by norm_num
theorem hc1745859 : (K28Cubic.c1 : ZMod 745859) ≠ 0 := by decide
theorem hpExp745859 : ¬ 745859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745873 : Nat.Prime 745873 := by norm_num
theorem hc1745873 : (K28Cubic.c1 : ZMod 745873) ≠ 0 := by decide
theorem hpExp745873 : ¬ 745873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745931 : Nat.Prime 745931 := by norm_num
theorem hc1745931 : (K28Cubic.c1 : ZMod 745931) ≠ 0 := by decide
theorem hpExp745931 : ¬ 745931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745933 : Nat.Prime 745933 := by norm_num
theorem hc1745933 : (K28Cubic.c1 : ZMod 745933) ≠ 0 := by decide
theorem hpExp745933 : ¬ 745933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745939 : Nat.Prime 745939 := by norm_num
theorem hc1745939 : (K28Cubic.c1 : ZMod 745939) ≠ 0 := by decide
theorem hpExp745939 : ¬ 745939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745951 : Nat.Prime 745951 := by norm_num
theorem hc1745951 : (K28Cubic.c1 : ZMod 745951) ≠ 0 := by decide
theorem hpExp745951 : ¬ 745951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745973 : Nat.Prime 745973 := by norm_num
theorem hc1745973 : (K28Cubic.c1 : ZMod 745973) ≠ 0 := by decide
theorem hpExp745973 : ¬ 745973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745981 : Nat.Prime 745981 := by norm_num
theorem hc1745981 : (K28Cubic.c1 : ZMod 745981) ≠ 0 := by decide
theorem hpExp745981 : ¬ 745981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745993 : Nat.Prime 745993 := by norm_num
theorem hc1745993 : (K28Cubic.c1 : ZMod 745993) ≠ 0 := by decide
theorem hpExp745993 : ¬ 745993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp745999 : Nat.Prime 745999 := by norm_num
theorem hc1745999 : (K28Cubic.c1 : ZMod 745999) ≠ 0 := by decide
theorem hpExp745999 : ¬ 745999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 745999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746023 : Nat.Prime 746023 := by norm_num
theorem hc1746023 : (K28Cubic.c1 : ZMod 746023) ≠ 0 := by decide
theorem hpExp746023 : ¬ 746023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746033 : Nat.Prime 746033 := by norm_num
theorem hc1746033 : (K28Cubic.c1 : ZMod 746033) ≠ 0 := by decide
theorem hpExp746033 : ¬ 746033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746041 : Nat.Prime 746041 := by norm_num
theorem hc1746041 : (K28Cubic.c1 : ZMod 746041) ≠ 0 := by decide
theorem hpExp746041 : ¬ 746041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746117 : Nat.Prime 746117 := by norm_num
theorem hc1746117 : (K28Cubic.c1 : ZMod 746117) ≠ 0 := by decide
theorem hpExp746117 : ¬ 746117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746129 : Nat.Prime 746129 := by norm_num
theorem hc1746129 : (K28Cubic.c1 : ZMod 746129) ≠ 0 := by decide
theorem hpExp746129 : ¬ 746129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746167 : Nat.Prime 746167 := by norm_num
theorem hc1746167 : (K28Cubic.c1 : ZMod 746167) ≠ 0 := by decide
theorem hpExp746167 : ¬ 746167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746171 : Nat.Prime 746171 := by norm_num
theorem hc1746171 : (K28Cubic.c1 : ZMod 746171) ≠ 0 := by decide
theorem hpExp746171 : ¬ 746171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746183 : Nat.Prime 746183 := by norm_num
theorem hc1746183 : (K28Cubic.c1 : ZMod 746183) ≠ 0 := by decide
theorem hpExp746183 : ¬ 746183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746191 : Nat.Prime 746191 := by norm_num
theorem hc1746191 : (K28Cubic.c1 : ZMod 746191) ≠ 0 := by decide
theorem hpExp746191 : ¬ 746191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746197 : Nat.Prime 746197 := by norm_num
theorem hc1746197 : (K28Cubic.c1 : ZMod 746197) ≠ 0 := by decide
theorem hpExp746197 : ¬ 746197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746209 : Nat.Prime 746209 := by norm_num
theorem hc1746209 : (K28Cubic.c1 : ZMod 746209) ≠ 0 := by decide
theorem hpExp746209 : ¬ 746209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746227 : Nat.Prime 746227 := by norm_num
theorem hc1746227 : (K28Cubic.c1 : ZMod 746227) ≠ 0 := by decide
theorem hpExp746227 : ¬ 746227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746231 : Nat.Prime 746231 := by norm_num
theorem hc1746231 : (K28Cubic.c1 : ZMod 746231) ≠ 0 := by decide
theorem hpExp746231 : ¬ 746231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746233 : Nat.Prime 746233 := by norm_num
theorem hc1746233 : (K28Cubic.c1 : ZMod 746233) ≠ 0 := by decide
theorem hpExp746233 : ¬ 746233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746243 : Nat.Prime 746243 := by norm_num
theorem hc1746243 : (K28Cubic.c1 : ZMod 746243) ≠ 0 := by decide
theorem hpExp746243 : ¬ 746243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746267 : Nat.Prime 746267 := by norm_num
theorem hc1746267 : (K28Cubic.c1 : ZMod 746267) ≠ 0 := by decide
theorem hpExp746267 : ¬ 746267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746309 : Nat.Prime 746309 := by norm_num
theorem hc1746309 : (K28Cubic.c1 : ZMod 746309) ≠ 0 := by decide
theorem hpExp746309 : ¬ 746309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746329 : Nat.Prime 746329 := by norm_num
theorem hc1746329 : (K28Cubic.c1 : ZMod 746329) ≠ 0 := by decide
theorem hpExp746329 : ¬ 746329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746353 : Nat.Prime 746353 := by norm_num
theorem hc1746353 : (K28Cubic.c1 : ZMod 746353) ≠ 0 := by decide
theorem hpExp746353 : ¬ 746353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746371 : Nat.Prime 746371 := by norm_num
theorem hc1746371 : (K28Cubic.c1 : ZMod 746371) ≠ 0 := by decide
theorem hpExp746371 : ¬ 746371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746411 : Nat.Prime 746411 := by norm_num
theorem hc1746411 : (K28Cubic.c1 : ZMod 746411) ≠ 0 := by decide
theorem hpExp746411 : ¬ 746411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746413 : Nat.Prime 746413 := by norm_num
theorem hc1746413 : (K28Cubic.c1 : ZMod 746413) ≠ 0 := by decide
theorem hpExp746413 : ¬ 746413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746429 : Nat.Prime 746429 := by norm_num
theorem hc1746429 : (K28Cubic.c1 : ZMod 746429) ≠ 0 := by decide
theorem hpExp746429 : ¬ 746429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746477 : Nat.Prime 746477 := by norm_num
theorem hc1746477 : (K28Cubic.c1 : ZMod 746477) ≠ 0 := by decide
theorem hpExp746477 : ¬ 746477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746479 : Nat.Prime 746479 := by norm_num
theorem hc1746479 : (K28Cubic.c1 : ZMod 746479) ≠ 0 := by decide
theorem hpExp746479 : ¬ 746479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746483 : Nat.Prime 746483 := by norm_num
theorem hc1746483 : (K28Cubic.c1 : ZMod 746483) ≠ 0 := by decide
theorem hpExp746483 : ¬ 746483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746497 : Nat.Prime 746497 := by norm_num
theorem hc1746497 : (K28Cubic.c1 : ZMod 746497) ≠ 0 := by decide
theorem hpExp746497 : ¬ 746497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746507 : Nat.Prime 746507 := by norm_num
theorem hc1746507 : (K28Cubic.c1 : ZMod 746507) ≠ 0 := by decide
theorem hpExp746507 : ¬ 746507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746509 : Nat.Prime 746509 := by norm_num
theorem hc1746509 : (K28Cubic.c1 : ZMod 746509) ≠ 0 := by decide
theorem hpExp746509 : ¬ 746509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746531 : Nat.Prime 746531 := by norm_num
theorem hc1746531 : (K28Cubic.c1 : ZMod 746531) ≠ 0 := by decide
theorem hpExp746531 : ¬ 746531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746533 : Nat.Prime 746533 := by norm_num
theorem hc1746533 : (K28Cubic.c1 : ZMod 746533) ≠ 0 := by decide
theorem hpExp746533 : ¬ 746533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746561 : Nat.Prime 746561 := by norm_num
theorem hc1746561 : (K28Cubic.c1 : ZMod 746561) ≠ 0 := by decide
theorem hpExp746561 : ¬ 746561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746563 : Nat.Prime 746563 := by norm_num
theorem hc1746563 : (K28Cubic.c1 : ZMod 746563) ≠ 0 := by decide
theorem hpExp746563 : ¬ 746563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746653 : Nat.Prime 746653 := by norm_num
theorem hc1746653 : (K28Cubic.c1 : ZMod 746653) ≠ 0 := by decide
theorem hpExp746653 : ¬ 746653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746659 : Nat.Prime 746659 := by norm_num
theorem hc1746659 : (K28Cubic.c1 : ZMod 746659) ≠ 0 := by decide
theorem hpExp746659 : ¬ 746659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746671 : Nat.Prime 746671 := by norm_num
theorem hc1746671 : (K28Cubic.c1 : ZMod 746671) ≠ 0 := by decide
theorem hpExp746671 : ¬ 746671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746677 : Nat.Prime 746677 := by norm_num
theorem hc1746677 : (K28Cubic.c1 : ZMod 746677) ≠ 0 := by decide
theorem hpExp746677 : ¬ 746677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746723 : Nat.Prime 746723 := by norm_num
theorem hc1746723 : (K28Cubic.c1 : ZMod 746723) ≠ 0 := by decide
theorem hpExp746723 : ¬ 746723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746743 : Nat.Prime 746743 := by norm_num
theorem hc1746743 : (K28Cubic.c1 : ZMod 746743) ≠ 0 := by decide
theorem hpExp746743 : ¬ 746743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746747 : Nat.Prime 746747 := by norm_num
theorem hc1746747 : (K28Cubic.c1 : ZMod 746747) ≠ 0 := by decide
theorem hpExp746747 : ¬ 746747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746749 : Nat.Prime 746749 := by norm_num
theorem hc1746749 : (K28Cubic.c1 : ZMod 746749) ≠ 0 := by decide
theorem hpExp746749 : ¬ 746749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746777 : Nat.Prime 746777 := by norm_num
theorem hc1746777 : (K28Cubic.c1 : ZMod 746777) ≠ 0 := by decide
theorem hpExp746777 : ¬ 746777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746797 : Nat.Prime 746797 := by norm_num
theorem hc1746797 : (K28Cubic.c1 : ZMod 746797) ≠ 0 := by decide
theorem hpExp746797 : ¬ 746797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746807 : Nat.Prime 746807 := by norm_num
theorem hc1746807 : (K28Cubic.c1 : ZMod 746807) ≠ 0 := by decide
theorem hpExp746807 : ¬ 746807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746813 : Nat.Prime 746813 := by norm_num
theorem hc1746813 : (K28Cubic.c1 : ZMod 746813) ≠ 0 := by decide
theorem hpExp746813 : ¬ 746813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746839 : Nat.Prime 746839 := by norm_num
theorem hc1746839 : (K28Cubic.c1 : ZMod 746839) ≠ 0 := by decide
theorem hpExp746839 : ¬ 746839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746869 : Nat.Prime 746869 := by norm_num
theorem hc1746869 : (K28Cubic.c1 : ZMod 746869) ≠ 0 := by decide
theorem hpExp746869 : ¬ 746869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746873 : Nat.Prime 746873 := by norm_num
theorem hc1746873 : (K28Cubic.c1 : ZMod 746873) ≠ 0 := by decide
theorem hpExp746873 : ¬ 746873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746903 : Nat.Prime 746903 := by norm_num
theorem hc1746903 : (K28Cubic.c1 : ZMod 746903) ≠ 0 := by decide
theorem hpExp746903 : ¬ 746903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746939 : Nat.Prime 746939 := by norm_num
theorem hc1746939 : (K28Cubic.c1 : ZMod 746939) ≠ 0 := by decide
theorem hpExp746939 : ¬ 746939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746951 : Nat.Prime 746951 := by norm_num
theorem hc1746951 : (K28Cubic.c1 : ZMod 746951) ≠ 0 := by decide
theorem hpExp746951 : ¬ 746951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746957 : Nat.Prime 746957 := by norm_num
theorem hc1746957 : (K28Cubic.c1 : ZMod 746957) ≠ 0 := by decide
theorem hpExp746957 : ¬ 746957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746969 : Nat.Prime 746969 := by norm_num
theorem hc1746969 : (K28Cubic.c1 : ZMod 746969) ≠ 0 := by decide
theorem hpExp746969 : ¬ 746969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp746989 : Nat.Prime 746989 := by norm_num
theorem hc1746989 : (K28Cubic.c1 : ZMod 746989) ≠ 0 := by decide
theorem hpExp746989 : ¬ 746989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 746989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747037 : Nat.Prime 747037 := by norm_num
theorem hc1747037 : (K28Cubic.c1 : ZMod 747037) ≠ 0 := by decide
theorem hpExp747037 : ¬ 747037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747073 : Nat.Prime 747073 := by norm_num
theorem hc1747073 : (K28Cubic.c1 : ZMod 747073) ≠ 0 := by decide
theorem hpExp747073 : ¬ 747073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747107 : Nat.Prime 747107 := by norm_num
theorem hc1747107 : (K28Cubic.c1 : ZMod 747107) ≠ 0 := by decide
theorem hpExp747107 : ¬ 747107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747139 : Nat.Prime 747139 := by norm_num
theorem hc1747139 : (K28Cubic.c1 : ZMod 747139) ≠ 0 := by decide
theorem hpExp747139 : ¬ 747139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747157 : Nat.Prime 747157 := by norm_num
theorem hc1747157 : (K28Cubic.c1 : ZMod 747157) ≠ 0 := by decide
theorem hpExp747157 : ¬ 747157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747161 : Nat.Prime 747161 := by norm_num
theorem hc1747161 : (K28Cubic.c1 : ZMod 747161) ≠ 0 := by decide
theorem hpExp747161 : ¬ 747161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747199 : Nat.Prime 747199 := by norm_num
theorem hc1747199 : (K28Cubic.c1 : ZMod 747199) ≠ 0 := by decide
theorem hpExp747199 : ¬ 747199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747203 : Nat.Prime 747203 := by norm_num
theorem hc1747203 : (K28Cubic.c1 : ZMod 747203) ≠ 0 := by decide
theorem hpExp747203 : ¬ 747203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747223 : Nat.Prime 747223 := by norm_num
theorem hc1747223 : (K28Cubic.c1 : ZMod 747223) ≠ 0 := by decide
theorem hpExp747223 : ¬ 747223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747239 : Nat.Prime 747239 := by norm_num
theorem hc1747239 : (K28Cubic.c1 : ZMod 747239) ≠ 0 := by decide
theorem hpExp747239 : ¬ 747239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747259 : Nat.Prime 747259 := by norm_num
theorem hc1747259 : (K28Cubic.c1 : ZMod 747259) ≠ 0 := by decide
theorem hpExp747259 : ¬ 747259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747287 : Nat.Prime 747287 := by norm_num
theorem hc1747287 : (K28Cubic.c1 : ZMod 747287) ≠ 0 := by decide
theorem hpExp747287 : ¬ 747287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747343 : Nat.Prime 747343 := by norm_num
theorem hc1747343 : (K28Cubic.c1 : ZMod 747343) ≠ 0 := by decide
theorem hpExp747343 : ¬ 747343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747361 : Nat.Prime 747361 := by norm_num
theorem hc1747361 : (K28Cubic.c1 : ZMod 747361) ≠ 0 := by decide
theorem hpExp747361 : ¬ 747361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747377 : Nat.Prime 747377 := by norm_num
theorem hc1747377 : (K28Cubic.c1 : ZMod 747377) ≠ 0 := by decide
theorem hpExp747377 : ¬ 747377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747401 : Nat.Prime 747401 := by norm_num
theorem hc1747401 : (K28Cubic.c1 : ZMod 747401) ≠ 0 := by decide
theorem hpExp747401 : ¬ 747401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747407 : Nat.Prime 747407 := by norm_num
theorem hc1747407 : (K28Cubic.c1 : ZMod 747407) ≠ 0 := by decide
theorem hpExp747407 : ¬ 747407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747451 : Nat.Prime 747451 := by norm_num
theorem hc1747451 : (K28Cubic.c1 : ZMod 747451) ≠ 0 := by decide
theorem hpExp747451 : ¬ 747451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747457 : Nat.Prime 747457 := by norm_num
theorem hc1747457 : (K28Cubic.c1 : ZMod 747457) ≠ 0 := by decide
theorem hpExp747457 : ¬ 747457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747493 : Nat.Prime 747493 := by norm_num
theorem hc1747493 : (K28Cubic.c1 : ZMod 747493) ≠ 0 := by decide
theorem hpExp747493 : ¬ 747493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747497 : Nat.Prime 747497 := by norm_num
theorem hc1747497 : (K28Cubic.c1 : ZMod 747497) ≠ 0 := by decide
theorem hpExp747497 : ¬ 747497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747529 : Nat.Prime 747529 := by norm_num
theorem hc1747529 : (K28Cubic.c1 : ZMod 747529) ≠ 0 := by decide
theorem hpExp747529 : ¬ 747529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747547 : Nat.Prime 747547 := by norm_num
theorem hc1747547 : (K28Cubic.c1 : ZMod 747547) ≠ 0 := by decide
theorem hpExp747547 : ¬ 747547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747557 : Nat.Prime 747557 := by norm_num
theorem hc1747557 : (K28Cubic.c1 : ZMod 747557) ≠ 0 := by decide
theorem hpExp747557 : ¬ 747557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747563 : Nat.Prime 747563 := by norm_num
theorem hc1747563 : (K28Cubic.c1 : ZMod 747563) ≠ 0 := by decide
theorem hpExp747563 : ¬ 747563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747587 : Nat.Prime 747587 := by norm_num
theorem hc1747587 : (K28Cubic.c1 : ZMod 747587) ≠ 0 := by decide
theorem hpExp747587 : ¬ 747587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747599 : Nat.Prime 747599 := by norm_num
theorem hc1747599 : (K28Cubic.c1 : ZMod 747599) ≠ 0 := by decide
theorem hpExp747599 : ¬ 747599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747619 : Nat.Prime 747619 := by norm_num
theorem hc1747619 : (K28Cubic.c1 : ZMod 747619) ≠ 0 := by decide
theorem hpExp747619 : ¬ 747619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747673 : Nat.Prime 747673 := by norm_num
theorem hc1747673 : (K28Cubic.c1 : ZMod 747673) ≠ 0 := by decide
theorem hpExp747673 : ¬ 747673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747679 : Nat.Prime 747679 := by norm_num
theorem hc1747679 : (K28Cubic.c1 : ZMod 747679) ≠ 0 := by decide
theorem hpExp747679 : ¬ 747679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747713 : Nat.Prime 747713 := by norm_num
theorem hc1747713 : (K28Cubic.c1 : ZMod 747713) ≠ 0 := by decide
theorem hpExp747713 : ¬ 747713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747737 : Nat.Prime 747737 := by norm_num
theorem hc1747737 : (K28Cubic.c1 : ZMod 747737) ≠ 0 := by decide
theorem hpExp747737 : ¬ 747737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747763 : Nat.Prime 747763 := by norm_num
theorem hc1747763 : (K28Cubic.c1 : ZMod 747763) ≠ 0 := by decide
theorem hpExp747763 : ¬ 747763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747811 : Nat.Prime 747811 := by norm_num
theorem hc1747811 : (K28Cubic.c1 : ZMod 747811) ≠ 0 := by decide
theorem hpExp747811 : ¬ 747811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747827 : Nat.Prime 747827 := by norm_num
theorem hc1747827 : (K28Cubic.c1 : ZMod 747827) ≠ 0 := by decide
theorem hpExp747827 : ¬ 747827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747833 : Nat.Prime 747833 := by norm_num
theorem hc1747833 : (K28Cubic.c1 : ZMod 747833) ≠ 0 := by decide
theorem hpExp747833 : ¬ 747833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747853 : Nat.Prime 747853 := by norm_num
theorem hc1747853 : (K28Cubic.c1 : ZMod 747853) ≠ 0 := by decide
theorem hpExp747853 : ¬ 747853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747869 : Nat.Prime 747869 := by norm_num
theorem hc1747869 : (K28Cubic.c1 : ZMod 747869) ≠ 0 := by decide
theorem hpExp747869 : ¬ 747869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747917 : Nat.Prime 747917 := by norm_num
theorem hc1747917 : (K28Cubic.c1 : ZMod 747917) ≠ 0 := by decide
theorem hpExp747917 : ¬ 747917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747919 : Nat.Prime 747919 := by norm_num
theorem hc1747919 : (K28Cubic.c1 : ZMod 747919) ≠ 0 := by decide
theorem hpExp747919 : ¬ 747919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747953 : Nat.Prime 747953 := by norm_num
theorem hc1747953 : (K28Cubic.c1 : ZMod 747953) ≠ 0 := by decide
theorem hpExp747953 : ¬ 747953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp747979 : Nat.Prime 747979 := by norm_num
theorem hc1747979 : (K28Cubic.c1 : ZMod 747979) ≠ 0 := by decide
theorem hpExp747979 : ¬ 747979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 747979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748019 : Nat.Prime 748019 := by norm_num
theorem hc1748019 : (K28Cubic.c1 : ZMod 748019) ≠ 0 := by decide
theorem hpExp748019 : ¬ 748019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748057 : Nat.Prime 748057 := by norm_num
theorem hc1748057 : (K28Cubic.c1 : ZMod 748057) ≠ 0 := by decide
theorem hpExp748057 : ¬ 748057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748091 : Nat.Prime 748091 := by norm_num
theorem hc1748091 : (K28Cubic.c1 : ZMod 748091) ≠ 0 := by decide
theorem hpExp748091 : ¬ 748091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748133 : Nat.Prime 748133 := by norm_num
theorem hc1748133 : (K28Cubic.c1 : ZMod 748133) ≠ 0 := by decide
theorem hpExp748133 : ¬ 748133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748169 : Nat.Prime 748169 := by norm_num
theorem hc1748169 : (K28Cubic.c1 : ZMod 748169) ≠ 0 := by decide
theorem hpExp748169 : ¬ 748169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748183 : Nat.Prime 748183 := by norm_num
theorem hc1748183 : (K28Cubic.c1 : ZMod 748183) ≠ 0 := by decide
theorem hpExp748183 : ¬ 748183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748199 : Nat.Prime 748199 := by norm_num
theorem hc1748199 : (K28Cubic.c1 : ZMod 748199) ≠ 0 := by decide
theorem hpExp748199 : ¬ 748199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748211 : Nat.Prime 748211 := by norm_num
theorem hc1748211 : (K28Cubic.c1 : ZMod 748211) ≠ 0 := by decide
theorem hpExp748211 : ¬ 748211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748249 : Nat.Prime 748249 := by norm_num
theorem hc1748249 : (K28Cubic.c1 : ZMod 748249) ≠ 0 := by decide
theorem hpExp748249 : ¬ 748249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748273 : Nat.Prime 748273 := by norm_num
theorem hc1748273 : (K28Cubic.c1 : ZMod 748273) ≠ 0 := by decide
theorem hpExp748273 : ¬ 748273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748283 : Nat.Prime 748283 := by norm_num
theorem hc1748283 : (K28Cubic.c1 : ZMod 748283) ≠ 0 := by decide
theorem hpExp748283 : ¬ 748283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748339 : Nat.Prime 748339 := by norm_num
theorem hc1748339 : (K28Cubic.c1 : ZMod 748339) ≠ 0 := by decide
theorem hpExp748339 : ¬ 748339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748361 : Nat.Prime 748361 := by norm_num
theorem hc1748361 : (K28Cubic.c1 : ZMod 748361) ≠ 0 := by decide
theorem hpExp748361 : ¬ 748361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748387 : Nat.Prime 748387 := by norm_num
theorem hc1748387 : (K28Cubic.c1 : ZMod 748387) ≠ 0 := by decide
theorem hpExp748387 : ¬ 748387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748441 : Nat.Prime 748441 := by norm_num
theorem hc1748441 : (K28Cubic.c1 : ZMod 748441) ≠ 0 := by decide
theorem hpExp748441 : ¬ 748441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748453 : Nat.Prime 748453 := by norm_num
theorem hc1748453 : (K28Cubic.c1 : ZMod 748453) ≠ 0 := by decide
theorem hpExp748453 : ¬ 748453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748463 : Nat.Prime 748463 := by norm_num
theorem hc1748463 : (K28Cubic.c1 : ZMod 748463) ≠ 0 := by decide
theorem hpExp748463 : ¬ 748463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748471 : Nat.Prime 748471 := by norm_num
theorem hc1748471 : (K28Cubic.c1 : ZMod 748471) ≠ 0 := by decide
theorem hpExp748471 : ¬ 748471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748481 : Nat.Prime 748481 := by norm_num
theorem hc1748481 : (K28Cubic.c1 : ZMod 748481) ≠ 0 := by decide
theorem hpExp748481 : ¬ 748481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748567 : Nat.Prime 748567 := by norm_num
theorem hc1748567 : (K28Cubic.c1 : ZMod 748567) ≠ 0 := by decide
theorem hpExp748567 : ¬ 748567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748589 : Nat.Prime 748589 := by norm_num
theorem hc1748589 : (K28Cubic.c1 : ZMod 748589) ≠ 0 := by decide
theorem hpExp748589 : ¬ 748589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748597 : Nat.Prime 748597 := by norm_num
theorem hc1748597 : (K28Cubic.c1 : ZMod 748597) ≠ 0 := by decide
theorem hpExp748597 : ¬ 748597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748609 : Nat.Prime 748609 := by norm_num
theorem hc1748609 : (K28Cubic.c1 : ZMod 748609) ≠ 0 := by decide
theorem hpExp748609 : ¬ 748609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748613 : Nat.Prime 748613 := by norm_num
theorem hc1748613 : (K28Cubic.c1 : ZMod 748613) ≠ 0 := by decide
theorem hpExp748613 : ¬ 748613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748633 : Nat.Prime 748633 := by norm_num
theorem hc1748633 : (K28Cubic.c1 : ZMod 748633) ≠ 0 := by decide
theorem hpExp748633 : ¬ 748633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748637 : Nat.Prime 748637 := by norm_num
theorem hc1748637 : (K28Cubic.c1 : ZMod 748637) ≠ 0 := by decide
theorem hpExp748637 : ¬ 748637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748691 : Nat.Prime 748691 := by norm_num
theorem hc1748691 : (K28Cubic.c1 : ZMod 748691) ≠ 0 := by decide
theorem hpExp748691 : ¬ 748691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748703 : Nat.Prime 748703 := by norm_num
theorem hc1748703 : (K28Cubic.c1 : ZMod 748703) ≠ 0 := by decide
theorem hpExp748703 : ¬ 748703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748711 : Nat.Prime 748711 := by norm_num
theorem hc1748711 : (K28Cubic.c1 : ZMod 748711) ≠ 0 := by decide
theorem hpExp748711 : ¬ 748711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748717 : Nat.Prime 748717 := by norm_num
theorem hc1748717 : (K28Cubic.c1 : ZMod 748717) ≠ 0 := by decide
theorem hpExp748717 : ¬ 748717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748723 : Nat.Prime 748723 := by norm_num
theorem hc1748723 : (K28Cubic.c1 : ZMod 748723) ≠ 0 := by decide
theorem hpExp748723 : ¬ 748723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748729 : Nat.Prime 748729 := by norm_num
theorem hc1748729 : (K28Cubic.c1 : ZMod 748729) ≠ 0 := by decide
theorem hpExp748729 : ¬ 748729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748763 : Nat.Prime 748763 := by norm_num
theorem hc1748763 : (K28Cubic.c1 : ZMod 748763) ≠ 0 := by decide
theorem hpExp748763 : ¬ 748763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp748801 : Nat.Prime 748801 := by norm_num
theorem hc1748801 : (K28Cubic.c1 : ZMod 748801) ≠ 0 := by decide
theorem hpExp748801 : ¬ 748801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 748801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block59648

/-- Raw-root certificates 59648 through 59903; original columns are stored explicitly. -/
def cert59648 : Fin 256 → RootCert := ![
  { original := ⟨59665, by norm_num⟩, p := 745001, hp := Block59648.hp745001, r := 159923, t := 146437, hrt := by decide, hc1 := Block59648.hc1745001, hpExp := Block59648.hpExp745001, ht := by decide },
  { original := ⟨59666, by norm_num⟩, p := 745001, hp := Block59648.hp745001, r := 363546, t := 591916, hrt := by decide, hc1 := Block59648.hc1745001, hpExp := Block59648.hpExp745001, ht := by decide },
  { original := ⟨59667, by norm_num⟩, p := 745013, hp := Block59648.hp745013, r := 225132, t := 547983, hrt := by decide, hc1 := Block59648.hc1745013, hpExp := Block59648.hpExp745013, ht := by decide },
  { original := ⟨59668, by norm_num⟩, p := 745027, hp := Block59648.hp745027, r := 680448, t := 262046, hrt := by decide, hc1 := Block59648.hc1745027, hpExp := Block59648.hpExp745027, ht := by decide },
  { original := ⟨59669, by norm_num⟩, p := 745033, hp := Block59648.hp745033, r := 368786, t := 282602, hrt := by decide, hc1 := Block59648.hc1745033, hpExp := Block59648.hpExp745033, ht := by decide },
  { original := ⟨59670, by norm_num⟩, p := 745033, hp := Block59648.hp745033, r := 519418, t := 729153, hrt := by decide, hc1 := Block59648.hc1745033, hpExp := Block59648.hpExp745033, ht := by decide },
  { original := ⟨59671, by norm_num⟩, p := 745033, hp := Block59648.hp745033, r := 662527, t := 478311, hrt := by decide, hc1 := Block59648.hc1745033, hpExp := Block59648.hpExp745033, ht := by decide },
  { original := ⟨59672, by norm_num⟩, p := 745051, hp := Block59648.hp745051, r := 343856, t := 439233, hrt := by decide, hc1 := Block59648.hc1745051, hpExp := Block59648.hpExp745051, ht := by decide },
  { original := ⟨59673, by norm_num⟩, p := 745103, hp := Block59648.hp745103, r := 45460, t := 318659, hrt := by decide, hc1 := Block59648.hc1745103, hpExp := Block59648.hpExp745103, ht := by decide },
  { original := ⟨59674, by norm_num⟩, p := 745133, hp := Block59648.hp745133, r := 293705, t := 5456, hrt := by decide, hc1 := Block59648.hc1745133, hpExp := Block59648.hpExp745133, ht := by decide },
  { original := ⟨59675, by norm_num⟩, p := 745141, hp := Block59648.hp745141, r := 72615, t := 535944, hrt := by decide, hc1 := Block59648.hc1745141, hpExp := Block59648.hpExp745141, ht := by decide },
  { original := ⟨59676, by norm_num⟩, p := 745181, hp := Block59648.hp745181, r := 312365, t := 140203, hrt := by decide, hc1 := Block59648.hc1745181, hpExp := Block59648.hpExp745181, ht := by decide },
  { original := ⟨59677, by norm_num⟩, p := 745187, hp := Block59648.hp745187, r := 31995, t := 299277, hrt := by decide, hc1 := Block59648.hc1745187, hpExp := Block59648.hpExp745187, ht := by decide },
  { original := ⟨59678, by norm_num⟩, p := 745189, hp := Block59648.hp745189, r := 475991, t := 627935, hrt := by decide, hc1 := Block59648.hc1745189, hpExp := Block59648.hpExp745189, ht := by decide },
  { original := ⟨59679, by norm_num⟩, p := 745201, hp := Block59648.hp745201, r := 120396, t := 631632, hrt := by decide, hc1 := Block59648.hc1745201, hpExp := Block59648.hpExp745201, ht := by decide },
  { original := ⟨59680, by norm_num⟩, p := 745201, hp := Block59648.hp745201, r := 489211, t := 590474, hrt := by decide, hc1 := Block59648.hc1745201, hpExp := Block59648.hpExp745201, ht := by decide },
  { original := ⟨59681, by norm_num⟩, p := 745201, hp := Block59648.hp745201, r := 743714, t := 268296, hrt := by decide, hc1 := Block59648.hc1745201, hpExp := Block59648.hpExp745201, ht := by decide },
  { original := ⟨59682, by norm_num⟩, p := 745231, hp := Block59648.hp745231, r := 593822, t := 588021, hrt := by decide, hc1 := Block59648.hc1745231, hpExp := Block59648.hpExp745231, ht := by decide },
  { original := ⟨59683, by norm_num⟩, p := 745243, hp := Block59648.hp745243, r := 591685, t := 390130, hrt := by decide, hc1 := Block59648.hc1745243, hpExp := Block59648.hpExp745243, ht := by decide },
  { original := ⟨59684, by norm_num⟩, p := 745273, hp := Block59648.hp745273, r := 465128, t := 316352, hrt := by decide, hc1 := Block59648.hc1745273, hpExp := Block59648.hpExp745273, ht := by decide },
  { original := ⟨59685, by norm_num⟩, p := 745307, hp := Block59648.hp745307, r := 79429, t := 584110, hrt := by decide, hc1 := Block59648.hc1745307, hpExp := Block59648.hpExp745307, ht := by decide },
  { original := ⟨59686, by norm_num⟩, p := 745337, hp := Block59648.hp745337, r := 427762, t := 63200, hrt := by decide, hc1 := Block59648.hc1745337, hpExp := Block59648.hpExp745337, ht := by decide },
  { original := ⟨59687, by norm_num⟩, p := 745343, hp := Block59648.hp745343, r := 707076, t := 75700, hrt := by decide, hc1 := Block59648.hc1745343, hpExp := Block59648.hpExp745343, ht := by decide },
  { original := ⟨59688, by norm_num⟩, p := 745357, hp := Block59648.hp745357, r := 36051, t := 270845, hrt := by decide, hc1 := Block59648.hc1745357, hpExp := Block59648.hpExp745357, ht := by decide },
  { original := ⟨59689, by norm_num⟩, p := 745357, hp := Block59648.hp745357, r := 505745, t := 48665, hrt := by decide, hc1 := Block59648.hc1745357, hpExp := Block59648.hpExp745357, ht := by decide },
  { original := ⟨59690, by norm_num⟩, p := 745357, hp := Block59648.hp745357, r := 744130, t := 425847, hrt := by decide, hc1 := Block59648.hc1745357, hpExp := Block59648.hpExp745357, ht := by decide },
  { original := ⟨59691, by norm_num⟩, p := 745369, hp := Block59648.hp745369, r := 583695, t := 695836, hrt := by decide, hc1 := Block59648.hc1745369, hpExp := Block59648.hpExp745369, ht := by decide },
  { original := ⟨59692, by norm_num⟩, p := 745379, hp := Block59648.hp745379, r := 457640, t := 403872, hrt := by decide, hc1 := Block59648.hc1745379, hpExp := Block59648.hpExp745379, ht := by decide },
  { original := ⟨59693, by norm_num⟩, p := 745397, hp := Block59648.hp745397, r := 272253, t := 118281, hrt := by decide, hc1 := Block59648.hc1745397, hpExp := Block59648.hpExp745397, ht := by decide },
  { original := ⟨59694, by norm_num⟩, p := 745397, hp := Block59648.hp745397, r := 617826, t := 544006, hrt := by decide, hc1 := Block59648.hc1745397, hpExp := Block59648.hpExp745397, ht := by decide },
  { original := ⟨59695, by norm_num⟩, p := 745397, hp := Block59648.hp745397, r := 710340, t := 83110, hrt := by decide, hc1 := Block59648.hc1745397, hpExp := Block59648.hpExp745397, ht := by decide },
  { original := ⟨59696, by norm_num⟩, p := 745471, hp := Block59648.hp745471, r := 715203, t := 194478, hrt := by decide, hc1 := Block59648.hc1745471, hpExp := Block59648.hpExp745471, ht := by decide },
  { original := ⟨59697, by norm_num⟩, p := 745477, hp := Block59648.hp745477, r := 320217, t := 102567, hrt := by decide, hc1 := Block59648.hc1745477, hpExp := Block59648.hpExp745477, ht := by decide },
  { original := ⟨59698, by norm_num⟩, p := 745517, hp := Block59648.hp745517, r := 59530, t := 463166, hrt := by decide, hc1 := Block59648.hc1745517, hpExp := Block59648.hpExp745517, ht := by decide },
  { original := ⟨59699, by norm_num⟩, p := 745517, hp := Block59648.hp745517, r := 314375, t := 108063, hrt := by decide, hc1 := Block59648.hc1745517, hpExp := Block59648.hpExp745517, ht := by decide },
  { original := ⟨59700, by norm_num⟩, p := 745517, hp := Block59648.hp745517, r := 597652, t := 174288, hrt := by decide, hc1 := Block59648.hc1745517, hpExp := Block59648.hpExp745517, ht := by decide },
  { original := ⟨59701, by norm_num⟩, p := 745529, hp := Block59648.hp745529, r := 485391, t := 250905, hrt := by decide, hc1 := Block59648.hc1745529, hpExp := Block59648.hpExp745529, ht := by decide },
  { original := ⟨59702, by norm_num⟩, p := 745573, hp := Block59648.hp745573, r := 23741, t := 413500, hrt := by decide, hc1 := Block59648.hc1745573, hpExp := Block59648.hpExp745573, ht := by decide },
  { original := ⟨59703, by norm_num⟩, p := 745621, hp := Block59648.hp745621, r := 732343, t := 131162, hrt := by decide, hc1 := Block59648.hc1745621, hpExp := Block59648.hpExp745621, ht := by decide },
  { original := ⟨59704, by norm_num⟩, p := 745631, hp := Block59648.hp745631, r := 27520, t := 71098, hrt := by decide, hc1 := Block59648.hc1745631, hpExp := Block59648.hpExp745631, ht := by decide },
  { original := ⟨59705, by norm_num⟩, p := 745697, hp := Block59648.hp745697, r := 21707, t := 125193, hrt := by decide, hc1 := Block59648.hc1745697, hpExp := Block59648.hpExp745697, ht := by decide },
  { original := ⟨59706, by norm_num⟩, p := 745697, hp := Block59648.hp745697, r := 67625, t := 156471, hrt := by decide, hc1 := Block59648.hc1745697, hpExp := Block59648.hpExp745697, ht := by decide },
  { original := ⟨59707, by norm_num⟩, p := 745697, hp := Block59648.hp745697, r := 470080, t := 464033, hrt := by decide, hc1 := Block59648.hc1745697, hpExp := Block59648.hpExp745697, ht := by decide },
  { original := ⟨59708, by norm_num⟩, p := 745711, hp := Block59648.hp745711, r := 287822, t := 68039, hrt := by decide, hc1 := Block59648.hc1745711, hpExp := Block59648.hpExp745711, ht := by decide },
  { original := ⟨59709, by norm_num⟩, p := 745727, hp := Block59648.hp745727, r := 157464, t := 686690, hrt := by decide, hc1 := Block59648.hc1745727, hpExp := Block59648.hpExp745727, ht := by decide },
  { original := ⟨59710, by norm_num⟩, p := 745733, hp := Block59648.hp745733, r := 165256, t := 628738, hrt := by decide, hc1 := Block59648.hc1745733, hpExp := Block59648.hpExp745733, ht := by decide },
  { original := ⟨59711, by norm_num⟩, p := 745733, hp := Block59648.hp745733, r := 274581, t := 669766, hrt := by decide, hc1 := Block59648.hc1745733, hpExp := Block59648.hpExp745733, ht := by decide },
  { original := ⟨59712, by norm_num⟩, p := 745733, hp := Block59648.hp745733, r := 667990, t := 192962, hrt := by decide, hc1 := Block59648.hc1745733, hpExp := Block59648.hpExp745733, ht := by decide },
  { original := ⟨59713, by norm_num⟩, p := 745741, hp := Block59648.hp745741, r := 34893, t := 594687, hrt := by decide, hc1 := Block59648.hc1745741, hpExp := Block59648.hpExp745741, ht := by decide },
  { original := ⟨59714, by norm_num⟩, p := 745751, hp := Block59648.hp745751, r := 740696, t := 418831, hrt := by decide, hc1 := Block59648.hc1745751, hpExp := Block59648.hpExp745751, ht := by decide },
  { original := ⟨59715, by norm_num⟩, p := 745753, hp := Block59648.hp745753, r := 25285, t := 132091, hrt := by decide, hc1 := Block59648.hc1745753, hpExp := Block59648.hpExp745753, ht := by decide },
  { original := ⟨59716, by norm_num⟩, p := 745753, hp := Block59648.hp745753, r := 452403, t := 213611, hrt := by decide, hc1 := Block59648.hc1745753, hpExp := Block59648.hpExp745753, ht := by decide },
  { original := ⟨59717, by norm_num⟩, p := 745753, hp := Block59648.hp745753, r := 671779, t := 400051, hrt := by decide, hc1 := Block59648.hc1745753, hpExp := Block59648.hpExp745753, ht := by decide },
  { original := ⟨59718, by norm_num⟩, p := 745757, hp := Block59648.hp745757, r := 63940, t := 318372, hrt := by decide, hc1 := Block59648.hc1745757, hpExp := Block59648.hpExp745757, ht := by decide },
  { original := ⟨59719, by norm_num⟩, p := 745859, hp := Block59648.hp745859, r := 352451, t := 501567, hrt := by decide, hc1 := Block59648.hc1745859, hpExp := Block59648.hpExp745859, ht := by decide },
  { original := ⟨59720, by norm_num⟩, p := 745859, hp := Block59648.hp745859, r := 590860, t := 614374, hrt := by decide, hc1 := Block59648.hc1745859, hpExp := Block59648.hpExp745859, ht := by decide },
  { original := ⟨59721, by norm_num⟩, p := 745859, hp := Block59648.hp745859, r := 660985, t := 375777, hrt := by decide, hc1 := Block59648.hc1745859, hpExp := Block59648.hpExp745859, ht := by decide },
  { original := ⟨59722, by norm_num⟩, p := 745873, hp := Block59648.hp745873, r := 442509, t := 662614, hrt := by decide, hc1 := Block59648.hc1745873, hpExp := Block59648.hpExp745873, ht := by decide },
  { original := ⟨59723, by norm_num⟩, p := 745873, hp := Block59648.hp745873, r := 489585, t := 124037, hrt := by decide, hc1 := Block59648.hc1745873, hpExp := Block59648.hpExp745873, ht := by decide },
  { original := ⟨59724, by norm_num⟩, p := 745873, hp := Block59648.hp745873, r := 542296, t := 705095, hrt := by decide, hc1 := Block59648.hc1745873, hpExp := Block59648.hpExp745873, ht := by decide },
  { original := ⟨59725, by norm_num⟩, p := 745931, hp := Block59648.hp745931, r := 524831, t := 19354, hrt := by decide, hc1 := Block59648.hc1745931, hpExp := Block59648.hpExp745931, ht := by decide },
  { original := ⟨59726, by norm_num⟩, p := 745933, hp := Block59648.hp745933, r := 547031, t := 225180, hrt := by decide, hc1 := Block59648.hc1745933, hpExp := Block59648.hpExp745933, ht := by decide },
  { original := ⟨59727, by norm_num⟩, p := 745939, hp := Block59648.hp745939, r := 692555, t := 589929, hrt := by decide, hc1 := Block59648.hc1745939, hpExp := Block59648.hpExp745939, ht := by decide },
  { original := ⟨59728, by norm_num⟩, p := 745951, hp := Block59648.hp745951, r := 447895, t := 648360, hrt := by decide, hc1 := Block59648.hc1745951, hpExp := Block59648.hpExp745951, ht := by decide },
  { original := ⟨59729, by norm_num⟩, p := 745973, hp := Block59648.hp745973, r := 660790, t := 675763, hrt := by decide, hc1 := Block59648.hc1745973, hpExp := Block59648.hpExp745973, ht := by decide },
  { original := ⟨59730, by norm_num⟩, p := 745981, hp := Block59648.hp745981, r := 677034, t := 165117, hrt := by decide, hc1 := Block59648.hc1745981, hpExp := Block59648.hpExp745981, ht := by decide },
  { original := ⟨59731, by norm_num⟩, p := 745993, hp := Block59648.hp745993, r := 400291, t := 140659, hrt := by decide, hc1 := Block59648.hc1745993, hpExp := Block59648.hpExp745993, ht := by decide },
  { original := ⟨59732, by norm_num⟩, p := 745999, hp := Block59648.hp745999, r := 516428, t := 181121, hrt := by decide, hc1 := Block59648.hc1745999, hpExp := Block59648.hpExp745999, ht := by decide },
  { original := ⟨59733, by norm_num⟩, p := 746023, hp := Block59648.hp746023, r := 402390, t := 408387, hrt := by decide, hc1 := Block59648.hc1746023, hpExp := Block59648.hpExp746023, ht := by decide },
  { original := ⟨59734, by norm_num⟩, p := 746033, hp := Block59648.hp746033, r := 9824, t := 459390, hrt := by decide, hc1 := Block59648.hc1746033, hpExp := Block59648.hpExp746033, ht := by decide },
  { original := ⟨59735, by norm_num⟩, p := 746041, hp := Block59648.hp746041, r := 290030, t := 457696, hrt := by decide, hc1 := Block59648.hc1746041, hpExp := Block59648.hpExp746041, ht := by decide },
  { original := ⟨59736, by norm_num⟩, p := 746117, hp := Block59648.hp746117, r := 419545, t := 76512, hrt := by decide, hc1 := Block59648.hc1746117, hpExp := Block59648.hpExp746117, ht := by decide },
  { original := ⟨59737, by norm_num⟩, p := 746129, hp := Block59648.hp746129, r := 33015, t := 213322, hrt := by decide, hc1 := Block59648.hc1746129, hpExp := Block59648.hpExp746129, ht := by decide },
  { original := ⟨59738, by norm_num⟩, p := 746167, hp := Block59648.hp746167, r := 393592, t := 44158, hrt := by decide, hc1 := Block59648.hc1746167, hpExp := Block59648.hpExp746167, ht := by decide },
  { original := ⟨59739, by norm_num⟩, p := 746167, hp := Block59648.hp746167, r := 648952, t := 104313, hrt := by decide, hc1 := Block59648.hc1746167, hpExp := Block59648.hpExp746167, ht := by decide },
  { original := ⟨59740, by norm_num⟩, p := 746167, hp := Block59648.hp746167, r := 698444, t := 597696, hrt := by decide, hc1 := Block59648.hc1746167, hpExp := Block59648.hpExp746167, ht := by decide },
  { original := ⟨59741, by norm_num⟩, p := 746171, hp := Block59648.hp746171, r := 567573, t := 737642, hrt := by decide, hc1 := Block59648.hc1746171, hpExp := Block59648.hpExp746171, ht := by decide },
  { original := ⟨59742, by norm_num⟩, p := 746183, hp := Block59648.hp746183, r := 194950, t := 156175, hrt := by decide, hc1 := Block59648.hc1746183, hpExp := Block59648.hpExp746183, ht := by decide },
  { original := ⟨59743, by norm_num⟩, p := 746191, hp := Block59648.hp746191, r := 496289, t := 328814, hrt := by decide, hc1 := Block59648.hc1746191, hpExp := Block59648.hpExp746191, ht := by decide },
  { original := ⟨59744, by norm_num⟩, p := 746197, hp := Block59648.hp746197, r := 24690, t := 294223, hrt := by decide, hc1 := Block59648.hc1746197, hpExp := Block59648.hpExp746197, ht := by decide },
  { original := ⟨59745, by norm_num⟩, p := 746209, hp := Block59648.hp746209, r := 673096, t := 73630, hrt := by decide, hc1 := Block59648.hc1746209, hpExp := Block59648.hpExp746209, ht := by decide },
  { original := ⟨59746, by norm_num⟩, p := 746227, hp := Block59648.hp746227, r := 681379, t := 598452, hrt := by decide, hc1 := Block59648.hc1746227, hpExp := Block59648.hpExp746227, ht := by decide },
  { original := ⟨59747, by norm_num⟩, p := 746231, hp := Block59648.hp746231, r := 269615, t := 616661, hrt := by decide, hc1 := Block59648.hc1746231, hpExp := Block59648.hpExp746231, ht := by decide },
  { original := ⟨59748, by norm_num⟩, p := 746231, hp := Block59648.hp746231, r := 486078, t := 717024, hrt := by decide, hc1 := Block59648.hc1746231, hpExp := Block59648.hpExp746231, ht := by decide },
  { original := ⟨59749, by norm_num⟩, p := 746231, hp := Block59648.hp746231, r := 493725, t := 158777, hrt := by decide, hc1 := Block59648.hc1746231, hpExp := Block59648.hpExp746231, ht := by decide },
  { original := ⟨59750, by norm_num⟩, p := 746233, hp := Block59648.hp746233, r := 186966, t := 108705, hrt := by decide, hc1 := Block59648.hc1746233, hpExp := Block59648.hpExp746233, ht := by decide },
  { original := ⟨59751, by norm_num⟩, p := 746243, hp := Block59648.hp746243, r := 318686, t := 616611, hrt := by decide, hc1 := Block59648.hc1746243, hpExp := Block59648.hpExp746243, ht := by decide },
  { original := ⟨59752, by norm_num⟩, p := 746267, hp := Block59648.hp746267, r := 643317, t := 527001, hrt := by decide, hc1 := Block59648.hc1746267, hpExp := Block59648.hpExp746267, ht := by decide },
  { original := ⟨59753, by norm_num⟩, p := 746309, hp := Block59648.hp746309, r := 333788, t := 43145, hrt := by decide, hc1 := Block59648.hc1746309, hpExp := Block59648.hpExp746309, ht := by decide },
  { original := ⟨59754, by norm_num⟩, p := 746329, hp := Block59648.hp746329, r := 142726, t := 114647, hrt := by decide, hc1 := Block59648.hc1746329, hpExp := Block59648.hpExp746329, ht := by decide },
  { original := ⟨59755, by norm_num⟩, p := 746329, hp := Block59648.hp746329, r := 375782, t := 722278, hrt := by decide, hc1 := Block59648.hc1746329, hpExp := Block59648.hpExp746329, ht := by decide },
  { original := ⟨59756, by norm_num⟩, p := 746329, hp := Block59648.hp746329, r := 712103, t := 655733, hrt := by decide, hc1 := Block59648.hc1746329, hpExp := Block59648.hpExp746329, ht := by decide },
  { original := ⟨59757, by norm_num⟩, p := 746353, hp := Block59648.hp746353, r := 385771, t := 34206, hrt := by decide, hc1 := Block59648.hc1746353, hpExp := Block59648.hpExp746353, ht := by decide },
  { original := ⟨59758, by norm_num⟩, p := 746371, hp := Block59648.hp746371, r := 55387, t := 685881, hrt := by decide, hc1 := Block59648.hc1746371, hpExp := Block59648.hpExp746371, ht := by decide },
  { original := ⟨59759, by norm_num⟩, p := 746411, hp := Block59648.hp746411, r := 328239, t := 740135, hrt := by decide, hc1 := Block59648.hc1746411, hpExp := Block59648.hpExp746411, ht := by decide },
  { original := ⟨59760, by norm_num⟩, p := 746411, hp := Block59648.hp746411, r := 335185, t := 690584, hrt := by decide, hc1 := Block59648.hc1746411, hpExp := Block59648.hpExp746411, ht := by decide },
  { original := ⟨59761, by norm_num⟩, p := 746411, hp := Block59648.hp746411, r := 685284, t := 62103, hrt := by decide, hc1 := Block59648.hc1746411, hpExp := Block59648.hpExp746411, ht := by decide },
  { original := ⟨59762, by norm_num⟩, p := 746413, hp := Block59648.hp746413, r := 537479, t := 395640, hrt := by decide, hc1 := Block59648.hc1746413, hpExp := Block59648.hpExp746413, ht := by decide },
  { original := ⟨59763, by norm_num⟩, p := 746429, hp := Block59648.hp746429, r := 188985, t := 464160, hrt := by decide, hc1 := Block59648.hc1746429, hpExp := Block59648.hpExp746429, ht := by decide },
  { original := ⟨59764, by norm_num⟩, p := 746429, hp := Block59648.hp746429, r := 314000, t := 288086, hrt := by decide, hc1 := Block59648.hc1746429, hpExp := Block59648.hpExp746429, ht := by decide },
  { original := ⟨59765, by norm_num⟩, p := 746429, hp := Block59648.hp746429, r := 720807, t := 740612, hrt := by decide, hc1 := Block59648.hc1746429, hpExp := Block59648.hpExp746429, ht := by decide },
  { original := ⟨59766, by norm_num⟩, p := 746477, hp := Block59648.hp746477, r := 607169, t := 402257, hrt := by decide, hc1 := Block59648.hc1746477, hpExp := Block59648.hpExp746477, ht := by decide },
  { original := ⟨59767, by norm_num⟩, p := 746479, hp := Block59648.hp746479, r := 213332, t := 448211, hrt := by decide, hc1 := Block59648.hc1746479, hpExp := Block59648.hpExp746479, ht := by decide },
  { original := ⟨59768, by norm_num⟩, p := 746483, hp := Block59648.hp746483, r := 376325, t := 739608, hrt := by decide, hc1 := Block59648.hc1746483, hpExp := Block59648.hpExp746483, ht := by decide },
  { original := ⟨59769, by norm_num⟩, p := 746483, hp := Block59648.hp746483, r := 502229, t := 157631, hrt := by decide, hc1 := Block59648.hc1746483, hpExp := Block59648.hpExp746483, ht := by decide },
  { original := ⟨59770, by norm_num⟩, p := 746483, hp := Block59648.hp746483, r := 590100, t := 595727, hrt := by decide, hc1 := Block59648.hc1746483, hpExp := Block59648.hpExp746483, ht := by decide },
  { original := ⟨59771, by norm_num⟩, p := 746497, hp := Block59648.hp746497, r := 297060, t := 401727, hrt := by decide, hc1 := Block59648.hc1746497, hpExp := Block59648.hpExp746497, ht := by decide },
  { original := ⟨59772, by norm_num⟩, p := 746507, hp := Block59648.hp746507, r := 341292, t := 697274, hrt := by decide, hc1 := Block59648.hc1746507, hpExp := Block59648.hpExp746507, ht := by decide },
  { original := ⟨59773, by norm_num⟩, p := 746507, hp := Block59648.hp746507, r := 360501, t := 263603, hrt := by decide, hc1 := Block59648.hc1746507, hpExp := Block59648.hpExp746507, ht := by decide },
  { original := ⟨59774, by norm_num⟩, p := 746507, hp := Block59648.hp746507, r := 700695, t := 532137, hrt := by decide, hc1 := Block59648.hc1746507, hpExp := Block59648.hpExp746507, ht := by decide },
  { original := ⟨59775, by norm_num⟩, p := 746509, hp := Block59648.hp746509, r := 350680, t := 296844, hrt := by decide, hc1 := Block59648.hc1746509, hpExp := Block59648.hpExp746509, ht := by decide },
  { original := ⟨59776, by norm_num⟩, p := 746531, hp := Block59648.hp746531, r := 61101, t := 343313, hrt := by decide, hc1 := Block59648.hc1746531, hpExp := Block59648.hpExp746531, ht := by decide },
  { original := ⟨59777, by norm_num⟩, p := 746533, hp := Block59648.hp746533, r := 404208, t := 476176, hrt := by decide, hc1 := Block59648.hc1746533, hpExp := Block59648.hpExp746533, ht := by decide },
  { original := ⟨59778, by norm_num⟩, p := 746561, hp := Block59648.hp746561, r := 116084, t := 373664, hrt := by decide, hc1 := Block59648.hc1746561, hpExp := Block59648.hpExp746561, ht := by decide },
  { original := ⟨59779, by norm_num⟩, p := 746563, hp := Block59648.hp746563, r := 100612, t := 347, hrt := by decide, hc1 := Block59648.hc1746563, hpExp := Block59648.hpExp746563, ht := by decide },
  { original := ⟨59780, by norm_num⟩, p := 746563, hp := Block59648.hp746563, r := 119213, t := 348760, hrt := by decide, hc1 := Block59648.hc1746563, hpExp := Block59648.hpExp746563, ht := by decide },
  { original := ⟨59781, by norm_num⟩, p := 746563, hp := Block59648.hp746563, r := 275836, t := 397456, hrt := by decide, hc1 := Block59648.hc1746563, hpExp := Block59648.hpExp746563, ht := by decide },
  { original := ⟨59782, by norm_num⟩, p := 746653, hp := Block59648.hp746653, r := 154521, t := 275602, hrt := by decide, hc1 := Block59648.hc1746653, hpExp := Block59648.hpExp746653, ht := by decide },
  { original := ⟨59783, by norm_num⟩, p := 746659, hp := Block59648.hp746659, r := 480771, t := 412888, hrt := by decide, hc1 := Block59648.hc1746659, hpExp := Block59648.hpExp746659, ht := by decide },
  { original := ⟨59784, by norm_num⟩, p := 746671, hp := Block59648.hp746671, r := 252184, t := 634462, hrt := by decide, hc1 := Block59648.hc1746671, hpExp := Block59648.hpExp746671, ht := by decide },
  { original := ⟨59785, by norm_num⟩, p := 746677, hp := Block59648.hp746677, r := 376152, t := 304645, hrt := by decide, hc1 := Block59648.hc1746677, hpExp := Block59648.hpExp746677, ht := by decide },
  { original := ⟨59786, by norm_num⟩, p := 746723, hp := Block59648.hp746723, r := 335034, t := 437133, hrt := by decide, hc1 := Block59648.hc1746723, hpExp := Block59648.hpExp746723, ht := by decide },
  { original := ⟨59787, by norm_num⟩, p := 746743, hp := Block59648.hp746743, r := 439761, t := 373026, hrt := by decide, hc1 := Block59648.hc1746743, hpExp := Block59648.hpExp746743, ht := by decide },
  { original := ⟨59788, by norm_num⟩, p := 746747, hp := Block59648.hp746747, r := 68491, t := 631297, hrt := by decide, hc1 := Block59648.hc1746747, hpExp := Block59648.hpExp746747, ht := by decide },
  { original := ⟨59789, by norm_num⟩, p := 746747, hp := Block59648.hp746747, r := 124282, t := 587232, hrt := by decide, hc1 := Block59648.hc1746747, hpExp := Block59648.hpExp746747, ht := by decide },
  { original := ⟨59790, by norm_num⟩, p := 746747, hp := Block59648.hp746747, r := 309492, t := 274965, hrt := by decide, hc1 := Block59648.hc1746747, hpExp := Block59648.hpExp746747, ht := by decide },
  { original := ⟨59791, by norm_num⟩, p := 746749, hp := Block59648.hp746749, r := 334982, t := 647408, hrt := by decide, hc1 := Block59648.hc1746749, hpExp := Block59648.hpExp746749, ht := by decide },
  { original := ⟨59792, by norm_num⟩, p := 746749, hp := Block59648.hp746749, r := 369145, t := 660651, hrt := by decide, hc1 := Block59648.hc1746749, hpExp := Block59648.hpExp746749, ht := by decide },
  { original := ⟨59793, by norm_num⟩, p := 746749, hp := Block59648.hp746749, r := 547926, t := 185439, hrt := by decide, hc1 := Block59648.hc1746749, hpExp := Block59648.hpExp746749, ht := by decide },
  { original := ⟨59794, by norm_num⟩, p := 746777, hp := Block59648.hp746777, r := 346125, t := 559264, hrt := by decide, hc1 := Block59648.hc1746777, hpExp := Block59648.hpExp746777, ht := by decide },
  { original := ⟨59795, by norm_num⟩, p := 746797, hp := Block59648.hp746797, r := 133040, t := 454328, hrt := by decide, hc1 := Block59648.hc1746797, hpExp := Block59648.hpExp746797, ht := by decide },
  { original := ⟨59796, by norm_num⟩, p := 746797, hp := Block59648.hp746797, r := 194469, t := 348613, hrt := by decide, hc1 := Block59648.hc1746797, hpExp := Block59648.hpExp746797, ht := by decide },
  { original := ⟨59797, by norm_num⟩, p := 746797, hp := Block59648.hp746797, r := 725912, t := 690653, hrt := by decide, hc1 := Block59648.hc1746797, hpExp := Block59648.hpExp746797, ht := by decide },
  { original := ⟨59798, by norm_num⟩, p := 746807, hp := Block59648.hp746807, r := 270362, t := 167723, hrt := by decide, hc1 := Block59648.hc1746807, hpExp := Block59648.hpExp746807, ht := by decide },
  { original := ⟨59799, by norm_num⟩, p := 746813, hp := Block59648.hp746813, r := 19358, t := 632405, hrt := by decide, hc1 := Block59648.hc1746813, hpExp := Block59648.hpExp746813, ht := by decide },
  { original := ⟨59800, by norm_num⟩, p := 746839, hp := Block59648.hp746839, r := 421554, t := 111794, hrt := by decide, hc1 := Block59648.hc1746839, hpExp := Block59648.hpExp746839, ht := by decide },
  { original := ⟨59801, by norm_num⟩, p := 746869, hp := Block59648.hp746869, r := 299708, t := 137164, hrt := by decide, hc1 := Block59648.hc1746869, hpExp := Block59648.hpExp746869, ht := by decide },
  { original := ⟨59802, by norm_num⟩, p := 746869, hp := Block59648.hp746869, r := 373876, t := 100750, hrt := by decide, hc1 := Block59648.hc1746869, hpExp := Block59648.hpExp746869, ht := by decide },
  { original := ⟨59803, by norm_num⟩, p := 746869, hp := Block59648.hp746869, r := 523051, t := 508955, hrt := by decide, hc1 := Block59648.hc1746869, hpExp := Block59648.hpExp746869, ht := by decide },
  { original := ⟨59804, by norm_num⟩, p := 746873, hp := Block59648.hp746873, r := 511359, t := 419304, hrt := by decide, hc1 := Block59648.hc1746873, hpExp := Block59648.hpExp746873, ht := by decide },
  { original := ⟨59805, by norm_num⟩, p := 746903, hp := Block59648.hp746903, r := 43083, t := 444118, hrt := by decide, hc1 := Block59648.hc1746903, hpExp := Block59648.hpExp746903, ht := by decide },
  { original := ⟨59806, by norm_num⟩, p := 746939, hp := Block59648.hp746939, r := 134241, t := 236205, hrt := by decide, hc1 := Block59648.hc1746939, hpExp := Block59648.hpExp746939, ht := by decide },
  { original := ⟨59807, by norm_num⟩, p := 746951, hp := Block59648.hp746951, r := 162801, t := 167335, hrt := by decide, hc1 := Block59648.hc1746951, hpExp := Block59648.hpExp746951, ht := by decide },
  { original := ⟨59808, by norm_num⟩, p := 746957, hp := Block59648.hp746957, r := 60613, t := 148361, hrt := by decide, hc1 := Block59648.hc1746957, hpExp := Block59648.hpExp746957, ht := by decide },
  { original := ⟨59809, by norm_num⟩, p := 746969, hp := Block59648.hp746969, r := 407826, t := 672440, hrt := by decide, hc1 := Block59648.hc1746969, hpExp := Block59648.hpExp746969, ht := by decide },
  { original := ⟨59810, by norm_num⟩, p := 746989, hp := Block59648.hp746989, r := 22907, t := 738458, hrt := by decide, hc1 := Block59648.hc1746989, hpExp := Block59648.hpExp746989, ht := by decide },
  { original := ⟨59811, by norm_num⟩, p := 746989, hp := Block59648.hp746989, r := 99520, t := 103902, hrt := by decide, hc1 := Block59648.hc1746989, hpExp := Block59648.hpExp746989, ht := by decide },
  { original := ⟨59812, by norm_num⟩, p := 746989, hp := Block59648.hp746989, r := 359415, t := 651618, hrt := by decide, hc1 := Block59648.hc1746989, hpExp := Block59648.hpExp746989, ht := by decide },
  { original := ⟨59813, by norm_num⟩, p := 747037, hp := Block59648.hp747037, r := 37837, t := 195775, hrt := by decide, hc1 := Block59648.hc1747037, hpExp := Block59648.hpExp747037, ht := by decide },
  { original := ⟨59814, by norm_num⟩, p := 747073, hp := Block59648.hp747073, r := 146254, t := 503156, hrt := by decide, hc1 := Block59648.hc1747073, hpExp := Block59648.hpExp747073, ht := by decide },
  { original := ⟨59815, by norm_num⟩, p := 747107, hp := Block59648.hp747107, r := 222992, t := 152642, hrt := by decide, hc1 := Block59648.hc1747107, hpExp := Block59648.hpExp747107, ht := by decide },
  { original := ⟨59816, by norm_num⟩, p := 747107, hp := Block59648.hp747107, r := 525323, t := 140205, hrt := by decide, hc1 := Block59648.hc1747107, hpExp := Block59648.hpExp747107, ht := by decide },
  { original := ⟨59817, by norm_num⟩, p := 747107, hp := Block59648.hp747107, r := 666232, t := 454260, hrt := by decide, hc1 := Block59648.hc1747107, hpExp := Block59648.hpExp747107, ht := by decide },
  { original := ⟨59818, by norm_num⟩, p := 747139, hp := Block59648.hp747139, r := 347148, t := 249433, hrt := by decide, hc1 := Block59648.hc1747139, hpExp := Block59648.hpExp747139, ht := by decide },
  { original := ⟨59819, by norm_num⟩, p := 747157, hp := Block59648.hp747157, r := 377281, t := 578021, hrt := by decide, hc1 := Block59648.hc1747157, hpExp := Block59648.hpExp747157, ht := by decide },
  { original := ⟨59820, by norm_num⟩, p := 747161, hp := Block59648.hp747161, r := 474156, t := 237896, hrt := by decide, hc1 := Block59648.hc1747161, hpExp := Block59648.hpExp747161, ht := by decide },
  { original := ⟨59821, by norm_num⟩, p := 747199, hp := Block59648.hp747199, r := 726132, t := 551524, hrt := by decide, hc1 := Block59648.hc1747199, hpExp := Block59648.hpExp747199, ht := by decide },
  { original := ⟨59822, by norm_num⟩, p := 747203, hp := Block59648.hp747203, r := 128140, t := 102998, hrt := by decide, hc1 := Block59648.hc1747203, hpExp := Block59648.hpExp747203, ht := by decide },
  { original := ⟨59823, by norm_num⟩, p := 747203, hp := Block59648.hp747203, r := 280833, t := 304391, hrt := by decide, hc1 := Block59648.hc1747203, hpExp := Block59648.hpExp747203, ht := by decide },
  { original := ⟨59824, by norm_num⟩, p := 747203, hp := Block59648.hp747203, r := 358104, t := 339814, hrt := by decide, hc1 := Block59648.hc1747203, hpExp := Block59648.hpExp747203, ht := by decide },
  { original := ⟨59825, by norm_num⟩, p := 747223, hp := Block59648.hp747223, r := 169121, t := 567483, hrt := by decide, hc1 := Block59648.hc1747223, hpExp := Block59648.hpExp747223, ht := by decide },
  { original := ⟨59826, by norm_num⟩, p := 747239, hp := Block59648.hp747239, r := 237135, t := 451951, hrt := by decide, hc1 := Block59648.hc1747239, hpExp := Block59648.hpExp747239, ht := by decide },
  { original := ⟨59827, by norm_num⟩, p := 747259, hp := Block59648.hp747259, r := 83602, t := 59536, hrt := by decide, hc1 := Block59648.hc1747259, hpExp := Block59648.hpExp747259, ht := by decide },
  { original := ⟨59828, by norm_num⟩, p := 747259, hp := Block59648.hp747259, r := 83934, t := 391038, hrt := by decide, hc1 := Block59648.hc1747259, hpExp := Block59648.hpExp747259, ht := by decide },
  { original := ⟨59829, by norm_num⟩, p := 747259, hp := Block59648.hp747259, r := 681048, t := 296685, hrt := by decide, hc1 := Block59648.hc1747259, hpExp := Block59648.hpExp747259, ht := by decide },
  { original := ⟨59830, by norm_num⟩, p := 747287, hp := Block59648.hp747287, r := 11648, t := 325039, hrt := by decide, hc1 := Block59648.hc1747287, hpExp := Block59648.hpExp747287, ht := by decide },
  { original := ⟨59831, by norm_num⟩, p := 747287, hp := Block59648.hp747287, r := 703789, t := 146310, hrt := by decide, hc1 := Block59648.hc1747287, hpExp := Block59648.hpExp747287, ht := by decide },
  { original := ⟨59832, by norm_num⟩, p := 747287, hp := Block59648.hp747287, r := 716796, t := 275938, hrt := by decide, hc1 := Block59648.hc1747287, hpExp := Block59648.hpExp747287, ht := by decide },
  { original := ⟨59833, by norm_num⟩, p := 747343, hp := Block59648.hp747343, r := 410927, t := 636596, hrt := by decide, hc1 := Block59648.hc1747343, hpExp := Block59648.hpExp747343, ht := by decide },
  { original := ⟨59834, by norm_num⟩, p := 747361, hp := Block59648.hp747361, r := 61408, t := 51953, hrt := by decide, hc1 := Block59648.hc1747361, hpExp := Block59648.hpExp747361, ht := by decide },
  { original := ⟨59835, by norm_num⟩, p := 747377, hp := Block59648.hp747377, r := 545332, t := 738205, hrt := by decide, hc1 := Block59648.hc1747377, hpExp := Block59648.hpExp747377, ht := by decide },
  { original := ⟨59836, by norm_num⟩, p := 747401, hp := Block59648.hp747401, r := 22528, t := 223170, hrt := by decide, hc1 := Block59648.hc1747401, hpExp := Block59648.hpExp747401, ht := by decide },
  { original := ⟨59837, by norm_num⟩, p := 747407, hp := Block59648.hp747407, r := 36993, t := 204137, hrt := by decide, hc1 := Block59648.hc1747407, hpExp := Block59648.hpExp747407, ht := by decide },
  { original := ⟨59838, by norm_num⟩, p := 747451, hp := Block59648.hp747451, r := 414736, t := 82032, hrt := by decide, hc1 := Block59648.hc1747451, hpExp := Block59648.hpExp747451, ht := by decide },
  { original := ⟨59839, by norm_num⟩, p := 747457, hp := Block59648.hp747457, r := 573243, t := 730783, hrt := by decide, hc1 := Block59648.hc1747457, hpExp := Block59648.hpExp747457, ht := by decide },
  { original := ⟨59840, by norm_num⟩, p := 747493, hp := Block59648.hp747493, r := 141150, t := 402192, hrt := by decide, hc1 := Block59648.hc1747493, hpExp := Block59648.hpExp747493, ht := by decide },
  { original := ⟨59841, by norm_num⟩, p := 747497, hp := Block59648.hp747497, r := 528307, t := 442274, hrt := by decide, hc1 := Block59648.hc1747497, hpExp := Block59648.hpExp747497, ht := by decide },
  { original := ⟨59842, by norm_num⟩, p := 747529, hp := Block59648.hp747529, r := 343717, t := 514633, hrt := by decide, hc1 := Block59648.hc1747529, hpExp := Block59648.hpExp747529, ht := by decide },
  { original := ⟨59843, by norm_num⟩, p := 747547, hp := Block59648.hp747547, r := 434127, t := 632773, hrt := by decide, hc1 := Block59648.hc1747547, hpExp := Block59648.hpExp747547, ht := by decide },
  { original := ⟨59844, by norm_num⟩, p := 747557, hp := Block59648.hp747557, r := 653305, t := 38984, hrt := by decide, hc1 := Block59648.hc1747557, hpExp := Block59648.hpExp747557, ht := by decide },
  { original := ⟨59845, by norm_num⟩, p := 747563, hp := Block59648.hp747563, r := 11787, t := 651213, hrt := by decide, hc1 := Block59648.hc1747563, hpExp := Block59648.hpExp747563, ht := by decide },
  { original := ⟨59846, by norm_num⟩, p := 747587, hp := Block59648.hp747587, r := 199275, t := 368272, hrt := by decide, hc1 := Block59648.hc1747587, hpExp := Block59648.hpExp747587, ht := by decide },
  { original := ⟨59847, by norm_num⟩, p := 747599, hp := Block59648.hp747599, r := 540022, t := 219977, hrt := by decide, hc1 := Block59648.hc1747599, hpExp := Block59648.hpExp747599, ht := by decide },
  { original := ⟨59848, by norm_num⟩, p := 747619, hp := Block59648.hp747619, r := 168835, t := 159797, hrt := by decide, hc1 := Block59648.hc1747619, hpExp := Block59648.hpExp747619, ht := by decide },
  { original := ⟨59849, by norm_num⟩, p := 747619, hp := Block59648.hp747619, r := 423493, t := 643934, hrt := by decide, hc1 := Block59648.hc1747619, hpExp := Block59648.hpExp747619, ht := by decide },
  { original := ⟨59850, by norm_num⟩, p := 747619, hp := Block59648.hp747619, r := 494093, t := 691507, hrt := by decide, hc1 := Block59648.hc1747619, hpExp := Block59648.hpExp747619, ht := by decide },
  { original := ⟨59851, by norm_num⟩, p := 747673, hp := Block59648.hp747673, r := 176827, t := 227429, hrt := by decide, hc1 := Block59648.hc1747673, hpExp := Block59648.hpExp747673, ht := by decide },
  { original := ⟨59852, by norm_num⟩, p := 747673, hp := Block59648.hp747673, r := 193290, t := 119118, hrt := by decide, hc1 := Block59648.hc1747673, hpExp := Block59648.hpExp747673, ht := by decide },
  { original := ⟨59853, by norm_num⟩, p := 747673, hp := Block59648.hp747673, r := 492622, t := 401126, hrt := by decide, hc1 := Block59648.hc1747673, hpExp := Block59648.hpExp747673, ht := by decide },
  { original := ⟨59854, by norm_num⟩, p := 747679, hp := Block59648.hp747679, r := 27681, t := 484011, hrt := by decide, hc1 := Block59648.hc1747679, hpExp := Block59648.hpExp747679, ht := by decide },
  { original := ⟨59855, by norm_num⟩, p := 747713, hp := Block59648.hp747713, r := 287611, t := 300116, hrt := by decide, hc1 := Block59648.hc1747713, hpExp := Block59648.hpExp747713, ht := by decide },
  { original := ⟨59856, by norm_num⟩, p := 747737, hp := Block59648.hp747737, r := 739547, t := 71141, hrt := by decide, hc1 := Block59648.hc1747737, hpExp := Block59648.hpExp747737, ht := by decide },
  { original := ⟨59857, by norm_num⟩, p := 747763, hp := Block59648.hp747763, r := 695144, t := 74713, hrt := by decide, hc1 := Block59648.hc1747763, hpExp := Block59648.hpExp747763, ht := by decide },
  { original := ⟨59858, by norm_num⟩, p := 747811, hp := Block59648.hp747811, r := 317328, t := 460958, hrt := by decide, hc1 := Block59648.hc1747811, hpExp := Block59648.hpExp747811, ht := by decide },
  { original := ⟨59859, by norm_num⟩, p := 747811, hp := Block59648.hp747811, r := 355961, t := 668906, hrt := by decide, hc1 := Block59648.hc1747811, hpExp := Block59648.hpExp747811, ht := by decide },
  { original := ⟨59860, by norm_num⟩, p := 747811, hp := Block59648.hp747811, r := 707171, t := 365758, hrt := by decide, hc1 := Block59648.hc1747811, hpExp := Block59648.hpExp747811, ht := by decide },
  { original := ⟨59861, by norm_num⟩, p := 747827, hp := Block59648.hp747827, r := 22013, t := 337477, hrt := by decide, hc1 := Block59648.hc1747827, hpExp := Block59648.hpExp747827, ht := by decide },
  { original := ⟨59862, by norm_num⟩, p := 747827, hp := Block59648.hp747827, r := 487681, t := 640397, hrt := by decide, hc1 := Block59648.hc1747827, hpExp := Block59648.hpExp747827, ht := by decide },
  { original := ⟨59863, by norm_num⟩, p := 747827, hp := Block59648.hp747827, r := 623745, t := 517780, hrt := by decide, hc1 := Block59648.hc1747827, hpExp := Block59648.hpExp747827, ht := by decide },
  { original := ⟨59864, by norm_num⟩, p := 747833, hp := Block59648.hp747833, r := 176828, t := 675238, hrt := by decide, hc1 := Block59648.hc1747833, hpExp := Block59648.hpExp747833, ht := by decide },
  { original := ⟨59865, by norm_num⟩, p := 747853, hp := Block59648.hp747853, r := 659678, t := 329429, hrt := by decide, hc1 := Block59648.hc1747853, hpExp := Block59648.hpExp747853, ht := by decide },
  { original := ⟨59866, by norm_num⟩, p := 747869, hp := Block59648.hp747869, r := 390269, t := 219799, hrt := by decide, hc1 := Block59648.hc1747869, hpExp := Block59648.hpExp747869, ht := by decide },
  { original := ⟨59867, by norm_num⟩, p := 747917, hp := Block59648.hp747917, r := 400849, t := 174654, hrt := by decide, hc1 := Block59648.hc1747917, hpExp := Block59648.hpExp747917, ht := by decide },
  { original := ⟨59868, by norm_num⟩, p := 747919, hp := Block59648.hp747919, r := 243650, t := 444350, hrt := by decide, hc1 := Block59648.hc1747919, hpExp := Block59648.hpExp747919, ht := by decide },
  { original := ⟨59869, by norm_num⟩, p := 747919, hp := Block59648.hp747919, r := 367290, t := 687926, hrt := by decide, hc1 := Block59648.hc1747919, hpExp := Block59648.hpExp747919, ht := by decide },
  { original := ⟨59870, by norm_num⟩, p := 747919, hp := Block59648.hp747919, r := 624883, t := 363562, hrt := by decide, hc1 := Block59648.hc1747919, hpExp := Block59648.hpExp747919, ht := by decide },
  { original := ⟨59871, by norm_num⟩, p := 747953, hp := Block59648.hp747953, r := 529548, t := 73281, hrt := by decide, hc1 := Block59648.hc1747953, hpExp := Block59648.hpExp747953, ht := by decide },
  { original := ⟨59872, by norm_num⟩, p := 747979, hp := Block59648.hp747979, r := 96684, t := 10141, hrt := by decide, hc1 := Block59648.hc1747979, hpExp := Block59648.hpExp747979, ht := by decide },
  { original := ⟨59873, by norm_num⟩, p := 747979, hp := Block59648.hp747979, r := 520395, t := 737154, hrt := by decide, hc1 := Block59648.hc1747979, hpExp := Block59648.hpExp747979, ht := by decide },
  { original := ⟨59874, by norm_num⟩, p := 747979, hp := Block59648.hp747979, r := 585876, t := 684, hrt := by decide, hc1 := Block59648.hc1747979, hpExp := Block59648.hpExp747979, ht := by decide },
  { original := ⟨59875, by norm_num⟩, p := 748019, hp := Block59648.hp748019, r := 61023, t := 372516, hrt := by decide, hc1 := Block59648.hc1748019, hpExp := Block59648.hpExp748019, ht := by decide },
  { original := ⟨59876, by norm_num⟩, p := 748019, hp := Block59648.hp748019, r := 124642, t := 341522, hrt := by decide, hc1 := Block59648.hc1748019, hpExp := Block59648.hpExp748019, ht := by decide },
  { original := ⟨59877, by norm_num⟩, p := 748019, hp := Block59648.hp748019, r := 269191, t := 33981, hrt := by decide, hc1 := Block59648.hc1748019, hpExp := Block59648.hpExp748019, ht := by decide },
  { original := ⟨59878, by norm_num⟩, p := 748057, hp := Block59648.hp748057, r := 614548, t := 682917, hrt := by decide, hc1 := Block59648.hc1748057, hpExp := Block59648.hpExp748057, ht := by decide },
  { original := ⟨59879, by norm_num⟩, p := 748091, hp := Block59648.hp748091, r := 319298, t := 734341, hrt := by decide, hc1 := Block59648.hc1748091, hpExp := Block59648.hpExp748091, ht := by decide },
  { original := ⟨59880, by norm_num⟩, p := 748133, hp := Block59648.hp748133, r := 319593, t := 301533, hrt := by decide, hc1 := Block59648.hc1748133, hpExp := Block59648.hpExp748133, ht := by decide },
  { original := ⟨59881, by norm_num⟩, p := 748169, hp := Block59648.hp748169, r := 121345, t := 662194, hrt := by decide, hc1 := Block59648.hc1748169, hpExp := Block59648.hpExp748169, ht := by decide },
  { original := ⟨59882, by norm_num⟩, p := 748183, hp := Block59648.hp748183, r := 417073, t := 307311, hrt := by decide, hc1 := Block59648.hc1748183, hpExp := Block59648.hpExp748183, ht := by decide },
  { original := ⟨59883, by norm_num⟩, p := 748199, hp := Block59648.hp748199, r := 15612, t := 268763, hrt := by decide, hc1 := Block59648.hc1748199, hpExp := Block59648.hpExp748199, ht := by decide },
  { original := ⟨59884, by norm_num⟩, p := 748211, hp := Block59648.hp748211, r := 410923, t := 717350, hrt := by decide, hc1 := Block59648.hc1748211, hpExp := Block59648.hpExp748211, ht := by decide },
  { original := ⟨59885, by norm_num⟩, p := 748249, hp := Block59648.hp748249, r := 656249, t := 329261, hrt := by decide, hc1 := Block59648.hc1748249, hpExp := Block59648.hpExp748249, ht := by decide },
  { original := ⟨59886, by norm_num⟩, p := 748273, hp := Block59648.hp748273, r := 468274, t := 173047, hrt := by decide, hc1 := Block59648.hc1748273, hpExp := Block59648.hpExp748273, ht := by decide },
  { original := ⟨59887, by norm_num⟩, p := 748283, hp := Block59648.hp748283, r := 679106, t := 132457, hrt := by decide, hc1 := Block59648.hc1748283, hpExp := Block59648.hpExp748283, ht := by decide },
  { original := ⟨59888, by norm_num⟩, p := 748339, hp := Block59648.hp748339, r := 264733, t := 351470, hrt := by decide, hc1 := Block59648.hc1748339, hpExp := Block59648.hpExp748339, ht := by decide },
  { original := ⟨59889, by norm_num⟩, p := 748361, hp := Block59648.hp748361, r := 552516, t := 247614, hrt := by decide, hc1 := Block59648.hc1748361, hpExp := Block59648.hpExp748361, ht := by decide },
  { original := ⟨59890, by norm_num⟩, p := 748387, hp := Block59648.hp748387, r := 77542, t := 176388, hrt := by decide, hc1 := Block59648.hc1748387, hpExp := Block59648.hpExp748387, ht := by decide },
  { original := ⟨59891, by norm_num⟩, p := 748441, hp := Block59648.hp748441, r := 330360, t := 446381, hrt := by decide, hc1 := Block59648.hc1748441, hpExp := Block59648.hpExp748441, ht := by decide },
  { original := ⟨59892, by norm_num⟩, p := 748453, hp := Block59648.hp748453, r := 741284, t := 122646, hrt := by decide, hc1 := Block59648.hc1748453, hpExp := Block59648.hpExp748453, ht := by decide },
  { original := ⟨59893, by norm_num⟩, p := 748463, hp := Block59648.hp748463, r := 65800, t := 729602, hrt := by decide, hc1 := Block59648.hc1748463, hpExp := Block59648.hpExp748463, ht := by decide },
  { original := ⟨59894, by norm_num⟩, p := 748471, hp := Block59648.hp748471, r := 85047, t := 148216, hrt := by decide, hc1 := Block59648.hc1748471, hpExp := Block59648.hpExp748471, ht := by decide },
  { original := ⟨59895, by norm_num⟩, p := 748471, hp := Block59648.hp748471, r := 141415, t := 640735, hrt := by decide, hc1 := Block59648.hc1748471, hpExp := Block59648.hpExp748471, ht := by decide },
  { original := ⟨59896, by norm_num⟩, p := 748471, hp := Block59648.hp748471, r := 145225, t := 707991, hrt := by decide, hc1 := Block59648.hc1748471, hpExp := Block59648.hpExp748471, ht := by decide },
  { original := ⟨59897, by norm_num⟩, p := 748481, hp := Block59648.hp748481, r := 660572, t := 413697, hrt := by decide, hc1 := Block59648.hc1748481, hpExp := Block59648.hpExp748481, ht := by decide },
  { original := ⟨59898, by norm_num⟩, p := 748567, hp := Block59648.hp748567, r := 683084, t := 746806, hrt := by decide, hc1 := Block59648.hc1748567, hpExp := Block59648.hpExp748567, ht := by decide },
  { original := ⟨59899, by norm_num⟩, p := 748589, hp := Block59648.hp748589, r := 101641, t := 534304, hrt := by decide, hc1 := Block59648.hc1748589, hpExp := Block59648.hpExp748589, ht := by decide },
  { original := ⟨59900, by norm_num⟩, p := 748597, hp := Block59648.hp748597, r := 146263, t := 63356, hrt := by decide, hc1 := Block59648.hc1748597, hpExp := Block59648.hpExp748597, ht := by decide },
  { original := ⟨59901, by norm_num⟩, p := 748609, hp := Block59648.hp748609, r := 186296, t := 690213, hrt := by decide, hc1 := Block59648.hc1748609, hpExp := Block59648.hpExp748609, ht := by decide },
  { original := ⟨59902, by norm_num⟩, p := 748613, hp := Block59648.hp748613, r := 604930, t := 414040, hrt := by decide, hc1 := Block59648.hc1748613, hpExp := Block59648.hpExp748613, ht := by decide },
  { original := ⟨59903, by norm_num⟩, p := 748633, hp := Block59648.hp748633, r := 421046, t := 149323, hrt := by decide, hc1 := Block59648.hc1748633, hpExp := Block59648.hpExp748633, ht := by decide },
  { original := ⟨59904, by norm_num⟩, p := 748637, hp := Block59648.hp748637, r := 149656, t := 680544, hrt := by decide, hc1 := Block59648.hc1748637, hpExp := Block59648.hpExp748637, ht := by decide },
  { original := ⟨59905, by norm_num⟩, p := 748691, hp := Block59648.hp748691, r := 683637, t := 140568, hrt := by decide, hc1 := Block59648.hc1748691, hpExp := Block59648.hpExp748691, ht := by decide },
  { original := ⟨59906, by norm_num⟩, p := 748703, hp := Block59648.hp748703, r := 220735, t := 561407, hrt := by decide, hc1 := Block59648.hc1748703, hpExp := Block59648.hpExp748703, ht := by decide },
  { original := ⟨59907, by norm_num⟩, p := 748711, hp := Block59648.hp748711, r := 321706, t := 398542, hrt := by decide, hc1 := Block59648.hc1748711, hpExp := Block59648.hpExp748711, ht := by decide },
  { original := ⟨59908, by norm_num⟩, p := 748711, hp := Block59648.hp748711, r := 322508, t := 610317, hrt := by decide, hc1 := Block59648.hc1748711, hpExp := Block59648.hpExp748711, ht := by decide },
  { original := ⟨59909, by norm_num⟩, p := 748711, hp := Block59648.hp748711, r := 547263, t := 488563, hrt := by decide, hc1 := Block59648.hc1748711, hpExp := Block59648.hpExp748711, ht := by decide },
  { original := ⟨59910, by norm_num⟩, p := 748717, hp := Block59648.hp748717, r := 82385, t := 486473, hrt := by decide, hc1 := Block59648.hc1748717, hpExp := Block59648.hpExp748717, ht := by decide },
  { original := ⟨59911, by norm_num⟩, p := 748717, hp := Block59648.hp748717, r := 622898, t := 402252, hrt := by decide, hc1 := Block59648.hc1748717, hpExp := Block59648.hpExp748717, ht := by decide },
  { original := ⟨59912, by norm_num⟩, p := 748717, hp := Block59648.hp748717, r := 690566, t := 608709, hrt := by decide, hc1 := Block59648.hc1748717, hpExp := Block59648.hpExp748717, ht := by decide },
  { original := ⟨59913, by norm_num⟩, p := 748723, hp := Block59648.hp748723, r := 56932, t := 255760, hrt := by decide, hc1 := Block59648.hc1748723, hpExp := Block59648.hpExp748723, ht := by decide },
  { original := ⟨59914, by norm_num⟩, p := 748723, hp := Block59648.hp748723, r := 154424, t := 649677, hrt := by decide, hc1 := Block59648.hc1748723, hpExp := Block59648.hpExp748723, ht := by decide },
  { original := ⟨59915, by norm_num⟩, p := 748723, hp := Block59648.hp748723, r := 201421, t := 592009, hrt := by decide, hc1 := Block59648.hc1748723, hpExp := Block59648.hpExp748723, ht := by decide },
  { original := ⟨59916, by norm_num⟩, p := 748729, hp := Block59648.hp748729, r := 265462, t := 415461, hrt := by decide, hc1 := Block59648.hc1748729, hpExp := Block59648.hpExp748729, ht := by decide },
  { original := ⟨59917, by norm_num⟩, p := 748763, hp := Block59648.hp748763, r := 454676, t := 420345, hrt := by decide, hc1 := Block59648.hc1748763, hpExp := Block59648.hpExp748763, ht := by decide },
  { original := ⟨59918, by norm_num⟩, p := 748801, hp := Block59648.hp748801, r := 45902, t := 617642, hrt := by decide, hc1 := Block59648.hc1748801, hpExp := Block59648.hpExp748801, ht := by decide },
  { original := ⟨59919, by norm_num⟩, p := 748801, hp := Block59648.hp748801, r := 326386, t := 143231, hrt := by decide, hc1 := Block59648.hc1748801, hpExp := Block59648.hpExp748801, ht := by decide },
  { original := ⟨59920, by norm_num⟩, p := 748801, hp := Block59648.hp748801, r := 493587, t := 736729, hrt := by decide, hc1 := Block59648.hc1748801, hpExp := Block59648.hpExp748801, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime59648 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert59648 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert59648_original : CertSeq 59648 cert59648 := by intro i; fin_cases i <;> rfl

theorem cert59648_rawRoot (i : Fin 256) : rawEval (cert59648 i).p (cert59648 i).r = 0 := by
  exact cert_rawRoot (cert59648 i)

@[simp] theorem prime59648_absNorm (i : Fin 256) :
    (prime59648 i).asIdeal.absNorm = (cert59648 i).p := by
  simp [prime59648]

@[simp] theorem prime59648_inertiaDeg (i : Fin 256) :
    (prime59648 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime59648]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert59648_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert59648_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59648_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime59648_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
