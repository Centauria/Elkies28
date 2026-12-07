import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block74752
theorem hp949427 : Nat.Prime 949427 := by norm_num
theorem hc1949427 : (K28Cubic.c1 : ZMod 949427) ≠ 0 := by decide
theorem hpExp949427 : ¬ 949427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949471 : Nat.Prime 949471 := by norm_num
theorem hc1949471 : (K28Cubic.c1 : ZMod 949471) ≠ 0 := by decide
theorem hpExp949471 : ¬ 949471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949477 : Nat.Prime 949477 := by norm_num
theorem hc1949477 : (K28Cubic.c1 : ZMod 949477) ≠ 0 := by decide
theorem hpExp949477 : ¬ 949477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949517 : Nat.Prime 949517 := by norm_num
theorem hc1949517 : (K28Cubic.c1 : ZMod 949517) ≠ 0 := by decide
theorem hpExp949517 : ¬ 949517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949523 : Nat.Prime 949523 := by norm_num
theorem hc1949523 : (K28Cubic.c1 : ZMod 949523) ≠ 0 := by decide
theorem hpExp949523 : ¬ 949523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949589 : Nat.Prime 949589 := by norm_num
theorem hc1949589 : (K28Cubic.c1 : ZMod 949589) ≠ 0 := by decide
theorem hpExp949589 : ¬ 949589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949607 : Nat.Prime 949607 := by norm_num
theorem hc1949607 : (K28Cubic.c1 : ZMod 949607) ≠ 0 := by decide
theorem hpExp949607 : ¬ 949607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949631 : Nat.Prime 949631 := by norm_num
theorem hc1949631 : (K28Cubic.c1 : ZMod 949631) ≠ 0 := by decide
theorem hpExp949631 : ¬ 949631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949633 : Nat.Prime 949633 := by norm_num
theorem hc1949633 : (K28Cubic.c1 : ZMod 949633) ≠ 0 := by decide
theorem hpExp949633 : ¬ 949633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949649 : Nat.Prime 949649 := by norm_num
theorem hc1949649 : (K28Cubic.c1 : ZMod 949649) ≠ 0 := by decide
theorem hpExp949649 : ¬ 949649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949651 : Nat.Prime 949651 := by norm_num
theorem hc1949651 : (K28Cubic.c1 : ZMod 949651) ≠ 0 := by decide
theorem hpExp949651 : ¬ 949651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949667 : Nat.Prime 949667 := by norm_num
theorem hc1949667 : (K28Cubic.c1 : ZMod 949667) ≠ 0 := by decide
theorem hpExp949667 : ¬ 949667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949687 : Nat.Prime 949687 := by norm_num
theorem hc1949687 : (K28Cubic.c1 : ZMod 949687) ≠ 0 := by decide
theorem hpExp949687 : ¬ 949687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949691 : Nat.Prime 949691 := by norm_num
theorem hc1949691 : (K28Cubic.c1 : ZMod 949691) ≠ 0 := by decide
theorem hpExp949691 : ¬ 949691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949699 : Nat.Prime 949699 := by norm_num
theorem hc1949699 : (K28Cubic.c1 : ZMod 949699) ≠ 0 := by decide
theorem hpExp949699 : ¬ 949699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949733 : Nat.Prime 949733 := by norm_num
theorem hc1949733 : (K28Cubic.c1 : ZMod 949733) ≠ 0 := by decide
theorem hpExp949733 : ¬ 949733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949771 : Nat.Prime 949771 := by norm_num
theorem hc1949771 : (K28Cubic.c1 : ZMod 949771) ≠ 0 := by decide
theorem hpExp949771 : ¬ 949771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949777 : Nat.Prime 949777 := by norm_num
theorem hc1949777 : (K28Cubic.c1 : ZMod 949777) ≠ 0 := by decide
theorem hpExp949777 : ¬ 949777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949789 : Nat.Prime 949789 := by norm_num
theorem hc1949789 : (K28Cubic.c1 : ZMod 949789) ≠ 0 := by decide
theorem hpExp949789 : ¬ 949789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949853 : Nat.Prime 949853 := by norm_num
theorem hc1949853 : (K28Cubic.c1 : ZMod 949853) ≠ 0 := by decide
theorem hpExp949853 : ¬ 949853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949937 : Nat.Prime 949937 := by norm_num
theorem hc1949937 : (K28Cubic.c1 : ZMod 949937) ≠ 0 := by decide
theorem hpExp949937 : ¬ 949937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949957 : Nat.Prime 949957 := by norm_num
theorem hc1949957 : (K28Cubic.c1 : ZMod 949957) ≠ 0 := by decide
theorem hpExp949957 : ¬ 949957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949961 : Nat.Prime 949961 := by norm_num
theorem hc1949961 : (K28Cubic.c1 : ZMod 949961) ≠ 0 := by decide
theorem hpExp949961 : ¬ 949961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949967 : Nat.Prime 949967 := by norm_num
theorem hc1949967 : (K28Cubic.c1 : ZMod 949967) ≠ 0 := by decide
theorem hpExp949967 : ¬ 949967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp949997 : Nat.Prime 949997 := by norm_num
theorem hc1949997 : (K28Cubic.c1 : ZMod 949997) ≠ 0 := by decide
theorem hpExp949997 : ¬ 949997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 949997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950009 : Nat.Prime 950009 := by norm_num
theorem hc1950009 : (K28Cubic.c1 : ZMod 950009) ≠ 0 := by decide
theorem hpExp950009 : ¬ 950009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950029 : Nat.Prime 950029 := by norm_num
theorem hc1950029 : (K28Cubic.c1 : ZMod 950029) ≠ 0 := by decide
theorem hpExp950029 : ¬ 950029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950039 : Nat.Prime 950039 := by norm_num
theorem hc1950039 : (K28Cubic.c1 : ZMod 950039) ≠ 0 := by decide
theorem hpExp950039 : ¬ 950039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950041 : Nat.Prime 950041 := by norm_num
theorem hc1950041 : (K28Cubic.c1 : ZMod 950041) ≠ 0 := by decide
theorem hpExp950041 : ¬ 950041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950083 : Nat.Prime 950083 := by norm_num
theorem hc1950083 : (K28Cubic.c1 : ZMod 950083) ≠ 0 := by decide
theorem hpExp950083 : ¬ 950083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950099 : Nat.Prime 950099 := by norm_num
theorem hc1950099 : (K28Cubic.c1 : ZMod 950099) ≠ 0 := by decide
theorem hpExp950099 : ¬ 950099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950149 : Nat.Prime 950149 := by norm_num
theorem hc1950149 : (K28Cubic.c1 : ZMod 950149) ≠ 0 := by decide
theorem hpExp950149 : ¬ 950149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950177 : Nat.Prime 950177 := by norm_num
theorem hc1950177 : (K28Cubic.c1 : ZMod 950177) ≠ 0 := by decide
theorem hpExp950177 : ¬ 950177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950179 : Nat.Prime 950179 := by norm_num
theorem hc1950179 : (K28Cubic.c1 : ZMod 950179) ≠ 0 := by decide
theorem hpExp950179 : ¬ 950179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950207 : Nat.Prime 950207 := by norm_num
theorem hc1950207 : (K28Cubic.c1 : ZMod 950207) ≠ 0 := by decide
theorem hpExp950207 : ¬ 950207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950221 : Nat.Prime 950221 := by norm_num
theorem hc1950221 : (K28Cubic.c1 : ZMod 950221) ≠ 0 := by decide
theorem hpExp950221 : ¬ 950221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950227 : Nat.Prime 950227 := by norm_num
theorem hc1950227 : (K28Cubic.c1 : ZMod 950227) ≠ 0 := by decide
theorem hpExp950227 : ¬ 950227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950233 : Nat.Prime 950233 := by norm_num
theorem hc1950233 : (K28Cubic.c1 : ZMod 950233) ≠ 0 := by decide
theorem hpExp950233 : ¬ 950233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950239 : Nat.Prime 950239 := by norm_num
theorem hc1950239 : (K28Cubic.c1 : ZMod 950239) ≠ 0 := by decide
theorem hpExp950239 : ¬ 950239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950251 : Nat.Prime 950251 := by norm_num
theorem hc1950251 : (K28Cubic.c1 : ZMod 950251) ≠ 0 := by decide
theorem hpExp950251 : ¬ 950251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950269 : Nat.Prime 950269 := by norm_num
theorem hc1950269 : (K28Cubic.c1 : ZMod 950269) ≠ 0 := by decide
theorem hpExp950269 : ¬ 950269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950329 : Nat.Prime 950329 := by norm_num
theorem hc1950329 : (K28Cubic.c1 : ZMod 950329) ≠ 0 := by decide
theorem hpExp950329 : ¬ 950329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950347 : Nat.Prime 950347 := by norm_num
theorem hc1950347 : (K28Cubic.c1 : ZMod 950347) ≠ 0 := by decide
theorem hpExp950347 : ¬ 950347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950357 : Nat.Prime 950357 := by norm_num
theorem hc1950357 : (K28Cubic.c1 : ZMod 950357) ≠ 0 := by decide
theorem hpExp950357 : ¬ 950357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950363 : Nat.Prime 950363 := by norm_num
theorem hc1950363 : (K28Cubic.c1 : ZMod 950363) ≠ 0 := by decide
theorem hpExp950363 : ¬ 950363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950393 : Nat.Prime 950393 := by norm_num
theorem hc1950393 : (K28Cubic.c1 : ZMod 950393) ≠ 0 := by decide
theorem hpExp950393 : ¬ 950393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950401 : Nat.Prime 950401 := by norm_num
theorem hc1950401 : (K28Cubic.c1 : ZMod 950401) ≠ 0 := by decide
theorem hpExp950401 : ¬ 950401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950423 : Nat.Prime 950423 := by norm_num
theorem hc1950423 : (K28Cubic.c1 : ZMod 950423) ≠ 0 := by decide
theorem hpExp950423 : ¬ 950423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950459 : Nat.Prime 950459 := by norm_num
theorem hc1950459 : (K28Cubic.c1 : ZMod 950459) ≠ 0 := by decide
theorem hpExp950459 : ¬ 950459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950473 : Nat.Prime 950473 := by norm_num
theorem hc1950473 : (K28Cubic.c1 : ZMod 950473) ≠ 0 := by decide
theorem hpExp950473 : ¬ 950473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950479 : Nat.Prime 950479 := by norm_num
theorem hc1950479 : (K28Cubic.c1 : ZMod 950479) ≠ 0 := by decide
theorem hpExp950479 : ¬ 950479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950483 : Nat.Prime 950483 := by norm_num
theorem hc1950483 : (K28Cubic.c1 : ZMod 950483) ≠ 0 := by decide
theorem hpExp950483 : ¬ 950483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950507 : Nat.Prime 950507 := by norm_num
theorem hc1950507 : (K28Cubic.c1 : ZMod 950507) ≠ 0 := by decide
theorem hpExp950507 : ¬ 950507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950519 : Nat.Prime 950519 := by norm_num
theorem hc1950519 : (K28Cubic.c1 : ZMod 950519) ≠ 0 := by decide
theorem hpExp950519 : ¬ 950519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950527 : Nat.Prime 950527 := by norm_num
theorem hc1950527 : (K28Cubic.c1 : ZMod 950527) ≠ 0 := by decide
theorem hpExp950527 : ¬ 950527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950557 : Nat.Prime 950557 := by norm_num
theorem hc1950557 : (K28Cubic.c1 : ZMod 950557) ≠ 0 := by decide
theorem hpExp950557 : ¬ 950557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950569 : Nat.Prime 950569 := by norm_num
theorem hc1950569 : (K28Cubic.c1 : ZMod 950569) ≠ 0 := by decide
theorem hpExp950569 : ¬ 950569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950611 : Nat.Prime 950611 := by norm_num
theorem hc1950611 : (K28Cubic.c1 : ZMod 950611) ≠ 0 := by decide
theorem hpExp950611 : ¬ 950611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950617 : Nat.Prime 950617 := by norm_num
theorem hc1950617 : (K28Cubic.c1 : ZMod 950617) ≠ 0 := by decide
theorem hpExp950617 : ¬ 950617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950633 : Nat.Prime 950633 := by norm_num
theorem hc1950633 : (K28Cubic.c1 : ZMod 950633) ≠ 0 := by decide
theorem hpExp950633 : ¬ 950633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950639 : Nat.Prime 950639 := by norm_num
theorem hc1950639 : (K28Cubic.c1 : ZMod 950639) ≠ 0 := by decide
theorem hpExp950639 : ¬ 950639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950647 : Nat.Prime 950647 := by norm_num
theorem hc1950647 : (K28Cubic.c1 : ZMod 950647) ≠ 0 := by decide
theorem hpExp950647 : ¬ 950647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950671 : Nat.Prime 950671 := by norm_num
theorem hc1950671 : (K28Cubic.c1 : ZMod 950671) ≠ 0 := by decide
theorem hpExp950671 : ¬ 950671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950681 : Nat.Prime 950681 := by norm_num
theorem hc1950681 : (K28Cubic.c1 : ZMod 950681) ≠ 0 := by decide
theorem hpExp950681 : ¬ 950681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950689 : Nat.Prime 950689 := by norm_num
theorem hc1950689 : (K28Cubic.c1 : ZMod 950689) ≠ 0 := by decide
theorem hpExp950689 : ¬ 950689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950693 : Nat.Prime 950693 := by norm_num
theorem hc1950693 : (K28Cubic.c1 : ZMod 950693) ≠ 0 := by decide
theorem hpExp950693 : ¬ 950693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950699 : Nat.Prime 950699 := by norm_num
theorem hc1950699 : (K28Cubic.c1 : ZMod 950699) ≠ 0 := by decide
theorem hpExp950699 : ¬ 950699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950717 : Nat.Prime 950717 := by norm_num
theorem hc1950717 : (K28Cubic.c1 : ZMod 950717) ≠ 0 := by decide
theorem hpExp950717 : ¬ 950717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950743 : Nat.Prime 950743 := by norm_num
theorem hc1950743 : (K28Cubic.c1 : ZMod 950743) ≠ 0 := by decide
theorem hpExp950743 : ¬ 950743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950753 : Nat.Prime 950753 := by norm_num
theorem hc1950753 : (K28Cubic.c1 : ZMod 950753) ≠ 0 := by decide
theorem hpExp950753 : ¬ 950753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950783 : Nat.Prime 950783 := by norm_num
theorem hc1950783 : (K28Cubic.c1 : ZMod 950783) ≠ 0 := by decide
theorem hpExp950783 : ¬ 950783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950791 : Nat.Prime 950791 := by norm_num
theorem hc1950791 : (K28Cubic.c1 : ZMod 950791) ≠ 0 := by decide
theorem hpExp950791 : ¬ 950791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950809 : Nat.Prime 950809 := by norm_num
theorem hc1950809 : (K28Cubic.c1 : ZMod 950809) ≠ 0 := by decide
theorem hpExp950809 : ¬ 950809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950813 : Nat.Prime 950813 := by norm_num
theorem hc1950813 : (K28Cubic.c1 : ZMod 950813) ≠ 0 := by decide
theorem hpExp950813 : ¬ 950813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950819 : Nat.Prime 950819 := by norm_num
theorem hc1950819 : (K28Cubic.c1 : ZMod 950819) ≠ 0 := by decide
theorem hpExp950819 : ¬ 950819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950837 : Nat.Prime 950837 := by norm_num
theorem hc1950837 : (K28Cubic.c1 : ZMod 950837) ≠ 0 := by decide
theorem hpExp950837 : ¬ 950837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950839 : Nat.Prime 950839 := by norm_num
theorem hc1950839 : (K28Cubic.c1 : ZMod 950839) ≠ 0 := by decide
theorem hpExp950839 : ¬ 950839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950867 : Nat.Prime 950867 := by norm_num
theorem hc1950867 : (K28Cubic.c1 : ZMod 950867) ≠ 0 := by decide
theorem hpExp950867 : ¬ 950867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950869 : Nat.Prime 950869 := by norm_num
theorem hc1950869 : (K28Cubic.c1 : ZMod 950869) ≠ 0 := by decide
theorem hpExp950869 : ¬ 950869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950879 : Nat.Prime 950879 := by norm_num
theorem hc1950879 : (K28Cubic.c1 : ZMod 950879) ≠ 0 := by decide
theorem hpExp950879 : ¬ 950879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950921 : Nat.Prime 950921 := by norm_num
theorem hc1950921 : (K28Cubic.c1 : ZMod 950921) ≠ 0 := by decide
theorem hpExp950921 : ¬ 950921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950927 : Nat.Prime 950927 := by norm_num
theorem hc1950927 : (K28Cubic.c1 : ZMod 950927) ≠ 0 := by decide
theorem hpExp950927 : ¬ 950927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950933 : Nat.Prime 950933 := by norm_num
theorem hc1950933 : (K28Cubic.c1 : ZMod 950933) ≠ 0 := by decide
theorem hpExp950933 : ¬ 950933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950947 : Nat.Prime 950947 := by norm_num
theorem hc1950947 : (K28Cubic.c1 : ZMod 950947) ≠ 0 := by decide
theorem hpExp950947 : ¬ 950947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950953 : Nat.Prime 950953 := by norm_num
theorem hc1950953 : (K28Cubic.c1 : ZMod 950953) ≠ 0 := by decide
theorem hpExp950953 : ¬ 950953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950959 : Nat.Prime 950959 := by norm_num
theorem hc1950959 : (K28Cubic.c1 : ZMod 950959) ≠ 0 := by decide
theorem hpExp950959 : ¬ 950959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp950993 : Nat.Prime 950993 := by norm_num
theorem hc1950993 : (K28Cubic.c1 : ZMod 950993) ≠ 0 := by decide
theorem hpExp950993 : ¬ 950993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 950993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951019 : Nat.Prime 951019 := by norm_num
theorem hc1951019 : (K28Cubic.c1 : ZMod 951019) ≠ 0 := by decide
theorem hpExp951019 : ¬ 951019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951023 : Nat.Prime 951023 := by norm_num
theorem hc1951023 : (K28Cubic.c1 : ZMod 951023) ≠ 0 := by decide
theorem hpExp951023 : ¬ 951023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951061 : Nat.Prime 951061 := by norm_num
theorem hc1951061 : (K28Cubic.c1 : ZMod 951061) ≠ 0 := by decide
theorem hpExp951061 : ¬ 951061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951079 : Nat.Prime 951079 := by norm_num
theorem hc1951079 : (K28Cubic.c1 : ZMod 951079) ≠ 0 := by decide
theorem hpExp951079 : ¬ 951079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951089 : Nat.Prime 951089 := by norm_num
theorem hc1951089 : (K28Cubic.c1 : ZMod 951089) ≠ 0 := by decide
theorem hpExp951089 : ¬ 951089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951091 : Nat.Prime 951091 := by norm_num
theorem hc1951091 : (K28Cubic.c1 : ZMod 951091) ≠ 0 := by decide
theorem hpExp951091 : ¬ 951091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951101 : Nat.Prime 951101 := by norm_num
theorem hc1951101 : (K28Cubic.c1 : ZMod 951101) ≠ 0 := by decide
theorem hpExp951101 : ¬ 951101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951107 : Nat.Prime 951107 := by norm_num
theorem hc1951107 : (K28Cubic.c1 : ZMod 951107) ≠ 0 := by decide
theorem hpExp951107 : ¬ 951107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951109 : Nat.Prime 951109 := by norm_num
theorem hc1951109 : (K28Cubic.c1 : ZMod 951109) ≠ 0 := by decide
theorem hpExp951109 : ¬ 951109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951131 : Nat.Prime 951131 := by norm_num
theorem hc1951131 : (K28Cubic.c1 : ZMod 951131) ≠ 0 := by decide
theorem hpExp951131 : ¬ 951131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951151 : Nat.Prime 951151 := by norm_num
theorem hc1951151 : (K28Cubic.c1 : ZMod 951151) ≠ 0 := by decide
theorem hpExp951151 : ¬ 951151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951161 : Nat.Prime 951161 := by norm_num
theorem hc1951161 : (K28Cubic.c1 : ZMod 951161) ≠ 0 := by decide
theorem hpExp951161 : ¬ 951161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951221 : Nat.Prime 951221 := by norm_num
theorem hc1951221 : (K28Cubic.c1 : ZMod 951221) ≠ 0 := by decide
theorem hpExp951221 : ¬ 951221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951259 : Nat.Prime 951259 := by norm_num
theorem hc1951259 : (K28Cubic.c1 : ZMod 951259) ≠ 0 := by decide
theorem hpExp951259 : ¬ 951259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951281 : Nat.Prime 951281 := by norm_num
theorem hc1951281 : (K28Cubic.c1 : ZMod 951281) ≠ 0 := by decide
theorem hpExp951281 : ¬ 951281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951299 : Nat.Prime 951299 := by norm_num
theorem hc1951299 : (K28Cubic.c1 : ZMod 951299) ≠ 0 := by decide
theorem hpExp951299 : ¬ 951299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951343 : Nat.Prime 951343 := by norm_num
theorem hc1951343 : (K28Cubic.c1 : ZMod 951343) ≠ 0 := by decide
theorem hpExp951343 : ¬ 951343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951367 : Nat.Prime 951367 := by norm_num
theorem hc1951367 : (K28Cubic.c1 : ZMod 951367) ≠ 0 := by decide
theorem hpExp951367 : ¬ 951367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951389 : Nat.Prime 951389 := by norm_num
theorem hc1951389 : (K28Cubic.c1 : ZMod 951389) ≠ 0 := by decide
theorem hpExp951389 : ¬ 951389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951407 : Nat.Prime 951407 := by norm_num
theorem hc1951407 : (K28Cubic.c1 : ZMod 951407) ≠ 0 := by decide
theorem hpExp951407 : ¬ 951407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951413 : Nat.Prime 951413 := by norm_num
theorem hc1951413 : (K28Cubic.c1 : ZMod 951413) ≠ 0 := by decide
theorem hpExp951413 : ¬ 951413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951427 : Nat.Prime 951427 := by norm_num
theorem hc1951427 : (K28Cubic.c1 : ZMod 951427) ≠ 0 := by decide
theorem hpExp951427 : ¬ 951427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951437 : Nat.Prime 951437 := by norm_num
theorem hc1951437 : (K28Cubic.c1 : ZMod 951437) ≠ 0 := by decide
theorem hpExp951437 : ¬ 951437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951469 : Nat.Prime 951469 := by norm_num
theorem hc1951469 : (K28Cubic.c1 : ZMod 951469) ≠ 0 := by decide
theorem hpExp951469 : ¬ 951469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951479 : Nat.Prime 951479 := by norm_num
theorem hc1951479 : (K28Cubic.c1 : ZMod 951479) ≠ 0 := by decide
theorem hpExp951479 : ¬ 951479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951491 : Nat.Prime 951491 := by norm_num
theorem hc1951491 : (K28Cubic.c1 : ZMod 951491) ≠ 0 := by decide
theorem hpExp951491 : ¬ 951491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951497 : Nat.Prime 951497 := by norm_num
theorem hc1951497 : (K28Cubic.c1 : ZMod 951497) ≠ 0 := by decide
theorem hpExp951497 : ¬ 951497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951553 : Nat.Prime 951553 := by norm_num
theorem hc1951553 : (K28Cubic.c1 : ZMod 951553) ≠ 0 := by decide
theorem hpExp951553 : ¬ 951553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951557 : Nat.Prime 951557 := by norm_num
theorem hc1951557 : (K28Cubic.c1 : ZMod 951557) ≠ 0 := by decide
theorem hpExp951557 : ¬ 951557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951571 : Nat.Prime 951571 := by norm_num
theorem hc1951571 : (K28Cubic.c1 : ZMod 951571) ≠ 0 := by decide
theorem hpExp951571 : ¬ 951571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951583 : Nat.Prime 951583 := by norm_num
theorem hc1951583 : (K28Cubic.c1 : ZMod 951583) ≠ 0 := by decide
theorem hpExp951583 : ¬ 951583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951589 : Nat.Prime 951589 := by norm_num
theorem hc1951589 : (K28Cubic.c1 : ZMod 951589) ≠ 0 := by decide
theorem hpExp951589 : ¬ 951589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951623 : Nat.Prime 951623 := by norm_num
theorem hc1951623 : (K28Cubic.c1 : ZMod 951623) ≠ 0 := by decide
theorem hpExp951623 : ¬ 951623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951637 : Nat.Prime 951637 := by norm_num
theorem hc1951637 : (K28Cubic.c1 : ZMod 951637) ≠ 0 := by decide
theorem hpExp951637 : ¬ 951637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951641 : Nat.Prime 951641 := by norm_num
theorem hc1951641 : (K28Cubic.c1 : ZMod 951641) ≠ 0 := by decide
theorem hpExp951641 : ¬ 951641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951647 : Nat.Prime 951647 := by norm_num
theorem hc1951647 : (K28Cubic.c1 : ZMod 951647) ≠ 0 := by decide
theorem hpExp951647 : ¬ 951647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951697 : Nat.Prime 951697 := by norm_num
theorem hc1951697 : (K28Cubic.c1 : ZMod 951697) ≠ 0 := by decide
theorem hpExp951697 : ¬ 951697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951749 : Nat.Prime 951749 := by norm_num
theorem hc1951749 : (K28Cubic.c1 : ZMod 951749) ≠ 0 := by decide
theorem hpExp951749 : ¬ 951749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951781 : Nat.Prime 951781 := by norm_num
theorem hc1951781 : (K28Cubic.c1 : ZMod 951781) ≠ 0 := by decide
theorem hpExp951781 : ¬ 951781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951791 : Nat.Prime 951791 := by norm_num
theorem hc1951791 : (K28Cubic.c1 : ZMod 951791) ≠ 0 := by decide
theorem hpExp951791 : ¬ 951791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951803 : Nat.Prime 951803 := by norm_num
theorem hc1951803 : (K28Cubic.c1 : ZMod 951803) ≠ 0 := by decide
theorem hpExp951803 : ¬ 951803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951829 : Nat.Prime 951829 := by norm_num
theorem hc1951829 : (K28Cubic.c1 : ZMod 951829) ≠ 0 := by decide
theorem hpExp951829 : ¬ 951829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951851 : Nat.Prime 951851 := by norm_num
theorem hc1951851 : (K28Cubic.c1 : ZMod 951851) ≠ 0 := by decide
theorem hpExp951851 : ¬ 951851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951887 : Nat.Prime 951887 := by norm_num
theorem hc1951887 : (K28Cubic.c1 : ZMod 951887) ≠ 0 := by decide
theorem hpExp951887 : ¬ 951887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951893 : Nat.Prime 951893 := by norm_num
theorem hc1951893 : (K28Cubic.c1 : ZMod 951893) ≠ 0 := by decide
theorem hpExp951893 : ¬ 951893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951941 : Nat.Prime 951941 := by norm_num
theorem hc1951941 : (K28Cubic.c1 : ZMod 951941) ≠ 0 := by decide
theorem hpExp951941 : ¬ 951941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951943 : Nat.Prime 951943 := by norm_num
theorem hc1951943 : (K28Cubic.c1 : ZMod 951943) ≠ 0 := by decide
theorem hpExp951943 : ¬ 951943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951959 : Nat.Prime 951959 := by norm_num
theorem hc1951959 : (K28Cubic.c1 : ZMod 951959) ≠ 0 := by decide
theorem hpExp951959 : ¬ 951959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951967 : Nat.Prime 951967 := by norm_num
theorem hc1951967 : (K28Cubic.c1 : ZMod 951967) ≠ 0 := by decide
theorem hpExp951967 : ¬ 951967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp951997 : Nat.Prime 951997 := by norm_num
theorem hc1951997 : (K28Cubic.c1 : ZMod 951997) ≠ 0 := by decide
theorem hpExp951997 : ¬ 951997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 951997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952009 : Nat.Prime 952009 := by norm_num
theorem hc1952009 : (K28Cubic.c1 : ZMod 952009) ≠ 0 := by decide
theorem hpExp952009 : ¬ 952009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952037 : Nat.Prime 952037 := by norm_num
theorem hc1952037 : (K28Cubic.c1 : ZMod 952037) ≠ 0 := by decide
theorem hpExp952037 : ¬ 952037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952087 : Nat.Prime 952087 := by norm_num
theorem hc1952087 : (K28Cubic.c1 : ZMod 952087) ≠ 0 := by decide
theorem hpExp952087 : ¬ 952087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952097 : Nat.Prime 952097 := by norm_num
theorem hc1952097 : (K28Cubic.c1 : ZMod 952097) ≠ 0 := by decide
theorem hpExp952097 : ¬ 952097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952111 : Nat.Prime 952111 := by norm_num
theorem hc1952111 : (K28Cubic.c1 : ZMod 952111) ≠ 0 := by decide
theorem hpExp952111 : ¬ 952111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952117 : Nat.Prime 952117 := by norm_num
theorem hc1952117 : (K28Cubic.c1 : ZMod 952117) ≠ 0 := by decide
theorem hpExp952117 : ¬ 952117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952123 : Nat.Prime 952123 := by norm_num
theorem hc1952123 : (K28Cubic.c1 : ZMod 952123) ≠ 0 := by decide
theorem hpExp952123 : ¬ 952123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952129 : Nat.Prime 952129 := by norm_num
theorem hc1952129 : (K28Cubic.c1 : ZMod 952129) ≠ 0 := by decide
theorem hpExp952129 : ¬ 952129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952151 : Nat.Prime 952151 := by norm_num
theorem hc1952151 : (K28Cubic.c1 : ZMod 952151) ≠ 0 := by decide
theorem hpExp952151 : ¬ 952151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952163 : Nat.Prime 952163 := by norm_num
theorem hc1952163 : (K28Cubic.c1 : ZMod 952163) ≠ 0 := by decide
theorem hpExp952163 : ¬ 952163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952169 : Nat.Prime 952169 := by norm_num
theorem hc1952169 : (K28Cubic.c1 : ZMod 952169) ≠ 0 := by decide
theorem hpExp952169 : ¬ 952169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952183 : Nat.Prime 952183 := by norm_num
theorem hc1952183 : (K28Cubic.c1 : ZMod 952183) ≠ 0 := by decide
theorem hpExp952183 : ¬ 952183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952219 : Nat.Prime 952219 := by norm_num
theorem hc1952219 : (K28Cubic.c1 : ZMod 952219) ≠ 0 := by decide
theorem hpExp952219 : ¬ 952219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952247 : Nat.Prime 952247 := by norm_num
theorem hc1952247 : (K28Cubic.c1 : ZMod 952247) ≠ 0 := by decide
theorem hpExp952247 : ¬ 952247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952253 : Nat.Prime 952253 := by norm_num
theorem hc1952253 : (K28Cubic.c1 : ZMod 952253) ≠ 0 := by decide
theorem hpExp952253 : ¬ 952253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952277 : Nat.Prime 952277 := by norm_num
theorem hc1952277 : (K28Cubic.c1 : ZMod 952277) ≠ 0 := by decide
theorem hpExp952277 : ¬ 952277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952279 : Nat.Prime 952279 := by norm_num
theorem hc1952279 : (K28Cubic.c1 : ZMod 952279) ≠ 0 := by decide
theorem hpExp952279 : ¬ 952279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952291 : Nat.Prime 952291 := by norm_num
theorem hc1952291 : (K28Cubic.c1 : ZMod 952291) ≠ 0 := by decide
theorem hpExp952291 : ¬ 952291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952297 : Nat.Prime 952297 := by norm_num
theorem hc1952297 : (K28Cubic.c1 : ZMod 952297) ≠ 0 := by decide
theorem hpExp952297 : ¬ 952297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952349 : Nat.Prime 952349 := by norm_num
theorem hc1952349 : (K28Cubic.c1 : ZMod 952349) ≠ 0 := by decide
theorem hpExp952349 : ¬ 952349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952379 : Nat.Prime 952379 := by norm_num
theorem hc1952379 : (K28Cubic.c1 : ZMod 952379) ≠ 0 := by decide
theorem hpExp952379 : ¬ 952379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952423 : Nat.Prime 952423 := by norm_num
theorem hc1952423 : (K28Cubic.c1 : ZMod 952423) ≠ 0 := by decide
theorem hpExp952423 : ¬ 952423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952429 : Nat.Prime 952429 := by norm_num
theorem hc1952429 : (K28Cubic.c1 : ZMod 952429) ≠ 0 := by decide
theorem hpExp952429 : ¬ 952429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952439 : Nat.Prime 952439 := by norm_num
theorem hc1952439 : (K28Cubic.c1 : ZMod 952439) ≠ 0 := by decide
theorem hpExp952439 : ¬ 952439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952481 : Nat.Prime 952481 := by norm_num
theorem hc1952481 : (K28Cubic.c1 : ZMod 952481) ≠ 0 := by decide
theorem hpExp952481 : ¬ 952481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952487 : Nat.Prime 952487 := by norm_num
theorem hc1952487 : (K28Cubic.c1 : ZMod 952487) ≠ 0 := by decide
theorem hpExp952487 : ¬ 952487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952507 : Nat.Prime 952507 := by norm_num
theorem hc1952507 : (K28Cubic.c1 : ZMod 952507) ≠ 0 := by decide
theorem hpExp952507 : ¬ 952507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952513 : Nat.Prime 952513 := by norm_num
theorem hc1952513 : (K28Cubic.c1 : ZMod 952513) ≠ 0 := by decide
theorem hpExp952513 : ¬ 952513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952541 : Nat.Prime 952541 := by norm_num
theorem hc1952541 : (K28Cubic.c1 : ZMod 952541) ≠ 0 := by decide
theorem hpExp952541 : ¬ 952541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952559 : Nat.Prime 952559 := by norm_num
theorem hc1952559 : (K28Cubic.c1 : ZMod 952559) ≠ 0 := by decide
theorem hpExp952559 : ¬ 952559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952573 : Nat.Prime 952573 := by norm_num
theorem hc1952573 : (K28Cubic.c1 : ZMod 952573) ≠ 0 := by decide
theorem hpExp952573 : ¬ 952573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952583 : Nat.Prime 952583 := by norm_num
theorem hc1952583 : (K28Cubic.c1 : ZMod 952583) ≠ 0 := by decide
theorem hpExp952583 : ¬ 952583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952619 : Nat.Prime 952619 := by norm_num
theorem hc1952619 : (K28Cubic.c1 : ZMod 952619) ≠ 0 := by decide
theorem hpExp952619 : ¬ 952619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952669 : Nat.Prime 952669 := by norm_num
theorem hc1952669 : (K28Cubic.c1 : ZMod 952669) ≠ 0 := by decide
theorem hpExp952669 : ¬ 952669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952687 : Nat.Prime 952687 := by norm_num
theorem hc1952687 : (K28Cubic.c1 : ZMod 952687) ≠ 0 := by decide
theorem hpExp952687 : ¬ 952687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952691 : Nat.Prime 952691 := by norm_num
theorem hc1952691 : (K28Cubic.c1 : ZMod 952691) ≠ 0 := by decide
theorem hpExp952691 : ¬ 952691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952709 : Nat.Prime 952709 := by norm_num
theorem hc1952709 : (K28Cubic.c1 : ZMod 952709) ≠ 0 := by decide
theorem hpExp952709 : ¬ 952709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952739 : Nat.Prime 952739 := by norm_num
theorem hc1952739 : (K28Cubic.c1 : ZMod 952739) ≠ 0 := by decide
theorem hpExp952739 : ¬ 952739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp952753 : Nat.Prime 952753 := by norm_num
theorem hc1952753 : (K28Cubic.c1 : ZMod 952753) ≠ 0 := by decide
theorem hpExp952753 : ¬ 952753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 952753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block74752

/-- Raw-root certificates 74752 through 75007; original columns are stored explicitly. -/
def cert74752 : Fin 256 → RootCert := ![
  { original := ⟨74769, by norm_num⟩, p := 949427, hp := Block74752.hp949427, r := 888707, t := 805901, hrt := by decide, hc1 := Block74752.hc1949427, hpExp := Block74752.hpExp949427, ht := by decide },
  { original := ⟨74770, by norm_num⟩, p := 949471, hp := Block74752.hp949471, r := 920725, t := 418200, hrt := by decide, hc1 := Block74752.hc1949471, hpExp := Block74752.hpExp949471, ht := by decide },
  { original := ⟨74771, by norm_num⟩, p := 949477, hp := Block74752.hp949477, r := 122550, t := 200229, hrt := by decide, hc1 := Block74752.hc1949477, hpExp := Block74752.hpExp949477, ht := by decide },
  { original := ⟨74772, by norm_num⟩, p := 949477, hp := Block74752.hp949477, r := 288170, t := 386829, hrt := by decide, hc1 := Block74752.hc1949477, hpExp := Block74752.hpExp949477, ht := by decide },
  { original := ⟨74773, by norm_num⟩, p := 949477, hp := Block74752.hp949477, r := 396765, t := 362419, hrt := by decide, hc1 := Block74752.hc1949477, hpExp := Block74752.hpExp949477, ht := by decide },
  { original := ⟨74774, by norm_num⟩, p := 949517, hp := Block74752.hp949517, r := 56086, t := 883355, hrt := by decide, hc1 := Block74752.hc1949517, hpExp := Block74752.hpExp949517, ht := by decide },
  { original := ⟨74775, by norm_num⟩, p := 949523, hp := Block74752.hp949523, r := 766059, t := 377460, hrt := by decide, hc1 := Block74752.hc1949523, hpExp := Block74752.hpExp949523, ht := by decide },
  { original := ⟨74776, by norm_num⟩, p := 949589, hp := Block74752.hp949589, r := 700253, t := 307355, hrt := by decide, hc1 := Block74752.hc1949589, hpExp := Block74752.hpExp949589, ht := by decide },
  { original := ⟨74777, by norm_num⟩, p := 949607, hp := Block74752.hp949607, r := 499907, t := 199176, hrt := by decide, hc1 := Block74752.hc1949607, hpExp := Block74752.hpExp949607, ht := by decide },
  { original := ⟨74778, by norm_num⟩, p := 949631, hp := Block74752.hp949631, r := 552422, t := 782890, hrt := by decide, hc1 := Block74752.hc1949631, hpExp := Block74752.hpExp949631, ht := by decide },
  { original := ⟨74779, by norm_num⟩, p := 949633, hp := Block74752.hp949633, r := 2560, t := 749679, hrt := by decide, hc1 := Block74752.hc1949633, hpExp := Block74752.hpExp949633, ht := by decide },
  { original := ⟨74780, by norm_num⟩, p := 949633, hp := Block74752.hp949633, r := 131297, t := 542212, hrt := by decide, hc1 := Block74752.hc1949633, hpExp := Block74752.hpExp949633, ht := by decide },
  { original := ⟨74781, by norm_num⟩, p := 949633, hp := Block74752.hp949633, r := 235504, t := 607375, hrt := by decide, hc1 := Block74752.hc1949633, hpExp := Block74752.hpExp949633, ht := by decide },
  { original := ⟨74782, by norm_num⟩, p := 949649, hp := Block74752.hp949649, r := 129269, t := 835710, hrt := by decide, hc1 := Block74752.hc1949649, hpExp := Block74752.hpExp949649, ht := by decide },
  { original := ⟨74783, by norm_num⟩, p := 949651, hp := Block74752.hp949651, r := 346129, t := 917934, hrt := by decide, hc1 := Block74752.hc1949651, hpExp := Block74752.hpExp949651, ht := by decide },
  { original := ⟨74784, by norm_num⟩, p := 949651, hp := Block74752.hp949651, r := 395223, t := 708651, hrt := by decide, hc1 := Block74752.hc1949651, hpExp := Block74752.hpExp949651, ht := by decide },
  { original := ⟨74785, by norm_num⟩, p := 949651, hp := Block74752.hp949651, r := 779250, t := 272717, hrt := by decide, hc1 := Block74752.hc1949651, hpExp := Block74752.hpExp949651, ht := by decide },
  { original := ⟨74786, by norm_num⟩, p := 949667, hp := Block74752.hp949667, r := 326414, t := 886922, hrt := by decide, hc1 := Block74752.hc1949667, hpExp := Block74752.hpExp949667, ht := by decide },
  { original := ⟨74787, by norm_num⟩, p := 949687, hp := Block74752.hp949687, r := 812677, t := 110043, hrt := by decide, hc1 := Block74752.hc1949687, hpExp := Block74752.hpExp949687, ht := by decide },
  { original := ⟨74788, by norm_num⟩, p := 949691, hp := Block74752.hp949691, r := 624040, t := 18813, hrt := by decide, hc1 := Block74752.hc1949691, hpExp := Block74752.hpExp949691, ht := by decide },
  { original := ⟨74789, by norm_num⟩, p := 949699, hp := Block74752.hp949699, r := 395768, t := 314066, hrt := by decide, hc1 := Block74752.hc1949699, hpExp := Block74752.hpExp949699, ht := by decide },
  { original := ⟨74790, by norm_num⟩, p := 949699, hp := Block74752.hp949699, r := 752938, t := 221131, hrt := by decide, hc1 := Block74752.hc1949699, hpExp := Block74752.hpExp949699, ht := by decide },
  { original := ⟨74791, by norm_num⟩, p := 949699, hp := Block74752.hp949699, r := 835513, t := 414502, hrt := by decide, hc1 := Block74752.hc1949699, hpExp := Block74752.hpExp949699, ht := by decide },
  { original := ⟨74792, by norm_num⟩, p := 949733, hp := Block74752.hp949733, r := 58226, t := 414857, hrt := by decide, hc1 := Block74752.hc1949733, hpExp := Block74752.hpExp949733, ht := by decide },
  { original := ⟨74793, by norm_num⟩, p := 949733, hp := Block74752.hp949733, r := 108478, t := 6160, hrt := by decide, hc1 := Block74752.hc1949733, hpExp := Block74752.hpExp949733, ht := by decide },
  { original := ⟨74794, by norm_num⟩, p := 949733, hp := Block74752.hp949733, r := 364017, t := 528716, hrt := by decide, hc1 := Block74752.hc1949733, hpExp := Block74752.hpExp949733, ht := by decide },
  { original := ⟨74795, by norm_num⟩, p := 949771, hp := Block74752.hp949771, r := 10481, t := 565818, hrt := by decide, hc1 := Block74752.hc1949771, hpExp := Block74752.hpExp949771, ht := by decide },
  { original := ⟨74796, by norm_num⟩, p := 949771, hp := Block74752.hp949771, r := 632871, t := 158125, hrt := by decide, hc1 := Block74752.hc1949771, hpExp := Block74752.hpExp949771, ht := by decide },
  { original := ⟨74797, by norm_num⟩, p := 949771, hp := Block74752.hp949771, r := 911030, t := 225828, hrt := by decide, hc1 := Block74752.hc1949771, hpExp := Block74752.hpExp949771, ht := by decide },
  { original := ⟨74798, by norm_num⟩, p := 949777, hp := Block74752.hp949777, r := 530306, t := 620365, hrt := by decide, hc1 := Block74752.hc1949777, hpExp := Block74752.hpExp949777, ht := by decide },
  { original := ⟨74799, by norm_num⟩, p := 949777, hp := Block74752.hp949777, r := 849443, t := 389403, hrt := by decide, hc1 := Block74752.hc1949777, hpExp := Block74752.hpExp949777, ht := by decide },
  { original := ⟨74800, by norm_num⟩, p := 949777, hp := Block74752.hp949777, r := 859329, t := 889786, hrt := by decide, hc1 := Block74752.hc1949777, hpExp := Block74752.hpExp949777, ht := by decide },
  { original := ⟨74801, by norm_num⟩, p := 949789, hp := Block74752.hp949789, r := 742033, t := 811855, hrt := by decide, hc1 := Block74752.hc1949789, hpExp := Block74752.hpExp949789, ht := by decide },
  { original := ⟨74802, by norm_num⟩, p := 949853, hp := Block74752.hp949853, r := 711675, t := 894205, hrt := by decide, hc1 := Block74752.hc1949853, hpExp := Block74752.hpExp949853, ht := by decide },
  { original := ⟨74803, by norm_num⟩, p := 949937, hp := Block74752.hp949937, r := 99732, t := 440814, hrt := by decide, hc1 := Block74752.hc1949937, hpExp := Block74752.hpExp949937, ht := by decide },
  { original := ⟨74804, by norm_num⟩, p := 949957, hp := Block74752.hp949957, r := 68819, t := 257543, hrt := by decide, hc1 := Block74752.hc1949957, hpExp := Block74752.hpExp949957, ht := by decide },
  { original := ⟨74805, by norm_num⟩, p := 949957, hp := Block74752.hp949957, r := 459171, t := 91052, hrt := by decide, hc1 := Block74752.hc1949957, hpExp := Block74752.hpExp949957, ht := by decide },
  { original := ⟨74806, by norm_num⟩, p := 949957, hp := Block74752.hp949957, r := 472133, t := 601362, hrt := by decide, hc1 := Block74752.hc1949957, hpExp := Block74752.hpExp949957, ht := by decide },
  { original := ⟨74807, by norm_num⟩, p := 949961, hp := Block74752.hp949961, r := 259993, t := 750692, hrt := by decide, hc1 := Block74752.hc1949961, hpExp := Block74752.hpExp949961, ht := by decide },
  { original := ⟨74808, by norm_num⟩, p := 949961, hp := Block74752.hp949961, r := 472297, t := 586600, hrt := by decide, hc1 := Block74752.hc1949961, hpExp := Block74752.hpExp949961, ht := by decide },
  { original := ⟨74809, by norm_num⟩, p := 949961, hp := Block74752.hp949961, r := 633775, t := 562630, hrt := by decide, hc1 := Block74752.hc1949961, hpExp := Block74752.hpExp949961, ht := by decide },
  { original := ⟨74810, by norm_num⟩, p := 949967, hp := Block74752.hp949967, r := 68694, t := 9061, hrt := by decide, hc1 := Block74752.hc1949967, hpExp := Block74752.hpExp949967, ht := by decide },
  { original := ⟨74811, by norm_num⟩, p := 949997, hp := Block74752.hp949997, r := 485771, t := 554587, hrt := by decide, hc1 := Block74752.hc1949997, hpExp := Block74752.hpExp949997, ht := by decide },
  { original := ⟨74812, by norm_num⟩, p := 950009, hp := Block74752.hp950009, r := 813313, t := 510500, hrt := by decide, hc1 := Block74752.hc1950009, hpExp := Block74752.hpExp950009, ht := by decide },
  { original := ⟨74813, by norm_num⟩, p := 950029, hp := Block74752.hp950029, r := 33738, t := 257201, hrt := by decide, hc1 := Block74752.hc1950029, hpExp := Block74752.hpExp950029, ht := by decide },
  { original := ⟨74814, by norm_num⟩, p := 950029, hp := Block74752.hp950029, r := 327312, t := 854647, hrt := by decide, hc1 := Block74752.hc1950029, hpExp := Block74752.hpExp950029, ht := by decide },
  { original := ⟨74815, by norm_num⟩, p := 950029, hp := Block74752.hp950029, r := 440591, t := 788210, hrt := by decide, hc1 := Block74752.hc1950029, hpExp := Block74752.hpExp950029, ht := by decide },
  { original := ⟨74816, by norm_num⟩, p := 950039, hp := Block74752.hp950039, r := 845429, t := 17197, hrt := by decide, hc1 := Block74752.hc1950039, hpExp := Block74752.hpExp950039, ht := by decide },
  { original := ⟨74817, by norm_num⟩, p := 950041, hp := Block74752.hp950041, r := 477037, t := 677759, hrt := by decide, hc1 := Block74752.hc1950041, hpExp := Block74752.hpExp950041, ht := by decide },
  { original := ⟨74818, by norm_num⟩, p := 950083, hp := Block74752.hp950083, r := 3614, t := 433039, hrt := by decide, hc1 := Block74752.hc1950083, hpExp := Block74752.hpExp950083, ht := by decide },
  { original := ⟨74819, by norm_num⟩, p := 950099, hp := Block74752.hp950099, r := 845759, t := 941739, hrt := by decide, hc1 := Block74752.hc1950099, hpExp := Block74752.hpExp950099, ht := by decide },
  { original := ⟨74820, by norm_num⟩, p := 950149, hp := Block74752.hp950149, r := 14175, t := 127988, hrt := by decide, hc1 := Block74752.hc1950149, hpExp := Block74752.hpExp950149, ht := by decide },
  { original := ⟨74821, by norm_num⟩, p := 950149, hp := Block74752.hp950149, r := 388778, t := 49944, hrt := by decide, hc1 := Block74752.hc1950149, hpExp := Block74752.hpExp950149, ht := by decide },
  { original := ⟨74822, by norm_num⟩, p := 950149, hp := Block74752.hp950149, r := 779845, t := 772217, hrt := by decide, hc1 := Block74752.hc1950149, hpExp := Block74752.hpExp950149, ht := by decide },
  { original := ⟨74823, by norm_num⟩, p := 950177, hp := Block74752.hp950177, r := 426895, t := 3398, hrt := by decide, hc1 := Block74752.hc1950177, hpExp := Block74752.hpExp950177, ht := by decide },
  { original := ⟨74824, by norm_num⟩, p := 950179, hp := Block74752.hp950179, r := 307774, t := 701420, hrt := by decide, hc1 := Block74752.hc1950179, hpExp := Block74752.hpExp950179, ht := by decide },
  { original := ⟨74825, by norm_num⟩, p := 950179, hp := Block74752.hp950179, r := 453814, t := 33608, hrt := by decide, hc1 := Block74752.hc1950179, hpExp := Block74752.hpExp950179, ht := by decide },
  { original := ⟨74826, by norm_num⟩, p := 950179, hp := Block74752.hp950179, r := 754857, t := 215151, hrt := by decide, hc1 := Block74752.hc1950179, hpExp := Block74752.hpExp950179, ht := by decide },
  { original := ⟨74827, by norm_num⟩, p := 950207, hp := Block74752.hp950207, r := 78562, t := 157723, hrt := by decide, hc1 := Block74752.hc1950207, hpExp := Block74752.hpExp950207, ht := by decide },
  { original := ⟨74828, by norm_num⟩, p := 950221, hp := Block74752.hp950221, r := 560010, t := 557962, hrt := by decide, hc1 := Block74752.hc1950221, hpExp := Block74752.hpExp950221, ht := by decide },
  { original := ⟨74829, by norm_num⟩, p := 950227, hp := Block74752.hp950227, r := 223745, t := 39251, hrt := by decide, hc1 := Block74752.hc1950227, hpExp := Block74752.hpExp950227, ht := by decide },
  { original := ⟨74830, by norm_num⟩, p := 950233, hp := Block74752.hp950233, r := 244286, t := 239813, hrt := by decide, hc1 := Block74752.hc1950233, hpExp := Block74752.hpExp950233, ht := by decide },
  { original := ⟨74831, by norm_num⟩, p := 950239, hp := Block74752.hp950239, r := 120927, t := 797546, hrt := by decide, hc1 := Block74752.hc1950239, hpExp := Block74752.hpExp950239, ht := by decide },
  { original := ⟨74832, by norm_num⟩, p := 950251, hp := Block74752.hp950251, r := 554263, t := 79781, hrt := by decide, hc1 := Block74752.hc1950251, hpExp := Block74752.hpExp950251, ht := by decide },
  { original := ⟨74833, by norm_num⟩, p := 950269, hp := Block74752.hp950269, r := 127345, t := 18732, hrt := by decide, hc1 := Block74752.hc1950269, hpExp := Block74752.hpExp950269, ht := by decide },
  { original := ⟨74834, by norm_num⟩, p := 950269, hp := Block74752.hp950269, r := 447923, t := 930503, hrt := by decide, hc1 := Block74752.hc1950269, hpExp := Block74752.hpExp950269, ht := by decide },
  { original := ⟨74835, by norm_num⟩, p := 950269, hp := Block74752.hp950269, r := 497414, t := 1034, hrt := by decide, hc1 := Block74752.hc1950269, hpExp := Block74752.hpExp950269, ht := by decide },
  { original := ⟨74836, by norm_num⟩, p := 950329, hp := Block74752.hp950329, r := 292905, t := 128012, hrt := by decide, hc1 := Block74752.hc1950329, hpExp := Block74752.hpExp950329, ht := by decide },
  { original := ⟨74837, by norm_num⟩, p := 950347, hp := Block74752.hp950347, r := 695804, t := 631206, hrt := by decide, hc1 := Block74752.hc1950347, hpExp := Block74752.hpExp950347, ht := by decide },
  { original := ⟨74838, by norm_num⟩, p := 950357, hp := Block74752.hp950357, r := 107248, t := 384070, hrt := by decide, hc1 := Block74752.hc1950357, hpExp := Block74752.hpExp950357, ht := by decide },
  { original := ⟨74839, by norm_num⟩, p := 950363, hp := Block74752.hp950363, r := 240049, t := 38261, hrt := by decide, hc1 := Block74752.hc1950363, hpExp := Block74752.hpExp950363, ht := by decide },
  { original := ⟨74840, by norm_num⟩, p := 950363, hp := Block74752.hp950363, r := 584410, t := 783860, hrt := by decide, hc1 := Block74752.hc1950363, hpExp := Block74752.hpExp950363, ht := by decide },
  { original := ⟨74841, by norm_num⟩, p := 950363, hp := Block74752.hp950363, r := 665962, t := 128242, hrt := by decide, hc1 := Block74752.hc1950363, hpExp := Block74752.hpExp950363, ht := by decide },
  { original := ⟨74842, by norm_num⟩, p := 950393, hp := Block74752.hp950393, r := 502231, t := 261792, hrt := by decide, hc1 := Block74752.hc1950393, hpExp := Block74752.hpExp950393, ht := by decide },
  { original := ⟨74843, by norm_num⟩, p := 950401, hp := Block74752.hp950401, r := 604549, t := 20443, hrt := by decide, hc1 := Block74752.hc1950401, hpExp := Block74752.hpExp950401, ht := by decide },
  { original := ⟨74844, by norm_num⟩, p := 950423, hp := Block74752.hp950423, r := 323172, t := 352116, hrt := by decide, hc1 := Block74752.hc1950423, hpExp := Block74752.hpExp950423, ht := by decide },
  { original := ⟨74845, by norm_num⟩, p := 950423, hp := Block74752.hp950423, r := 716392, t := 759530, hrt := by decide, hc1 := Block74752.hc1950423, hpExp := Block74752.hpExp950423, ht := by decide },
  { original := ⟨74846, by norm_num⟩, p := 950423, hp := Block74752.hp950423, r := 791806, t := 789200, hrt := by decide, hc1 := Block74752.hc1950423, hpExp := Block74752.hpExp950423, ht := by decide },
  { original := ⟨74847, by norm_num⟩, p := 950459, hp := Block74752.hp950459, r := 375492, t := 165406, hrt := by decide, hc1 := Block74752.hc1950459, hpExp := Block74752.hpExp950459, ht := by decide },
  { original := ⟨74848, by norm_num⟩, p := 950473, hp := Block74752.hp950473, r := 819091, t := 38731, hrt := by decide, hc1 := Block74752.hc1950473, hpExp := Block74752.hpExp950473, ht := by decide },
  { original := ⟨74849, by norm_num⟩, p := 950479, hp := Block74752.hp950479, r := 209708, t := 111975, hrt := by decide, hc1 := Block74752.hc1950479, hpExp := Block74752.hpExp950479, ht := by decide },
  { original := ⟨74850, by norm_num⟩, p := 950479, hp := Block74752.hp950479, r := 598251, t := 500141, hrt := by decide, hc1 := Block74752.hc1950479, hpExp := Block74752.hpExp950479, ht := by decide },
  { original := ⟨74851, by norm_num⟩, p := 950479, hp := Block74752.hp950479, r := 933576, t := 338363, hrt := by decide, hc1 := Block74752.hc1950479, hpExp := Block74752.hpExp950479, ht := by decide },
  { original := ⟨74852, by norm_num⟩, p := 950483, hp := Block74752.hp950483, r := 601484, t := 112054, hrt := by decide, hc1 := Block74752.hc1950483, hpExp := Block74752.hpExp950483, ht := by decide },
  { original := ⟨74853, by norm_num⟩, p := 950507, hp := Block74752.hp950507, r := 74934, t := 261167, hrt := by decide, hc1 := Block74752.hc1950507, hpExp := Block74752.hpExp950507, ht := by decide },
  { original := ⟨74854, by norm_num⟩, p := 950507, hp := Block74752.hp950507, r := 562107, t := 831385, hrt := by decide, hc1 := Block74752.hc1950507, hpExp := Block74752.hpExp950507, ht := by decide },
  { original := ⟨74855, by norm_num⟩, p := 950507, hp := Block74752.hp950507, r := 916704, t := 808462, hrt := by decide, hc1 := Block74752.hc1950507, hpExp := Block74752.hpExp950507, ht := by decide },
  { original := ⟨74856, by norm_num⟩, p := 950519, hp := Block74752.hp950519, r := 407834, t := 455277, hrt := by decide, hc1 := Block74752.hc1950519, hpExp := Block74752.hpExp950519, ht := by decide },
  { original := ⟨74857, by norm_num⟩, p := 950527, hp := Block74752.hp950527, r := 813632, t := 472009, hrt := by decide, hc1 := Block74752.hc1950527, hpExp := Block74752.hpExp950527, ht := by decide },
  { original := ⟨74858, by norm_num⟩, p := 950557, hp := Block74752.hp950557, r := 361610, t := 230850, hrt := by decide, hc1 := Block74752.hc1950557, hpExp := Block74752.hpExp950557, ht := by decide },
  { original := ⟨74859, by norm_num⟩, p := 950569, hp := Block74752.hp950569, r := 490676, t := 145459, hrt := by decide, hc1 := Block74752.hc1950569, hpExp := Block74752.hpExp950569, ht := by decide },
  { original := ⟨74860, by norm_num⟩, p := 950611, hp := Block74752.hp950611, r := 106309, t := 263303, hrt := by decide, hc1 := Block74752.hc1950611, hpExp := Block74752.hpExp950611, ht := by decide },
  { original := ⟨74861, by norm_num⟩, p := 950617, hp := Block74752.hp950617, r := 269251, t := 558579, hrt := by decide, hc1 := Block74752.hc1950617, hpExp := Block74752.hpExp950617, ht := by decide },
  { original := ⟨74862, by norm_num⟩, p := 950617, hp := Block74752.hp950617, r := 395864, t := 197996, hrt := by decide, hc1 := Block74752.hc1950617, hpExp := Block74752.hpExp950617, ht := by decide },
  { original := ⟨74863, by norm_num⟩, p := 950617, hp := Block74752.hp950617, r := 700088, t := 194042, hrt := by decide, hc1 := Block74752.hc1950617, hpExp := Block74752.hpExp950617, ht := by decide },
  { original := ⟨74864, by norm_num⟩, p := 950633, hp := Block74752.hp950633, r := 138111, t := 176635, hrt := by decide, hc1 := Block74752.hc1950633, hpExp := Block74752.hpExp950633, ht := by decide },
  { original := ⟨74865, by norm_num⟩, p := 950633, hp := Block74752.hp950633, r := 249890, t := 633085, hrt := by decide, hc1 := Block74752.hc1950633, hpExp := Block74752.hpExp950633, ht := by decide },
  { original := ⟨74866, by norm_num⟩, p := 950633, hp := Block74752.hp950633, r := 906585, t := 140913, hrt := by decide, hc1 := Block74752.hc1950633, hpExp := Block74752.hpExp950633, ht := by decide },
  { original := ⟨74867, by norm_num⟩, p := 950639, hp := Block74752.hp950639, r := 162591, t := 540935, hrt := by decide, hc1 := Block74752.hc1950639, hpExp := Block74752.hpExp950639, ht := by decide },
  { original := ⟨74868, by norm_num⟩, p := 950647, hp := Block74752.hp950647, r := 830950, t := 673506, hrt := by decide, hc1 := Block74752.hc1950647, hpExp := Block74752.hpExp950647, ht := by decide },
  { original := ⟨74869, by norm_num⟩, p := 950671, hp := Block74752.hp950671, r := 448605, t := 702417, hrt := by decide, hc1 := Block74752.hc1950671, hpExp := Block74752.hpExp950671, ht := by decide },
  { original := ⟨74870, by norm_num⟩, p := 950681, hp := Block74752.hp950681, r := 910528, t := 195735, hrt := by decide, hc1 := Block74752.hc1950681, hpExp := Block74752.hpExp950681, ht := by decide },
  { original := ⟨74871, by norm_num⟩, p := 950689, hp := Block74752.hp950689, r := 457996, t := 870195, hrt := by decide, hc1 := Block74752.hc1950689, hpExp := Block74752.hpExp950689, ht := by decide },
  { original := ⟨74872, by norm_num⟩, p := 950693, hp := Block74752.hp950693, r := 618730, t := 540931, hrt := by decide, hc1 := Block74752.hc1950693, hpExp := Block74752.hpExp950693, ht := by decide },
  { original := ⟨74873, by norm_num⟩, p := 950699, hp := Block74752.hp950699, r := 308623, t := 368397, hrt := by decide, hc1 := Block74752.hc1950699, hpExp := Block74752.hpExp950699, ht := by decide },
  { original := ⟨74874, by norm_num⟩, p := 950717, hp := Block74752.hp950717, r := 295733, t := 579085, hrt := by decide, hc1 := Block74752.hc1950717, hpExp := Block74752.hpExp950717, ht := by decide },
  { original := ⟨74875, by norm_num⟩, p := 950743, hp := Block74752.hp950743, r := 794237, t := 263640, hrt := by decide, hc1 := Block74752.hc1950743, hpExp := Block74752.hpExp950743, ht := by decide },
  { original := ⟨74876, by norm_num⟩, p := 950753, hp := Block74752.hp950753, r := 236817, t := 578338, hrt := by decide, hc1 := Block74752.hc1950753, hpExp := Block74752.hpExp950753, ht := by decide },
  { original := ⟨74877, by norm_num⟩, p := 950783, hp := Block74752.hp950783, r := 605495, t := 622027, hrt := by decide, hc1 := Block74752.hc1950783, hpExp := Block74752.hpExp950783, ht := by decide },
  { original := ⟨74878, by norm_num⟩, p := 950791, hp := Block74752.hp950791, r := 586168, t := 119322, hrt := by decide, hc1 := Block74752.hc1950791, hpExp := Block74752.hpExp950791, ht := by decide },
  { original := ⟨74879, by norm_num⟩, p := 950809, hp := Block74752.hp950809, r := 193826, t := 495883, hrt := by decide, hc1 := Block74752.hc1950809, hpExp := Block74752.hpExp950809, ht := by decide },
  { original := ⟨74880, by norm_num⟩, p := 950813, hp := Block74752.hp950813, r := 912901, t := 787461, hrt := by decide, hc1 := Block74752.hc1950813, hpExp := Block74752.hpExp950813, ht := by decide },
  { original := ⟨74881, by norm_num⟩, p := 950819, hp := Block74752.hp950819, r := 285904, t := 945398, hrt := by decide, hc1 := Block74752.hc1950819, hpExp := Block74752.hpExp950819, ht := by decide },
  { original := ⟨74882, by norm_num⟩, p := 950837, hp := Block74752.hp950837, r := 68270, t := 812019, hrt := by decide, hc1 := Block74752.hc1950837, hpExp := Block74752.hpExp950837, ht := by decide },
  { original := ⟨74883, by norm_num⟩, p := 950839, hp := Block74752.hp950839, r := 881840, t := 886804, hrt := by decide, hc1 := Block74752.hc1950839, hpExp := Block74752.hpExp950839, ht := by decide },
  { original := ⟨74884, by norm_num⟩, p := 950867, hp := Block74752.hp950867, r := 479852, t := 717525, hrt := by decide, hc1 := Block74752.hc1950867, hpExp := Block74752.hpExp950867, ht := by decide },
  { original := ⟨74885, by norm_num⟩, p := 950869, hp := Block74752.hp950869, r := 251477, t := 865888, hrt := by decide, hc1 := Block74752.hc1950869, hpExp := Block74752.hpExp950869, ht := by decide },
  { original := ⟨74886, by norm_num⟩, p := 950879, hp := Block74752.hp950879, r := 923768, t := 312574, hrt := by decide, hc1 := Block74752.hc1950879, hpExp := Block74752.hpExp950879, ht := by decide },
  { original := ⟨74887, by norm_num⟩, p := 950921, hp := Block74752.hp950921, r := 123458, t := 466023, hrt := by decide, hc1 := Block74752.hc1950921, hpExp := Block74752.hpExp950921, ht := by decide },
  { original := ⟨74888, by norm_num⟩, p := 950921, hp := Block74752.hp950921, r := 275077, t := 380072, hrt := by decide, hc1 := Block74752.hc1950921, hpExp := Block74752.hpExp950921, ht := by decide },
  { original := ⟨74889, by norm_num⟩, p := 950921, hp := Block74752.hp950921, r := 554314, t := 104826, hrt := by decide, hc1 := Block74752.hc1950921, hpExp := Block74752.hpExp950921, ht := by decide },
  { original := ⟨74890, by norm_num⟩, p := 950927, hp := Block74752.hp950927, r := 876618, t := 659343, hrt := by decide, hc1 := Block74752.hc1950927, hpExp := Block74752.hpExp950927, ht := by decide },
  { original := ⟨74891, by norm_num⟩, p := 950933, hp := Block74752.hp950933, r := 715629, t := 41590, hrt := by decide, hc1 := Block74752.hc1950933, hpExp := Block74752.hpExp950933, ht := by decide },
  { original := ⟨74892, by norm_num⟩, p := 950947, hp := Block74752.hp950947, r := 702004, t := 333810, hrt := by decide, hc1 := Block74752.hc1950947, hpExp := Block74752.hpExp950947, ht := by decide },
  { original := ⟨74893, by norm_num⟩, p := 950953, hp := Block74752.hp950953, r := 9913, t := 782031, hrt := by decide, hc1 := Block74752.hc1950953, hpExp := Block74752.hpExp950953, ht := by decide },
  { original := ⟨74894, by norm_num⟩, p := 950953, hp := Block74752.hp950953, r := 515336, t := 394826, hrt := by decide, hc1 := Block74752.hc1950953, hpExp := Block74752.hpExp950953, ht := by decide },
  { original := ⟨74895, by norm_num⟩, p := 950953, hp := Block74752.hp950953, r := 538084, t := 725049, hrt := by decide, hc1 := Block74752.hc1950953, hpExp := Block74752.hpExp950953, ht := by decide },
  { original := ⟨74896, by norm_num⟩, p := 950959, hp := Block74752.hp950959, r := 118906, t := 461057, hrt := by decide, hc1 := Block74752.hc1950959, hpExp := Block74752.hpExp950959, ht := by decide },
  { original := ⟨74897, by norm_num⟩, p := 950993, hp := Block74752.hp950993, r := 231378, t := 416360, hrt := by decide, hc1 := Block74752.hc1950993, hpExp := Block74752.hpExp950993, ht := by decide },
  { original := ⟨74898, by norm_num⟩, p := 950993, hp := Block74752.hp950993, r := 333956, t := 752427, hrt := by decide, hc1 := Block74752.hc1950993, hpExp := Block74752.hpExp950993, ht := by decide },
  { original := ⟨74899, by norm_num⟩, p := 950993, hp := Block74752.hp950993, r := 732419, t := 733199, hrt := by decide, hc1 := Block74752.hc1950993, hpExp := Block74752.hpExp950993, ht := by decide },
  { original := ⟨74900, by norm_num⟩, p := 951019, hp := Block74752.hp951019, r := 538962, t := 315655, hrt := by decide, hc1 := Block74752.hc1951019, hpExp := Block74752.hpExp951019, ht := by decide },
  { original := ⟨74901, by norm_num⟩, p := 951023, hp := Block74752.hp951023, r := 707746, t := 667149, hrt := by decide, hc1 := Block74752.hc1951023, hpExp := Block74752.hpExp951023, ht := by decide },
  { original := ⟨74902, by norm_num⟩, p := 951061, hp := Block74752.hp951061, r := 68543, t := 257634, hrt := by decide, hc1 := Block74752.hc1951061, hpExp := Block74752.hpExp951061, ht := by decide },
  { original := ⟨74903, by norm_num⟩, p := 951079, hp := Block74752.hp951079, r := 274544, t := 591204, hrt := by decide, hc1 := Block74752.hc1951079, hpExp := Block74752.hpExp951079, ht := by decide },
  { original := ⟨74904, by norm_num⟩, p := 951079, hp := Block74752.hp951079, r := 330081, t := 882744, hrt := by decide, hc1 := Block74752.hc1951079, hpExp := Block74752.hpExp951079, ht := by decide },
  { original := ⟨74905, by norm_num⟩, p := 951079, hp := Block74752.hp951079, r := 682601, t := 428210, hrt := by decide, hc1 := Block74752.hc1951079, hpExp := Block74752.hpExp951079, ht := by decide },
  { original := ⟨74906, by norm_num⟩, p := 951089, hp := Block74752.hp951089, r := 740861, t := 400102, hrt := by decide, hc1 := Block74752.hc1951089, hpExp := Block74752.hpExp951089, ht := by decide },
  { original := ⟨74907, by norm_num⟩, p := 951091, hp := Block74752.hp951091, r := 318394, t := 13767, hrt := by decide, hc1 := Block74752.hc1951091, hpExp := Block74752.hpExp951091, ht := by decide },
  { original := ⟨74908, by norm_num⟩, p := 951101, hp := Block74752.hp951101, r := 447757, t := 92604, hrt := by decide, hc1 := Block74752.hc1951101, hpExp := Block74752.hpExp951101, ht := by decide },
  { original := ⟨74909, by norm_num⟩, p := 951107, hp := Block74752.hp951107, r := 336691, t := 871581, hrt := by decide, hc1 := Block74752.hc1951107, hpExp := Block74752.hpExp951107, ht := by decide },
  { original := ⟨74910, by norm_num⟩, p := 951109, hp := Block74752.hp951109, r := 485647, t := 429022, hrt := by decide, hc1 := Block74752.hc1951109, hpExp := Block74752.hpExp951109, ht := by decide },
  { original := ⟨74911, by norm_num⟩, p := 951131, hp := Block74752.hp951131, r := 78329, t := 115460, hrt := by decide, hc1 := Block74752.hc1951131, hpExp := Block74752.hpExp951131, ht := by decide },
  { original := ⟨74912, by norm_num⟩, p := 951151, hp := Block74752.hp951151, r := 811860, t := 538481, hrt := by decide, hc1 := Block74752.hc1951151, hpExp := Block74752.hpExp951151, ht := by decide },
  { original := ⟨74913, by norm_num⟩, p := 951161, hp := Block74752.hp951161, r := 30254, t := 27009, hrt := by decide, hc1 := Block74752.hc1951161, hpExp := Block74752.hpExp951161, ht := by decide },
  { original := ⟨74914, by norm_num⟩, p := 951161, hp := Block74752.hp951161, r := 747235, t := 946189, hrt := by decide, hc1 := Block74752.hc1951161, hpExp := Block74752.hpExp951161, ht := by decide },
  { original := ⟨74915, by norm_num⟩, p := 951161, hp := Block74752.hp951161, r := 763876, t := 929124, hrt := by decide, hc1 := Block74752.hc1951161, hpExp := Block74752.hpExp951161, ht := by decide },
  { original := ⟨74916, by norm_num⟩, p := 951221, hp := Block74752.hp951221, r := 771582, t := 540479, hrt := by decide, hc1 := Block74752.hc1951221, hpExp := Block74752.hpExp951221, ht := by decide },
  { original := ⟨74917, by norm_num⟩, p := 951259, hp := Block74752.hp951259, r := 2961, t := 348749, hrt := by decide, hc1 := Block74752.hc1951259, hpExp := Block74752.hpExp951259, ht := by decide },
  { original := ⟨74918, by norm_num⟩, p := 951281, hp := Block74752.hp951281, r := 197589, t := 290066, hrt := by decide, hc1 := Block74752.hc1951281, hpExp := Block74752.hpExp951281, ht := by decide },
  { original := ⟨74919, by norm_num⟩, p := 951299, hp := Block74752.hp951299, r := 880408, t := 415344, hrt := by decide, hc1 := Block74752.hc1951299, hpExp := Block74752.hpExp951299, ht := by decide },
  { original := ⟨74920, by norm_num⟩, p := 951343, hp := Block74752.hp951343, r := 533930, t := 525643, hrt := by decide, hc1 := Block74752.hc1951343, hpExp := Block74752.hpExp951343, ht := by decide },
  { original := ⟨74921, by norm_num⟩, p := 951367, hp := Block74752.hp951367, r := 313058, t := 319453, hrt := by decide, hc1 := Block74752.hc1951367, hpExp := Block74752.hpExp951367, ht := by decide },
  { original := ⟨74922, by norm_num⟩, p := 951389, hp := Block74752.hp951389, r := 173113, t := 258516, hrt := by decide, hc1 := Block74752.hc1951389, hpExp := Block74752.hpExp951389, ht := by decide },
  { original := ⟨74923, by norm_num⟩, p := 951389, hp := Block74752.hp951389, r := 209579, t := 472362, hrt := by decide, hc1 := Block74752.hc1951389, hpExp := Block74752.hpExp951389, ht := by decide },
  { original := ⟨74924, by norm_num⟩, p := 951389, hp := Block74752.hp951389, r := 572198, t := 220511, hrt := by decide, hc1 := Block74752.hc1951389, hpExp := Block74752.hpExp951389, ht := by decide },
  { original := ⟨74925, by norm_num⟩, p := 951407, hp := Block74752.hp951407, r := 388305, t := 26662, hrt := by decide, hc1 := Block74752.hc1951407, hpExp := Block74752.hpExp951407, ht := by decide },
  { original := ⟨74926, by norm_num⟩, p := 951413, hp := Block74752.hp951413, r := 823844, t := 25833, hrt := by decide, hc1 := Block74752.hc1951413, hpExp := Block74752.hpExp951413, ht := by decide },
  { original := ⟨74927, by norm_num⟩, p := 951427, hp := Block74752.hp951427, r := 94811, t := 21392, hrt := by decide, hc1 := Block74752.hc1951427, hpExp := Block74752.hpExp951427, ht := by decide },
  { original := ⟨74928, by norm_num⟩, p := 951437, hp := Block74752.hp951437, r := 514696, t := 138089, hrt := by decide, hc1 := Block74752.hc1951437, hpExp := Block74752.hpExp951437, ht := by decide },
  { original := ⟨74929, by norm_num⟩, p := 951469, hp := Block74752.hp951469, r := 152747, t := 788185, hrt := by decide, hc1 := Block74752.hc1951469, hpExp := Block74752.hpExp951469, ht := by decide },
  { original := ⟨74930, by norm_num⟩, p := 951469, hp := Block74752.hp951469, r := 609199, t := 285188, hrt := by decide, hc1 := Block74752.hc1951469, hpExp := Block74752.hpExp951469, ht := by decide },
  { original := ⟨74931, by norm_num⟩, p := 951469, hp := Block74752.hp951469, r := 836395, t := 829565, hrt := by decide, hc1 := Block74752.hc1951469, hpExp := Block74752.hpExp951469, ht := by decide },
  { original := ⟨74932, by norm_num⟩, p := 951479, hp := Block74752.hp951479, r := 840285, t := 511873, hrt := by decide, hc1 := Block74752.hc1951479, hpExp := Block74752.hpExp951479, ht := by decide },
  { original := ⟨74933, by norm_num⟩, p := 951491, hp := Block74752.hp951491, r := 899911, t := 400071, hrt := by decide, hc1 := Block74752.hc1951491, hpExp := Block74752.hpExp951491, ht := by decide },
  { original := ⟨74934, by norm_num⟩, p := 951497, hp := Block74752.hp951497, r := 563324, t := 651560, hrt := by decide, hc1 := Block74752.hc1951497, hpExp := Block74752.hpExp951497, ht := by decide },
  { original := ⟨74935, by norm_num⟩, p := 951553, hp := Block74752.hp951553, r := 578771, t := 564808, hrt := by decide, hc1 := Block74752.hc1951553, hpExp := Block74752.hpExp951553, ht := by decide },
  { original := ⟨74936, by norm_num⟩, p := 951557, hp := Block74752.hp951557, r := 405652, t := 325819, hrt := by decide, hc1 := Block74752.hc1951557, hpExp := Block74752.hpExp951557, ht := by decide },
  { original := ⟨74937, by norm_num⟩, p := 951571, hp := Block74752.hp951571, r := 299678, t := 690164, hrt := by decide, hc1 := Block74752.hc1951571, hpExp := Block74752.hpExp951571, ht := by decide },
  { original := ⟨74938, by norm_num⟩, p := 951583, hp := Block74752.hp951583, r := 386630, t := 430628, hrt := by decide, hc1 := Block74752.hc1951583, hpExp := Block74752.hpExp951583, ht := by decide },
  { original := ⟨74939, by norm_num⟩, p := 951589, hp := Block74752.hp951589, r := 584600, t := 313223, hrt := by decide, hc1 := Block74752.hc1951589, hpExp := Block74752.hpExp951589, ht := by decide },
  { original := ⟨74940, by norm_num⟩, p := 951623, hp := Block74752.hp951623, r := 262859, t := 543003, hrt := by decide, hc1 := Block74752.hc1951623, hpExp := Block74752.hpExp951623, ht := by decide },
  { original := ⟨74941, by norm_num⟩, p := 951637, hp := Block74752.hp951637, r := 87744, t := 593854, hrt := by decide, hc1 := Block74752.hc1951637, hpExp := Block74752.hpExp951637, ht := by decide },
  { original := ⟨74942, by norm_num⟩, p := 951641, hp := Block74752.hp951641, r := 724945, t := 28755, hrt := by decide, hc1 := Block74752.hc1951641, hpExp := Block74752.hpExp951641, ht := by decide },
  { original := ⟨74943, by norm_num⟩, p := 951647, hp := Block74752.hp951647, r := 217511, t := 570142, hrt := by decide, hc1 := Block74752.hc1951647, hpExp := Block74752.hpExp951647, ht := by decide },
  { original := ⟨74944, by norm_num⟩, p := 951697, hp := Block74752.hp951697, r := 846125, t := 63537, hrt := by decide, hc1 := Block74752.hc1951697, hpExp := Block74752.hpExp951697, ht := by decide },
  { original := ⟨74945, by norm_num⟩, p := 951749, hp := Block74752.hp951749, r := 332107, t := 136803, hrt := by decide, hc1 := Block74752.hc1951749, hpExp := Block74752.hpExp951749, ht := by decide },
  { original := ⟨74946, by norm_num⟩, p := 951781, hp := Block74752.hp951781, r := 815856, t := 929840, hrt := by decide, hc1 := Block74752.hc1951781, hpExp := Block74752.hpExp951781, ht := by decide },
  { original := ⟨74947, by norm_num⟩, p := 951791, hp := Block74752.hp951791, r := 183534, t := 153782, hrt := by decide, hc1 := Block74752.hc1951791, hpExp := Block74752.hpExp951791, ht := by decide },
  { original := ⟨74948, by norm_num⟩, p := 951803, hp := Block74752.hp951803, r := 23725, t := 588907, hrt := by decide, hc1 := Block74752.hc1951803, hpExp := Block74752.hpExp951803, ht := by decide },
  { original := ⟨74949, by norm_num⟩, p := 951829, hp := Block74752.hp951829, r := 773458, t := 822557, hrt := by decide, hc1 := Block74752.hc1951829, hpExp := Block74752.hpExp951829, ht := by decide },
  { original := ⟨74950, by norm_num⟩, p := 951851, hp := Block74752.hp951851, r := 432852, t := 177916, hrt := by decide, hc1 := Block74752.hc1951851, hpExp := Block74752.hpExp951851, ht := by decide },
  { original := ⟨74951, by norm_num⟩, p := 951887, hp := Block74752.hp951887, r := 533929, t := 79180, hrt := by decide, hc1 := Block74752.hc1951887, hpExp := Block74752.hpExp951887, ht := by decide },
  { original := ⟨74952, by norm_num⟩, p := 951893, hp := Block74752.hp951893, r := 301396, t := 456999, hrt := by decide, hc1 := Block74752.hc1951893, hpExp := Block74752.hpExp951893, ht := by decide },
  { original := ⟨74953, by norm_num⟩, p := 951893, hp := Block74752.hp951893, r := 633406, t := 684596, hrt := by decide, hc1 := Block74752.hc1951893, hpExp := Block74752.hpExp951893, ht := by decide },
  { original := ⟨74954, by norm_num⟩, p := 951893, hp := Block74752.hp951893, r := 702847, t := 762191, hrt := by decide, hc1 := Block74752.hc1951893, hpExp := Block74752.hpExp951893, ht := by decide },
  { original := ⟨74955, by norm_num⟩, p := 951941, hp := Block74752.hp951941, r := 363068, t := 810772, hrt := by decide, hc1 := Block74752.hc1951941, hpExp := Block74752.hpExp951941, ht := by decide },
  { original := ⟨74956, by norm_num⟩, p := 951941, hp := Block74752.hp951941, r := 771163, t := 568583, hrt := by decide, hc1 := Block74752.hc1951941, hpExp := Block74752.hpExp951941, ht := by decide },
  { original := ⟨74957, by norm_num⟩, p := 951941, hp := Block74752.hp951941, r := 883077, t := 524527, hrt := by decide, hc1 := Block74752.hc1951941, hpExp := Block74752.hpExp951941, ht := by decide },
  { original := ⟨74958, by norm_num⟩, p := 951943, hp := Block74752.hp951943, r := 178032, t := 23188, hrt := by decide, hc1 := Block74752.hc1951943, hpExp := Block74752.hpExp951943, ht := by decide },
  { original := ⟨74959, by norm_num⟩, p := 951959, hp := Block74752.hp951959, r := 718228, t := 438102, hrt := by decide, hc1 := Block74752.hc1951959, hpExp := Block74752.hpExp951959, ht := by decide },
  { original := ⟨74960, by norm_num⟩, p := 951967, hp := Block74752.hp951967, r := 351607, t := 185612, hrt := by decide, hc1 := Block74752.hc1951967, hpExp := Block74752.hpExp951967, ht := by decide },
  { original := ⟨74961, by norm_num⟩, p := 951997, hp := Block74752.hp951997, r := 399697, t := 800699, hrt := by decide, hc1 := Block74752.hc1951997, hpExp := Block74752.hpExp951997, ht := by decide },
  { original := ⟨74962, by norm_num⟩, p := 951997, hp := Block74752.hp951997, r := 548211, t := 660740, hrt := by decide, hc1 := Block74752.hc1951997, hpExp := Block74752.hpExp951997, ht := by decide },
  { original := ⟨74963, by norm_num⟩, p := 951997, hp := Block74752.hp951997, r := 670078, t := 442555, hrt := by decide, hc1 := Block74752.hc1951997, hpExp := Block74752.hpExp951997, ht := by decide },
  { original := ⟨74964, by norm_num⟩, p := 952009, hp := Block74752.hp952009, r := 318266, t := 409988, hrt := by decide, hc1 := Block74752.hc1952009, hpExp := Block74752.hpExp952009, ht := by decide },
  { original := ⟨74965, by norm_num⟩, p := 952037, hp := Block74752.hp952037, r := 847318, t := 144299, hrt := by decide, hc1 := Block74752.hc1952037, hpExp := Block74752.hpExp952037, ht := by decide },
  { original := ⟨74966, by norm_num⟩, p := 952087, hp := Block74752.hp952087, r := 44026, t := 563601, hrt := by decide, hc1 := Block74752.hc1952087, hpExp := Block74752.hpExp952087, ht := by decide },
  { original := ⟨74967, by norm_num⟩, p := 952097, hp := Block74752.hp952097, r := 502798, t := 833228, hrt := by decide, hc1 := Block74752.hc1952097, hpExp := Block74752.hpExp952097, ht := by decide },
  { original := ⟨74968, by norm_num⟩, p := 952111, hp := Block74752.hp952111, r := 251982, t := 698005, hrt := by decide, hc1 := Block74752.hc1952111, hpExp := Block74752.hpExp952111, ht := by decide },
  { original := ⟨74969, by norm_num⟩, p := 952111, hp := Block74752.hp952111, r := 552574, t := 184884, hrt := by decide, hc1 := Block74752.hc1952111, hpExp := Block74752.hpExp952111, ht := by decide },
  { original := ⟨74970, by norm_num⟩, p := 952111, hp := Block74752.hp952111, r := 871437, t := 69222, hrt := by decide, hc1 := Block74752.hc1952111, hpExp := Block74752.hpExp952111, ht := by decide },
  { original := ⟨74971, by norm_num⟩, p := 952117, hp := Block74752.hp952117, r := 209536, t := 648541, hrt := by decide, hc1 := Block74752.hc1952117, hpExp := Block74752.hpExp952117, ht := by decide },
  { original := ⟨74972, by norm_num⟩, p := 952117, hp := Block74752.hp952117, r := 264703, t := 299579, hrt := by decide, hc1 := Block74752.hc1952117, hpExp := Block74752.hpExp952117, ht := by decide },
  { original := ⟨74973, by norm_num⟩, p := 952117, hp := Block74752.hp952117, r := 378234, t := 3997, hrt := by decide, hc1 := Block74752.hc1952117, hpExp := Block74752.hpExp952117, ht := by decide },
  { original := ⟨74974, by norm_num⟩, p := 952123, hp := Block74752.hp952123, r := 484966, t := 575507, hrt := by decide, hc1 := Block74752.hc1952123, hpExp := Block74752.hpExp952123, ht := by decide },
  { original := ⟨74975, by norm_num⟩, p := 952129, hp := Block74752.hp952129, r := 919600, t := 868770, hrt := by decide, hc1 := Block74752.hc1952129, hpExp := Block74752.hpExp952129, ht := by decide },
  { original := ⟨74976, by norm_num⟩, p := 952151, hp := Block74752.hp952151, r := 369460, t := 917873, hrt := by decide, hc1 := Block74752.hc1952151, hpExp := Block74752.hpExp952151, ht := by decide },
  { original := ⟨74977, by norm_num⟩, p := 952163, hp := Block74752.hp952163, r := 36174, t := 667046, hrt := by decide, hc1 := Block74752.hc1952163, hpExp := Block74752.hpExp952163, ht := by decide },
  { original := ⟨74978, by norm_num⟩, p := 952163, hp := Block74752.hp952163, r := 396557, t := 341875, hrt := by decide, hc1 := Block74752.hc1952163, hpExp := Block74752.hpExp952163, ht := by decide },
  { original := ⟨74979, by norm_num⟩, p := 952163, hp := Block74752.hp952163, r := 782941, t := 895405, hrt := by decide, hc1 := Block74752.hc1952163, hpExp := Block74752.hpExp952163, ht := by decide },
  { original := ⟨74980, by norm_num⟩, p := 952169, hp := Block74752.hp952169, r := 758, t := 329674, hrt := by decide, hc1 := Block74752.hc1952169, hpExp := Block74752.hpExp952169, ht := by decide },
  { original := ⟨74981, by norm_num⟩, p := 952183, hp := Block74752.hp952183, r := 173324, t := 421200, hrt := by decide, hc1 := Block74752.hc1952183, hpExp := Block74752.hpExp952183, ht := by decide },
  { original := ⟨74982, by norm_num⟩, p := 952183, hp := Block74752.hp952183, r := 278098, t := 154296, hrt := by decide, hc1 := Block74752.hc1952183, hpExp := Block74752.hpExp952183, ht := by decide },
  { original := ⟨74983, by norm_num⟩, p := 952183, hp := Block74752.hp952183, r := 605421, t := 376687, hrt := by decide, hc1 := Block74752.hc1952183, hpExp := Block74752.hpExp952183, ht := by decide },
  { original := ⟨74984, by norm_num⟩, p := 952219, hp := Block74752.hp952219, r := 271304, t := 113959, hrt := by decide, hc1 := Block74752.hc1952219, hpExp := Block74752.hpExp952219, ht := by decide },
  { original := ⟨74985, by norm_num⟩, p := 952219, hp := Block74752.hp952219, r := 523301, t := 568312, hrt := by decide, hc1 := Block74752.hc1952219, hpExp := Block74752.hpExp952219, ht := by decide },
  { original := ⟨74986, by norm_num⟩, p := 952219, hp := Block74752.hp952219, r := 530155, t := 269948, hrt := by decide, hc1 := Block74752.hc1952219, hpExp := Block74752.hpExp952219, ht := by decide },
  { original := ⟨74987, by norm_num⟩, p := 952247, hp := Block74752.hp952247, r := 862234, t := 662580, hrt := by decide, hc1 := Block74752.hc1952247, hpExp := Block74752.hpExp952247, ht := by decide },
  { original := ⟨74988, by norm_num⟩, p := 952253, hp := Block74752.hp952253, r := 120724, t := 746968, hrt := by decide, hc1 := Block74752.hc1952253, hpExp := Block74752.hpExp952253, ht := by decide },
  { original := ⟨74989, by norm_num⟩, p := 952253, hp := Block74752.hp952253, r := 383595, t := 549462, hrt := by decide, hc1 := Block74752.hc1952253, hpExp := Block74752.hpExp952253, ht := by decide },
  { original := ⟨74990, by norm_num⟩, p := 952253, hp := Block74752.hp952253, r := 534261, t := 608076, hrt := by decide, hc1 := Block74752.hc1952253, hpExp := Block74752.hpExp952253, ht := by decide },
  { original := ⟨74991, by norm_num⟩, p := 952277, hp := Block74752.hp952277, r := 842539, t := 440706, hrt := by decide, hc1 := Block74752.hc1952277, hpExp := Block74752.hpExp952277, ht := by decide },
  { original := ⟨74992, by norm_num⟩, p := 952279, hp := Block74752.hp952279, r := 750840, t := 872159, hrt := by decide, hc1 := Block74752.hc1952279, hpExp := Block74752.hpExp952279, ht := by decide },
  { original := ⟨74993, by norm_num⟩, p := 952291, hp := Block74752.hp952291, r := 252567, t := 42391, hrt := by decide, hc1 := Block74752.hc1952291, hpExp := Block74752.hpExp952291, ht := by decide },
  { original := ⟨74994, by norm_num⟩, p := 952291, hp := Block74752.hp952291, r := 533165, t := 618785, hrt := by decide, hc1 := Block74752.hc1952291, hpExp := Block74752.hpExp952291, ht := by decide },
  { original := ⟨74995, by norm_num⟩, p := 952291, hp := Block74752.hp952291, r := 806091, t := 291115, hrt := by decide, hc1 := Block74752.hc1952291, hpExp := Block74752.hpExp952291, ht := by decide },
  { original := ⟨74996, by norm_num⟩, p := 952297, hp := Block74752.hp952297, r := 755513, t := 11216, hrt := by decide, hc1 := Block74752.hc1952297, hpExp := Block74752.hpExp952297, ht := by decide },
  { original := ⟨74997, by norm_num⟩, p := 952349, hp := Block74752.hp952349, r := 632024, t := 125058, hrt := by decide, hc1 := Block74752.hc1952349, hpExp := Block74752.hpExp952349, ht := by decide },
  { original := ⟨74998, by norm_num⟩, p := 952379, hp := Block74752.hp952379, r := 129472, t := 85580, hrt := by decide, hc1 := Block74752.hc1952379, hpExp := Block74752.hpExp952379, ht := by decide },
  { original := ⟨74999, by norm_num⟩, p := 952423, hp := Block74752.hp952423, r := 900022, t := 779446, hrt := by decide, hc1 := Block74752.hc1952423, hpExp := Block74752.hpExp952423, ht := by decide },
  { original := ⟨75000, by norm_num⟩, p := 952429, hp := Block74752.hp952429, r := 186266, t := 685250, hrt := by decide, hc1 := Block74752.hc1952429, hpExp := Block74752.hpExp952429, ht := by decide },
  { original := ⟨75001, by norm_num⟩, p := 952429, hp := Block74752.hp952429, r := 385534, t := 429977, hrt := by decide, hc1 := Block74752.hc1952429, hpExp := Block74752.hpExp952429, ht := by decide },
  { original := ⟨75002, by norm_num⟩, p := 952429, hp := Block74752.hp952429, r := 634333, t := 789631, hrt := by decide, hc1 := Block74752.hc1952429, hpExp := Block74752.hpExp952429, ht := by decide },
  { original := ⟨75003, by norm_num⟩, p := 952439, hp := Block74752.hp952439, r := 237188, t := 664209, hrt := by decide, hc1 := Block74752.hc1952439, hpExp := Block74752.hpExp952439, ht := by decide },
  { original := ⟨75004, by norm_num⟩, p := 952481, hp := Block74752.hp952481, r := 118243, t := 309062, hrt := by decide, hc1 := Block74752.hc1952481, hpExp := Block74752.hpExp952481, ht := by decide },
  { original := ⟨75005, by norm_num⟩, p := 952481, hp := Block74752.hp952481, r := 625794, t := 460877, hrt := by decide, hc1 := Block74752.hc1952481, hpExp := Block74752.hpExp952481, ht := by decide },
  { original := ⟨75006, by norm_num⟩, p := 952481, hp := Block74752.hp952481, r := 723090, t := 182542, hrt := by decide, hc1 := Block74752.hc1952481, hpExp := Block74752.hpExp952481, ht := by decide },
  { original := ⟨75007, by norm_num⟩, p := 952487, hp := Block74752.hp952487, r := 58658, t := 787147, hrt := by decide, hc1 := Block74752.hc1952487, hpExp := Block74752.hpExp952487, ht := by decide },
  { original := ⟨75008, by norm_num⟩, p := 952487, hp := Block74752.hp952487, r := 314563, t := 72872, hrt := by decide, hc1 := Block74752.hc1952487, hpExp := Block74752.hpExp952487, ht := by decide },
  { original := ⟨75009, by norm_num⟩, p := 952487, hp := Block74752.hp952487, r := 864566, t := 92468, hrt := by decide, hc1 := Block74752.hc1952487, hpExp := Block74752.hpExp952487, ht := by decide },
  { original := ⟨75010, by norm_num⟩, p := 952507, hp := Block74752.hp952507, r := 315016, t := 499920, hrt := by decide, hc1 := Block74752.hc1952507, hpExp := Block74752.hpExp952507, ht := by decide },
  { original := ⟨75011, by norm_num⟩, p := 952507, hp := Block74752.hp952507, r := 337356, t := 915597, hrt := by decide, hc1 := Block74752.hc1952507, hpExp := Block74752.hpExp952507, ht := by decide },
  { original := ⟨75012, by norm_num⟩, p := 952507, hp := Block74752.hp952507, r := 860946, t := 489497, hrt := by decide, hc1 := Block74752.hc1952507, hpExp := Block74752.hpExp952507, ht := by decide },
  { original := ⟨75013, by norm_num⟩, p := 952513, hp := Block74752.hp952513, r := 521390, t := 867133, hrt := by decide, hc1 := Block74752.hc1952513, hpExp := Block74752.hpExp952513, ht := by decide },
  { original := ⟨75014, by norm_num⟩, p := 952541, hp := Block74752.hp952541, r := 769117, t := 397970, hrt := by decide, hc1 := Block74752.hc1952541, hpExp := Block74752.hpExp952541, ht := by decide },
  { original := ⟨75015, by norm_num⟩, p := 952559, hp := Block74752.hp952559, r := 262982, t := 387769, hrt := by decide, hc1 := Block74752.hc1952559, hpExp := Block74752.hpExp952559, ht := by decide },
  { original := ⟨75016, by norm_num⟩, p := 952573, hp := Block74752.hp952573, r := 342506, t := 538255, hrt := by decide, hc1 := Block74752.hc1952573, hpExp := Block74752.hpExp952573, ht := by decide },
  { original := ⟨75017, by norm_num⟩, p := 952583, hp := Block74752.hp952583, r := 101483, t := 180831, hrt := by decide, hc1 := Block74752.hc1952583, hpExp := Block74752.hpExp952583, ht := by decide },
  { original := ⟨75018, by norm_num⟩, p := 952619, hp := Block74752.hp952619, r := 584693, t := 511813, hrt := by decide, hc1 := Block74752.hc1952619, hpExp := Block74752.hpExp952619, ht := by decide },
  { original := ⟨75019, by norm_num⟩, p := 952669, hp := Block74752.hp952669, r := 168124, t := 579960, hrt := by decide, hc1 := Block74752.hc1952669, hpExp := Block74752.hpExp952669, ht := by decide },
  { original := ⟨75020, by norm_num⟩, p := 952687, hp := Block74752.hp952687, r := 664843, t := 220556, hrt := by decide, hc1 := Block74752.hc1952687, hpExp := Block74752.hpExp952687, ht := by decide },
  { original := ⟨75021, by norm_num⟩, p := 952691, hp := Block74752.hp952691, r := 563112, t := 468641, hrt := by decide, hc1 := Block74752.hc1952691, hpExp := Block74752.hpExp952691, ht := by decide },
  { original := ⟨75022, by norm_num⟩, p := 952709, hp := Block74752.hp952709, r := 212090, t := 833941, hrt := by decide, hc1 := Block74752.hc1952709, hpExp := Block74752.hpExp952709, ht := by decide },
  { original := ⟨75023, by norm_num⟩, p := 952739, hp := Block74752.hp952739, r := 923604, t := 826659, hrt := by decide, hc1 := Block74752.hc1952739, hpExp := Block74752.hpExp952739, ht := by decide },
  { original := ⟨75024, by norm_num⟩, p := 952753, hp := Block74752.hp952753, r := 6866, t := 279566, hrt := by decide, hc1 := Block74752.hc1952753, hpExp := Block74752.hpExp952753, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime74752 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert74752 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert74752_original : CertSeq 74752 cert74752 := by intro i; fin_cases i <;> rfl

theorem cert74752_rawRoot (i : Fin 256) : rawEval (cert74752 i).p (cert74752 i).r = 0 := by
  exact cert_rawRoot (cert74752 i)

@[simp] theorem prime74752_absNorm (i : Fin 256) :
    (prime74752 i).asIdeal.absNorm = (cert74752 i).p := by
  simp [prime74752]

@[simp] theorem prime74752_inertiaDeg (i : Fin 256) :
    (prime74752 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime74752]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert74752_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert74752_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime74752_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime74752_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
