import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block21248
theorem hp240283 : Nat.Prime 240283 := by norm_num
theorem hc1240283 : (K28Cubic.c1 : ZMod 240283) ≠ 0 := by decide
theorem hpExp240283 : ¬ 240283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240287 : Nat.Prime 240287 := by norm_num
theorem hc1240287 : (K28Cubic.c1 : ZMod 240287) ≠ 0 := by decide
theorem hpExp240287 : ¬ 240287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240319 : Nat.Prime 240319 := by norm_num
theorem hc1240319 : (K28Cubic.c1 : ZMod 240319) ≠ 0 := by decide
theorem hpExp240319 : ¬ 240319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240341 : Nat.Prime 240341 := by norm_num
theorem hc1240341 : (K28Cubic.c1 : ZMod 240341) ≠ 0 := by decide
theorem hpExp240341 : ¬ 240341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240421 : Nat.Prime 240421 := by norm_num
theorem hc1240421 : (K28Cubic.c1 : ZMod 240421) ≠ 0 := by decide
theorem hpExp240421 : ¬ 240421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240437 : Nat.Prime 240437 := by norm_num
theorem hc1240437 : (K28Cubic.c1 : ZMod 240437) ≠ 0 := by decide
theorem hpExp240437 : ¬ 240437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240473 : Nat.Prime 240473 := by norm_num
theorem hc1240473 : (K28Cubic.c1 : ZMod 240473) ≠ 0 := by decide
theorem hpExp240473 : ¬ 240473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240479 : Nat.Prime 240479 := by norm_num
theorem hc1240479 : (K28Cubic.c1 : ZMod 240479) ≠ 0 := by decide
theorem hpExp240479 : ¬ 240479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240491 : Nat.Prime 240491 := by norm_num
theorem hc1240491 : (K28Cubic.c1 : ZMod 240491) ≠ 0 := by decide
theorem hpExp240491 : ¬ 240491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240509 : Nat.Prime 240509 := by norm_num
theorem hc1240509 : (K28Cubic.c1 : ZMod 240509) ≠ 0 := by decide
theorem hpExp240509 : ¬ 240509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240517 : Nat.Prime 240517 := by norm_num
theorem hc1240517 : (K28Cubic.c1 : ZMod 240517) ≠ 0 := by decide
theorem hpExp240517 : ¬ 240517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240551 : Nat.Prime 240551 := by norm_num
theorem hc1240551 : (K28Cubic.c1 : ZMod 240551) ≠ 0 := by decide
theorem hpExp240551 : ¬ 240551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240587 : Nat.Prime 240587 := by norm_num
theorem hc1240587 : (K28Cubic.c1 : ZMod 240587) ≠ 0 := by decide
theorem hpExp240587 : ¬ 240587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240599 : Nat.Prime 240599 := by norm_num
theorem hc1240599 : (K28Cubic.c1 : ZMod 240599) ≠ 0 := by decide
theorem hpExp240599 : ¬ 240599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240623 : Nat.Prime 240623 := by norm_num
theorem hc1240623 : (K28Cubic.c1 : ZMod 240623) ≠ 0 := by decide
theorem hpExp240623 : ¬ 240623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240631 : Nat.Prime 240631 := by norm_num
theorem hc1240631 : (K28Cubic.c1 : ZMod 240631) ≠ 0 := by decide
theorem hpExp240631 : ¬ 240631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240641 : Nat.Prime 240641 := by norm_num
theorem hc1240641 : (K28Cubic.c1 : ZMod 240641) ≠ 0 := by decide
theorem hpExp240641 : ¬ 240641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240659 : Nat.Prime 240659 := by norm_num
theorem hc1240659 : (K28Cubic.c1 : ZMod 240659) ≠ 0 := by decide
theorem hpExp240659 : ¬ 240659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240677 : Nat.Prime 240677 := by norm_num
theorem hc1240677 : (K28Cubic.c1 : ZMod 240677) ≠ 0 := by decide
theorem hpExp240677 : ¬ 240677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240707 : Nat.Prime 240707 := by norm_num
theorem hc1240707 : (K28Cubic.c1 : ZMod 240707) ≠ 0 := by decide
theorem hpExp240707 : ¬ 240707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240719 : Nat.Prime 240719 := by norm_num
theorem hc1240719 : (K28Cubic.c1 : ZMod 240719) ≠ 0 := by decide
theorem hpExp240719 : ¬ 240719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240739 : Nat.Prime 240739 := by norm_num
theorem hc1240739 : (K28Cubic.c1 : ZMod 240739) ≠ 0 := by decide
theorem hpExp240739 : ¬ 240739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240743 : Nat.Prime 240743 := by norm_num
theorem hc1240743 : (K28Cubic.c1 : ZMod 240743) ≠ 0 := by decide
theorem hpExp240743 : ¬ 240743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240763 : Nat.Prime 240763 := by norm_num
theorem hc1240763 : (K28Cubic.c1 : ZMod 240763) ≠ 0 := by decide
theorem hpExp240763 : ¬ 240763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240769 : Nat.Prime 240769 := by norm_num
theorem hc1240769 : (K28Cubic.c1 : ZMod 240769) ≠ 0 := by decide
theorem hpExp240769 : ¬ 240769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240797 : Nat.Prime 240797 := by norm_num
theorem hc1240797 : (K28Cubic.c1 : ZMod 240797) ≠ 0 := by decide
theorem hpExp240797 : ¬ 240797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240829 : Nat.Prime 240829 := by norm_num
theorem hc1240829 : (K28Cubic.c1 : ZMod 240829) ≠ 0 := by decide
theorem hpExp240829 : ¬ 240829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240859 : Nat.Prime 240859 := by norm_num
theorem hc1240859 : (K28Cubic.c1 : ZMod 240859) ≠ 0 := by decide
theorem hpExp240859 : ¬ 240859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240869 : Nat.Prime 240869 := by norm_num
theorem hc1240869 : (K28Cubic.c1 : ZMod 240869) ≠ 0 := by decide
theorem hpExp240869 : ¬ 240869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240881 : Nat.Prime 240881 := by norm_num
theorem hc1240881 : (K28Cubic.c1 : ZMod 240881) ≠ 0 := by decide
theorem hpExp240881 : ¬ 240881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240893 : Nat.Prime 240893 := by norm_num
theorem hc1240893 : (K28Cubic.c1 : ZMod 240893) ≠ 0 := by decide
theorem hpExp240893 : ¬ 240893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240899 : Nat.Prime 240899 := by norm_num
theorem hc1240899 : (K28Cubic.c1 : ZMod 240899) ≠ 0 := by decide
theorem hpExp240899 : ¬ 240899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240913 : Nat.Prime 240913 := by norm_num
theorem hc1240913 : (K28Cubic.c1 : ZMod 240913) ≠ 0 := by decide
theorem hpExp240913 : ¬ 240913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240943 : Nat.Prime 240943 := by norm_num
theorem hc1240943 : (K28Cubic.c1 : ZMod 240943) ≠ 0 := by decide
theorem hpExp240943 : ¬ 240943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240953 : Nat.Prime 240953 := by norm_num
theorem hc1240953 : (K28Cubic.c1 : ZMod 240953) ≠ 0 := by decide
theorem hpExp240953 : ¬ 240953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240967 : Nat.Prime 240967 := by norm_num
theorem hc1240967 : (K28Cubic.c1 : ZMod 240967) ≠ 0 := by decide
theorem hpExp240967 : ¬ 240967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp240997 : Nat.Prime 240997 := by norm_num
theorem hc1240997 : (K28Cubic.c1 : ZMod 240997) ≠ 0 := by decide
theorem hpExp240997 : ¬ 240997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 240997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241027 : Nat.Prime 241027 := by norm_num
theorem hc1241027 : (K28Cubic.c1 : ZMod 241027) ≠ 0 := by decide
theorem hpExp241027 : ¬ 241027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241037 : Nat.Prime 241037 := by norm_num
theorem hc1241037 : (K28Cubic.c1 : ZMod 241037) ≠ 0 := by decide
theorem hpExp241037 : ¬ 241037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241051 : Nat.Prime 241051 := by norm_num
theorem hc1241051 : (K28Cubic.c1 : ZMod 241051) ≠ 0 := by decide
theorem hpExp241051 : ¬ 241051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241061 : Nat.Prime 241061 := by norm_num
theorem hc1241061 : (K28Cubic.c1 : ZMod 241061) ≠ 0 := by decide
theorem hpExp241061 : ¬ 241061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241067 : Nat.Prime 241067 := by norm_num
theorem hc1241067 : (K28Cubic.c1 : ZMod 241067) ≠ 0 := by decide
theorem hpExp241067 : ¬ 241067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241069 : Nat.Prime 241069 := by norm_num
theorem hc1241069 : (K28Cubic.c1 : ZMod 241069) ≠ 0 := by decide
theorem hpExp241069 : ¬ 241069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241093 : Nat.Prime 241093 := by norm_num
theorem hc1241093 : (K28Cubic.c1 : ZMod 241093) ≠ 0 := by decide
theorem hpExp241093 : ¬ 241093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241117 : Nat.Prime 241117 := by norm_num
theorem hc1241117 : (K28Cubic.c1 : ZMod 241117) ≠ 0 := by decide
theorem hpExp241117 : ¬ 241117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241127 : Nat.Prime 241127 := by norm_num
theorem hc1241127 : (K28Cubic.c1 : ZMod 241127) ≠ 0 := by decide
theorem hpExp241127 : ¬ 241127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241141 : Nat.Prime 241141 := by norm_num
theorem hc1241141 : (K28Cubic.c1 : ZMod 241141) ≠ 0 := by decide
theorem hpExp241141 : ¬ 241141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241169 : Nat.Prime 241169 := by norm_num
theorem hc1241169 : (K28Cubic.c1 : ZMod 241169) ≠ 0 := by decide
theorem hpExp241169 : ¬ 241169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241207 : Nat.Prime 241207 := by norm_num
theorem hc1241207 : (K28Cubic.c1 : ZMod 241207) ≠ 0 := by decide
theorem hpExp241207 : ¬ 241207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241229 : Nat.Prime 241229 := by norm_num
theorem hc1241229 : (K28Cubic.c1 : ZMod 241229) ≠ 0 := by decide
theorem hpExp241229 : ¬ 241229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241253 : Nat.Prime 241253 := by norm_num
theorem hc1241253 : (K28Cubic.c1 : ZMod 241253) ≠ 0 := by decide
theorem hpExp241253 : ¬ 241253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241259 : Nat.Prime 241259 := by norm_num
theorem hc1241259 : (K28Cubic.c1 : ZMod 241259) ≠ 0 := by decide
theorem hpExp241259 : ¬ 241259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241327 : Nat.Prime 241327 := by norm_num
theorem hc1241327 : (K28Cubic.c1 : ZMod 241327) ≠ 0 := by decide
theorem hpExp241327 : ¬ 241327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241337 : Nat.Prime 241337 := by norm_num
theorem hc1241337 : (K28Cubic.c1 : ZMod 241337) ≠ 0 := by decide
theorem hpExp241337 : ¬ 241337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241363 : Nat.Prime 241363 := by norm_num
theorem hc1241363 : (K28Cubic.c1 : ZMod 241363) ≠ 0 := by decide
theorem hpExp241363 : ¬ 241363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241393 : Nat.Prime 241393 := by norm_num
theorem hc1241393 : (K28Cubic.c1 : ZMod 241393) ≠ 0 := by decide
theorem hpExp241393 : ¬ 241393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241421 : Nat.Prime 241421 := by norm_num
theorem hc1241421 : (K28Cubic.c1 : ZMod 241421) ≠ 0 := by decide
theorem hpExp241421 : ¬ 241421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241429 : Nat.Prime 241429 := by norm_num
theorem hc1241429 : (K28Cubic.c1 : ZMod 241429) ≠ 0 := by decide
theorem hpExp241429 : ¬ 241429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241453 : Nat.Prime 241453 := by norm_num
theorem hc1241453 : (K28Cubic.c1 : ZMod 241453) ≠ 0 := by decide
theorem hpExp241453 : ¬ 241453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241463 : Nat.Prime 241463 := by norm_num
theorem hc1241463 : (K28Cubic.c1 : ZMod 241463) ≠ 0 := by decide
theorem hpExp241463 : ¬ 241463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241469 : Nat.Prime 241469 := by norm_num
theorem hc1241469 : (K28Cubic.c1 : ZMod 241469) ≠ 0 := by decide
theorem hpExp241469 : ¬ 241469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241489 : Nat.Prime 241489 := by norm_num
theorem hc1241489 : (K28Cubic.c1 : ZMod 241489) ≠ 0 := by decide
theorem hpExp241489 : ¬ 241489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241511 : Nat.Prime 241511 := by norm_num
theorem hc1241511 : (K28Cubic.c1 : ZMod 241511) ≠ 0 := by decide
theorem hpExp241511 : ¬ 241511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241537 : Nat.Prime 241537 := by norm_num
theorem hc1241537 : (K28Cubic.c1 : ZMod 241537) ≠ 0 := by decide
theorem hpExp241537 : ¬ 241537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241543 : Nat.Prime 241543 := by norm_num
theorem hc1241543 : (K28Cubic.c1 : ZMod 241543) ≠ 0 := by decide
theorem hpExp241543 : ¬ 241543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241559 : Nat.Prime 241559 := by norm_num
theorem hc1241559 : (K28Cubic.c1 : ZMod 241559) ≠ 0 := by decide
theorem hpExp241559 : ¬ 241559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241561 : Nat.Prime 241561 := by norm_num
theorem hc1241561 : (K28Cubic.c1 : ZMod 241561) ≠ 0 := by decide
theorem hpExp241561 : ¬ 241561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241567 : Nat.Prime 241567 := by norm_num
theorem hc1241567 : (K28Cubic.c1 : ZMod 241567) ≠ 0 := by decide
theorem hpExp241567 : ¬ 241567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241589 : Nat.Prime 241589 := by norm_num
theorem hc1241589 : (K28Cubic.c1 : ZMod 241589) ≠ 0 := by decide
theorem hpExp241589 : ¬ 241589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241639 : Nat.Prime 241639 := by norm_num
theorem hc1241639 : (K28Cubic.c1 : ZMod 241639) ≠ 0 := by decide
theorem hpExp241639 : ¬ 241639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241651 : Nat.Prime 241651 := by norm_num
theorem hc1241651 : (K28Cubic.c1 : ZMod 241651) ≠ 0 := by decide
theorem hpExp241651 : ¬ 241651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241663 : Nat.Prime 241663 := by norm_num
theorem hc1241663 : (K28Cubic.c1 : ZMod 241663) ≠ 0 := by decide
theorem hpExp241663 : ¬ 241663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241679 : Nat.Prime 241679 := by norm_num
theorem hc1241679 : (K28Cubic.c1 : ZMod 241679) ≠ 0 := by decide
theorem hpExp241679 : ¬ 241679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241711 : Nat.Prime 241711 := by norm_num
theorem hc1241711 : (K28Cubic.c1 : ZMod 241711) ≠ 0 := by decide
theorem hpExp241711 : ¬ 241711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241727 : Nat.Prime 241727 := by norm_num
theorem hc1241727 : (K28Cubic.c1 : ZMod 241727) ≠ 0 := by decide
theorem hpExp241727 : ¬ 241727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241739 : Nat.Prime 241739 := by norm_num
theorem hc1241739 : (K28Cubic.c1 : ZMod 241739) ≠ 0 := by decide
theorem hpExp241739 : ¬ 241739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241771 : Nat.Prime 241771 := by norm_num
theorem hc1241771 : (K28Cubic.c1 : ZMod 241771) ≠ 0 := by decide
theorem hpExp241771 : ¬ 241771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241781 : Nat.Prime 241781 := by norm_num
theorem hc1241781 : (K28Cubic.c1 : ZMod 241781) ≠ 0 := by decide
theorem hpExp241781 : ¬ 241781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241783 : Nat.Prime 241783 := by norm_num
theorem hc1241783 : (K28Cubic.c1 : ZMod 241783) ≠ 0 := by decide
theorem hpExp241783 : ¬ 241783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241793 : Nat.Prime 241793 := by norm_num
theorem hc1241793 : (K28Cubic.c1 : ZMod 241793) ≠ 0 := by decide
theorem hpExp241793 : ¬ 241793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241807 : Nat.Prime 241807 := by norm_num
theorem hc1241807 : (K28Cubic.c1 : ZMod 241807) ≠ 0 := by decide
theorem hpExp241807 : ¬ 241807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241817 : Nat.Prime 241817 := by norm_num
theorem hc1241817 : (K28Cubic.c1 : ZMod 241817) ≠ 0 := by decide
theorem hpExp241817 : ¬ 241817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241823 : Nat.Prime 241823 := by norm_num
theorem hc1241823 : (K28Cubic.c1 : ZMod 241823) ≠ 0 := by decide
theorem hpExp241823 : ¬ 241823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241873 : Nat.Prime 241873 := by norm_num
theorem hc1241873 : (K28Cubic.c1 : ZMod 241873) ≠ 0 := by decide
theorem hpExp241873 : ¬ 241873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241877 : Nat.Prime 241877 := by norm_num
theorem hc1241877 : (K28Cubic.c1 : ZMod 241877) ≠ 0 := by decide
theorem hpExp241877 : ¬ 241877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241903 : Nat.Prime 241903 := by norm_num
theorem hc1241903 : (K28Cubic.c1 : ZMod 241903) ≠ 0 := by decide
theorem hpExp241903 : ¬ 241903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241907 : Nat.Prime 241907 := by norm_num
theorem hc1241907 : (K28Cubic.c1 : ZMod 241907) ≠ 0 := by decide
theorem hpExp241907 : ¬ 241907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241919 : Nat.Prime 241919 := by norm_num
theorem hc1241919 : (K28Cubic.c1 : ZMod 241919) ≠ 0 := by decide
theorem hpExp241919 : ¬ 241919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241921 : Nat.Prime 241921 := by norm_num
theorem hc1241921 : (K28Cubic.c1 : ZMod 241921) ≠ 0 := by decide
theorem hpExp241921 : ¬ 241921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241931 : Nat.Prime 241931 := by norm_num
theorem hc1241931 : (K28Cubic.c1 : ZMod 241931) ≠ 0 := by decide
theorem hpExp241931 : ¬ 241931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241939 : Nat.Prime 241939 := by norm_num
theorem hc1241939 : (K28Cubic.c1 : ZMod 241939) ≠ 0 := by decide
theorem hpExp241939 : ¬ 241939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241951 : Nat.Prime 241951 := by norm_num
theorem hc1241951 : (K28Cubic.c1 : ZMod 241951) ≠ 0 := by decide
theorem hpExp241951 : ¬ 241951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241963 : Nat.Prime 241963 := by norm_num
theorem hc1241963 : (K28Cubic.c1 : ZMod 241963) ≠ 0 := by decide
theorem hpExp241963 : ¬ 241963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp241979 : Nat.Prime 241979 := by norm_num
theorem hc1241979 : (K28Cubic.c1 : ZMod 241979) ≠ 0 := by decide
theorem hpExp241979 : ¬ 241979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 241979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242057 : Nat.Prime 242057 := by norm_num
theorem hc1242057 : (K28Cubic.c1 : ZMod 242057) ≠ 0 := by decide
theorem hpExp242057 : ¬ 242057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242059 : Nat.Prime 242059 := by norm_num
theorem hc1242059 : (K28Cubic.c1 : ZMod 242059) ≠ 0 := by decide
theorem hpExp242059 : ¬ 242059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242083 : Nat.Prime 242083 := by norm_num
theorem hc1242083 : (K28Cubic.c1 : ZMod 242083) ≠ 0 := by decide
theorem hpExp242083 : ¬ 242083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242093 : Nat.Prime 242093 := by norm_num
theorem hc1242093 : (K28Cubic.c1 : ZMod 242093) ≠ 0 := by decide
theorem hpExp242093 : ¬ 242093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242101 : Nat.Prime 242101 := by norm_num
theorem hc1242101 : (K28Cubic.c1 : ZMod 242101) ≠ 0 := by decide
theorem hpExp242101 : ¬ 242101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242129 : Nat.Prime 242129 := by norm_num
theorem hc1242129 : (K28Cubic.c1 : ZMod 242129) ≠ 0 := by decide
theorem hpExp242129 : ¬ 242129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242147 : Nat.Prime 242147 := by norm_num
theorem hc1242147 : (K28Cubic.c1 : ZMod 242147) ≠ 0 := by decide
theorem hpExp242147 : ¬ 242147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242161 : Nat.Prime 242161 := by norm_num
theorem hc1242161 : (K28Cubic.c1 : ZMod 242161) ≠ 0 := by decide
theorem hpExp242161 : ¬ 242161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242171 : Nat.Prime 242171 := by norm_num
theorem hc1242171 : (K28Cubic.c1 : ZMod 242171) ≠ 0 := by decide
theorem hpExp242171 : ¬ 242171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242173 : Nat.Prime 242173 := by norm_num
theorem hc1242173 : (K28Cubic.c1 : ZMod 242173) ≠ 0 := by decide
theorem hpExp242173 : ¬ 242173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242197 : Nat.Prime 242197 := by norm_num
theorem hc1242197 : (K28Cubic.c1 : ZMod 242197) ≠ 0 := by decide
theorem hpExp242197 : ¬ 242197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242201 : Nat.Prime 242201 := by norm_num
theorem hc1242201 : (K28Cubic.c1 : ZMod 242201) ≠ 0 := by decide
theorem hpExp242201 : ¬ 242201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242227 : Nat.Prime 242227 := by norm_num
theorem hc1242227 : (K28Cubic.c1 : ZMod 242227) ≠ 0 := by decide
theorem hpExp242227 : ¬ 242227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242257 : Nat.Prime 242257 := by norm_num
theorem hc1242257 : (K28Cubic.c1 : ZMod 242257) ≠ 0 := by decide
theorem hpExp242257 : ¬ 242257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242261 : Nat.Prime 242261 := by norm_num
theorem hc1242261 : (K28Cubic.c1 : ZMod 242261) ≠ 0 := by decide
theorem hpExp242261 : ¬ 242261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242273 : Nat.Prime 242273 := by norm_num
theorem hc1242273 : (K28Cubic.c1 : ZMod 242273) ≠ 0 := by decide
theorem hpExp242273 : ¬ 242273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242279 : Nat.Prime 242279 := by norm_num
theorem hc1242279 : (K28Cubic.c1 : ZMod 242279) ≠ 0 := by decide
theorem hpExp242279 : ¬ 242279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242309 : Nat.Prime 242309 := by norm_num
theorem hc1242309 : (K28Cubic.c1 : ZMod 242309) ≠ 0 := by decide
theorem hpExp242309 : ¬ 242309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242329 : Nat.Prime 242329 := by norm_num
theorem hc1242329 : (K28Cubic.c1 : ZMod 242329) ≠ 0 := by decide
theorem hpExp242329 : ¬ 242329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242357 : Nat.Prime 242357 := by norm_num
theorem hc1242357 : (K28Cubic.c1 : ZMod 242357) ≠ 0 := by decide
theorem hpExp242357 : ¬ 242357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242377 : Nat.Prime 242377 := by norm_num
theorem hc1242377 : (K28Cubic.c1 : ZMod 242377) ≠ 0 := by decide
theorem hpExp242377 : ¬ 242377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242393 : Nat.Prime 242393 := by norm_num
theorem hc1242393 : (K28Cubic.c1 : ZMod 242393) ≠ 0 := by decide
theorem hpExp242393 : ¬ 242393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242399 : Nat.Prime 242399 := by norm_num
theorem hc1242399 : (K28Cubic.c1 : ZMod 242399) ≠ 0 := by decide
theorem hpExp242399 : ¬ 242399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242413 : Nat.Prime 242413 := by norm_num
theorem hc1242413 : (K28Cubic.c1 : ZMod 242413) ≠ 0 := by decide
theorem hpExp242413 : ¬ 242413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242419 : Nat.Prime 242419 := by norm_num
theorem hc1242419 : (K28Cubic.c1 : ZMod 242419) ≠ 0 := by decide
theorem hpExp242419 : ¬ 242419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242441 : Nat.Prime 242441 := by norm_num
theorem hc1242441 : (K28Cubic.c1 : ZMod 242441) ≠ 0 := by decide
theorem hpExp242441 : ¬ 242441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242447 : Nat.Prime 242447 := by norm_num
theorem hc1242447 : (K28Cubic.c1 : ZMod 242447) ≠ 0 := by decide
theorem hpExp242447 : ¬ 242447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242467 : Nat.Prime 242467 := by norm_num
theorem hc1242467 : (K28Cubic.c1 : ZMod 242467) ≠ 0 := by decide
theorem hpExp242467 : ¬ 242467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242491 : Nat.Prime 242491 := by norm_num
theorem hc1242491 : (K28Cubic.c1 : ZMod 242491) ≠ 0 := by decide
theorem hpExp242491 : ¬ 242491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242509 : Nat.Prime 242509 := by norm_num
theorem hc1242509 : (K28Cubic.c1 : ZMod 242509) ≠ 0 := by decide
theorem hpExp242509 : ¬ 242509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242519 : Nat.Prime 242519 := by norm_num
theorem hc1242519 : (K28Cubic.c1 : ZMod 242519) ≠ 0 := by decide
theorem hpExp242519 : ¬ 242519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242551 : Nat.Prime 242551 := by norm_num
theorem hc1242551 : (K28Cubic.c1 : ZMod 242551) ≠ 0 := by decide
theorem hpExp242551 : ¬ 242551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242591 : Nat.Prime 242591 := by norm_num
theorem hc1242591 : (K28Cubic.c1 : ZMod 242591) ≠ 0 := by decide
theorem hpExp242591 : ¬ 242591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242603 : Nat.Prime 242603 := by norm_num
theorem hc1242603 : (K28Cubic.c1 : ZMod 242603) ≠ 0 := by decide
theorem hpExp242603 : ¬ 242603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242621 : Nat.Prime 242621 := by norm_num
theorem hc1242621 : (K28Cubic.c1 : ZMod 242621) ≠ 0 := by decide
theorem hpExp242621 : ¬ 242621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242629 : Nat.Prime 242629 := by norm_num
theorem hc1242629 : (K28Cubic.c1 : ZMod 242629) ≠ 0 := by decide
theorem hpExp242629 : ¬ 242629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242639 : Nat.Prime 242639 := by norm_num
theorem hc1242639 : (K28Cubic.c1 : ZMod 242639) ≠ 0 := by decide
theorem hpExp242639 : ¬ 242639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242647 : Nat.Prime 242647 := by norm_num
theorem hc1242647 : (K28Cubic.c1 : ZMod 242647) ≠ 0 := by decide
theorem hpExp242647 : ¬ 242647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242677 : Nat.Prime 242677 := by norm_num
theorem hc1242677 : (K28Cubic.c1 : ZMod 242677) ≠ 0 := by decide
theorem hpExp242677 : ¬ 242677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242713 : Nat.Prime 242713 := by norm_num
theorem hc1242713 : (K28Cubic.c1 : ZMod 242713) ≠ 0 := by decide
theorem hpExp242713 : ¬ 242713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242729 : Nat.Prime 242729 := by norm_num
theorem hc1242729 : (K28Cubic.c1 : ZMod 242729) ≠ 0 := by decide
theorem hpExp242729 : ¬ 242729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242731 : Nat.Prime 242731 := by norm_num
theorem hc1242731 : (K28Cubic.c1 : ZMod 242731) ≠ 0 := by decide
theorem hpExp242731 : ¬ 242731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242773 : Nat.Prime 242773 := by norm_num
theorem hc1242773 : (K28Cubic.c1 : ZMod 242773) ≠ 0 := by decide
theorem hpExp242773 : ¬ 242773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242779 : Nat.Prime 242779 := by norm_num
theorem hc1242779 : (K28Cubic.c1 : ZMod 242779) ≠ 0 := by decide
theorem hpExp242779 : ¬ 242779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242819 : Nat.Prime 242819 := by norm_num
theorem hc1242819 : (K28Cubic.c1 : ZMod 242819) ≠ 0 := by decide
theorem hpExp242819 : ¬ 242819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242863 : Nat.Prime 242863 := by norm_num
theorem hc1242863 : (K28Cubic.c1 : ZMod 242863) ≠ 0 := by decide
theorem hpExp242863 : ¬ 242863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242867 : Nat.Prime 242867 := by norm_num
theorem hc1242867 : (K28Cubic.c1 : ZMod 242867) ≠ 0 := by decide
theorem hpExp242867 : ¬ 242867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242873 : Nat.Prime 242873 := by norm_num
theorem hc1242873 : (K28Cubic.c1 : ZMod 242873) ≠ 0 := by decide
theorem hpExp242873 : ¬ 242873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242887 : Nat.Prime 242887 := by norm_num
theorem hc1242887 : (K28Cubic.c1 : ZMod 242887) ≠ 0 := by decide
theorem hpExp242887 : ¬ 242887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242911 : Nat.Prime 242911 := by norm_num
theorem hc1242911 : (K28Cubic.c1 : ZMod 242911) ≠ 0 := by decide
theorem hpExp242911 : ¬ 242911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242923 : Nat.Prime 242923 := by norm_num
theorem hc1242923 : (K28Cubic.c1 : ZMod 242923) ≠ 0 := by decide
theorem hpExp242923 : ¬ 242923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242927 : Nat.Prime 242927 := by norm_num
theorem hc1242927 : (K28Cubic.c1 : ZMod 242927) ≠ 0 := by decide
theorem hpExp242927 : ¬ 242927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242989 : Nat.Prime 242989 := by norm_num
theorem hc1242989 : (K28Cubic.c1 : ZMod 242989) ≠ 0 := by decide
theorem hpExp242989 : ¬ 242989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp242999 : Nat.Prime 242999 := by norm_num
theorem hc1242999 : (K28Cubic.c1 : ZMod 242999) ≠ 0 := by decide
theorem hpExp242999 : ¬ 242999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 242999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243011 : Nat.Prime 243011 := by norm_num
theorem hc1243011 : (K28Cubic.c1 : ZMod 243011) ≠ 0 := by decide
theorem hpExp243011 : ¬ 243011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243073 : Nat.Prime 243073 := by norm_num
theorem hc1243073 : (K28Cubic.c1 : ZMod 243073) ≠ 0 := by decide
theorem hpExp243073 : ¬ 243073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243091 : Nat.Prime 243091 := by norm_num
theorem hc1243091 : (K28Cubic.c1 : ZMod 243091) ≠ 0 := by decide
theorem hpExp243091 : ¬ 243091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243101 : Nat.Prime 243101 := by norm_num
theorem hc1243101 : (K28Cubic.c1 : ZMod 243101) ≠ 0 := by decide
theorem hpExp243101 : ¬ 243101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243109 : Nat.Prime 243109 := by norm_num
theorem hc1243109 : (K28Cubic.c1 : ZMod 243109) ≠ 0 := by decide
theorem hpExp243109 : ¬ 243109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243119 : Nat.Prime 243119 := by norm_num
theorem hc1243119 : (K28Cubic.c1 : ZMod 243119) ≠ 0 := by decide
theorem hpExp243119 : ¬ 243119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243121 : Nat.Prime 243121 := by norm_num
theorem hc1243121 : (K28Cubic.c1 : ZMod 243121) ≠ 0 := by decide
theorem hpExp243121 : ¬ 243121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243137 : Nat.Prime 243137 := by norm_num
theorem hc1243137 : (K28Cubic.c1 : ZMod 243137) ≠ 0 := by decide
theorem hpExp243137 : ¬ 243137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243149 : Nat.Prime 243149 := by norm_num
theorem hc1243149 : (K28Cubic.c1 : ZMod 243149) ≠ 0 := by decide
theorem hpExp243149 : ¬ 243149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243161 : Nat.Prime 243161 := by norm_num
theorem hc1243161 : (K28Cubic.c1 : ZMod 243161) ≠ 0 := by decide
theorem hpExp243161 : ¬ 243161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243167 : Nat.Prime 243167 := by norm_num
theorem hc1243167 : (K28Cubic.c1 : ZMod 243167) ≠ 0 := by decide
theorem hpExp243167 : ¬ 243167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243203 : Nat.Prime 243203 := by norm_num
theorem hc1243203 : (K28Cubic.c1 : ZMod 243203) ≠ 0 := by decide
theorem hpExp243203 : ¬ 243203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243227 : Nat.Prime 243227 := by norm_num
theorem hc1243227 : (K28Cubic.c1 : ZMod 243227) ≠ 0 := by decide
theorem hpExp243227 : ¬ 243227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243233 : Nat.Prime 243233 := by norm_num
theorem hc1243233 : (K28Cubic.c1 : ZMod 243233) ≠ 0 := by decide
theorem hpExp243233 : ¬ 243233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp243259 : Nat.Prime 243259 := by norm_num
theorem hc1243259 : (K28Cubic.c1 : ZMod 243259) ≠ 0 := by decide
theorem hpExp243259 : ¬ 243259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 243259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block21248

/-- Raw-root certificates 21248 through 21503; original columns are stored explicitly. -/
def cert21248 : Fin 256 → RootCert := ![
  { original := ⟨21265, by norm_num⟩, p := 240283, hp := Block21248.hp240283, r := 119402, t := 74920, hrt := by decide, hc1 := Block21248.hc1240283, hpExp := Block21248.hpExp240283, ht := by decide },
  { original := ⟨21266, by norm_num⟩, p := 240283, hp := Block21248.hp240283, r := 121583, t := 201637, hrt := by decide, hc1 := Block21248.hc1240283, hpExp := Block21248.hpExp240283, ht := by decide },
  { original := ⟨21267, by norm_num⟩, p := 240287, hp := Block21248.hp240287, r := 114719, t := 58859, hrt := by decide, hc1 := Block21248.hc1240287, hpExp := Block21248.hpExp240287, ht := by decide },
  { original := ⟨21268, by norm_num⟩, p := 240319, hp := Block21248.hp240319, r := 7163, t := 1698, hrt := by decide, hc1 := Block21248.hc1240319, hpExp := Block21248.hpExp240319, ht := by decide },
  { original := ⟨21269, by norm_num⟩, p := 240319, hp := Block21248.hp240319, r := 70637, t := 110314, hrt := by decide, hc1 := Block21248.hc1240319, hpExp := Block21248.hpExp240319, ht := by decide },
  { original := ⟨21270, by norm_num⟩, p := 240319, hp := Block21248.hp240319, r := 138789, t := 128307, hrt := by decide, hc1 := Block21248.hc1240319, hpExp := Block21248.hpExp240319, ht := by decide },
  { original := ⟨21271, by norm_num⟩, p := 240341, hp := Block21248.hp240341, r := 21724, t := 54289, hrt := by decide, hc1 := Block21248.hc1240341, hpExp := Block21248.hpExp240341, ht := by decide },
  { original := ⟨21272, by norm_num⟩, p := 240341, hp := Block21248.hp240341, r := 23908, t := 43026, hrt := by decide, hc1 := Block21248.hc1240341, hpExp := Block21248.hpExp240341, ht := by decide },
  { original := ⟨21273, by norm_num⟩, p := 240341, hp := Block21248.hp240341, r := 80996, t := 143026, hrt := by decide, hc1 := Block21248.hc1240341, hpExp := Block21248.hpExp240341, ht := by decide },
  { original := ⟨21274, by norm_num⟩, p := 240421, hp := Block21248.hp240421, r := 32208, t := 199994, hrt := by decide, hc1 := Block21248.hc1240421, hpExp := Block21248.hpExp240421, ht := by decide },
  { original := ⟨21275, by norm_num⟩, p := 240437, hp := Block21248.hp240437, r := 92558, t := 215318, hrt := by decide, hc1 := Block21248.hc1240437, hpExp := Block21248.hpExp240437, ht := by decide },
  { original := ⟨21276, by norm_num⟩, p := 240473, hp := Block21248.hp240473, r := 180121, t := 51609, hrt := by decide, hc1 := Block21248.hc1240473, hpExp := Block21248.hpExp240473, ht := by decide },
  { original := ⟨21277, by norm_num⟩, p := 240473, hp := Block21248.hp240473, r := 221649, t := 187440, hrt := by decide, hc1 := Block21248.hc1240473, hpExp := Block21248.hpExp240473, ht := by decide },
  { original := ⟨21278, by norm_num⟩, p := 240473, hp := Block21248.hp240473, r := 227807, t := 1424, hrt := by decide, hc1 := Block21248.hc1240473, hpExp := Block21248.hpExp240473, ht := by decide },
  { original := ⟨21279, by norm_num⟩, p := 240479, hp := Block21248.hp240479, r := 126014, t := 202800, hrt := by decide, hc1 := Block21248.hc1240479, hpExp := Block21248.hpExp240479, ht := by decide },
  { original := ⟨21280, by norm_num⟩, p := 240491, hp := Block21248.hp240491, r := 180318, t := 151083, hrt := by decide, hc1 := Block21248.hc1240491, hpExp := Block21248.hpExp240491, ht := by decide },
  { original := ⟨21281, by norm_num⟩, p := 240509, hp := Block21248.hp240509, r := 15655, t := 227725, hrt := by decide, hc1 := Block21248.hc1240509, hpExp := Block21248.hpExp240509, ht := by decide },
  { original := ⟨21282, by norm_num⟩, p := 240509, hp := Block21248.hp240509, r := 25724, t := 160463, hrt := by decide, hc1 := Block21248.hc1240509, hpExp := Block21248.hpExp240509, ht := by decide },
  { original := ⟨21283, by norm_num⟩, p := 240509, hp := Block21248.hp240509, r := 146513, t := 92830, hrt := by decide, hc1 := Block21248.hc1240509, hpExp := Block21248.hpExp240509, ht := by decide },
  { original := ⟨21284, by norm_num⟩, p := 240517, hp := Block21248.hp240517, r := 33715, t := 7848, hrt := by decide, hc1 := Block21248.hc1240517, hpExp := Block21248.hpExp240517, ht := by decide },
  { original := ⟨21285, by norm_num⟩, p := 240551, hp := Block21248.hp240551, r := 99743, t := 161617, hrt := by decide, hc1 := Block21248.hc1240551, hpExp := Block21248.hpExp240551, ht := by decide },
  { original := ⟨21286, by norm_num⟩, p := 240587, hp := Block21248.hp240587, r := 6592, t := 162439, hrt := by decide, hc1 := Block21248.hc1240587, hpExp := Block21248.hpExp240587, ht := by decide },
  { original := ⟨21287, by norm_num⟩, p := 240599, hp := Block21248.hp240599, r := 92623, t := 44825, hrt := by decide, hc1 := Block21248.hc1240599, hpExp := Block21248.hpExp240599, ht := by decide },
  { original := ⟨21288, by norm_num⟩, p := 240623, hp := Block21248.hp240623, r := 100684, t := 204461, hrt := by decide, hc1 := Block21248.hc1240623, hpExp := Block21248.hpExp240623, ht := by decide },
  { original := ⟨21289, by norm_num⟩, p := 240623, hp := Block21248.hp240623, r := 150778, t := 218418, hrt := by decide, hc1 := Block21248.hc1240623, hpExp := Block21248.hpExp240623, ht := by decide },
  { original := ⟨21290, by norm_num⟩, p := 240623, hp := Block21248.hp240623, r := 211513, t := 58367, hrt := by decide, hc1 := Block21248.hc1240623, hpExp := Block21248.hpExp240623, ht := by decide },
  { original := ⟨21291, by norm_num⟩, p := 240631, hp := Block21248.hp240631, r := 141806, t := 138252, hrt := by decide, hc1 := Block21248.hc1240631, hpExp := Block21248.hpExp240631, ht := by decide },
  { original := ⟨21292, by norm_num⟩, p := 240641, hp := Block21248.hp240641, r := 208199, t := 189940, hrt := by decide, hc1 := Block21248.hc1240641, hpExp := Block21248.hpExp240641, ht := by decide },
  { original := ⟨21293, by norm_num⟩, p := 240659, hp := Block21248.hp240659, r := 40190, t := 16270, hrt := by decide, hc1 := Block21248.hc1240659, hpExp := Block21248.hpExp240659, ht := by decide },
  { original := ⟨21294, by norm_num⟩, p := 240677, hp := Block21248.hp240677, r := 240225, t := 152130, hrt := by decide, hc1 := Block21248.hc1240677, hpExp := Block21248.hpExp240677, ht := by decide },
  { original := ⟨21295, by norm_num⟩, p := 240707, hp := Block21248.hp240707, r := 126786, t := 116361, hrt := by decide, hc1 := Block21248.hc1240707, hpExp := Block21248.hpExp240707, ht := by decide },
  { original := ⟨21296, by norm_num⟩, p := 240719, hp := Block21248.hp240719, r := 16800, t := 223258, hrt := by decide, hc1 := Block21248.hc1240719, hpExp := Block21248.hpExp240719, ht := by decide },
  { original := ⟨21297, by norm_num⟩, p := 240719, hp := Block21248.hp240719, r := 191608, t := 190483, hrt := by decide, hc1 := Block21248.hc1240719, hpExp := Block21248.hpExp240719, ht := by decide },
  { original := ⟨21298, by norm_num⟩, p := 240719, hp := Block21248.hp240719, r := 204381, t := 67697, hrt := by decide, hc1 := Block21248.hc1240719, hpExp := Block21248.hpExp240719, ht := by decide },
  { original := ⟨21299, by norm_num⟩, p := 240739, hp := Block21248.hp240739, r := 27041, t := 154250, hrt := by decide, hc1 := Block21248.hc1240739, hpExp := Block21248.hpExp240739, ht := by decide },
  { original := ⟨21300, by norm_num⟩, p := 240739, hp := Block21248.hp240739, r := 30710, t := 97738, hrt := by decide, hc1 := Block21248.hc1240739, hpExp := Block21248.hpExp240739, ht := by decide },
  { original := ⟨21301, by norm_num⟩, p := 240739, hp := Block21248.hp240739, r := 228645, t := 229490, hrt := by decide, hc1 := Block21248.hc1240739, hpExp := Block21248.hpExp240739, ht := by decide },
  { original := ⟨21302, by norm_num⟩, p := 240743, hp := Block21248.hp240743, r := 192634, t := 187797, hrt := by decide, hc1 := Block21248.hc1240743, hpExp := Block21248.hpExp240743, ht := by decide },
  { original := ⟨21303, by norm_num⟩, p := 240763, hp := Block21248.hp240763, r := 4612, t := 171931, hrt := by decide, hc1 := Block21248.hc1240763, hpExp := Block21248.hpExp240763, ht := by decide },
  { original := ⟨21304, by norm_num⟩, p := 240763, hp := Block21248.hp240763, r := 56425, t := 19637, hrt := by decide, hc1 := Block21248.hc1240763, hpExp := Block21248.hpExp240763, ht := by decide },
  { original := ⟨21305, by norm_num⟩, p := 240763, hp := Block21248.hp240763, r := 59326, t := 49195, hrt := by decide, hc1 := Block21248.hc1240763, hpExp := Block21248.hpExp240763, ht := by decide },
  { original := ⟨21306, by norm_num⟩, p := 240769, hp := Block21248.hp240769, r := 12819, t := 22380, hrt := by decide, hc1 := Block21248.hc1240769, hpExp := Block21248.hpExp240769, ht := by decide },
  { original := ⟨21307, by norm_num⟩, p := 240769, hp := Block21248.hp240769, r := 42928, t := 12639, hrt := by decide, hc1 := Block21248.hc1240769, hpExp := Block21248.hpExp240769, ht := by decide },
  { original := ⟨21308, by norm_num⟩, p := 240769, hp := Block21248.hp240769, r := 155534, t := 205750, hrt := by decide, hc1 := Block21248.hc1240769, hpExp := Block21248.hpExp240769, ht := by decide },
  { original := ⟨21309, by norm_num⟩, p := 240797, hp := Block21248.hp240797, r := 110347, t := 216770, hrt := by decide, hc1 := Block21248.hc1240797, hpExp := Block21248.hpExp240797, ht := by decide },
  { original := ⟨21310, by norm_num⟩, p := 240829, hp := Block21248.hp240829, r := 218985, t := 232644, hrt := by decide, hc1 := Block21248.hc1240829, hpExp := Block21248.hpExp240829, ht := by decide },
  { original := ⟨21311, by norm_num⟩, p := 240859, hp := Block21248.hp240859, r := 44291, t := 136927, hrt := by decide, hc1 := Block21248.hc1240859, hpExp := Block21248.hpExp240859, ht := by decide },
  { original := ⟨21312, by norm_num⟩, p := 240869, hp := Block21248.hp240869, r := 165487, t := 112849, hrt := by decide, hc1 := Block21248.hc1240869, hpExp := Block21248.hpExp240869, ht := by decide },
  { original := ⟨21313, by norm_num⟩, p := 240881, hp := Block21248.hp240881, r := 199715, t := 65836, hrt := by decide, hc1 := Block21248.hc1240881, hpExp := Block21248.hpExp240881, ht := by decide },
  { original := ⟨21314, by norm_num⟩, p := 240893, hp := Block21248.hp240893, r := 225384, t := 222693, hrt := by decide, hc1 := Block21248.hc1240893, hpExp := Block21248.hpExp240893, ht := by decide },
  { original := ⟨21315, by norm_num⟩, p := 240899, hp := Block21248.hp240899, r := 65098, t := 38434, hrt := by decide, hc1 := Block21248.hc1240899, hpExp := Block21248.hpExp240899, ht := by decide },
  { original := ⟨21316, by norm_num⟩, p := 240899, hp := Block21248.hp240899, r := 154502, t := 52637, hrt := by decide, hc1 := Block21248.hc1240899, hpExp := Block21248.hpExp240899, ht := by decide },
  { original := ⟨21317, by norm_num⟩, p := 240899, hp := Block21248.hp240899, r := 198417, t := 149828, hrt := by decide, hc1 := Block21248.hc1240899, hpExp := Block21248.hpExp240899, ht := by decide },
  { original := ⟨21318, by norm_num⟩, p := 240913, hp := Block21248.hp240913, r := 206164, t := 85022, hrt := by decide, hc1 := Block21248.hc1240913, hpExp := Block21248.hpExp240913, ht := by decide },
  { original := ⟨21319, by norm_num⟩, p := 240943, hp := Block21248.hp240943, r := 61879, t := 155568, hrt := by decide, hc1 := Block21248.hc1240943, hpExp := Block21248.hpExp240943, ht := by decide },
  { original := ⟨21320, by norm_num⟩, p := 240953, hp := Block21248.hp240953, r := 94874, t := 57421, hrt := by decide, hc1 := Block21248.hc1240953, hpExp := Block21248.hpExp240953, ht := by decide },
  { original := ⟨21321, by norm_num⟩, p := 240953, hp := Block21248.hp240953, r := 205782, t := 28657, hrt := by decide, hc1 := Block21248.hc1240953, hpExp := Block21248.hpExp240953, ht := by decide },
  { original := ⟨21322, by norm_num⟩, p := 240953, hp := Block21248.hp240953, r := 215828, t := 154875, hrt := by decide, hc1 := Block21248.hc1240953, hpExp := Block21248.hpExp240953, ht := by decide },
  { original := ⟨21323, by norm_num⟩, p := 240967, hp := Block21248.hp240967, r := 32732, t := 7977, hrt := by decide, hc1 := Block21248.hc1240967, hpExp := Block21248.hpExp240967, ht := by decide },
  { original := ⟨21324, by norm_num⟩, p := 240967, hp := Block21248.hp240967, r := 68960, t := 91858, hrt := by decide, hc1 := Block21248.hc1240967, hpExp := Block21248.hpExp240967, ht := by decide },
  { original := ⟨21325, by norm_num⟩, p := 240967, hp := Block21248.hp240967, r := 213418, t := 141132, hrt := by decide, hc1 := Block21248.hc1240967, hpExp := Block21248.hpExp240967, ht := by decide },
  { original := ⟨21326, by norm_num⟩, p := 240997, hp := Block21248.hp240997, r := 77773, t := 201739, hrt := by decide, hc1 := Block21248.hc1240997, hpExp := Block21248.hpExp240997, ht := by decide },
  { original := ⟨21327, by norm_num⟩, p := 241027, hp := Block21248.hp241027, r := 77291, t := 53224, hrt := by decide, hc1 := Block21248.hc1241027, hpExp := Block21248.hpExp241027, ht := by decide },
  { original := ⟨21328, by norm_num⟩, p := 241027, hp := Block21248.hp241027, r := 139594, t := 125485, hrt := by decide, hc1 := Block21248.hc1241027, hpExp := Block21248.hpExp241027, ht := by decide },
  { original := ⟨21329, by norm_num⟩, p := 241027, hp := Block21248.hp241027, r := 189333, t := 62318, hrt := by decide, hc1 := Block21248.hc1241027, hpExp := Block21248.hpExp241027, ht := by decide },
  { original := ⟨21330, by norm_num⟩, p := 241037, hp := Block21248.hp241037, r := 74552, t := 231222, hrt := by decide, hc1 := Block21248.hc1241037, hpExp := Block21248.hpExp241037, ht := by decide },
  { original := ⟨21331, by norm_num⟩, p := 241051, hp := Block21248.hp241051, r := 50515, t := 52637, hrt := by decide, hc1 := Block21248.hc1241051, hpExp := Block21248.hpExp241051, ht := by decide },
  { original := ⟨21332, by norm_num⟩, p := 241061, hp := Block21248.hp241061, r := 37761, t := 205340, hrt := by decide, hc1 := Block21248.hc1241061, hpExp := Block21248.hpExp241061, ht := by decide },
  { original := ⟨21333, by norm_num⟩, p := 241067, hp := Block21248.hp241067, r := 93888, t := 28688, hrt := by decide, hc1 := Block21248.hc1241067, hpExp := Block21248.hpExp241067, ht := by decide },
  { original := ⟨21334, by norm_num⟩, p := 241069, hp := Block21248.hp241069, r := 63464, t := 77068, hrt := by decide, hc1 := Block21248.hc1241069, hpExp := Block21248.hpExp241069, ht := by decide },
  { original := ⟨21335, by norm_num⟩, p := 241093, hp := Block21248.hp241093, r := 87040, t := 56972, hrt := by decide, hc1 := Block21248.hc1241093, hpExp := Block21248.hpExp241093, ht := by decide },
  { original := ⟨21336, by norm_num⟩, p := 241093, hp := Block21248.hp241093, r := 167173, t := 36081, hrt := by decide, hc1 := Block21248.hc1241093, hpExp := Block21248.hpExp241093, ht := by decide },
  { original := ⟨21337, by norm_num⟩, p := 241093, hp := Block21248.hp241093, r := 205981, t := 148040, hrt := by decide, hc1 := Block21248.hc1241093, hpExp := Block21248.hpExp241093, ht := by decide },
  { original := ⟨21338, by norm_num⟩, p := 241117, hp := Block21248.hp241117, r := 52147, t := 165712, hrt := by decide, hc1 := Block21248.hc1241117, hpExp := Block21248.hpExp241117, ht := by decide },
  { original := ⟨21339, by norm_num⟩, p := 241127, hp := Block21248.hp241127, r := 164252, t := 100613, hrt := by decide, hc1 := Block21248.hc1241127, hpExp := Block21248.hpExp241127, ht := by decide },
  { original := ⟨21340, by norm_num⟩, p := 241141, hp := Block21248.hp241141, r := 197632, t := 179354, hrt := by decide, hc1 := Block21248.hc1241141, hpExp := Block21248.hpExp241141, ht := by decide },
  { original := ⟨21341, by norm_num⟩, p := 241169, hp := Block21248.hp241169, r := 18723, t := 110506, hrt := by decide, hc1 := Block21248.hc1241169, hpExp := Block21248.hpExp241169, ht := by decide },
  { original := ⟨21342, by norm_num⟩, p := 241169, hp := Block21248.hp241169, r := 59327, t := 115980, hrt := by decide, hc1 := Block21248.hc1241169, hpExp := Block21248.hpExp241169, ht := by decide },
  { original := ⟨21343, by norm_num⟩, p := 241169, hp := Block21248.hp241169, r := 143710, t := 14683, hrt := by decide, hc1 := Block21248.hc1241169, hpExp := Block21248.hpExp241169, ht := by decide },
  { original := ⟨21344, by norm_num⟩, p := 241207, hp := Block21248.hp241207, r := 15543, t := 154634, hrt := by decide, hc1 := Block21248.hc1241207, hpExp := Block21248.hpExp241207, ht := by decide },
  { original := ⟨21345, by norm_num⟩, p := 241207, hp := Block21248.hp241207, r := 118703, t := 153274, hrt := by decide, hc1 := Block21248.hc1241207, hpExp := Block21248.hpExp241207, ht := by decide },
  { original := ⟨21346, by norm_num⟩, p := 241207, hp := Block21248.hp241207, r := 210831, t := 174506, hrt := by decide, hc1 := Block21248.hc1241207, hpExp := Block21248.hpExp241207, ht := by decide },
  { original := ⟨21347, by norm_num⟩, p := 241229, hp := Block21248.hp241229, r := 58581, t := 227503, hrt := by decide, hc1 := Block21248.hc1241229, hpExp := Block21248.hpExp241229, ht := by decide },
  { original := ⟨21348, by norm_num⟩, p := 241253, hp := Block21248.hp241253, r := 105206, t := 225612, hrt := by decide, hc1 := Block21248.hc1241253, hpExp := Block21248.hpExp241253, ht := by decide },
  { original := ⟨21349, by norm_num⟩, p := 241259, hp := Block21248.hp241259, r := 60558, t := 156895, hrt := by decide, hc1 := Block21248.hc1241259, hpExp := Block21248.hpExp241259, ht := by decide },
  { original := ⟨21350, by norm_num⟩, p := 241327, hp := Block21248.hp241327, r := 90716, t := 233886, hrt := by decide, hc1 := Block21248.hc1241327, hpExp := Block21248.hpExp241327, ht := by decide },
  { original := ⟨21351, by norm_num⟩, p := 241327, hp := Block21248.hp241327, r := 124556, t := 45808, hrt := by decide, hc1 := Block21248.hc1241327, hpExp := Block21248.hpExp241327, ht := by decide },
  { original := ⟨21352, by norm_num⟩, p := 241327, hp := Block21248.hp241327, r := 161445, t := 202960, hrt := by decide, hc1 := Block21248.hc1241327, hpExp := Block21248.hpExp241327, ht := by decide },
  { original := ⟨21353, by norm_num⟩, p := 241337, hp := Block21248.hp241337, r := 200828, t := 149914, hrt := by decide, hc1 := Block21248.hc1241337, hpExp := Block21248.hpExp241337, ht := by decide },
  { original := ⟨21354, by norm_num⟩, p := 241363, hp := Block21248.hp241363, r := 204084, t := 107970, hrt := by decide, hc1 := Block21248.hc1241363, hpExp := Block21248.hpExp241363, ht := by decide },
  { original := ⟨21355, by norm_num⟩, p := 241393, hp := Block21248.hp241393, r := 157760, t := 197635, hrt := by decide, hc1 := Block21248.hc1241393, hpExp := Block21248.hpExp241393, ht := by decide },
  { original := ⟨21356, by norm_num⟩, p := 241421, hp := Block21248.hp241421, r := 125005, t := 143935, hrt := by decide, hc1 := Block21248.hc1241421, hpExp := Block21248.hpExp241421, ht := by decide },
  { original := ⟨21357, by norm_num⟩, p := 241429, hp := Block21248.hp241429, r := 5785, t := 101845, hrt := by decide, hc1 := Block21248.hc1241429, hpExp := Block21248.hpExp241429, ht := by decide },
  { original := ⟨21358, by norm_num⟩, p := 241429, hp := Block21248.hp241429, r := 55003, t := 66127, hrt := by decide, hc1 := Block21248.hc1241429, hpExp := Block21248.hpExp241429, ht := by decide },
  { original := ⟨21359, by norm_num⟩, p := 241429, hp := Block21248.hp241429, r := 76090, t := 73457, hrt := by decide, hc1 := Block21248.hc1241429, hpExp := Block21248.hpExp241429, ht := by decide },
  { original := ⟨21360, by norm_num⟩, p := 241453, hp := Block21248.hp241453, r := 112282, t := 185856, hrt := by decide, hc1 := Block21248.hc1241453, hpExp := Block21248.hpExp241453, ht := by decide },
  { original := ⟨21361, by norm_num⟩, p := 241463, hp := Block21248.hp241463, r := 80866, t := 212269, hrt := by decide, hc1 := Block21248.hc1241463, hpExp := Block21248.hpExp241463, ht := by decide },
  { original := ⟨21362, by norm_num⟩, p := 241469, hp := Block21248.hp241469, r := 52509, t := 216350, hrt := by decide, hc1 := Block21248.hc1241469, hpExp := Block21248.hpExp241469, ht := by decide },
  { original := ⟨21363, by norm_num⟩, p := 241489, hp := Block21248.hp241489, r := 60808, t := 191306, hrt := by decide, hc1 := Block21248.hc1241489, hpExp := Block21248.hpExp241489, ht := by decide },
  { original := ⟨21364, by norm_num⟩, p := 241511, hp := Block21248.hp241511, r := 139550, t := 122449, hrt := by decide, hc1 := Block21248.hc1241511, hpExp := Block21248.hpExp241511, ht := by decide },
  { original := ⟨21365, by norm_num⟩, p := 241537, hp := Block21248.hp241537, r := 52602, t := 92207, hrt := by decide, hc1 := Block21248.hc1241537, hpExp := Block21248.hpExp241537, ht := by decide },
  { original := ⟨21366, by norm_num⟩, p := 241537, hp := Block21248.hp241537, r := 114263, t := 131632, hrt := by decide, hc1 := Block21248.hc1241537, hpExp := Block21248.hpExp241537, ht := by decide },
  { original := ⟨21367, by norm_num⟩, p := 241537, hp := Block21248.hp241537, r := 163834, t := 17698, hrt := by decide, hc1 := Block21248.hc1241537, hpExp := Block21248.hpExp241537, ht := by decide },
  { original := ⟨21368, by norm_num⟩, p := 241543, hp := Block21248.hp241543, r := 35509, t := 131201, hrt := by decide, hc1 := Block21248.hc1241543, hpExp := Block21248.hpExp241543, ht := by decide },
  { original := ⟨21369, by norm_num⟩, p := 241559, hp := Block21248.hp241559, r := 1167, t := 56470, hrt := by decide, hc1 := Block21248.hc1241559, hpExp := Block21248.hpExp241559, ht := by decide },
  { original := ⟨21370, by norm_num⟩, p := 241559, hp := Block21248.hp241559, r := 71929, t := 92715, hrt := by decide, hc1 := Block21248.hc1241559, hpExp := Block21248.hpExp241559, ht := by decide },
  { original := ⟨21371, by norm_num⟩, p := 241559, hp := Block21248.hp241559, r := 233500, t := 92374, hrt := by decide, hc1 := Block21248.hc1241559, hpExp := Block21248.hpExp241559, ht := by decide },
  { original := ⟨21372, by norm_num⟩, p := 241561, hp := Block21248.hp241561, r := 169024, t := 203475, hrt := by decide, hc1 := Block21248.hc1241561, hpExp := Block21248.hpExp241561, ht := by decide },
  { original := ⟨21373, by norm_num⟩, p := 241567, hp := Block21248.hp241567, r := 121895, t := 13520, hrt := by decide, hc1 := Block21248.hc1241567, hpExp := Block21248.hpExp241567, ht := by decide },
  { original := ⟨21374, by norm_num⟩, p := 241589, hp := Block21248.hp241589, r := 38245, t := 8287, hrt := by decide, hc1 := Block21248.hc1241589, hpExp := Block21248.hpExp241589, ht := by decide },
  { original := ⟨21375, by norm_num⟩, p := 241589, hp := Block21248.hp241589, r := 63093, t := 138788, hrt := by decide, hc1 := Block21248.hc1241589, hpExp := Block21248.hpExp241589, ht := by decide },
  { original := ⟨21376, by norm_num⟩, p := 241589, hp := Block21248.hp241589, r := 135977, t := 94514, hrt := by decide, hc1 := Block21248.hc1241589, hpExp := Block21248.hpExp241589, ht := by decide },
  { original := ⟨21377, by norm_num⟩, p := 241639, hp := Block21248.hp241639, r := 207229, t := 220098, hrt := by decide, hc1 := Block21248.hc1241639, hpExp := Block21248.hpExp241639, ht := by decide },
  { original := ⟨21378, by norm_num⟩, p := 241651, hp := Block21248.hp241651, r := 231822, t := 85556, hrt := by decide, hc1 := Block21248.hc1241651, hpExp := Block21248.hpExp241651, ht := by decide },
  { original := ⟨21379, by norm_num⟩, p := 241663, hp := Block21248.hp241663, r := 121094, t := 210284, hrt := by decide, hc1 := Block21248.hc1241663, hpExp := Block21248.hpExp241663, ht := by decide },
  { original := ⟨21380, by norm_num⟩, p := 241679, hp := Block21248.hp241679, r := 141488, t := 58657, hrt := by decide, hc1 := Block21248.hc1241679, hpExp := Block21248.hpExp241679, ht := by decide },
  { original := ⟨21381, by norm_num⟩, p := 241679, hp := Block21248.hp241679, r := 197694, t := 45071, hrt := by decide, hc1 := Block21248.hc1241679, hpExp := Block21248.hpExp241679, ht := by decide },
  { original := ⟨21382, by norm_num⟩, p := 241679, hp := Block21248.hp241679, r := 207218, t := 137951, hrt := by decide, hc1 := Block21248.hc1241679, hpExp := Block21248.hpExp241679, ht := by decide },
  { original := ⟨21383, by norm_num⟩, p := 241711, hp := Block21248.hp241711, r := 62659, t := 52481, hrt := by decide, hc1 := Block21248.hc1241711, hpExp := Block21248.hpExp241711, ht := by decide },
  { original := ⟨21384, by norm_num⟩, p := 241727, hp := Block21248.hp241727, r := 152051, t := 156961, hrt := by decide, hc1 := Block21248.hc1241727, hpExp := Block21248.hpExp241727, ht := by decide },
  { original := ⟨21385, by norm_num⟩, p := 241739, hp := Block21248.hp241739, r := 115788, t := 212026, hrt := by decide, hc1 := Block21248.hc1241739, hpExp := Block21248.hpExp241739, ht := by decide },
  { original := ⟨21386, by norm_num⟩, p := 241771, hp := Block21248.hp241771, r := 149046, t := 116116, hrt := by decide, hc1 := Block21248.hc1241771, hpExp := Block21248.hpExp241771, ht := by decide },
  { original := ⟨21387, by norm_num⟩, p := 241781, hp := Block21248.hp241781, r := 181262, t := 107389, hrt := by decide, hc1 := Block21248.hc1241781, hpExp := Block21248.hpExp241781, ht := by decide },
  { original := ⟨21388, by norm_num⟩, p := 241783, hp := Block21248.hp241783, r := 58850, t := 180179, hrt := by decide, hc1 := Block21248.hc1241783, hpExp := Block21248.hpExp241783, ht := by decide },
  { original := ⟨21389, by norm_num⟩, p := 241793, hp := Block21248.hp241793, r := 190395, t := 86774, hrt := by decide, hc1 := Block21248.hc1241793, hpExp := Block21248.hpExp241793, ht := by decide },
  { original := ⟨21390, by norm_num⟩, p := 241807, hp := Block21248.hp241807, r := 156525, t := 139099, hrt := by decide, hc1 := Block21248.hc1241807, hpExp := Block21248.hpExp241807, ht := by decide },
  { original := ⟨21391, by norm_num⟩, p := 241817, hp := Block21248.hp241817, r := 15595, t := 94977, hrt := by decide, hc1 := Block21248.hc1241817, hpExp := Block21248.hpExp241817, ht := by decide },
  { original := ⟨21392, by norm_num⟩, p := 241823, hp := Block21248.hp241823, r := 83775, t := 187070, hrt := by decide, hc1 := Block21248.hc1241823, hpExp := Block21248.hpExp241823, ht := by decide },
  { original := ⟨21393, by norm_num⟩, p := 241823, hp := Block21248.hp241823, r := 159135, t := 17855, hrt := by decide, hc1 := Block21248.hc1241823, hpExp := Block21248.hpExp241823, ht := by decide },
  { original := ⟨21394, by norm_num⟩, p := 241823, hp := Block21248.hp241823, r := 188918, t := 36898, hrt := by decide, hc1 := Block21248.hc1241823, hpExp := Block21248.hpExp241823, ht := by decide },
  { original := ⟨21395, by norm_num⟩, p := 241873, hp := Block21248.hp241873, r := 124865, t := 123435, hrt := by decide, hc1 := Block21248.hc1241873, hpExp := Block21248.hpExp241873, ht := by decide },
  { original := ⟨21396, by norm_num⟩, p := 241877, hp := Block21248.hp241877, r := 158543, t := 45933, hrt := by decide, hc1 := Block21248.hc1241877, hpExp := Block21248.hpExp241877, ht := by decide },
  { original := ⟨21397, by norm_num⟩, p := 241903, hp := Block21248.hp241903, r := 235456, t := 203407, hrt := by decide, hc1 := Block21248.hc1241903, hpExp := Block21248.hpExp241903, ht := by decide },
  { original := ⟨21398, by norm_num⟩, p := 241907, hp := Block21248.hp241907, r := 31230, t := 76328, hrt := by decide, hc1 := Block21248.hc1241907, hpExp := Block21248.hpExp241907, ht := by decide },
  { original := ⟨21399, by norm_num⟩, p := 241919, hp := Block21248.hp241919, r := 224289, t := 95339, hrt := by decide, hc1 := Block21248.hc1241919, hpExp := Block21248.hpExp241919, ht := by decide },
  { original := ⟨21400, by norm_num⟩, p := 241921, hp := Block21248.hp241921, r := 21419, t := 214200, hrt := by decide, hc1 := Block21248.hc1241921, hpExp := Block21248.hpExp241921, ht := by decide },
  { original := ⟨21401, by norm_num⟩, p := 241931, hp := Block21248.hp241931, r := 122034, t := 164153, hrt := by decide, hc1 := Block21248.hc1241931, hpExp := Block21248.hpExp241931, ht := by decide },
  { original := ⟨21402, by norm_num⟩, p := 241931, hp := Block21248.hp241931, r := 122318, t := 14092, hrt := by decide, hc1 := Block21248.hc1241931, hpExp := Block21248.hpExp241931, ht := by decide },
  { original := ⟨21403, by norm_num⟩, p := 241931, hp := Block21248.hp241931, r := 200694, t := 63686, hrt := by decide, hc1 := Block21248.hc1241931, hpExp := Block21248.hpExp241931, ht := by decide },
  { original := ⟨21404, by norm_num⟩, p := 241939, hp := Block21248.hp241939, r := 17225, t := 203190, hrt := by decide, hc1 := Block21248.hc1241939, hpExp := Block21248.hpExp241939, ht := by decide },
  { original := ⟨21405, by norm_num⟩, p := 241939, hp := Block21248.hp241939, r := 138781, t := 103781, hrt := by decide, hc1 := Block21248.hc1241939, hpExp := Block21248.hpExp241939, ht := by decide },
  { original := ⟨21406, by norm_num⟩, p := 241939, hp := Block21248.hp241939, r := 190683, t := 176907, hrt := by decide, hc1 := Block21248.hc1241939, hpExp := Block21248.hpExp241939, ht := by decide },
  { original := ⟨21407, by norm_num⟩, p := 241951, hp := Block21248.hp241951, r := 110943, t := 2742, hrt := by decide, hc1 := Block21248.hc1241951, hpExp := Block21248.hpExp241951, ht := by decide },
  { original := ⟨21408, by norm_num⟩, p := 241963, hp := Block21248.hp241963, r := 106826, t := 137337, hrt := by decide, hc1 := Block21248.hc1241963, hpExp := Block21248.hpExp241963, ht := by decide },
  { original := ⟨21409, by norm_num⟩, p := 241963, hp := Block21248.hp241963, r := 140227, t := 43114, hrt := by decide, hc1 := Block21248.hc1241963, hpExp := Block21248.hpExp241963, ht := by decide },
  { original := ⟨21410, by norm_num⟩, p := 241963, hp := Block21248.hp241963, r := 196916, t := 61512, hrt := by decide, hc1 := Block21248.hc1241963, hpExp := Block21248.hpExp241963, ht := by decide },
  { original := ⟨21411, by norm_num⟩, p := 241979, hp := Block21248.hp241979, r := 28633, t := 186663, hrt := by decide, hc1 := Block21248.hc1241979, hpExp := Block21248.hpExp241979, ht := by decide },
  { original := ⟨21412, by norm_num⟩, p := 241979, hp := Block21248.hp241979, r := 60064, t := 107807, hrt := by decide, hc1 := Block21248.hc1241979, hpExp := Block21248.hpExp241979, ht := by decide },
  { original := ⟨21413, by norm_num⟩, p := 241979, hp := Block21248.hp241979, r := 69231, t := 189488, hrt := by decide, hc1 := Block21248.hc1241979, hpExp := Block21248.hpExp241979, ht := by decide },
  { original := ⟨21414, by norm_num⟩, p := 242057, hp := Block21248.hp242057, r := 170598, t := 71937, hrt := by decide, hc1 := Block21248.hc1242057, hpExp := Block21248.hpExp242057, ht := by decide },
  { original := ⟨21415, by norm_num⟩, p := 242059, hp := Block21248.hp242059, r := 240798, t := 177804, hrt := by decide, hc1 := Block21248.hc1242059, hpExp := Block21248.hpExp242059, ht := by decide },
  { original := ⟨21416, by norm_num⟩, p := 242083, hp := Block21248.hp242083, r := 24071, t := 176744, hrt := by decide, hc1 := Block21248.hc1242083, hpExp := Block21248.hpExp242083, ht := by decide },
  { original := ⟨21417, by norm_num⟩, p := 242083, hp := Block21248.hp242083, r := 30630, t := 79075, hrt := by decide, hc1 := Block21248.hc1242083, hpExp := Block21248.hpExp242083, ht := by decide },
  { original := ⟨21418, by norm_num⟩, p := 242083, hp := Block21248.hp242083, r := 240743, t := 228347, hrt := by decide, hc1 := Block21248.hc1242083, hpExp := Block21248.hpExp242083, ht := by decide },
  { original := ⟨21419, by norm_num⟩, p := 242093, hp := Block21248.hp242093, r := 235420, t := 187633, hrt := by decide, hc1 := Block21248.hc1242093, hpExp := Block21248.hpExp242093, ht := by decide },
  { original := ⟨21420, by norm_num⟩, p := 242101, hp := Block21248.hp242101, r := 15080, t := 189369, hrt := by decide, hc1 := Block21248.hc1242101, hpExp := Block21248.hpExp242101, ht := by decide },
  { original := ⟨21421, by norm_num⟩, p := 242129, hp := Block21248.hp242129, r := 115358, t := 41308, hrt := by decide, hc1 := Block21248.hc1242129, hpExp := Block21248.hpExp242129, ht := by decide },
  { original := ⟨21422, by norm_num⟩, p := 242147, hp := Block21248.hp242147, r := 187687, t := 113827, hrt := by decide, hc1 := Block21248.hc1242147, hpExp := Block21248.hpExp242147, ht := by decide },
  { original := ⟨21423, by norm_num⟩, p := 242161, hp := Block21248.hp242161, r := 5293, t := 110967, hrt := by decide, hc1 := Block21248.hc1242161, hpExp := Block21248.hpExp242161, ht := by decide },
  { original := ⟨21424, by norm_num⟩, p := 242161, hp := Block21248.hp242161, r := 50361, t := 199263, hrt := by decide, hc1 := Block21248.hc1242161, hpExp := Block21248.hpExp242161, ht := by decide },
  { original := ⟨21425, by norm_num⟩, p := 242161, hp := Block21248.hp242161, r := 167765, t := 174092, hrt := by decide, hc1 := Block21248.hc1242161, hpExp := Block21248.hpExp242161, ht := by decide },
  { original := ⟨21426, by norm_num⟩, p := 242171, hp := Block21248.hp242171, r := 29778, t := 87125, hrt := by decide, hc1 := Block21248.hc1242171, hpExp := Block21248.hpExp242171, ht := by decide },
  { original := ⟨21427, by norm_num⟩, p := 242171, hp := Block21248.hp242171, r := 130109, t := 123478, hrt := by decide, hc1 := Block21248.hc1242171, hpExp := Block21248.hpExp242171, ht := by decide },
  { original := ⟨21428, by norm_num⟩, p := 242171, hp := Block21248.hp242171, r := 201441, t := 31568, hrt := by decide, hc1 := Block21248.hc1242171, hpExp := Block21248.hpExp242171, ht := by decide },
  { original := ⟨21429, by norm_num⟩, p := 242173, hp := Block21248.hp242173, r := 101907, t := 84513, hrt := by decide, hc1 := Block21248.hc1242173, hpExp := Block21248.hpExp242173, ht := by decide },
  { original := ⟨21430, by norm_num⟩, p := 242197, hp := Block21248.hp242197, r := 207553, t := 45514, hrt := by decide, hc1 := Block21248.hc1242197, hpExp := Block21248.hpExp242197, ht := by decide },
  { original := ⟨21431, by norm_num⟩, p := 242201, hp := Block21248.hp242201, r := 31121, t := 162585, hrt := by decide, hc1 := Block21248.hc1242201, hpExp := Block21248.hpExp242201, ht := by decide },
  { original := ⟨21432, by norm_num⟩, p := 242201, hp := Block21248.hp242201, r := 82264, t := 20257, hrt := by decide, hc1 := Block21248.hc1242201, hpExp := Block21248.hpExp242201, ht := by decide },
  { original := ⟨21433, by norm_num⟩, p := 242201, hp := Block21248.hp242201, r := 203741, t := 59359, hrt := by decide, hc1 := Block21248.hc1242201, hpExp := Block21248.hpExp242201, ht := by decide },
  { original := ⟨21434, by norm_num⟩, p := 242227, hp := Block21248.hp242227, r := 232712, t := 160116, hrt := by decide, hc1 := Block21248.hc1242227, hpExp := Block21248.hpExp242227, ht := by decide },
  { original := ⟨21435, by norm_num⟩, p := 242257, hp := Block21248.hp242257, r := 100763, t := 80816, hrt := by decide, hc1 := Block21248.hc1242257, hpExp := Block21248.hpExp242257, ht := by decide },
  { original := ⟨21436, by norm_num⟩, p := 242261, hp := Block21248.hp242261, r := 134055, t := 111846, hrt := by decide, hc1 := Block21248.hc1242261, hpExp := Block21248.hpExp242261, ht := by decide },
  { original := ⟨21437, by norm_num⟩, p := 242273, hp := Block21248.hp242273, r := 15475, t := 236792, hrt := by decide, hc1 := Block21248.hc1242273, hpExp := Block21248.hpExp242273, ht := by decide },
  { original := ⟨21438, by norm_num⟩, p := 242279, hp := Block21248.hp242279, r := 15364, t := 30640, hrt := by decide, hc1 := Block21248.hc1242279, hpExp := Block21248.hpExp242279, ht := by decide },
  { original := ⟨21439, by norm_num⟩, p := 242309, hp := Block21248.hp242309, r := 148297, t := 99122, hrt := by decide, hc1 := Block21248.hc1242309, hpExp := Block21248.hpExp242309, ht := by decide },
  { original := ⟨21440, by norm_num⟩, p := 242329, hp := Block21248.hp242329, r := 224457, t := 219350, hrt := by decide, hc1 := Block21248.hc1242329, hpExp := Block21248.hpExp242329, ht := by decide },
  { original := ⟨21441, by norm_num⟩, p := 242357, hp := Block21248.hp242357, r := 110691, t := 6044, hrt := by decide, hc1 := Block21248.hc1242357, hpExp := Block21248.hpExp242357, ht := by decide },
  { original := ⟨21442, by norm_num⟩, p := 242377, hp := Block21248.hp242377, r := 72627, t := 132646, hrt := by decide, hc1 := Block21248.hc1242377, hpExp := Block21248.hpExp242377, ht := by decide },
  { original := ⟨21443, by norm_num⟩, p := 242393, hp := Block21248.hp242393, r := 136238, t := 212165, hrt := by decide, hc1 := Block21248.hc1242393, hpExp := Block21248.hpExp242393, ht := by decide },
  { original := ⟨21444, by norm_num⟩, p := 242399, hp := Block21248.hp242399, r := 29534, t := 225898, hrt := by decide, hc1 := Block21248.hc1242399, hpExp := Block21248.hpExp242399, ht := by decide },
  { original := ⟨21445, by norm_num⟩, p := 242413, hp := Block21248.hp242413, r := 235048, t := 146573, hrt := by decide, hc1 := Block21248.hc1242413, hpExp := Block21248.hpExp242413, ht := by decide },
  { original := ⟨21446, by norm_num⟩, p := 242419, hp := Block21248.hp242419, r := 162038, t := 31550, hrt := by decide, hc1 := Block21248.hc1242419, hpExp := Block21248.hpExp242419, ht := by decide },
  { original := ⟨21447, by norm_num⟩, p := 242441, hp := Block21248.hp242441, r := 238625, t := 188748, hrt := by decide, hc1 := Block21248.hc1242441, hpExp := Block21248.hpExp242441, ht := by decide },
  { original := ⟨21448, by norm_num⟩, p := 242447, hp := Block21248.hp242447, r := 146856, t := 73039, hrt := by decide, hc1 := Block21248.hc1242447, hpExp := Block21248.hpExp242447, ht := by decide },
  { original := ⟨21449, by norm_num⟩, p := 242467, hp := Block21248.hp242467, r := 210112, t := 85284, hrt := by decide, hc1 := Block21248.hc1242467, hpExp := Block21248.hpExp242467, ht := by decide },
  { original := ⟨21450, by norm_num⟩, p := 242467, hp := Block21248.hp242467, r := 232510, t := 133870, hrt := by decide, hc1 := Block21248.hc1242467, hpExp := Block21248.hpExp242467, ht := by decide },
  { original := ⟨21451, by norm_num⟩, p := 242467, hp := Block21248.hp242467, r := 234203, t := 23313, hrt := by decide, hc1 := Block21248.hc1242467, hpExp := Block21248.hpExp242467, ht := by decide },
  { original := ⟨21452, by norm_num⟩, p := 242491, hp := Block21248.hp242491, r := 25792, t := 160216, hrt := by decide, hc1 := Block21248.hc1242491, hpExp := Block21248.hpExp242491, ht := by decide },
  { original := ⟨21453, by norm_num⟩, p := 242491, hp := Block21248.hp242491, r := 77194, t := 108958, hrt := by decide, hc1 := Block21248.hc1242491, hpExp := Block21248.hpExp242491, ht := by decide },
  { original := ⟨21454, by norm_num⟩, p := 242491, hp := Block21248.hp242491, r := 186506, t := 215808, hrt := by decide, hc1 := Block21248.hc1242491, hpExp := Block21248.hpExp242491, ht := by decide },
  { original := ⟨21455, by norm_num⟩, p := 242509, hp := Block21248.hp242509, r := 51397, t := 10439, hrt := by decide, hc1 := Block21248.hc1242509, hpExp := Block21248.hpExp242509, ht := by decide },
  { original := ⟨21456, by norm_num⟩, p := 242519, hp := Block21248.hp242519, r := 122187, t := 228047, hrt := by decide, hc1 := Block21248.hc1242519, hpExp := Block21248.hpExp242519, ht := by decide },
  { original := ⟨21457, by norm_num⟩, p := 242551, hp := Block21248.hp242551, r := 19720, t := 40115, hrt := by decide, hc1 := Block21248.hc1242551, hpExp := Block21248.hpExp242551, ht := by decide },
  { original := ⟨21458, by norm_num⟩, p := 242551, hp := Block21248.hp242551, r := 24234, t := 183907, hrt := by decide, hc1 := Block21248.hc1242551, hpExp := Block21248.hpExp242551, ht := by decide },
  { original := ⟨21459, by norm_num⟩, p := 242551, hp := Block21248.hp242551, r := 206178, t := 18529, hrt := by decide, hc1 := Block21248.hc1242551, hpExp := Block21248.hpExp242551, ht := by decide },
  { original := ⟨21460, by norm_num⟩, p := 242591, hp := Block21248.hp242591, r := 109585, t := 45378, hrt := by decide, hc1 := Block21248.hc1242591, hpExp := Block21248.hpExp242591, ht := by decide },
  { original := ⟨21461, by norm_num⟩, p := 242603, hp := Block21248.hp242603, r := 166929, t := 160962, hrt := by decide, hc1 := Block21248.hc1242603, hpExp := Block21248.hpExp242603, ht := by decide },
  { original := ⟨21462, by norm_num⟩, p := 242621, hp := Block21248.hp242621, r := 221448, t := 134910, hrt := by decide, hc1 := Block21248.hc1242621, hpExp := Block21248.hpExp242621, ht := by decide },
  { original := ⟨21463, by norm_num⟩, p := 242629, hp := Block21248.hp242629, r := 189011, t := 220712, hrt := by decide, hc1 := Block21248.hc1242629, hpExp := Block21248.hpExp242629, ht := by decide },
  { original := ⟨21464, by norm_num⟩, p := 242639, hp := Block21248.hp242639, r := 152494, t := 204781, hrt := by decide, hc1 := Block21248.hc1242639, hpExp := Block21248.hpExp242639, ht := by decide },
  { original := ⟨21465, by norm_num⟩, p := 242647, hp := Block21248.hp242647, r := 130751, t := 109202, hrt := by decide, hc1 := Block21248.hc1242647, hpExp := Block21248.hpExp242647, ht := by decide },
  { original := ⟨21466, by norm_num⟩, p := 242647, hp := Block21248.hp242647, r := 202876, t := 56824, hrt := by decide, hc1 := Block21248.hc1242647, hpExp := Block21248.hpExp242647, ht := by decide },
  { original := ⟨21467, by norm_num⟩, p := 242647, hp := Block21248.hp242647, r := 234204, t := 76621, hrt := by decide, hc1 := Block21248.hc1242647, hpExp := Block21248.hpExp242647, ht := by decide },
  { original := ⟨21468, by norm_num⟩, p := 242677, hp := Block21248.hp242677, r := 112621, t := 126366, hrt := by decide, hc1 := Block21248.hc1242677, hpExp := Block21248.hpExp242677, ht := by decide },
  { original := ⟨21469, by norm_num⟩, p := 242713, hp := Block21248.hp242713, r := 98535, t := 173781, hrt := by decide, hc1 := Block21248.hc1242713, hpExp := Block21248.hpExp242713, ht := by decide },
  { original := ⟨21470, by norm_num⟩, p := 242729, hp := Block21248.hp242729, r := 58429, t := 169700, hrt := by decide, hc1 := Block21248.hc1242729, hpExp := Block21248.hpExp242729, ht := by decide },
  { original := ⟨21471, by norm_num⟩, p := 242729, hp := Block21248.hp242729, r := 88920, t := 100705, hrt := by decide, hc1 := Block21248.hc1242729, hpExp := Block21248.hpExp242729, ht := by decide },
  { original := ⟨21472, by norm_num⟩, p := 242729, hp := Block21248.hp242729, r := 150039, t := 215053, hrt := by decide, hc1 := Block21248.hc1242729, hpExp := Block21248.hpExp242729, ht := by decide },
  { original := ⟨21473, by norm_num⟩, p := 242731, hp := Block21248.hp242731, r := 137715, t := 177802, hrt := by decide, hc1 := Block21248.hc1242731, hpExp := Block21248.hpExp242731, ht := by decide },
  { original := ⟨21474, by norm_num⟩, p := 242773, hp := Block21248.hp242773, r := 82410, t := 16893, hrt := by decide, hc1 := Block21248.hc1242773, hpExp := Block21248.hpExp242773, ht := by decide },
  { original := ⟨21475, by norm_num⟩, p := 242773, hp := Block21248.hp242773, r := 164825, t := 150460, hrt := by decide, hc1 := Block21248.hc1242773, hpExp := Block21248.hpExp242773, ht := by decide },
  { original := ⟨21476, by norm_num⟩, p := 242773, hp := Block21248.hp242773, r := 189239, t := 75420, hrt := by decide, hc1 := Block21248.hc1242773, hpExp := Block21248.hpExp242773, ht := by decide },
  { original := ⟨21477, by norm_num⟩, p := 242779, hp := Block21248.hp242779, r := 104496, t := 95585, hrt := by decide, hc1 := Block21248.hc1242779, hpExp := Block21248.hpExp242779, ht := by decide },
  { original := ⟨21478, by norm_num⟩, p := 242819, hp := Block21248.hp242819, r := 196641, t := 102516, hrt := by decide, hc1 := Block21248.hc1242819, hpExp := Block21248.hpExp242819, ht := by decide },
  { original := ⟨21479, by norm_num⟩, p := 242863, hp := Block21248.hp242863, r := 134669, t := 10435, hrt := by decide, hc1 := Block21248.hc1242863, hpExp := Block21248.hpExp242863, ht := by decide },
  { original := ⟨21480, by norm_num⟩, p := 242867, hp := Block21248.hp242867, r := 11833, t := 10710, hrt := by decide, hc1 := Block21248.hc1242867, hpExp := Block21248.hpExp242867, ht := by decide },
  { original := ⟨21481, by norm_num⟩, p := 242873, hp := Block21248.hp242873, r := 128124, t := 998, hrt := by decide, hc1 := Block21248.hc1242873, hpExp := Block21248.hpExp242873, ht := by decide },
  { original := ⟨21482, by norm_num⟩, p := 242887, hp := Block21248.hp242887, r := 99491, t := 75883, hrt := by decide, hc1 := Block21248.hc1242887, hpExp := Block21248.hpExp242887, ht := by decide },
  { original := ⟨21483, by norm_num⟩, p := 242911, hp := Block21248.hp242911, r := 1866, t := 2904, hrt := by decide, hc1 := Block21248.hc1242911, hpExp := Block21248.hpExp242911, ht := by decide },
  { original := ⟨21484, by norm_num⟩, p := 242911, hp := Block21248.hp242911, r := 53555, t := 219541, hrt := by decide, hc1 := Block21248.hc1242911, hpExp := Block21248.hpExp242911, ht := by decide },
  { original := ⟨21485, by norm_num⟩, p := 242911, hp := Block21248.hp242911, r := 178109, t := 20466, hrt := by decide, hc1 := Block21248.hc1242911, hpExp := Block21248.hpExp242911, ht := by decide },
  { original := ⟨21486, by norm_num⟩, p := 242923, hp := Block21248.hp242923, r := 35763, t := 12436, hrt := by decide, hc1 := Block21248.hc1242923, hpExp := Block21248.hpExp242923, ht := by decide },
  { original := ⟨21487, by norm_num⟩, p := 242923, hp := Block21248.hp242923, r := 74183, t := 194982, hrt := by decide, hc1 := Block21248.hc1242923, hpExp := Block21248.hpExp242923, ht := by decide },
  { original := ⟨21488, by norm_num⟩, p := 242923, hp := Block21248.hp242923, r := 166084, t := 35505, hrt := by decide, hc1 := Block21248.hc1242923, hpExp := Block21248.hpExp242923, ht := by decide },
  { original := ⟨21489, by norm_num⟩, p := 242927, hp := Block21248.hp242927, r := 161206, t := 217995, hrt := by decide, hc1 := Block21248.hc1242927, hpExp := Block21248.hpExp242927, ht := by decide },
  { original := ⟨21490, by norm_num⟩, p := 242989, hp := Block21248.hp242989, r := 41612, t := 169473, hrt := by decide, hc1 := Block21248.hc1242989, hpExp := Block21248.hpExp242989, ht := by decide },
  { original := ⟨21491, by norm_num⟩, p := 242999, hp := Block21248.hp242999, r := 163898, t := 204864, hrt := by decide, hc1 := Block21248.hc1242999, hpExp := Block21248.hpExp242999, ht := by decide },
  { original := ⟨21492, by norm_num⟩, p := 243011, hp := Block21248.hp243011, r := 116510, t := 93268, hrt := by decide, hc1 := Block21248.hc1243011, hpExp := Block21248.hpExp243011, ht := by decide },
  { original := ⟨21493, by norm_num⟩, p := 243011, hp := Block21248.hp243011, r := 122427, t := 8768, hrt := by decide, hc1 := Block21248.hc1243011, hpExp := Block21248.hpExp243011, ht := by decide },
  { original := ⟨21494, by norm_num⟩, p := 243011, hp := Block21248.hp243011, r := 130508, t := 140975, hrt := by decide, hc1 := Block21248.hc1243011, hpExp := Block21248.hpExp243011, ht := by decide },
  { original := ⟨21495, by norm_num⟩, p := 243073, hp := Block21248.hp243073, r := 144998, t := 31175, hrt := by decide, hc1 := Block21248.hc1243073, hpExp := Block21248.hpExp243073, ht := by decide },
  { original := ⟨21496, by norm_num⟩, p := 243073, hp := Block21248.hp243073, r := 204349, t := 45272, hrt := by decide, hc1 := Block21248.hc1243073, hpExp := Block21248.hpExp243073, ht := by decide },
  { original := ⟨21497, by norm_num⟩, p := 243073, hp := Block21248.hp243073, r := 224229, t := 166626, hrt := by decide, hc1 := Block21248.hc1243073, hpExp := Block21248.hpExp243073, ht := by decide },
  { original := ⟨21498, by norm_num⟩, p := 243091, hp := Block21248.hp243091, r := 39916, t := 164388, hrt := by decide, hc1 := Block21248.hc1243091, hpExp := Block21248.hpExp243091, ht := by decide },
  { original := ⟨21499, by norm_num⟩, p := 243101, hp := Block21248.hp243101, r := 207749, t := 134204, hrt := by decide, hc1 := Block21248.hc1243101, hpExp := Block21248.hpExp243101, ht := by decide },
  { original := ⟨21500, by norm_num⟩, p := 243109, hp := Block21248.hp243109, r := 29110, t := 99411, hrt := by decide, hc1 := Block21248.hc1243109, hpExp := Block21248.hpExp243109, ht := by decide },
  { original := ⟨21501, by norm_num⟩, p := 243109, hp := Block21248.hp243109, r := 161513, t := 19544, hrt := by decide, hc1 := Block21248.hc1243109, hpExp := Block21248.hpExp243109, ht := by decide },
  { original := ⟨21502, by norm_num⟩, p := 243109, hp := Block21248.hp243109, r := 198198, t := 124154, hrt := by decide, hc1 := Block21248.hc1243109, hpExp := Block21248.hpExp243109, ht := by decide },
  { original := ⟨21503, by norm_num⟩, p := 243119, hp := Block21248.hp243119, r := 26673, t := 205442, hrt := by decide, hc1 := Block21248.hc1243119, hpExp := Block21248.hpExp243119, ht := by decide },
  { original := ⟨21504, by norm_num⟩, p := 243119, hp := Block21248.hp243119, r := 98638, t := 28475, hrt := by decide, hc1 := Block21248.hc1243119, hpExp := Block21248.hpExp243119, ht := by decide },
  { original := ⟨21505, by norm_num⟩, p := 243119, hp := Block21248.hp243119, r := 128135, t := 9202, hrt := by decide, hc1 := Block21248.hc1243119, hpExp := Block21248.hpExp243119, ht := by decide },
  { original := ⟨21506, by norm_num⟩, p := 243121, hp := Block21248.hp243121, r := 40013, t := 97599, hrt := by decide, hc1 := Block21248.hc1243121, hpExp := Block21248.hpExp243121, ht := by decide },
  { original := ⟨21507, by norm_num⟩, p := 243121, hp := Block21248.hp243121, r := 161729, t := 100000, hrt := by decide, hc1 := Block21248.hc1243121, hpExp := Block21248.hpExp243121, ht := by decide },
  { original := ⟨21508, by norm_num⟩, p := 243121, hp := Block21248.hp243121, r := 173592, t := 45522, hrt := by decide, hc1 := Block21248.hc1243121, hpExp := Block21248.hpExp243121, ht := by decide },
  { original := ⟨21509, by norm_num⟩, p := 243137, hp := Block21248.hp243137, r := 25330, t := 96608, hrt := by decide, hc1 := Block21248.hc1243137, hpExp := Block21248.hpExp243137, ht := by decide },
  { original := ⟨21510, by norm_num⟩, p := 243149, hp := Block21248.hp243149, r := 43970, t := 19005, hrt := by decide, hc1 := Block21248.hc1243149, hpExp := Block21248.hpExp243149, ht := by decide },
  { original := ⟨21511, by norm_num⟩, p := 243149, hp := Block21248.hp243149, r := 115860, t := 182285, hrt := by decide, hc1 := Block21248.hc1243149, hpExp := Block21248.hpExp243149, ht := by decide },
  { original := ⟨21512, by norm_num⟩, p := 243149, hp := Block21248.hp243149, r := 117917, t := 41859, hrt := by decide, hc1 := Block21248.hc1243149, hpExp := Block21248.hpExp243149, ht := by decide },
  { original := ⟨21513, by norm_num⟩, p := 243161, hp := Block21248.hp243161, r := 68691, t := 236825, hrt := by decide, hc1 := Block21248.hc1243161, hpExp := Block21248.hpExp243161, ht := by decide },
  { original := ⟨21514, by norm_num⟩, p := 243161, hp := Block21248.hp243161, r := 121233, t := 187758, hrt := by decide, hc1 := Block21248.hc1243161, hpExp := Block21248.hpExp243161, ht := by decide },
  { original := ⟨21515, by norm_num⟩, p := 243161, hp := Block21248.hp243161, r := 125297, t := 61739, hrt := by decide, hc1 := Block21248.hc1243161, hpExp := Block21248.hpExp243161, ht := by decide },
  { original := ⟨21516, by norm_num⟩, p := 243167, hp := Block21248.hp243167, r := 234894, t := 111266, hrt := by decide, hc1 := Block21248.hc1243167, hpExp := Block21248.hpExp243167, ht := by decide },
  { original := ⟨21517, by norm_num⟩, p := 243203, hp := Block21248.hp243203, r := 176839, t := 59571, hrt := by decide, hc1 := Block21248.hc1243203, hpExp := Block21248.hpExp243203, ht := by decide },
  { original := ⟨21518, by norm_num⟩, p := 243227, hp := Block21248.hp243227, r := 7266, t := 188462, hrt := by decide, hc1 := Block21248.hc1243227, hpExp := Block21248.hpExp243227, ht := by decide },
  { original := ⟨21519, by norm_num⟩, p := 243233, hp := Block21248.hp243233, r := 6611, t := 142261, hrt := by decide, hc1 := Block21248.hc1243233, hpExp := Block21248.hpExp243233, ht := by decide },
  { original := ⟨21520, by norm_num⟩, p := 243259, hp := Block21248.hp243259, r := 215211, t := 119328, hrt := by decide, hc1 := Block21248.hc1243259, hpExp := Block21248.hpExp243259, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime21248 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert21248 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert21248_original : CertSeq 21248 cert21248 := by intro i; fin_cases i <;> rfl

theorem cert21248_rawRoot (i : Fin 256) : rawEval (cert21248 i).p (cert21248 i).r = 0 := by
  exact cert_rawRoot (cert21248 i)

@[simp] theorem prime21248_absNorm (i : Fin 256) :
    (prime21248 i).asIdeal.absNorm = (cert21248 i).p := by
  simp [prime21248]

@[simp] theorem prime21248_inertiaDeg (i : Fin 256) :
    (prime21248 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime21248]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert21248_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert21248_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime21248_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime21248_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
