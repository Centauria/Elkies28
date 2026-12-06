import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block53504
theorem hp661513 : Nat.Prime 661513 := by norm_num
theorem hc1661513 : (K28Cubic.c1 : ZMod 661513) ≠ 0 := by decide
theorem hpExp661513 : ¬ 661513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661517 : Nat.Prime 661517 := by norm_num
theorem hc1661517 : (K28Cubic.c1 : ZMod 661517) ≠ 0 := by decide
theorem hpExp661517 : ¬ 661517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661541 : Nat.Prime 661541 := by norm_num
theorem hc1661541 : (K28Cubic.c1 : ZMod 661541) ≠ 0 := by decide
theorem hpExp661541 : ¬ 661541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661547 : Nat.Prime 661547 := by norm_num
theorem hc1661547 : (K28Cubic.c1 : ZMod 661547) ≠ 0 := by decide
theorem hpExp661547 : ¬ 661547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661603 : Nat.Prime 661603 := by norm_num
theorem hc1661603 : (K28Cubic.c1 : ZMod 661603) ≠ 0 := by decide
theorem hpExp661603 : ¬ 661603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661613 : Nat.Prime 661613 := by norm_num
theorem hc1661613 : (K28Cubic.c1 : ZMod 661613) ≠ 0 := by decide
theorem hpExp661613 : ¬ 661613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661621 : Nat.Prime 661621 := by norm_num
theorem hc1661621 : (K28Cubic.c1 : ZMod 661621) ≠ 0 := by decide
theorem hpExp661621 : ¬ 661621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661663 : Nat.Prime 661663 := by norm_num
theorem hc1661663 : (K28Cubic.c1 : ZMod 661663) ≠ 0 := by decide
theorem hpExp661663 : ¬ 661663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661673 : Nat.Prime 661673 := by norm_num
theorem hc1661673 : (K28Cubic.c1 : ZMod 661673) ≠ 0 := by decide
theorem hpExp661673 : ¬ 661673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661679 : Nat.Prime 661679 := by norm_num
theorem hc1661679 : (K28Cubic.c1 : ZMod 661679) ≠ 0 := by decide
theorem hpExp661679 : ¬ 661679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661697 : Nat.Prime 661697 := by norm_num
theorem hc1661697 : (K28Cubic.c1 : ZMod 661697) ≠ 0 := by decide
theorem hpExp661697 : ¬ 661697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661721 : Nat.Prime 661721 := by norm_num
theorem hc1661721 : (K28Cubic.c1 : ZMod 661721) ≠ 0 := by decide
theorem hpExp661721 : ¬ 661721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661741 : Nat.Prime 661741 := by norm_num
theorem hc1661741 : (K28Cubic.c1 : ZMod 661741) ≠ 0 := by decide
theorem hpExp661741 : ¬ 661741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661769 : Nat.Prime 661769 := by norm_num
theorem hc1661769 : (K28Cubic.c1 : ZMod 661769) ≠ 0 := by decide
theorem hpExp661769 : ¬ 661769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661777 : Nat.Prime 661777 := by norm_num
theorem hc1661777 : (K28Cubic.c1 : ZMod 661777) ≠ 0 := by decide
theorem hpExp661777 : ¬ 661777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661823 : Nat.Prime 661823 := by norm_num
theorem hc1661823 : (K28Cubic.c1 : ZMod 661823) ≠ 0 := by decide
theorem hpExp661823 : ¬ 661823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661849 : Nat.Prime 661849 := by norm_num
theorem hc1661849 : (K28Cubic.c1 : ZMod 661849) ≠ 0 := by decide
theorem hpExp661849 : ¬ 661849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661873 : Nat.Prime 661873 := by norm_num
theorem hc1661873 : (K28Cubic.c1 : ZMod 661873) ≠ 0 := by decide
theorem hpExp661873 : ¬ 661873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661877 : Nat.Prime 661877 := by norm_num
theorem hc1661877 : (K28Cubic.c1 : ZMod 661877) ≠ 0 := by decide
theorem hpExp661877 : ¬ 661877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661883 : Nat.Prime 661883 := by norm_num
theorem hc1661883 : (K28Cubic.c1 : ZMod 661883) ≠ 0 := by decide
theorem hpExp661883 : ¬ 661883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661889 : Nat.Prime 661889 := by norm_num
theorem hc1661889 : (K28Cubic.c1 : ZMod 661889) ≠ 0 := by decide
theorem hpExp661889 : ¬ 661889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661897 : Nat.Prime 661897 := by norm_num
theorem hc1661897 : (K28Cubic.c1 : ZMod 661897) ≠ 0 := by decide
theorem hpExp661897 : ¬ 661897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661909 : Nat.Prime 661909 := by norm_num
theorem hc1661909 : (K28Cubic.c1 : ZMod 661909) ≠ 0 := by decide
theorem hpExp661909 : ¬ 661909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661931 : Nat.Prime 661931 := by norm_num
theorem hc1661931 : (K28Cubic.c1 : ZMod 661931) ≠ 0 := by decide
theorem hpExp661931 : ¬ 661931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661939 : Nat.Prime 661939 := by norm_num
theorem hc1661939 : (K28Cubic.c1 : ZMod 661939) ≠ 0 := by decide
theorem hpExp661939 : ¬ 661939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661951 : Nat.Prime 661951 := by norm_num
theorem hc1661951 : (K28Cubic.c1 : ZMod 661951) ≠ 0 := by decide
theorem hpExp661951 : ¬ 661951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661987 : Nat.Prime 661987 := by norm_num
theorem hc1661987 : (K28Cubic.c1 : ZMod 661987) ≠ 0 := by decide
theorem hpExp661987 : ¬ 661987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp661993 : Nat.Prime 661993 := by norm_num
theorem hc1661993 : (K28Cubic.c1 : ZMod 661993) ≠ 0 := by decide
theorem hpExp661993 : ¬ 661993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 661993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662021 : Nat.Prime 662021 := by norm_num
theorem hc1662021 : (K28Cubic.c1 : ZMod 662021) ≠ 0 := by decide
theorem hpExp662021 : ¬ 662021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662029 : Nat.Prime 662029 := by norm_num
theorem hc1662029 : (K28Cubic.c1 : ZMod 662029) ≠ 0 := by decide
theorem hpExp662029 : ¬ 662029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662059 : Nat.Prime 662059 := by norm_num
theorem hc1662059 : (K28Cubic.c1 : ZMod 662059) ≠ 0 := by decide
theorem hpExp662059 : ¬ 662059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662063 : Nat.Prime 662063 := by norm_num
theorem hc1662063 : (K28Cubic.c1 : ZMod 662063) ≠ 0 := by decide
theorem hpExp662063 : ¬ 662063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662083 : Nat.Prime 662083 := by norm_num
theorem hc1662083 : (K28Cubic.c1 : ZMod 662083) ≠ 0 := by decide
theorem hpExp662083 : ¬ 662083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662107 : Nat.Prime 662107 := by norm_num
theorem hc1662107 : (K28Cubic.c1 : ZMod 662107) ≠ 0 := by decide
theorem hpExp662107 : ¬ 662107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662111 : Nat.Prime 662111 := by norm_num
theorem hc1662111 : (K28Cubic.c1 : ZMod 662111) ≠ 0 := by decide
theorem hpExp662111 : ¬ 662111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662141 : Nat.Prime 662141 := by norm_num
theorem hc1662141 : (K28Cubic.c1 : ZMod 662141) ≠ 0 := by decide
theorem hpExp662141 : ¬ 662141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662149 : Nat.Prime 662149 := by norm_num
theorem hc1662149 : (K28Cubic.c1 : ZMod 662149) ≠ 0 := by decide
theorem hpExp662149 : ¬ 662149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662203 : Nat.Prime 662203 := by norm_num
theorem hc1662203 : (K28Cubic.c1 : ZMod 662203) ≠ 0 := by decide
theorem hpExp662203 : ¬ 662203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662231 : Nat.Prime 662231 := by norm_num
theorem hc1662231 : (K28Cubic.c1 : ZMod 662231) ≠ 0 := by decide
theorem hpExp662231 : ¬ 662231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662251 : Nat.Prime 662251 := by norm_num
theorem hc1662251 : (K28Cubic.c1 : ZMod 662251) ≠ 0 := by decide
theorem hpExp662251 : ¬ 662251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662261 : Nat.Prime 662261 := by norm_num
theorem hc1662261 : (K28Cubic.c1 : ZMod 662261) ≠ 0 := by decide
theorem hpExp662261 : ¬ 662261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662287 : Nat.Prime 662287 := by norm_num
theorem hc1662287 : (K28Cubic.c1 : ZMod 662287) ≠ 0 := by decide
theorem hpExp662287 : ¬ 662287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662309 : Nat.Prime 662309 := by norm_num
theorem hc1662309 : (K28Cubic.c1 : ZMod 662309) ≠ 0 := by decide
theorem hpExp662309 : ¬ 662309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662327 : Nat.Prime 662327 := by norm_num
theorem hc1662327 : (K28Cubic.c1 : ZMod 662327) ≠ 0 := by decide
theorem hpExp662327 : ¬ 662327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662339 : Nat.Prime 662339 := by norm_num
theorem hc1662339 : (K28Cubic.c1 : ZMod 662339) ≠ 0 := by decide
theorem hpExp662339 : ¬ 662339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662351 : Nat.Prime 662351 := by norm_num
theorem hc1662351 : (K28Cubic.c1 : ZMod 662351) ≠ 0 := by decide
theorem hpExp662351 : ¬ 662351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662353 : Nat.Prime 662353 := by norm_num
theorem hc1662353 : (K28Cubic.c1 : ZMod 662353) ≠ 0 := by decide
theorem hpExp662353 : ¬ 662353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662357 : Nat.Prime 662357 := by norm_num
theorem hc1662357 : (K28Cubic.c1 : ZMod 662357) ≠ 0 := by decide
theorem hpExp662357 : ¬ 662357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662369 : Nat.Prime 662369 := by norm_num
theorem hc1662369 : (K28Cubic.c1 : ZMod 662369) ≠ 0 := by decide
theorem hpExp662369 : ¬ 662369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662401 : Nat.Prime 662401 := by norm_num
theorem hc1662401 : (K28Cubic.c1 : ZMod 662401) ≠ 0 := by decide
theorem hpExp662401 : ¬ 662401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662407 : Nat.Prime 662407 := by norm_num
theorem hc1662407 : (K28Cubic.c1 : ZMod 662407) ≠ 0 := by decide
theorem hpExp662407 : ¬ 662407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662449 : Nat.Prime 662449 := by norm_num
theorem hc1662449 : (K28Cubic.c1 : ZMod 662449) ≠ 0 := by decide
theorem hpExp662449 : ¬ 662449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662483 : Nat.Prime 662483 := by norm_num
theorem hc1662483 : (K28Cubic.c1 : ZMod 662483) ≠ 0 := by decide
theorem hpExp662483 : ¬ 662483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662513 : Nat.Prime 662513 := by norm_num
theorem hc1662513 : (K28Cubic.c1 : ZMod 662513) ≠ 0 := by decide
theorem hpExp662513 : ¬ 662513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662527 : Nat.Prime 662527 := by norm_num
theorem hc1662527 : (K28Cubic.c1 : ZMod 662527) ≠ 0 := by decide
theorem hpExp662527 : ¬ 662527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662537 : Nat.Prime 662537 := by norm_num
theorem hc1662537 : (K28Cubic.c1 : ZMod 662537) ≠ 0 := by decide
theorem hpExp662537 : ¬ 662537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662539 : Nat.Prime 662539 := by norm_num
theorem hc1662539 : (K28Cubic.c1 : ZMod 662539) ≠ 0 := by decide
theorem hpExp662539 : ¬ 662539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662551 : Nat.Prime 662551 := by norm_num
theorem hc1662551 : (K28Cubic.c1 : ZMod 662551) ≠ 0 := by decide
theorem hpExp662551 : ¬ 662551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662617 : Nat.Prime 662617 := by norm_num
theorem hc1662617 : (K28Cubic.c1 : ZMod 662617) ≠ 0 := by decide
theorem hpExp662617 : ¬ 662617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662647 : Nat.Prime 662647 := by norm_num
theorem hc1662647 : (K28Cubic.c1 : ZMod 662647) ≠ 0 := by decide
theorem hpExp662647 : ¬ 662647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662657 : Nat.Prime 662657 := by norm_num
theorem hc1662657 : (K28Cubic.c1 : ZMod 662657) ≠ 0 := by decide
theorem hpExp662657 : ¬ 662657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662671 : Nat.Prime 662671 := by norm_num
theorem hc1662671 : (K28Cubic.c1 : ZMod 662671) ≠ 0 := by decide
theorem hpExp662671 : ¬ 662671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662681 : Nat.Prime 662681 := by norm_num
theorem hc1662681 : (K28Cubic.c1 : ZMod 662681) ≠ 0 := by decide
theorem hpExp662681 : ¬ 662681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662689 : Nat.Prime 662689 := by norm_num
theorem hc1662689 : (K28Cubic.c1 : ZMod 662689) ≠ 0 := by decide
theorem hpExp662689 : ¬ 662689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662693 : Nat.Prime 662693 := by norm_num
theorem hc1662693 : (K28Cubic.c1 : ZMod 662693) ≠ 0 := by decide
theorem hpExp662693 : ¬ 662693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662719 : Nat.Prime 662719 := by norm_num
theorem hc1662719 : (K28Cubic.c1 : ZMod 662719) ≠ 0 := by decide
theorem hpExp662719 : ¬ 662719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662771 : Nat.Prime 662771 := by norm_num
theorem hc1662771 : (K28Cubic.c1 : ZMod 662771) ≠ 0 := by decide
theorem hpExp662771 : ¬ 662771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662773 : Nat.Prime 662773 := by norm_num
theorem hc1662773 : (K28Cubic.c1 : ZMod 662773) ≠ 0 := by decide
theorem hpExp662773 : ¬ 662773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662789 : Nat.Prime 662789 := by norm_num
theorem hc1662789 : (K28Cubic.c1 : ZMod 662789) ≠ 0 := by decide
theorem hpExp662789 : ¬ 662789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662797 : Nat.Prime 662797 := by norm_num
theorem hc1662797 : (K28Cubic.c1 : ZMod 662797) ≠ 0 := by decide
theorem hpExp662797 : ¬ 662797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662819 : Nat.Prime 662819 := by norm_num
theorem hc1662819 : (K28Cubic.c1 : ZMod 662819) ≠ 0 := by decide
theorem hpExp662819 : ¬ 662819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662833 : Nat.Prime 662833 := by norm_num
theorem hc1662833 : (K28Cubic.c1 : ZMod 662833) ≠ 0 := by decide
theorem hpExp662833 : ¬ 662833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662839 : Nat.Prime 662839 := by norm_num
theorem hc1662839 : (K28Cubic.c1 : ZMod 662839) ≠ 0 := by decide
theorem hpExp662839 : ¬ 662839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662867 : Nat.Prime 662867 := by norm_num
theorem hc1662867 : (K28Cubic.c1 : ZMod 662867) ≠ 0 := by decide
theorem hpExp662867 : ¬ 662867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662897 : Nat.Prime 662897 := by norm_num
theorem hc1662897 : (K28Cubic.c1 : ZMod 662897) ≠ 0 := by decide
theorem hpExp662897 : ¬ 662897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662899 : Nat.Prime 662899 := by norm_num
theorem hc1662899 : (K28Cubic.c1 : ZMod 662899) ≠ 0 := by decide
theorem hpExp662899 : ¬ 662899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662917 : Nat.Prime 662917 := by norm_num
theorem hc1662917 : (K28Cubic.c1 : ZMod 662917) ≠ 0 := by decide
theorem hpExp662917 : ¬ 662917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662939 : Nat.Prime 662939 := by norm_num
theorem hc1662939 : (K28Cubic.c1 : ZMod 662939) ≠ 0 := by decide
theorem hpExp662939 : ¬ 662939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662947 : Nat.Prime 662947 := by norm_num
theorem hc1662947 : (K28Cubic.c1 : ZMod 662947) ≠ 0 := by decide
theorem hpExp662947 : ¬ 662947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp662957 : Nat.Prime 662957 := by norm_num
theorem hc1662957 : (K28Cubic.c1 : ZMod 662957) ≠ 0 := by decide
theorem hpExp662957 : ¬ 662957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 662957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663007 : Nat.Prime 663007 := by norm_num
theorem hc1663007 : (K28Cubic.c1 : ZMod 663007) ≠ 0 := by decide
theorem hpExp663007 : ¬ 663007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663031 : Nat.Prime 663031 := by norm_num
theorem hc1663031 : (K28Cubic.c1 : ZMod 663031) ≠ 0 := by decide
theorem hpExp663031 : ¬ 663031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663037 : Nat.Prime 663037 := by norm_num
theorem hc1663037 : (K28Cubic.c1 : ZMod 663037) ≠ 0 := by decide
theorem hpExp663037 : ¬ 663037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663049 : Nat.Prime 663049 := by norm_num
theorem hc1663049 : (K28Cubic.c1 : ZMod 663049) ≠ 0 := by decide
theorem hpExp663049 : ¬ 663049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663053 : Nat.Prime 663053 := by norm_num
theorem hc1663053 : (K28Cubic.c1 : ZMod 663053) ≠ 0 := by decide
theorem hpExp663053 : ¬ 663053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663071 : Nat.Prime 663071 := by norm_num
theorem hc1663071 : (K28Cubic.c1 : ZMod 663071) ≠ 0 := by decide
theorem hpExp663071 : ¬ 663071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663097 : Nat.Prime 663097 := by norm_num
theorem hc1663097 : (K28Cubic.c1 : ZMod 663097) ≠ 0 := by decide
theorem hpExp663097 : ¬ 663097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663161 : Nat.Prime 663161 := by norm_num
theorem hc1663161 : (K28Cubic.c1 : ZMod 663161) ≠ 0 := by decide
theorem hpExp663161 : ¬ 663161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663163 : Nat.Prime 663163 := by norm_num
theorem hc1663163 : (K28Cubic.c1 : ZMod 663163) ≠ 0 := by decide
theorem hpExp663163 : ¬ 663163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663191 : Nat.Prime 663191 := by norm_num
theorem hc1663191 : (K28Cubic.c1 : ZMod 663191) ≠ 0 := by decide
theorem hpExp663191 : ¬ 663191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663203 : Nat.Prime 663203 := by norm_num
theorem hc1663203 : (K28Cubic.c1 : ZMod 663203) ≠ 0 := by decide
theorem hpExp663203 : ¬ 663203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663241 : Nat.Prime 663241 := by norm_num
theorem hc1663241 : (K28Cubic.c1 : ZMod 663241) ≠ 0 := by decide
theorem hpExp663241 : ¬ 663241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663263 : Nat.Prime 663263 := by norm_num
theorem hc1663263 : (K28Cubic.c1 : ZMod 663263) ≠ 0 := by decide
theorem hpExp663263 : ¬ 663263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663269 : Nat.Prime 663269 := by norm_num
theorem hc1663269 : (K28Cubic.c1 : ZMod 663269) ≠ 0 := by decide
theorem hpExp663269 : ¬ 663269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663283 : Nat.Prime 663283 := by norm_num
theorem hc1663283 : (K28Cubic.c1 : ZMod 663283) ≠ 0 := by decide
theorem hpExp663283 : ¬ 663283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663301 : Nat.Prime 663301 := by norm_num
theorem hc1663301 : (K28Cubic.c1 : ZMod 663301) ≠ 0 := by decide
theorem hpExp663301 : ¬ 663301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663331 : Nat.Prime 663331 := by norm_num
theorem hc1663331 : (K28Cubic.c1 : ZMod 663331) ≠ 0 := by decide
theorem hpExp663331 : ¬ 663331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663349 : Nat.Prime 663349 := by norm_num
theorem hc1663349 : (K28Cubic.c1 : ZMod 663349) ≠ 0 := by decide
theorem hpExp663349 : ¬ 663349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663359 : Nat.Prime 663359 := by norm_num
theorem hc1663359 : (K28Cubic.c1 : ZMod 663359) ≠ 0 := by decide
theorem hpExp663359 : ¬ 663359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663407 : Nat.Prime 663407 := by norm_num
theorem hc1663407 : (K28Cubic.c1 : ZMod 663407) ≠ 0 := by decide
theorem hpExp663407 : ¬ 663407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663409 : Nat.Prime 663409 := by norm_num
theorem hc1663409 : (K28Cubic.c1 : ZMod 663409) ≠ 0 := by decide
theorem hpExp663409 : ¬ 663409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663517 : Nat.Prime 663517 := by norm_num
theorem hc1663517 : (K28Cubic.c1 : ZMod 663517) ≠ 0 := by decide
theorem hpExp663517 : ¬ 663517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663539 : Nat.Prime 663539 := by norm_num
theorem hc1663539 : (K28Cubic.c1 : ZMod 663539) ≠ 0 := by decide
theorem hpExp663539 : ¬ 663539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663541 : Nat.Prime 663541 := by norm_num
theorem hc1663541 : (K28Cubic.c1 : ZMod 663541) ≠ 0 := by decide
theorem hpExp663541 : ¬ 663541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663547 : Nat.Prime 663547 := by norm_num
theorem hc1663547 : (K28Cubic.c1 : ZMod 663547) ≠ 0 := by decide
theorem hpExp663547 : ¬ 663547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663557 : Nat.Prime 663557 := by norm_num
theorem hc1663557 : (K28Cubic.c1 : ZMod 663557) ≠ 0 := by decide
theorem hpExp663557 : ¬ 663557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663563 : Nat.Prime 663563 := by norm_num
theorem hc1663563 : (K28Cubic.c1 : ZMod 663563) ≠ 0 := by decide
theorem hpExp663563 : ¬ 663563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663571 : Nat.Prime 663571 := by norm_num
theorem hc1663571 : (K28Cubic.c1 : ZMod 663571) ≠ 0 := by decide
theorem hpExp663571 : ¬ 663571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663581 : Nat.Prime 663581 := by norm_num
theorem hc1663581 : (K28Cubic.c1 : ZMod 663581) ≠ 0 := by decide
theorem hpExp663581 : ¬ 663581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663631 : Nat.Prime 663631 := by norm_num
theorem hc1663631 : (K28Cubic.c1 : ZMod 663631) ≠ 0 := by decide
theorem hpExp663631 : ¬ 663631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663653 : Nat.Prime 663653 := by norm_num
theorem hc1663653 : (K28Cubic.c1 : ZMod 663653) ≠ 0 := by decide
theorem hpExp663653 : ¬ 663653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663683 : Nat.Prime 663683 := by norm_num
theorem hc1663683 : (K28Cubic.c1 : ZMod 663683) ≠ 0 := by decide
theorem hpExp663683 : ¬ 663683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663709 : Nat.Prime 663709 := by norm_num
theorem hc1663709 : (K28Cubic.c1 : ZMod 663709) ≠ 0 := by decide
theorem hpExp663709 : ¬ 663709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663713 : Nat.Prime 663713 := by norm_num
theorem hc1663713 : (K28Cubic.c1 : ZMod 663713) ≠ 0 := by decide
theorem hpExp663713 : ¬ 663713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663737 : Nat.Prime 663737 := by norm_num
theorem hc1663737 : (K28Cubic.c1 : ZMod 663737) ≠ 0 := by decide
theorem hpExp663737 : ¬ 663737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663787 : Nat.Prime 663787 := by norm_num
theorem hc1663787 : (K28Cubic.c1 : ZMod 663787) ≠ 0 := by decide
theorem hpExp663787 : ¬ 663787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663823 : Nat.Prime 663823 := by norm_num
theorem hc1663823 : (K28Cubic.c1 : ZMod 663823) ≠ 0 := by decide
theorem hpExp663823 : ¬ 663823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663857 : Nat.Prime 663857 := by norm_num
theorem hc1663857 : (K28Cubic.c1 : ZMod 663857) ≠ 0 := by decide
theorem hpExp663857 : ¬ 663857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663869 : Nat.Prime 663869 := by norm_num
theorem hc1663869 : (K28Cubic.c1 : ZMod 663869) ≠ 0 := by decide
theorem hpExp663869 : ¬ 663869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663881 : Nat.Prime 663881 := by norm_num
theorem hc1663881 : (K28Cubic.c1 : ZMod 663881) ≠ 0 := by decide
theorem hpExp663881 : ¬ 663881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663937 : Nat.Prime 663937 := by norm_num
theorem hc1663937 : (K28Cubic.c1 : ZMod 663937) ≠ 0 := by decide
theorem hpExp663937 : ¬ 663937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663959 : Nat.Prime 663959 := by norm_num
theorem hc1663959 : (K28Cubic.c1 : ZMod 663959) ≠ 0 := by decide
theorem hpExp663959 : ¬ 663959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663967 : Nat.Prime 663967 := by norm_num
theorem hc1663967 : (K28Cubic.c1 : ZMod 663967) ≠ 0 := by decide
theorem hpExp663967 : ¬ 663967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663977 : Nat.Prime 663977 := by norm_num
theorem hc1663977 : (K28Cubic.c1 : ZMod 663977) ≠ 0 := by decide
theorem hpExp663977 : ¬ 663977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663979 : Nat.Prime 663979 := by norm_num
theorem hc1663979 : (K28Cubic.c1 : ZMod 663979) ≠ 0 := by decide
theorem hpExp663979 : ¬ 663979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp663983 : Nat.Prime 663983 := by norm_num
theorem hc1663983 : (K28Cubic.c1 : ZMod 663983) ≠ 0 := by decide
theorem hpExp663983 : ¬ 663983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 663983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664009 : Nat.Prime 664009 := by norm_num
theorem hc1664009 : (K28Cubic.c1 : ZMod 664009) ≠ 0 := by decide
theorem hpExp664009 : ¬ 664009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664061 : Nat.Prime 664061 := by norm_num
theorem hc1664061 : (K28Cubic.c1 : ZMod 664061) ≠ 0 := by decide
theorem hpExp664061 : ¬ 664061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664067 : Nat.Prime 664067 := by norm_num
theorem hc1664067 : (K28Cubic.c1 : ZMod 664067) ≠ 0 := by decide
theorem hpExp664067 : ¬ 664067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664099 : Nat.Prime 664099 := by norm_num
theorem hc1664099 : (K28Cubic.c1 : ZMod 664099) ≠ 0 := by decide
theorem hpExp664099 : ¬ 664099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664117 : Nat.Prime 664117 := by norm_num
theorem hc1664117 : (K28Cubic.c1 : ZMod 664117) ≠ 0 := by decide
theorem hpExp664117 : ¬ 664117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664121 : Nat.Prime 664121 := by norm_num
theorem hc1664121 : (K28Cubic.c1 : ZMod 664121) ≠ 0 := by decide
theorem hpExp664121 : ¬ 664121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664123 : Nat.Prime 664123 := by norm_num
theorem hc1664123 : (K28Cubic.c1 : ZMod 664123) ≠ 0 := by decide
theorem hpExp664123 : ¬ 664123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664133 : Nat.Prime 664133 := by norm_num
theorem hc1664133 : (K28Cubic.c1 : ZMod 664133) ≠ 0 := by decide
theorem hpExp664133 : ¬ 664133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664141 : Nat.Prime 664141 := by norm_num
theorem hc1664141 : (K28Cubic.c1 : ZMod 664141) ≠ 0 := by decide
theorem hpExp664141 : ¬ 664141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664193 : Nat.Prime 664193 := by norm_num
theorem hc1664193 : (K28Cubic.c1 : ZMod 664193) ≠ 0 := by decide
theorem hpExp664193 : ¬ 664193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664199 : Nat.Prime 664199 := by norm_num
theorem hc1664199 : (K28Cubic.c1 : ZMod 664199) ≠ 0 := by decide
theorem hpExp664199 : ¬ 664199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664211 : Nat.Prime 664211 := by norm_num
theorem hc1664211 : (K28Cubic.c1 : ZMod 664211) ≠ 0 := by decide
theorem hpExp664211 : ¬ 664211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664243 : Nat.Prime 664243 := by norm_num
theorem hc1664243 : (K28Cubic.c1 : ZMod 664243) ≠ 0 := by decide
theorem hpExp664243 : ¬ 664243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664253 : Nat.Prime 664253 := by norm_num
theorem hc1664253 : (K28Cubic.c1 : ZMod 664253) ≠ 0 := by decide
theorem hpExp664253 : ¬ 664253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664289 : Nat.Prime 664289 := by norm_num
theorem hc1664289 : (K28Cubic.c1 : ZMod 664289) ≠ 0 := by decide
theorem hpExp664289 : ¬ 664289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664369 : Nat.Prime 664369 := by norm_num
theorem hc1664369 : (K28Cubic.c1 : ZMod 664369) ≠ 0 := by decide
theorem hpExp664369 : ¬ 664369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664381 : Nat.Prime 664381 := by norm_num
theorem hc1664381 : (K28Cubic.c1 : ZMod 664381) ≠ 0 := by decide
theorem hpExp664381 : ¬ 664381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664427 : Nat.Prime 664427 := by norm_num
theorem hc1664427 : (K28Cubic.c1 : ZMod 664427) ≠ 0 := by decide
theorem hpExp664427 : ¬ 664427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664459 : Nat.Prime 664459 := by norm_num
theorem hc1664459 : (K28Cubic.c1 : ZMod 664459) ≠ 0 := by decide
theorem hpExp664459 : ¬ 664459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664471 : Nat.Prime 664471 := by norm_num
theorem hc1664471 : (K28Cubic.c1 : ZMod 664471) ≠ 0 := by decide
theorem hpExp664471 : ¬ 664471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664507 : Nat.Prime 664507 := by norm_num
theorem hc1664507 : (K28Cubic.c1 : ZMod 664507) ≠ 0 := by decide
theorem hpExp664507 : ¬ 664507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664511 : Nat.Prime 664511 := by norm_num
theorem hc1664511 : (K28Cubic.c1 : ZMod 664511) ≠ 0 := by decide
theorem hpExp664511 : ¬ 664511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664537 : Nat.Prime 664537 := by norm_num
theorem hc1664537 : (K28Cubic.c1 : ZMod 664537) ≠ 0 := by decide
theorem hpExp664537 : ¬ 664537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664571 : Nat.Prime 664571 := by norm_num
theorem hc1664571 : (K28Cubic.c1 : ZMod 664571) ≠ 0 := by decide
theorem hpExp664571 : ¬ 664571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664579 : Nat.Prime 664579 := by norm_num
theorem hc1664579 : (K28Cubic.c1 : ZMod 664579) ≠ 0 := by decide
theorem hpExp664579 : ¬ 664579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664589 : Nat.Prime 664589 := by norm_num
theorem hc1664589 : (K28Cubic.c1 : ZMod 664589) ≠ 0 := by decide
theorem hpExp664589 : ¬ 664589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664613 : Nat.Prime 664613 := by norm_num
theorem hc1664613 : (K28Cubic.c1 : ZMod 664613) ≠ 0 := by decide
theorem hpExp664613 : ¬ 664613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664619 : Nat.Prime 664619 := by norm_num
theorem hc1664619 : (K28Cubic.c1 : ZMod 664619) ≠ 0 := by decide
theorem hpExp664619 : ¬ 664619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664633 : Nat.Prime 664633 := by norm_num
theorem hc1664633 : (K28Cubic.c1 : ZMod 664633) ≠ 0 := by decide
theorem hpExp664633 : ¬ 664633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664663 : Nat.Prime 664663 := by norm_num
theorem hc1664663 : (K28Cubic.c1 : ZMod 664663) ≠ 0 := by decide
theorem hpExp664663 : ¬ 664663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664667 : Nat.Prime 664667 := by norm_num
theorem hc1664667 : (K28Cubic.c1 : ZMod 664667) ≠ 0 := by decide
theorem hpExp664667 : ¬ 664667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664691 : Nat.Prime 664691 := by norm_num
theorem hc1664691 : (K28Cubic.c1 : ZMod 664691) ≠ 0 := by decide
theorem hpExp664691 : ¬ 664691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664693 : Nat.Prime 664693 := by norm_num
theorem hc1664693 : (K28Cubic.c1 : ZMod 664693) ≠ 0 := by decide
theorem hpExp664693 : ¬ 664693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664757 : Nat.Prime 664757 := by norm_num
theorem hc1664757 : (K28Cubic.c1 : ZMod 664757) ≠ 0 := by decide
theorem hpExp664757 : ¬ 664757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664771 : Nat.Prime 664771 := by norm_num
theorem hc1664771 : (K28Cubic.c1 : ZMod 664771) ≠ 0 := by decide
theorem hpExp664771 : ¬ 664771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664793 : Nat.Prime 664793 := by norm_num
theorem hc1664793 : (K28Cubic.c1 : ZMod 664793) ≠ 0 := by decide
theorem hpExp664793 : ¬ 664793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664849 : Nat.Prime 664849 := by norm_num
theorem hc1664849 : (K28Cubic.c1 : ZMod 664849) ≠ 0 := by decide
theorem hpExp664849 : ¬ 664849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664879 : Nat.Prime 664879 := by norm_num
theorem hc1664879 : (K28Cubic.c1 : ZMod 664879) ≠ 0 := by decide
theorem hpExp664879 : ¬ 664879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664933 : Nat.Prime 664933 := by norm_num
theorem hc1664933 : (K28Cubic.c1 : ZMod 664933) ≠ 0 := by decide
theorem hpExp664933 : ¬ 664933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664949 : Nat.Prime 664949 := by norm_num
theorem hc1664949 : (K28Cubic.c1 : ZMod 664949) ≠ 0 := by decide
theorem hpExp664949 : ¬ 664949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp664973 : Nat.Prime 664973 := by norm_num
theorem hc1664973 : (K28Cubic.c1 : ZMod 664973) ≠ 0 := by decide
theorem hpExp664973 : ¬ 664973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 664973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665011 : Nat.Prime 665011 := by norm_num
theorem hc1665011 : (K28Cubic.c1 : ZMod 665011) ≠ 0 := by decide
theorem hpExp665011 : ¬ 665011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665051 : Nat.Prime 665051 := by norm_num
theorem hc1665051 : (K28Cubic.c1 : ZMod 665051) ≠ 0 := by decide
theorem hpExp665051 : ¬ 665051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665053 : Nat.Prime 665053 := by norm_num
theorem hc1665053 : (K28Cubic.c1 : ZMod 665053) ≠ 0 := by decide
theorem hpExp665053 : ¬ 665053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665089 : Nat.Prime 665089 := by norm_num
theorem hc1665089 : (K28Cubic.c1 : ZMod 665089) ≠ 0 := by decide
theorem hpExp665089 : ¬ 665089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665117 : Nat.Prime 665117 := by norm_num
theorem hc1665117 : (K28Cubic.c1 : ZMod 665117) ≠ 0 := by decide
theorem hpExp665117 : ¬ 665117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665123 : Nat.Prime 665123 := by norm_num
theorem hc1665123 : (K28Cubic.c1 : ZMod 665123) ≠ 0 := by decide
theorem hpExp665123 : ¬ 665123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665131 : Nat.Prime 665131 := by norm_num
theorem hc1665131 : (K28Cubic.c1 : ZMod 665131) ≠ 0 := by decide
theorem hpExp665131 : ¬ 665131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665141 : Nat.Prime 665141 := by norm_num
theorem hc1665141 : (K28Cubic.c1 : ZMod 665141) ≠ 0 := by decide
theorem hpExp665141 : ¬ 665141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665177 : Nat.Prime 665177 := by norm_num
theorem hc1665177 : (K28Cubic.c1 : ZMod 665177) ≠ 0 := by decide
theorem hpExp665177 : ¬ 665177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665179 : Nat.Prime 665179 := by norm_num
theorem hc1665179 : (K28Cubic.c1 : ZMod 665179) ≠ 0 := by decide
theorem hpExp665179 : ¬ 665179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665201 : Nat.Prime 665201 := by norm_num
theorem hc1665201 : (K28Cubic.c1 : ZMod 665201) ≠ 0 := by decide
theorem hpExp665201 : ¬ 665201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665207 : Nat.Prime 665207 := by norm_num
theorem hc1665207 : (K28Cubic.c1 : ZMod 665207) ≠ 0 := by decide
theorem hpExp665207 : ¬ 665207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665213 : Nat.Prime 665213 := by norm_num
theorem hc1665213 : (K28Cubic.c1 : ZMod 665213) ≠ 0 := by decide
theorem hpExp665213 : ¬ 665213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp665233 : Nat.Prime 665233 := by norm_num
theorem hc1665233 : (K28Cubic.c1 : ZMod 665233) ≠ 0 := by decide
theorem hpExp665233 : ¬ 665233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 665233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block53504

/-- Raw-root certificates 53504 through 53759; original columns are stored explicitly. -/
def cert53504 : Fin 256 → RootCert := ![
  { original := ⟨53521, by norm_num⟩, p := 661513, hp := Block53504.hp661513, r := 486279, t := 641998, hrt := by decide, hc1 := Block53504.hc1661513, hpExp := Block53504.hpExp661513, ht := by decide },
  { original := ⟨53522, by norm_num⟩, p := 661513, hp := Block53504.hp661513, r := 599166, t := 75434, hrt := by decide, hc1 := Block53504.hc1661513, hpExp := Block53504.hpExp661513, ht := by decide },
  { original := ⟨53523, by norm_num⟩, p := 661517, hp := Block53504.hp661517, r := 144978, t := 510048, hrt := by decide, hc1 := Block53504.hc1661517, hpExp := Block53504.hpExp661517, ht := by decide },
  { original := ⟨53524, by norm_num⟩, p := 661541, hp := Block53504.hp661541, r := 182917, t := 628961, hrt := by decide, hc1 := Block53504.hc1661541, hpExp := Block53504.hpExp661541, ht := by decide },
  { original := ⟨53525, by norm_num⟩, p := 661541, hp := Block53504.hp661541, r := 403701, t := 216502, hrt := by decide, hc1 := Block53504.hc1661541, hpExp := Block53504.hpExp661541, ht := by decide },
  { original := ⟨53526, by norm_num⟩, p := 661541, hp := Block53504.hp661541, r := 474082, t := 477619, hrt := by decide, hc1 := Block53504.hc1661541, hpExp := Block53504.hpExp661541, ht := by decide },
  { original := ⟨53527, by norm_num⟩, p := 661547, hp := Block53504.hp661547, r := 608700, t := 131027, hrt := by decide, hc1 := Block53504.hc1661547, hpExp := Block53504.hpExp661547, ht := by decide },
  { original := ⟨53528, by norm_num⟩, p := 661603, hp := Block53504.hp661603, r := 227469, t := 559643, hrt := by decide, hc1 := Block53504.hc1661603, hpExp := Block53504.hpExp661603, ht := by decide },
  { original := ⟨53529, by norm_num⟩, p := 661603, hp := Block53504.hp661603, r := 310099, t := 334864, hrt := by decide, hc1 := Block53504.hc1661603, hpExp := Block53504.hpExp661603, ht := by decide },
  { original := ⟨53530, by norm_num⟩, p := 661603, hp := Block53504.hp661603, r := 473542, t := 428699, hrt := by decide, hc1 := Block53504.hc1661603, hpExp := Block53504.hpExp661603, ht := by decide },
  { original := ⟨53531, by norm_num⟩, p := 661613, hp := Block53504.hp661613, r := 18637, t := 639616, hrt := by decide, hc1 := Block53504.hc1661613, hpExp := Block53504.hpExp661613, ht := by decide },
  { original := ⟨53532, by norm_num⟩, p := 661613, hp := Block53504.hp661613, r := 26435, t := 387649, hrt := by decide, hc1 := Block53504.hc1661613, hpExp := Block53504.hpExp661613, ht := by decide },
  { original := ⟨53533, by norm_num⟩, p := 661613, hp := Block53504.hp661613, r := 350407, t := 295961, hrt := by decide, hc1 := Block53504.hc1661613, hpExp := Block53504.hpExp661613, ht := by decide },
  { original := ⟨53534, by norm_num⟩, p := 661621, hp := Block53504.hp661621, r := 55751, t := 195101, hrt := by decide, hc1 := Block53504.hc1661621, hpExp := Block53504.hpExp661621, ht := by decide },
  { original := ⟨53535, by norm_num⟩, p := 661621, hp := Block53504.hp661621, r := 202224, t := 188011, hrt := by decide, hc1 := Block53504.hc1661621, hpExp := Block53504.hpExp661621, ht := by decide },
  { original := ⟨53536, by norm_num⟩, p := 661621, hp := Block53504.hp661621, r := 588474, t := 278509, hrt := by decide, hc1 := Block53504.hc1661621, hpExp := Block53504.hpExp661621, ht := by decide },
  { original := ⟨53537, by norm_num⟩, p := 661663, hp := Block53504.hp661663, r := 213024, t := 216265, hrt := by decide, hc1 := Block53504.hc1661663, hpExp := Block53504.hpExp661663, ht := by decide },
  { original := ⟨53538, by norm_num⟩, p := 661673, hp := Block53504.hp661673, r := 68723, t := 185324, hrt := by decide, hc1 := Block53504.hc1661673, hpExp := Block53504.hpExp661673, ht := by decide },
  { original := ⟨53539, by norm_num⟩, p := 661673, hp := Block53504.hp661673, r := 134282, t := 48713, hrt := by decide, hc1 := Block53504.hc1661673, hpExp := Block53504.hpExp661673, ht := by decide },
  { original := ⟨53540, by norm_num⟩, p := 661673, hp := Block53504.hp661673, r := 590456, t := 427636, hrt := by decide, hc1 := Block53504.hc1661673, hpExp := Block53504.hpExp661673, ht := by decide },
  { original := ⟨53541, by norm_num⟩, p := 661679, hp := Block53504.hp661679, r := 257408, t := 536906, hrt := by decide, hc1 := Block53504.hc1661679, hpExp := Block53504.hpExp661679, ht := by decide },
  { original := ⟨53542, by norm_num⟩, p := 661679, hp := Block53504.hp661679, r := 504583, t := 121463, hrt := by decide, hc1 := Block53504.hc1661679, hpExp := Block53504.hpExp661679, ht := by decide },
  { original := ⟨53543, by norm_num⟩, p := 661679, hp := Block53504.hp661679, r := 556005, t := 3310, hrt := by decide, hc1 := Block53504.hc1661679, hpExp := Block53504.hpExp661679, ht := by decide },
  { original := ⟨53544, by norm_num⟩, p := 661697, hp := Block53504.hp661697, r := 498119, t := 403686, hrt := by decide, hc1 := Block53504.hc1661697, hpExp := Block53504.hpExp661697, ht := by decide },
  { original := ⟨53545, by norm_num⟩, p := 661721, hp := Block53504.hp661721, r := 10590, t := 283249, hrt := by decide, hc1 := Block53504.hc1661721, hpExp := Block53504.hpExp661721, ht := by decide },
  { original := ⟨53546, by norm_num⟩, p := 661741, hp := Block53504.hp661741, r := 258822, t := 527558, hrt := by decide, hc1 := Block53504.hc1661741, hpExp := Block53504.hpExp661741, ht := by decide },
  { original := ⟨53547, by norm_num⟩, p := 661769, hp := Block53504.hp661769, r := 77208, t := 400926, hrt := by decide, hc1 := Block53504.hc1661769, hpExp := Block53504.hpExp661769, ht := by decide },
  { original := ⟨53548, by norm_num⟩, p := 661777, hp := Block53504.hp661777, r := 541976, t := 398466, hrt := by decide, hc1 := Block53504.hc1661777, hpExp := Block53504.hpExp661777, ht := by decide },
  { original := ⟨53549, by norm_num⟩, p := 661823, hp := Block53504.hp661823, r := 41373, t := 582357, hrt := by decide, hc1 := Block53504.hc1661823, hpExp := Block53504.hpExp661823, ht := by decide },
  { original := ⟨53550, by norm_num⟩, p := 661823, hp := Block53504.hp661823, r := 413423, t := 391601, hrt := by decide, hc1 := Block53504.hc1661823, hpExp := Block53504.hpExp661823, ht := by decide },
  { original := ⟨53551, by norm_num⟩, p := 661823, hp := Block53504.hp661823, r := 490056, t := 349688, hrt := by decide, hc1 := Block53504.hc1661823, hpExp := Block53504.hpExp661823, ht := by decide },
  { original := ⟨53552, by norm_num⟩, p := 661849, hp := Block53504.hp661849, r := 602426, t := 13357, hrt := by decide, hc1 := Block53504.hc1661849, hpExp := Block53504.hpExp661849, ht := by decide },
  { original := ⟨53553, by norm_num⟩, p := 661873, hp := Block53504.hp661873, r := 482355, t := 533582, hrt := by decide, hc1 := Block53504.hc1661873, hpExp := Block53504.hpExp661873, ht := by decide },
  { original := ⟨53554, by norm_num⟩, p := 661877, hp := Block53504.hp661877, r := 413199, t := 490625, hrt := by decide, hc1 := Block53504.hc1661877, hpExp := Block53504.hpExp661877, ht := by decide },
  { original := ⟨53555, by norm_num⟩, p := 661883, hp := Block53504.hp661883, r := 594934, t := 159687, hrt := by decide, hc1 := Block53504.hc1661883, hpExp := Block53504.hpExp661883, ht := by decide },
  { original := ⟨53556, by norm_num⟩, p := 661889, hp := Block53504.hp661889, r := 68122, t := 533649, hrt := by decide, hc1 := Block53504.hc1661889, hpExp := Block53504.hpExp661889, ht := by decide },
  { original := ⟨53557, by norm_num⟩, p := 661897, hp := Block53504.hp661897, r := 23463, t := 288766, hrt := by decide, hc1 := Block53504.hc1661897, hpExp := Block53504.hpExp661897, ht := by decide },
  { original := ⟨53558, by norm_num⟩, p := 661909, hp := Block53504.hp661909, r := 76751, t := 433544, hrt := by decide, hc1 := Block53504.hc1661909, hpExp := Block53504.hpExp661909, ht := by decide },
  { original := ⟨53559, by norm_num⟩, p := 661909, hp := Block53504.hp661909, r := 422820, t := 132068, hrt := by decide, hc1 := Block53504.hc1661909, hpExp := Block53504.hpExp661909, ht := by decide },
  { original := ⟨53560, by norm_num⟩, p := 661909, hp := Block53504.hp661909, r := 618645, t := 96297, hrt := by decide, hc1 := Block53504.hc1661909, hpExp := Block53504.hpExp661909, ht := by decide },
  { original := ⟨53561, by norm_num⟩, p := 661931, hp := Block53504.hp661931, r := 323934, t := 299515, hrt := by decide, hc1 := Block53504.hc1661931, hpExp := Block53504.hpExp661931, ht := by decide },
  { original := ⟨53562, by norm_num⟩, p := 661939, hp := Block53504.hp661939, r := 503287, t := 351088, hrt := by decide, hc1 := Block53504.hc1661939, hpExp := Block53504.hpExp661939, ht := by decide },
  { original := ⟨53563, by norm_num⟩, p := 661951, hp := Block53504.hp661951, r := 617592, t := 284887, hrt := by decide, hc1 := Block53504.hc1661951, hpExp := Block53504.hpExp661951, ht := by decide },
  { original := ⟨53564, by norm_num⟩, p := 661987, hp := Block53504.hp661987, r := 338692, t := 118778, hrt := by decide, hc1 := Block53504.hc1661987, hpExp := Block53504.hpExp661987, ht := by decide },
  { original := ⟨53565, by norm_num⟩, p := 661993, hp := Block53504.hp661993, r := 61067, t := 302125, hrt := by decide, hc1 := Block53504.hc1661993, hpExp := Block53504.hpExp661993, ht := by decide },
  { original := ⟨53566, by norm_num⟩, p := 662021, hp := Block53504.hp662021, r := 219336, t := 160658, hrt := by decide, hc1 := Block53504.hc1662021, hpExp := Block53504.hpExp662021, ht := by decide },
  { original := ⟨53567, by norm_num⟩, p := 662029, hp := Block53504.hp662029, r := 19672, t := 209246, hrt := by decide, hc1 := Block53504.hc1662029, hpExp := Block53504.hpExp662029, ht := by decide },
  { original := ⟨53568, by norm_num⟩, p := 662029, hp := Block53504.hp662029, r := 166052, t := 290495, hrt := by decide, hc1 := Block53504.hc1662029, hpExp := Block53504.hpExp662029, ht := by decide },
  { original := ⟨53569, by norm_num⟩, p := 662029, hp := Block53504.hp662029, r := 265870, t := 162288, hrt := by decide, hc1 := Block53504.hc1662029, hpExp := Block53504.hpExp662029, ht := by decide },
  { original := ⟨53570, by norm_num⟩, p := 662059, hp := Block53504.hp662059, r := 503441, t := 336364, hrt := by decide, hc1 := Block53504.hc1662059, hpExp := Block53504.hpExp662059, ht := by decide },
  { original := ⟨53571, by norm_num⟩, p := 662063, hp := Block53504.hp662063, r := 642270, t := 611124, hrt := by decide, hc1 := Block53504.hc1662063, hpExp := Block53504.hpExp662063, ht := by decide },
  { original := ⟨53572, by norm_num⟩, p := 662083, hp := Block53504.hp662083, r := 91902, t := 570013, hrt := by decide, hc1 := Block53504.hc1662083, hpExp := Block53504.hpExp662083, ht := by decide },
  { original := ⟨53573, by norm_num⟩, p := 662107, hp := Block53504.hp662107, r := 143906, t := 530411, hrt := by decide, hc1 := Block53504.hc1662107, hpExp := Block53504.hpExp662107, ht := by decide },
  { original := ⟨53574, by norm_num⟩, p := 662107, hp := Block53504.hp662107, r := 223326, t := 66683, hrt := by decide, hc1 := Block53504.hc1662107, hpExp := Block53504.hpExp662107, ht := by decide },
  { original := ⟨53575, by norm_num⟩, p := 662107, hp := Block53504.hp662107, r := 354432, t := 65013, hrt := by decide, hc1 := Block53504.hc1662107, hpExp := Block53504.hpExp662107, ht := by decide },
  { original := ⟨53576, by norm_num⟩, p := 662111, hp := Block53504.hp662111, r := 268354, t := 302998, hrt := by decide, hc1 := Block53504.hc1662111, hpExp := Block53504.hpExp662111, ht := by decide },
  { original := ⟨53577, by norm_num⟩, p := 662141, hp := Block53504.hp662141, r := 129440, t := 408799, hrt := by decide, hc1 := Block53504.hc1662141, hpExp := Block53504.hpExp662141, ht := by decide },
  { original := ⟨53578, by norm_num⟩, p := 662149, hp := Block53504.hp662149, r := 432339, t := 396493, hrt := by decide, hc1 := Block53504.hc1662149, hpExp := Block53504.hpExp662149, ht := by decide },
  { original := ⟨53579, by norm_num⟩, p := 662203, hp := Block53504.hp662203, r := 257576, t := 144993, hrt := by decide, hc1 := Block53504.hc1662203, hpExp := Block53504.hpExp662203, ht := by decide },
  { original := ⟨53580, by norm_num⟩, p := 662231, hp := Block53504.hp662231, r := 396426, t := 280596, hrt := by decide, hc1 := Block53504.hc1662231, hpExp := Block53504.hpExp662231, ht := by decide },
  { original := ⟨53581, by norm_num⟩, p := 662251, hp := Block53504.hp662251, r := 597787, t := 114342, hrt := by decide, hc1 := Block53504.hc1662251, hpExp := Block53504.hpExp662251, ht := by decide },
  { original := ⟨53582, by norm_num⟩, p := 662261, hp := Block53504.hp662261, r := 514090, t := 42867, hrt := by decide, hc1 := Block53504.hc1662261, hpExp := Block53504.hpExp662261, ht := by decide },
  { original := ⟨53583, by norm_num⟩, p := 662287, hp := Block53504.hp662287, r := 1169, t := 158696, hrt := by decide, hc1 := Block53504.hc1662287, hpExp := Block53504.hpExp662287, ht := by decide },
  { original := ⟨53584, by norm_num⟩, p := 662287, hp := Block53504.hp662287, r := 184546, t := 329581, hrt := by decide, hc1 := Block53504.hc1662287, hpExp := Block53504.hpExp662287, ht := by decide },
  { original := ⟨53585, by norm_num⟩, p := 662287, hp := Block53504.hp662287, r := 563857, t := 174010, hrt := by decide, hc1 := Block53504.hc1662287, hpExp := Block53504.hpExp662287, ht := by decide },
  { original := ⟨53586, by norm_num⟩, p := 662309, hp := Block53504.hp662309, r := 334308, t := 637827, hrt := by decide, hc1 := Block53504.hc1662309, hpExp := Block53504.hpExp662309, ht := by decide },
  { original := ⟨53587, by norm_num⟩, p := 662327, hp := Block53504.hp662327, r := 71451, t := 614874, hrt := by decide, hc1 := Block53504.hc1662327, hpExp := Block53504.hpExp662327, ht := by decide },
  { original := ⟨53588, by norm_num⟩, p := 662327, hp := Block53504.hp662327, r := 126648, t := 556792, hrt := by decide, hc1 := Block53504.hc1662327, hpExp := Block53504.hpExp662327, ht := by decide },
  { original := ⟨53589, by norm_num⟩, p := 662327, hp := Block53504.hp662327, r := 332617, t := 152988, hrt := by decide, hc1 := Block53504.hc1662327, hpExp := Block53504.hpExp662327, ht := by decide },
  { original := ⟨53590, by norm_num⟩, p := 662339, hp := Block53504.hp662339, r := 589689, t := 432329, hrt := by decide, hc1 := Block53504.hc1662339, hpExp := Block53504.hpExp662339, ht := by decide },
  { original := ⟨53591, by norm_num⟩, p := 662351, hp := Block53504.hp662351, r := 594604, t := 528616, hrt := by decide, hc1 := Block53504.hc1662351, hpExp := Block53504.hpExp662351, ht := by decide },
  { original := ⟨53592, by norm_num⟩, p := 662353, hp := Block53504.hp662353, r := 365743, t := 160256, hrt := by decide, hc1 := Block53504.hc1662353, hpExp := Block53504.hpExp662353, ht := by decide },
  { original := ⟨53593, by norm_num⟩, p := 662357, hp := Block53504.hp662357, r := 255699, t := 150755, hrt := by decide, hc1 := Block53504.hc1662357, hpExp := Block53504.hpExp662357, ht := by decide },
  { original := ⟨53594, by norm_num⟩, p := 662369, hp := Block53504.hp662369, r := 236631, t := 357076, hrt := by decide, hc1 := Block53504.hc1662369, hpExp := Block53504.hpExp662369, ht := by decide },
  { original := ⟨53595, by norm_num⟩, p := 662369, hp := Block53504.hp662369, r := 445140, t := 518724, hrt := by decide, hc1 := Block53504.hc1662369, hpExp := Block53504.hpExp662369, ht := by decide },
  { original := ⟨53596, by norm_num⟩, p := 662369, hp := Block53504.hp662369, r := 540212, t := 448938, hrt := by decide, hc1 := Block53504.hc1662369, hpExp := Block53504.hpExp662369, ht := by decide },
  { original := ⟨53597, by norm_num⟩, p := 662401, hp := Block53504.hp662401, r := 606661, t := 348813, hrt := by decide, hc1 := Block53504.hc1662401, hpExp := Block53504.hpExp662401, ht := by decide },
  { original := ⟨53598, by norm_num⟩, p := 662407, hp := Block53504.hp662407, r := 8064, t := 71642, hrt := by decide, hc1 := Block53504.hc1662407, hpExp := Block53504.hpExp662407, ht := by decide },
  { original := ⟨53599, by norm_num⟩, p := 662449, hp := Block53504.hp662449, r := 131012, t := 79001, hrt := by decide, hc1 := Block53504.hc1662449, hpExp := Block53504.hpExp662449, ht := by decide },
  { original := ⟨53600, by norm_num⟩, p := 662483, hp := Block53504.hp662483, r := 592007, t := 637343, hrt := by decide, hc1 := Block53504.hc1662483, hpExp := Block53504.hpExp662483, ht := by decide },
  { original := ⟨53601, by norm_num⟩, p := 662513, hp := Block53504.hp662513, r := 547796, t := 261615, hrt := by decide, hc1 := Block53504.hc1662513, hpExp := Block53504.hpExp662513, ht := by decide },
  { original := ⟨53602, by norm_num⟩, p := 662527, hp := Block53504.hp662527, r := 7697, t := 233498, hrt := by decide, hc1 := Block53504.hc1662527, hpExp := Block53504.hpExp662527, ht := by decide },
  { original := ⟨53603, by norm_num⟩, p := 662527, hp := Block53504.hp662527, r := 591240, t := 647257, hrt := by decide, hc1 := Block53504.hc1662527, hpExp := Block53504.hpExp662527, ht := by decide },
  { original := ⟨53604, by norm_num⟩, p := 662527, hp := Block53504.hp662527, r := 644963, t := 444299, hrt := by decide, hc1 := Block53504.hc1662527, hpExp := Block53504.hpExp662527, ht := by decide },
  { original := ⟨53605, by norm_num⟩, p := 662537, hp := Block53504.hp662537, r := 508647, t := 364994, hrt := by decide, hc1 := Block53504.hc1662537, hpExp := Block53504.hpExp662537, ht := by decide },
  { original := ⟨53606, by norm_num⟩, p := 662539, hp := Block53504.hp662539, r := 651856, t := 283454, hrt := by decide, hc1 := Block53504.hc1662539, hpExp := Block53504.hpExp662539, ht := by decide },
  { original := ⟨53607, by norm_num⟩, p := 662551, hp := Block53504.hp662551, r := 579510, t := 647773, hrt := by decide, hc1 := Block53504.hc1662551, hpExp := Block53504.hpExp662551, ht := by decide },
  { original := ⟨53608, by norm_num⟩, p := 662617, hp := Block53504.hp662617, r := 38547, t := 581408, hrt := by decide, hc1 := Block53504.hc1662617, hpExp := Block53504.hpExp662617, ht := by decide },
  { original := ⟨53609, by norm_num⟩, p := 662647, hp := Block53504.hp662647, r := 7947, t := 391087, hrt := by decide, hc1 := Block53504.hc1662647, hpExp := Block53504.hpExp662647, ht := by decide },
  { original := ⟨53610, by norm_num⟩, p := 662657, hp := Block53504.hp662657, r := 188853, t := 609145, hrt := by decide, hc1 := Block53504.hc1662657, hpExp := Block53504.hpExp662657, ht := by decide },
  { original := ⟨53611, by norm_num⟩, p := 662671, hp := Block53504.hp662671, r := 8087, t := 327876, hrt := by decide, hc1 := Block53504.hc1662671, hpExp := Block53504.hpExp662671, ht := by decide },
  { original := ⟨53612, by norm_num⟩, p := 662671, hp := Block53504.hp662671, r := 436532, t := 339373, hrt := by decide, hc1 := Block53504.hc1662671, hpExp := Block53504.hpExp662671, ht := by decide },
  { original := ⟨53613, by norm_num⟩, p := 662671, hp := Block53504.hp662671, r := 481262, t := 658093, hrt := by decide, hc1 := Block53504.hc1662671, hpExp := Block53504.hpExp662671, ht := by decide },
  { original := ⟨53614, by norm_num⟩, p := 662681, hp := Block53504.hp662681, r := 264464, t := 221687, hrt := by decide, hc1 := Block53504.hc1662681, hpExp := Block53504.hpExp662681, ht := by decide },
  { original := ⟨53615, by norm_num⟩, p := 662681, hp := Block53504.hp662681, r := 283778, t := 196665, hrt := by decide, hc1 := Block53504.hc1662681, hpExp := Block53504.hpExp662681, ht := by decide },
  { original := ⟨53616, by norm_num⟩, p := 662681, hp := Block53504.hp662681, r := 377341, t := 244329, hrt := by decide, hc1 := Block53504.hc1662681, hpExp := Block53504.hpExp662681, ht := by decide },
  { original := ⟨53617, by norm_num⟩, p := 662689, hp := Block53504.hp662689, r := 268068, t := 476516, hrt := by decide, hc1 := Block53504.hc1662689, hpExp := Block53504.hpExp662689, ht := by decide },
  { original := ⟨53618, by norm_num⟩, p := 662693, hp := Block53504.hp662693, r := 155721, t := 340737, hrt := by decide, hc1 := Block53504.hc1662693, hpExp := Block53504.hpExp662693, ht := by decide },
  { original := ⟨53619, by norm_num⟩, p := 662719, hp := Block53504.hp662719, r := 187400, t := 627672, hrt := by decide, hc1 := Block53504.hc1662719, hpExp := Block53504.hpExp662719, ht := by decide },
  { original := ⟨53620, by norm_num⟩, p := 662771, hp := Block53504.hp662771, r := 531512, t := 205838, hrt := by decide, hc1 := Block53504.hc1662771, hpExp := Block53504.hpExp662771, ht := by decide },
  { original := ⟨53621, by norm_num⟩, p := 662773, hp := Block53504.hp662773, r := 133025, t := 243720, hrt := by decide, hc1 := Block53504.hc1662773, hpExp := Block53504.hpExp662773, ht := by decide },
  { original := ⟨53622, by norm_num⟩, p := 662789, hp := Block53504.hp662789, r := 45586, t := 269162, hrt := by decide, hc1 := Block53504.hc1662789, hpExp := Block53504.hpExp662789, ht := by decide },
  { original := ⟨53623, by norm_num⟩, p := 662797, hp := Block53504.hp662797, r := 295858, t := 401314, hrt := by decide, hc1 := Block53504.hc1662797, hpExp := Block53504.hpExp662797, ht := by decide },
  { original := ⟨53624, by norm_num⟩, p := 662819, hp := Block53504.hp662819, r := 345763, t := 334453, hrt := by decide, hc1 := Block53504.hc1662819, hpExp := Block53504.hpExp662819, ht := by decide },
  { original := ⟨53625, by norm_num⟩, p := 662833, hp := Block53504.hp662833, r := 340763, t := 10031, hrt := by decide, hc1 := Block53504.hc1662833, hpExp := Block53504.hpExp662833, ht := by decide },
  { original := ⟨53626, by norm_num⟩, p := 662839, hp := Block53504.hp662839, r := 374807, t := 8524, hrt := by decide, hc1 := Block53504.hc1662839, hpExp := Block53504.hpExp662839, ht := by decide },
  { original := ⟨53627, by norm_num⟩, p := 662867, hp := Block53504.hp662867, r := 454919, t := 399494, hrt := by decide, hc1 := Block53504.hc1662867, hpExp := Block53504.hpExp662867, ht := by decide },
  { original := ⟨53628, by norm_num⟩, p := 662897, hp := Block53504.hp662897, r := 240269, t := 410180, hrt := by decide, hc1 := Block53504.hc1662897, hpExp := Block53504.hpExp662897, ht := by decide },
  { original := ⟨53629, by norm_num⟩, p := 662899, hp := Block53504.hp662899, r := 37918, t := 139877, hrt := by decide, hc1 := Block53504.hc1662899, hpExp := Block53504.hpExp662899, ht := by decide },
  { original := ⟨53630, by norm_num⟩, p := 662899, hp := Block53504.hp662899, r := 240954, t := 300001, hrt := by decide, hc1 := Block53504.hc1662899, hpExp := Block53504.hpExp662899, ht := by decide },
  { original := ⟨53631, by norm_num⟩, p := 662899, hp := Block53504.hp662899, r := 275937, t := 223021, hrt := by decide, hc1 := Block53504.hc1662899, hpExp := Block53504.hpExp662899, ht := by decide },
  { original := ⟨53632, by norm_num⟩, p := 662917, hp := Block53504.hp662917, r := 520373, t := 310719, hrt := by decide, hc1 := Block53504.hc1662917, hpExp := Block53504.hpExp662917, ht := by decide },
  { original := ⟨53633, by norm_num⟩, p := 662939, hp := Block53504.hp662939, r := 594, t := 279833, hrt := by decide, hc1 := Block53504.hc1662939, hpExp := Block53504.hpExp662939, ht := by decide },
  { original := ⟨53634, by norm_num⟩, p := 662939, hp := Block53504.hp662939, r := 45955, t := 453593, hrt := by decide, hc1 := Block53504.hc1662939, hpExp := Block53504.hpExp662939, ht := by decide },
  { original := ⟨53635, by norm_num⟩, p := 662939, hp := Block53504.hp662939, r := 77928, t := 592452, hrt := by decide, hc1 := Block53504.hc1662939, hpExp := Block53504.hpExp662939, ht := by decide },
  { original := ⟨53636, by norm_num⟩, p := 662947, hp := Block53504.hp662947, r := 84232, t := 584400, hrt := by decide, hc1 := Block53504.hc1662947, hpExp := Block53504.hpExp662947, ht := by decide },
  { original := ⟨53637, by norm_num⟩, p := 662947, hp := Block53504.hp662947, r := 196628, t := 578555, hrt := by decide, hc1 := Block53504.hc1662947, hpExp := Block53504.hpExp662947, ht := by decide },
  { original := ⟨53638, by norm_num⟩, p := 662947, hp := Block53504.hp662947, r := 306705, t := 162939, hrt := by decide, hc1 := Block53504.hc1662947, hpExp := Block53504.hpExp662947, ht := by decide },
  { original := ⟨53639, by norm_num⟩, p := 662957, hp := Block53504.hp662957, r := 89287, t := 259147, hrt := by decide, hc1 := Block53504.hc1662957, hpExp := Block53504.hpExp662957, ht := by decide },
  { original := ⟨53640, by norm_num⟩, p := 662957, hp := Block53504.hp662957, r := 463594, t := 289311, hrt := by decide, hc1 := Block53504.hc1662957, hpExp := Block53504.hpExp662957, ht := by decide },
  { original := ⟨53641, by norm_num⟩, p := 662957, hp := Block53504.hp662957, r := 483567, t := 114499, hrt := by decide, hc1 := Block53504.hc1662957, hpExp := Block53504.hpExp662957, ht := by decide },
  { original := ⟨53642, by norm_num⟩, p := 663007, hp := Block53504.hp663007, r := 495955, t := 441000, hrt := by decide, hc1 := Block53504.hc1663007, hpExp := Block53504.hpExp663007, ht := by decide },
  { original := ⟨53643, by norm_num⟩, p := 663031, hp := Block53504.hp663031, r := 105779, t := 485662, hrt := by decide, hc1 := Block53504.hc1663031, hpExp := Block53504.hpExp663031, ht := by decide },
  { original := ⟨53644, by norm_num⟩, p := 663037, hp := Block53504.hp663037, r := 51125, t := 81152, hrt := by decide, hc1 := Block53504.hc1663037, hpExp := Block53504.hpExp663037, ht := by decide },
  { original := ⟨53645, by norm_num⟩, p := 663049, hp := Block53504.hp663049, r := 348290, t := 424094, hrt := by decide, hc1 := Block53504.hc1663049, hpExp := Block53504.hpExp663049, ht := by decide },
  { original := ⟨53646, by norm_num⟩, p := 663049, hp := Block53504.hp663049, r := 365262, t := 662567, hrt := by decide, hc1 := Block53504.hc1663049, hpExp := Block53504.hpExp663049, ht := by decide },
  { original := ⟨53647, by norm_num⟩, p := 663049, hp := Block53504.hp663049, r := 649847, t := 239437, hrt := by decide, hc1 := Block53504.hc1663049, hpExp := Block53504.hpExp663049, ht := by decide },
  { original := ⟨53648, by norm_num⟩, p := 663053, hp := Block53504.hp663053, r := 162800, t := 581259, hrt := by decide, hc1 := Block53504.hc1663053, hpExp := Block53504.hpExp663053, ht := by decide },
  { original := ⟨53649, by norm_num⟩, p := 663071, hp := Block53504.hp663071, r := 97205, t := 548514, hrt := by decide, hc1 := Block53504.hc1663071, hpExp := Block53504.hpExp663071, ht := by decide },
  { original := ⟨53650, by norm_num⟩, p := 663097, hp := Block53504.hp663097, r := 30153, t := 155397, hrt := by decide, hc1 := Block53504.hc1663097, hpExp := Block53504.hpExp663097, ht := by decide },
  { original := ⟨53651, by norm_num⟩, p := 663161, hp := Block53504.hp663161, r := 348442, t := 374821, hrt := by decide, hc1 := Block53504.hc1663161, hpExp := Block53504.hpExp663161, ht := by decide },
  { original := ⟨53652, by norm_num⟩, p := 663163, hp := Block53504.hp663163, r := 585875, t := 352064, hrt := by decide, hc1 := Block53504.hc1663163, hpExp := Block53504.hpExp663163, ht := by decide },
  { original := ⟨53653, by norm_num⟩, p := 663191, hp := Block53504.hp663191, r := 138338, t := 144047, hrt := by decide, hc1 := Block53504.hc1663191, hpExp := Block53504.hpExp663191, ht := by decide },
  { original := ⟨53654, by norm_num⟩, p := 663203, hp := Block53504.hp663203, r := 519730, t := 337819, hrt := by decide, hc1 := Block53504.hc1663203, hpExp := Block53504.hpExp663203, ht := by decide },
  { original := ⟨53655, by norm_num⟩, p := 663241, hp := Block53504.hp663241, r := 349485, t := 22023, hrt := by decide, hc1 := Block53504.hc1663241, hpExp := Block53504.hpExp663241, ht := by decide },
  { original := ⟨53656, by norm_num⟩, p := 663241, hp := Block53504.hp663241, r := 359172, t := 237366, hrt := by decide, hc1 := Block53504.hc1663241, hpExp := Block53504.hpExp663241, ht := by decide },
  { original := ⟨53657, by norm_num⟩, p := 663241, hp := Block53504.hp663241, r := 439443, t := 403852, hrt := by decide, hc1 := Block53504.hc1663241, hpExp := Block53504.hpExp663241, ht := by decide },
  { original := ⟨53658, by norm_num⟩, p := 663263, hp := Block53504.hp663263, r := 79475, t := 565755, hrt := by decide, hc1 := Block53504.hc1663263, hpExp := Block53504.hpExp663263, ht := by decide },
  { original := ⟨53659, by norm_num⟩, p := 663269, hp := Block53504.hp663269, r := 124185, t := 149753, hrt := by decide, hc1 := Block53504.hc1663269, hpExp := Block53504.hpExp663269, ht := by decide },
  { original := ⟨53660, by norm_num⟩, p := 663283, hp := Block53504.hp663283, r := 317108, t := 23624, hrt := by decide, hc1 := Block53504.hc1663283, hpExp := Block53504.hpExp663283, ht := by decide },
  { original := ⟨53661, by norm_num⟩, p := 663301, hp := Block53504.hp663301, r := 206298, t := 519116, hrt := by decide, hc1 := Block53504.hc1663301, hpExp := Block53504.hpExp663301, ht := by decide },
  { original := ⟨53662, by norm_num⟩, p := 663331, hp := Block53504.hp663331, r := 338926, t := 230555, hrt := by decide, hc1 := Block53504.hc1663331, hpExp := Block53504.hpExp663331, ht := by decide },
  { original := ⟨53663, by norm_num⟩, p := 663349, hp := Block53504.hp663349, r := 126339, t := 323710, hrt := by decide, hc1 := Block53504.hc1663349, hpExp := Block53504.hpExp663349, ht := by decide },
  { original := ⟨53664, by norm_num⟩, p := 663359, hp := Block53504.hp663359, r := 645562, t := 233024, hrt := by decide, hc1 := Block53504.hc1663359, hpExp := Block53504.hpExp663359, ht := by decide },
  { original := ⟨53665, by norm_num⟩, p := 663407, hp := Block53504.hp663407, r := 29807, t := 24488, hrt := by decide, hc1 := Block53504.hc1663407, hpExp := Block53504.hpExp663407, ht := by decide },
  { original := ⟨53666, by norm_num⟩, p := 663409, hp := Block53504.hp663409, r := 369483, t := 174837, hrt := by decide, hc1 := Block53504.hc1663409, hpExp := Block53504.hpExp663409, ht := by decide },
  { original := ⟨53667, by norm_num⟩, p := 663409, hp := Block53504.hp663409, r := 483389, t := 320929, hrt := by decide, hc1 := Block53504.hc1663409, hpExp := Block53504.hpExp663409, ht := by decide },
  { original := ⟨53668, by norm_num⟩, p := 663409, hp := Block53504.hp663409, r := 586530, t := 167643, hrt := by decide, hc1 := Block53504.hc1663409, hpExp := Block53504.hpExp663409, ht := by decide },
  { original := ⟨53669, by norm_num⟩, p := 663517, hp := Block53504.hp663517, r := 474118, t := 460050, hrt := by decide, hc1 := Block53504.hc1663517, hpExp := Block53504.hpExp663517, ht := by decide },
  { original := ⟨53670, by norm_num⟩, p := 663539, hp := Block53504.hp663539, r := 357855, t := 79877, hrt := by decide, hc1 := Block53504.hc1663539, hpExp := Block53504.hpExp663539, ht := by decide },
  { original := ⟨53671, by norm_num⟩, p := 663541, hp := Block53504.hp663541, r := 298498, t := 643896, hrt := by decide, hc1 := Block53504.hc1663541, hpExp := Block53504.hpExp663541, ht := by decide },
  { original := ⟨53672, by norm_num⟩, p := 663547, hp := Block53504.hp663547, r := 12076, t := 100610, hrt := by decide, hc1 := Block53504.hc1663547, hpExp := Block53504.hpExp663547, ht := by decide },
  { original := ⟨53673, by norm_num⟩, p := 663557, hp := Block53504.hp663557, r := 260029, t := 625132, hrt := by decide, hc1 := Block53504.hc1663557, hpExp := Block53504.hpExp663557, ht := by decide },
  { original := ⟨53674, by norm_num⟩, p := 663563, hp := Block53504.hp663563, r := 26712, t := 192716, hrt := by decide, hc1 := Block53504.hc1663563, hpExp := Block53504.hpExp663563, ht := by decide },
  { original := ⟨53675, by norm_num⟩, p := 663571, hp := Block53504.hp663571, r := 638718, t := 620550, hrt := by decide, hc1 := Block53504.hc1663571, hpExp := Block53504.hpExp663571, ht := by decide },
  { original := ⟨53676, by norm_num⟩, p := 663581, hp := Block53504.hp663581, r := 628225, t := 25811, hrt := by decide, hc1 := Block53504.hc1663581, hpExp := Block53504.hpExp663581, ht := by decide },
  { original := ⟨53677, by norm_num⟩, p := 663631, hp := Block53504.hp663631, r := 97081, t := 338966, hrt := by decide, hc1 := Block53504.hc1663631, hpExp := Block53504.hpExp663631, ht := by decide },
  { original := ⟨53678, by norm_num⟩, p := 663653, hp := Block53504.hp663653, r := 157309, t := 475570, hrt := by decide, hc1 := Block53504.hc1663653, hpExp := Block53504.hpExp663653, ht := by decide },
  { original := ⟨53679, by norm_num⟩, p := 663683, hp := Block53504.hp663683, r := 43211, t := 358282, hrt := by decide, hc1 := Block53504.hc1663683, hpExp := Block53504.hpExp663683, ht := by decide },
  { original := ⟨53680, by norm_num⟩, p := 663709, hp := Block53504.hp663709, r := 429049, t := 490503, hrt := by decide, hc1 := Block53504.hc1663709, hpExp := Block53504.hpExp663709, ht := by decide },
  { original := ⟨53681, by norm_num⟩, p := 663713, hp := Block53504.hp663713, r := 361260, t := 90476, hrt := by decide, hc1 := Block53504.hc1663713, hpExp := Block53504.hpExp663713, ht := by decide },
  { original := ⟨53682, by norm_num⟩, p := 663737, hp := Block53504.hp663737, r := 27914, t := 271467, hrt := by decide, hc1 := Block53504.hc1663737, hpExp := Block53504.hpExp663737, ht := by decide },
  { original := ⟨53683, by norm_num⟩, p := 663787, hp := Block53504.hp663787, r := 226801, t := 639562, hrt := by decide, hc1 := Block53504.hc1663787, hpExp := Block53504.hpExp663787, ht := by decide },
  { original := ⟨53684, by norm_num⟩, p := 663787, hp := Block53504.hp663787, r := 521140, t := 55139, hrt := by decide, hc1 := Block53504.hc1663787, hpExp := Block53504.hpExp663787, ht := by decide },
  { original := ⟨53685, by norm_num⟩, p := 663787, hp := Block53504.hp663787, r := 642073, t := 632873, hrt := by decide, hc1 := Block53504.hc1663787, hpExp := Block53504.hpExp663787, ht := by decide },
  { original := ⟨53686, by norm_num⟩, p := 663823, hp := Block53504.hp663823, r := 459020, t := 590906, hrt := by decide, hc1 := Block53504.hc1663823, hpExp := Block53504.hpExp663823, ht := by decide },
  { original := ⟨53687, by norm_num⟩, p := 663857, hp := Block53504.hp663857, r := 222285, t := 230614, hrt := by decide, hc1 := Block53504.hc1663857, hpExp := Block53504.hpExp663857, ht := by decide },
  { original := ⟨53688, by norm_num⟩, p := 663869, hp := Block53504.hp663869, r := 229369, t := 309352, hrt := by decide, hc1 := Block53504.hc1663869, hpExp := Block53504.hpExp663869, ht := by decide },
  { original := ⟨53689, by norm_num⟩, p := 663869, hp := Block53504.hp663869, r := 408683, t := 290795, hrt := by decide, hc1 := Block53504.hc1663869, hpExp := Block53504.hpExp663869, ht := by decide },
  { original := ⟨53690, by norm_num⟩, p := 663869, hp := Block53504.hp663869, r := 536879, t := 63722, hrt := by decide, hc1 := Block53504.hc1663869, hpExp := Block53504.hpExp663869, ht := by decide },
  { original := ⟨53691, by norm_num⟩, p := 663881, hp := Block53504.hp663881, r := 650525, t := 31008, hrt := by decide, hc1 := Block53504.hc1663881, hpExp := Block53504.hpExp663881, ht := by decide },
  { original := ⟨53692, by norm_num⟩, p := 663937, hp := Block53504.hp663937, r := 406452, t := 620779, hrt := by decide, hc1 := Block53504.hc1663937, hpExp := Block53504.hpExp663937, ht := by decide },
  { original := ⟨53693, by norm_num⟩, p := 663959, hp := Block53504.hp663959, r := 424024, t := 256733, hrt := by decide, hc1 := Block53504.hc1663959, hpExp := Block53504.hpExp663959, ht := by decide },
  { original := ⟨53694, by norm_num⟩, p := 663967, hp := Block53504.hp663967, r := 398915, t := 318624, hrt := by decide, hc1 := Block53504.hc1663967, hpExp := Block53504.hpExp663967, ht := by decide },
  { original := ⟨53695, by norm_num⟩, p := 663977, hp := Block53504.hp663977, r := 545619, t := 180014, hrt := by decide, hc1 := Block53504.hc1663977, hpExp := Block53504.hpExp663977, ht := by decide },
  { original := ⟨53696, by norm_num⟩, p := 663979, hp := Block53504.hp663979, r := 445768, t := 558510, hrt := by decide, hc1 := Block53504.hc1663979, hpExp := Block53504.hpExp663979, ht := by decide },
  { original := ⟨53697, by norm_num⟩, p := 663983, hp := Block53504.hp663983, r := 412363, t := 502564, hrt := by decide, hc1 := Block53504.hc1663983, hpExp := Block53504.hpExp663983, ht := by decide },
  { original := ⟨53698, by norm_num⟩, p := 664009, hp := Block53504.hp664009, r := 432123, t := 16635, hrt := by decide, hc1 := Block53504.hc1664009, hpExp := Block53504.hpExp664009, ht := by decide },
  { original := ⟨53699, by norm_num⟩, p := 664061, hp := Block53504.hp664061, r := 52587, t := 290822, hrt := by decide, hc1 := Block53504.hc1664061, hpExp := Block53504.hpExp664061, ht := by decide },
  { original := ⟨53700, by norm_num⟩, p := 664067, hp := Block53504.hp664067, r := 642911, t := 461835, hrt := by decide, hc1 := Block53504.hc1664067, hpExp := Block53504.hpExp664067, ht := by decide },
  { original := ⟨53701, by norm_num⟩, p := 664099, hp := Block53504.hp664099, r := 368400, t := 496768, hrt := by decide, hc1 := Block53504.hc1664099, hpExp := Block53504.hpExp664099, ht := by decide },
  { original := ⟨53702, by norm_num⟩, p := 664117, hp := Block53504.hp664117, r := 196288, t := 530588, hrt := by decide, hc1 := Block53504.hc1664117, hpExp := Block53504.hpExp664117, ht := by decide },
  { original := ⟨53703, by norm_num⟩, p := 664121, hp := Block53504.hp664121, r := 579270, t := 483768, hrt := by decide, hc1 := Block53504.hc1664121, hpExp := Block53504.hpExp664121, ht := by decide },
  { original := ⟨53704, by norm_num⟩, p := 664123, hp := Block53504.hp664123, r := 11405, t := 123855, hrt := by decide, hc1 := Block53504.hc1664123, hpExp := Block53504.hpExp664123, ht := by decide },
  { original := ⟨53705, by norm_num⟩, p := 664123, hp := Block53504.hp664123, r := 443814, t := 160745, hrt := by decide, hc1 := Block53504.hc1664123, hpExp := Block53504.hpExp664123, ht := by decide },
  { original := ⟨53706, by norm_num⟩, p := 664123, hp := Block53504.hp664123, r := 594711, t := 379523, hrt := by decide, hc1 := Block53504.hc1664123, hpExp := Block53504.hpExp664123, ht := by decide },
  { original := ⟨53707, by norm_num⟩, p := 664133, hp := Block53504.hp664133, r := 178273, t := 369235, hrt := by decide, hc1 := Block53504.hc1664133, hpExp := Block53504.hpExp664133, ht := by decide },
  { original := ⟨53708, by norm_num⟩, p := 664141, hp := Block53504.hp664141, r := 115489, t := 106759, hrt := by decide, hc1 := Block53504.hc1664141, hpExp := Block53504.hpExp664141, ht := by decide },
  { original := ⟨53709, by norm_num⟩, p := 664193, hp := Block53504.hp664193, r := 80407, t := 541377, hrt := by decide, hc1 := Block53504.hc1664193, hpExp := Block53504.hpExp664193, ht := by decide },
  { original := ⟨53710, by norm_num⟩, p := 664199, hp := Block53504.hp664199, r := 636175, t := 108632, hrt := by decide, hc1 := Block53504.hc1664199, hpExp := Block53504.hpExp664199, ht := by decide },
  { original := ⟨53711, by norm_num⟩, p := 664211, hp := Block53504.hp664211, r := 154821, t := 393731, hrt := by decide, hc1 := Block53504.hc1664211, hpExp := Block53504.hpExp664211, ht := by decide },
  { original := ⟨53712, by norm_num⟩, p := 664243, hp := Block53504.hp664243, r := 50464, t := 163680, hrt := by decide, hc1 := Block53504.hc1664243, hpExp := Block53504.hpExp664243, ht := by decide },
  { original := ⟨53713, by norm_num⟩, p := 664253, hp := Block53504.hp664253, r := 654275, t := 265480, hrt := by decide, hc1 := Block53504.hc1664253, hpExp := Block53504.hpExp664253, ht := by decide },
  { original := ⟨53714, by norm_num⟩, p := 664289, hp := Block53504.hp664289, r := 194341, t := 265082, hrt := by decide, hc1 := Block53504.hc1664289, hpExp := Block53504.hpExp664289, ht := by decide },
  { original := ⟨53715, by norm_num⟩, p := 664369, hp := Block53504.hp664369, r := 614690, t := 418287, hrt := by decide, hc1 := Block53504.hc1664369, hpExp := Block53504.hpExp664369, ht := by decide },
  { original := ⟨53716, by norm_num⟩, p := 664381, hp := Block53504.hp664381, r := 180828, t := 494699, hrt := by decide, hc1 := Block53504.hc1664381, hpExp := Block53504.hpExp664381, ht := by decide },
  { original := ⟨53717, by norm_num⟩, p := 664427, hp := Block53504.hp664427, r := 63183, t := 523153, hrt := by decide, hc1 := Block53504.hc1664427, hpExp := Block53504.hpExp664427, ht := by decide },
  { original := ⟨53718, by norm_num⟩, p := 664427, hp := Block53504.hp664427, r := 76336, t := 87026, hrt := by decide, hc1 := Block53504.hc1664427, hpExp := Block53504.hpExp664427, ht := by decide },
  { original := ⟨53719, by norm_num⟩, p := 664427, hp := Block53504.hp664427, r := 264905, t := 54248, hrt := by decide, hc1 := Block53504.hc1664427, hpExp := Block53504.hpExp664427, ht := by decide },
  { original := ⟨53720, by norm_num⟩, p := 664459, hp := Block53504.hp664459, r := 141742, t := 368596, hrt := by decide, hc1 := Block53504.hc1664459, hpExp := Block53504.hpExp664459, ht := by decide },
  { original := ⟨53721, by norm_num⟩, p := 664459, hp := Block53504.hp664459, r := 404792, t := 424534, hrt := by decide, hc1 := Block53504.hc1664459, hpExp := Block53504.hpExp664459, ht := by decide },
  { original := ⟨53722, by norm_num⟩, p := 664459, hp := Block53504.hp664459, r := 521200, t := 535788, hrt := by decide, hc1 := Block53504.hc1664459, hpExp := Block53504.hpExp664459, ht := by decide },
  { original := ⟨53723, by norm_num⟩, p := 664471, hp := Block53504.hp664471, r := 928, t := 289092, hrt := by decide, hc1 := Block53504.hc1664471, hpExp := Block53504.hpExp664471, ht := by decide },
  { original := ⟨53724, by norm_num⟩, p := 664471, hp := Block53504.hp664471, r := 38662, t := 399871, hrt := by decide, hc1 := Block53504.hc1664471, hpExp := Block53504.hpExp664471, ht := by decide },
  { original := ⟨53725, by norm_num⟩, p := 664471, hp := Block53504.hp664471, r := 135432, t := 639979, hrt := by decide, hc1 := Block53504.hc1664471, hpExp := Block53504.hpExp664471, ht := by decide },
  { original := ⟨53726, by norm_num⟩, p := 664507, hp := Block53504.hp664507, r := 481817, t := 116801, hrt := by decide, hc1 := Block53504.hc1664507, hpExp := Block53504.hpExp664507, ht := by decide },
  { original := ⟨53727, by norm_num⟩, p := 664511, hp := Block53504.hp664511, r := 12903, t := 627029, hrt := by decide, hc1 := Block53504.hc1664511, hpExp := Block53504.hpExp664511, ht := by decide },
  { original := ⟨53728, by norm_num⟩, p := 664511, hp := Block53504.hp664511, r := 96292, t := 262516, hrt := by decide, hc1 := Block53504.hc1664511, hpExp := Block53504.hpExp664511, ht := by decide },
  { original := ⟨53729, by norm_num⟩, p := 664511, hp := Block53504.hp664511, r := 275870, t := 439477, hrt := by decide, hc1 := Block53504.hc1664511, hpExp := Block53504.hpExp664511, ht := by decide },
  { original := ⟨53730, by norm_num⟩, p := 664537, hp := Block53504.hp664537, r := 529235, t := 194943, hrt := by decide, hc1 := Block53504.hc1664537, hpExp := Block53504.hpExp664537, ht := by decide },
  { original := ⟨53731, by norm_num⟩, p := 664571, hp := Block53504.hp664571, r := 570493, t := 159228, hrt := by decide, hc1 := Block53504.hc1664571, hpExp := Block53504.hpExp664571, ht := by decide },
  { original := ⟨53732, by norm_num⟩, p := 664579, hp := Block53504.hp664579, r := 298662, t := 208509, hrt := by decide, hc1 := Block53504.hc1664579, hpExp := Block53504.hpExp664579, ht := by decide },
  { original := ⟨53733, by norm_num⟩, p := 664589, hp := Block53504.hp664589, r := 178213, t := 23471, hrt := by decide, hc1 := Block53504.hc1664589, hpExp := Block53504.hpExp664589, ht := by decide },
  { original := ⟨53734, by norm_num⟩, p := 664613, hp := Block53504.hp664613, r := 344085, t := 255384, hrt := by decide, hc1 := Block53504.hc1664613, hpExp := Block53504.hpExp664613, ht := by decide },
  { original := ⟨53735, by norm_num⟩, p := 664613, hp := Block53504.hp664613, r := 437179, t := 83315, hrt := by decide, hc1 := Block53504.hc1664613, hpExp := Block53504.hpExp664613, ht := by decide },
  { original := ⟨53736, by norm_num⟩, p := 664613, hp := Block53504.hp664613, r := 465412, t := 325914, hrt := by decide, hc1 := Block53504.hc1664613, hpExp := Block53504.hpExp664613, ht := by decide },
  { original := ⟨53737, by norm_num⟩, p := 664619, hp := Block53504.hp664619, r := 193404, t := 481579, hrt := by decide, hc1 := Block53504.hc1664619, hpExp := Block53504.hpExp664619, ht := by decide },
  { original := ⟨53738, by norm_num⟩, p := 664633, hp := Block53504.hp664633, r := 578907, t := 265756, hrt := by decide, hc1 := Block53504.hc1664633, hpExp := Block53504.hpExp664633, ht := by decide },
  { original := ⟨53739, by norm_num⟩, p := 664663, hp := Block53504.hp664663, r := 157679, t := 448625, hrt := by decide, hc1 := Block53504.hc1664663, hpExp := Block53504.hpExp664663, ht := by decide },
  { original := ⟨53740, by norm_num⟩, p := 664667, hp := Block53504.hp664667, r := 29906, t := 362086, hrt := by decide, hc1 := Block53504.hc1664667, hpExp := Block53504.hpExp664667, ht := by decide },
  { original := ⟨53741, by norm_num⟩, p := 664667, hp := Block53504.hp664667, r := 221284, t := 157119, hrt := by decide, hc1 := Block53504.hc1664667, hpExp := Block53504.hpExp664667, ht := by decide },
  { original := ⟨53742, by norm_num⟩, p := 664667, hp := Block53504.hp664667, r := 454621, t := 145462, hrt := by decide, hc1 := Block53504.hc1664667, hpExp := Block53504.hpExp664667, ht := by decide },
  { original := ⟨53743, by norm_num⟩, p := 664691, hp := Block53504.hp664691, r := 156773, t := 85530, hrt := by decide, hc1 := Block53504.hc1664691, hpExp := Block53504.hpExp664691, ht := by decide },
  { original := ⟨53744, by norm_num⟩, p := 664693, hp := Block53504.hp664693, r := 165398, t := 229163, hrt := by decide, hc1 := Block53504.hc1664693, hpExp := Block53504.hpExp664693, ht := by decide },
  { original := ⟨53745, by norm_num⟩, p := 664757, hp := Block53504.hp664757, r := 79244, t := 561491, hrt := by decide, hc1 := Block53504.hc1664757, hpExp := Block53504.hpExp664757, ht := by decide },
  { original := ⟨53746, by norm_num⟩, p := 664757, hp := Block53504.hp664757, r := 98545, t := 33672, hrt := by decide, hc1 := Block53504.hc1664757, hpExp := Block53504.hpExp664757, ht := by decide },
  { original := ⟨53747, by norm_num⟩, p := 664757, hp := Block53504.hp664757, r := 155570, t := 69594, hrt := by decide, hc1 := Block53504.hc1664757, hpExp := Block53504.hpExp664757, ht := by decide },
  { original := ⟨53748, by norm_num⟩, p := 664771, hp := Block53504.hp664771, r := 430049, t := 560167, hrt := by decide, hc1 := Block53504.hc1664771, hpExp := Block53504.hpExp664771, ht := by decide },
  { original := ⟨53749, by norm_num⟩, p := 664793, hp := Block53504.hp664793, r := 565494, t := 366041, hrt := by decide, hc1 := Block53504.hc1664793, hpExp := Block53504.hpExp664793, ht := by decide },
  { original := ⟨53750, by norm_num⟩, p := 664849, hp := Block53504.hp664849, r := 593447, t := 166462, hrt := by decide, hc1 := Block53504.hc1664849, hpExp := Block53504.hpExp664849, ht := by decide },
  { original := ⟨53751, by norm_num⟩, p := 664879, hp := Block53504.hp664879, r := 179513, t := 417006, hrt := by decide, hc1 := Block53504.hc1664879, hpExp := Block53504.hpExp664879, ht := by decide },
  { original := ⟨53752, by norm_num⟩, p := 664933, hp := Block53504.hp664933, r := 361559, t := 163693, hrt := by decide, hc1 := Block53504.hc1664933, hpExp := Block53504.hpExp664933, ht := by decide },
  { original := ⟨53753, by norm_num⟩, p := 664949, hp := Block53504.hp664949, r := 369502, t := 127538, hrt := by decide, hc1 := Block53504.hc1664949, hpExp := Block53504.hpExp664949, ht := by decide },
  { original := ⟨53754, by norm_num⟩, p := 664973, hp := Block53504.hp664973, r := 254340, t := 616892, hrt := by decide, hc1 := Block53504.hc1664973, hpExp := Block53504.hpExp664973, ht := by decide },
  { original := ⟨53755, by norm_num⟩, p := 665011, hp := Block53504.hp665011, r := 194019, t := 546428, hrt := by decide, hc1 := Block53504.hc1665011, hpExp := Block53504.hpExp665011, ht := by decide },
  { original := ⟨53756, by norm_num⟩, p := 665051, hp := Block53504.hp665051, r := 233126, t := 557211, hrt := by decide, hc1 := Block53504.hc1665051, hpExp := Block53504.hpExp665051, ht := by decide },
  { original := ⟨53757, by norm_num⟩, p := 665051, hp := Block53504.hp665051, r := 567087, t := 26964, hrt := by decide, hc1 := Block53504.hc1665051, hpExp := Block53504.hpExp665051, ht := by decide },
  { original := ⟨53758, by norm_num⟩, p := 665051, hp := Block53504.hp665051, r := 657983, t := 80876, hrt := by decide, hc1 := Block53504.hc1665051, hpExp := Block53504.hpExp665051, ht := by decide },
  { original := ⟨53759, by norm_num⟩, p := 665053, hp := Block53504.hp665053, r := 410269, t := 516134, hrt := by decide, hc1 := Block53504.hc1665053, hpExp := Block53504.hpExp665053, ht := by decide },
  { original := ⟨53760, by norm_num⟩, p := 665089, hp := Block53504.hp665089, r := 311891, t := 155722, hrt := by decide, hc1 := Block53504.hc1665089, hpExp := Block53504.hpExp665089, ht := by decide },
  { original := ⟨53761, by norm_num⟩, p := 665117, hp := Block53504.hp665117, r := 344880, t := 415378, hrt := by decide, hc1 := Block53504.hc1665117, hpExp := Block53504.hpExp665117, ht := by decide },
  { original := ⟨53762, by norm_num⟩, p := 665123, hp := Block53504.hp665123, r := 154848, t := 518711, hrt := by decide, hc1 := Block53504.hc1665123, hpExp := Block53504.hpExp665123, ht := by decide },
  { original := ⟨53763, by norm_num⟩, p := 665131, hp := Block53504.hp665131, r := 113689, t := 408602, hrt := by decide, hc1 := Block53504.hc1665131, hpExp := Block53504.hpExp665131, ht := by decide },
  { original := ⟨53764, by norm_num⟩, p := 665141, hp := Block53504.hp665141, r := 551616, t := 328734, hrt := by decide, hc1 := Block53504.hc1665141, hpExp := Block53504.hpExp665141, ht := by decide },
  { original := ⟨53765, by norm_num⟩, p := 665177, hp := Block53504.hp665177, r := 109568, t := 209384, hrt := by decide, hc1 := Block53504.hc1665177, hpExp := Block53504.hpExp665177, ht := by decide },
  { original := ⟨53766, by norm_num⟩, p := 665177, hp := Block53504.hp665177, r := 479752, t := 160550, hrt := by decide, hc1 := Block53504.hc1665177, hpExp := Block53504.hpExp665177, ht := by decide },
  { original := ⟨53767, by norm_num⟩, p := 665177, hp := Block53504.hp665177, r := 520707, t := 295243, hrt := by decide, hc1 := Block53504.hc1665177, hpExp := Block53504.hpExp665177, ht := by decide },
  { original := ⟨53768, by norm_num⟩, p := 665179, hp := Block53504.hp665179, r := 417396, t := 548151, hrt := by decide, hc1 := Block53504.hc1665179, hpExp := Block53504.hpExp665179, ht := by decide },
  { original := ⟨53769, by norm_num⟩, p := 665179, hp := Block53504.hp665179, r := 443073, t := 308233, hrt := by decide, hc1 := Block53504.hc1665179, hpExp := Block53504.hpExp665179, ht := by decide },
  { original := ⟨53770, by norm_num⟩, p := 665179, hp := Block53504.hp665179, r := 526324, t := 473974, hrt := by decide, hc1 := Block53504.hc1665179, hpExp := Block53504.hpExp665179, ht := by decide },
  { original := ⟨53771, by norm_num⟩, p := 665201, hp := Block53504.hp665201, r := 520895, t := 396090, hrt := by decide, hc1 := Block53504.hc1665201, hpExp := Block53504.hpExp665201, ht := by decide },
  { original := ⟨53772, by norm_num⟩, p := 665207, hp := Block53504.hp665207, r := 177533, t := 534605, hrt := by decide, hc1 := Block53504.hc1665207, hpExp := Block53504.hpExp665207, ht := by decide },
  { original := ⟨53773, by norm_num⟩, p := 665207, hp := Block53504.hp665207, r := 519428, t := 58969, hrt := by decide, hc1 := Block53504.hc1665207, hpExp := Block53504.hpExp665207, ht := by decide },
  { original := ⟨53774, by norm_num⟩, p := 665207, hp := Block53504.hp665207, r := 660525, t := 71633, hrt := by decide, hc1 := Block53504.hc1665207, hpExp := Block53504.hpExp665207, ht := by decide },
  { original := ⟨53775, by norm_num⟩, p := 665213, hp := Block53504.hp665213, r := 561082, t := 33143, hrt := by decide, hc1 := Block53504.hc1665213, hpExp := Block53504.hpExp665213, ht := by decide },
  { original := ⟨53776, by norm_num⟩, p := 665233, hp := Block53504.hp665233, r := 103811, t := 331545, hrt := by decide, hc1 := Block53504.hc1665233, hpExp := Block53504.hpExp665233, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime53504 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert53504 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert53504_original : CertSeq 53504 cert53504 := by intro i; fin_cases i <;> rfl

theorem cert53504_rawRoot (i : Fin 256) : rawEval (cert53504 i).p (cert53504 i).r = 0 := by
  exact cert_rawRoot (cert53504 i)

@[simp] theorem prime53504_absNorm (i : Fin 256) :
    (prime53504 i).asIdeal.absNorm = (cert53504 i).p := by
  simp [prime53504]

@[simp] theorem prime53504_inertiaDeg (i : Fin 256) :
    (prime53504 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime53504]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert53504_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert53504_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime53504_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime53504_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
