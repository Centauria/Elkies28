import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block92672
theorem hp1199087 : Nat.Prime 1199087 := by norm_num
theorem hc11199087 : (K28Cubic.c1 : ZMod 1199087) ≠ 0 := by decide
theorem hpExp1199087 : ¬ 1199087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199089 : Nat.Prime 1199089 := by norm_num
theorem hc11199089 : (K28Cubic.c1 : ZMod 1199089) ≠ 0 := by decide
theorem hpExp1199089 : ¬ 1199089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199117 : Nat.Prime 1199117 := by norm_num
theorem hc11199117 : (K28Cubic.c1 : ZMod 1199117) ≠ 0 := by decide
theorem hpExp1199117 : ¬ 1199117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199123 : Nat.Prime 1199123 := by norm_num
theorem hc11199123 : (K28Cubic.c1 : ZMod 1199123) ≠ 0 := by decide
theorem hpExp1199123 : ¬ 1199123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199183 : Nat.Prime 1199183 := by norm_num
theorem hc11199183 : (K28Cubic.c1 : ZMod 1199183) ≠ 0 := by decide
theorem hpExp1199183 : ¬ 1199183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199203 : Nat.Prime 1199203 := by norm_num
theorem hc11199203 : (K28Cubic.c1 : ZMod 1199203) ≠ 0 := by decide
theorem hpExp1199203 : ¬ 1199203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199257 : Nat.Prime 1199257 := by norm_num
theorem hc11199257 : (K28Cubic.c1 : ZMod 1199257) ≠ 0 := by decide
theorem hpExp1199257 : ¬ 1199257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199309 : Nat.Prime 1199309 := by norm_num
theorem hc11199309 : (K28Cubic.c1 : ZMod 1199309) ≠ 0 := by decide
theorem hpExp1199309 : ¬ 1199309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199329 : Nat.Prime 1199329 := by norm_num
theorem hc11199329 : (K28Cubic.c1 : ZMod 1199329) ≠ 0 := by decide
theorem hpExp1199329 : ¬ 1199329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199357 : Nat.Prime 1199357 := by norm_num
theorem hc11199357 : (K28Cubic.c1 : ZMod 1199357) ≠ 0 := by decide
theorem hpExp1199357 : ¬ 1199357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199369 : Nat.Prime 1199369 := by norm_num
theorem hc11199369 : (K28Cubic.c1 : ZMod 1199369) ≠ 0 := by decide
theorem hpExp1199369 : ¬ 1199369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199371 : Nat.Prime 1199371 := by norm_num
theorem hc11199371 : (K28Cubic.c1 : ZMod 1199371) ≠ 0 := by decide
theorem hpExp1199371 : ¬ 1199371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199389 : Nat.Prime 1199389 := by norm_num
theorem hc11199389 : (K28Cubic.c1 : ZMod 1199389) ≠ 0 := by decide
theorem hpExp1199389 : ¬ 1199389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199423 : Nat.Prime 1199423 := by norm_num
theorem hc11199423 : (K28Cubic.c1 : ZMod 1199423) ≠ 0 := by decide
theorem hpExp1199423 : ¬ 1199423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199441 : Nat.Prime 1199441 := by norm_num
theorem hc11199441 : (K28Cubic.c1 : ZMod 1199441) ≠ 0 := by decide
theorem hpExp1199441 : ¬ 1199441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199447 : Nat.Prime 1199447 := by norm_num
theorem hc11199447 : (K28Cubic.c1 : ZMod 1199447) ≠ 0 := by decide
theorem hpExp1199447 : ¬ 1199447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199459 : Nat.Prime 1199459 := by norm_num
theorem hc11199459 : (K28Cubic.c1 : ZMod 1199459) ≠ 0 := by decide
theorem hpExp1199459 : ¬ 1199459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199461 : Nat.Prime 1199461 := by norm_num
theorem hc11199461 : (K28Cubic.c1 : ZMod 1199461) ≠ 0 := by decide
theorem hpExp1199461 : ¬ 1199461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199491 : Nat.Prime 1199491 := by norm_num
theorem hc11199491 : (K28Cubic.c1 : ZMod 1199491) ≠ 0 := by decide
theorem hpExp1199491 : ¬ 1199491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199507 : Nat.Prime 1199507 := by norm_num
theorem hc11199507 : (K28Cubic.c1 : ZMod 1199507) ≠ 0 := by decide
theorem hpExp1199507 : ¬ 1199507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199509 : Nat.Prime 1199509 := by norm_num
theorem hc11199509 : (K28Cubic.c1 : ZMod 1199509) ≠ 0 := by decide
theorem hpExp1199509 : ¬ 1199509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199521 : Nat.Prime 1199521 := by norm_num
theorem hc11199521 : (K28Cubic.c1 : ZMod 1199521) ≠ 0 := by decide
theorem hpExp1199521 : ¬ 1199521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199587 : Nat.Prime 1199587 := by norm_num
theorem hc11199587 : (K28Cubic.c1 : ZMod 1199587) ≠ 0 := by decide
theorem hpExp1199587 : ¬ 1199587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199591 : Nat.Prime 1199591 := by norm_num
theorem hc11199591 : (K28Cubic.c1 : ZMod 1199591) ≠ 0 := by decide
theorem hpExp1199591 : ¬ 1199591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199623 : Nat.Prime 1199623 := by norm_num
theorem hc11199623 : (K28Cubic.c1 : ZMod 1199623) ≠ 0 := by decide
theorem hpExp1199623 : ¬ 1199623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199629 : Nat.Prime 1199629 := by norm_num
theorem hc11199629 : (K28Cubic.c1 : ZMod 1199629) ≠ 0 := by decide
theorem hpExp1199629 : ¬ 1199629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199659 : Nat.Prime 1199659 := by norm_num
theorem hc11199659 : (K28Cubic.c1 : ZMod 1199659) ≠ 0 := by decide
theorem hpExp1199659 : ¬ 1199659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199663 : Nat.Prime 1199663 := by norm_num
theorem hc11199663 : (K28Cubic.c1 : ZMod 1199663) ≠ 0 := by decide
theorem hpExp1199663 : ¬ 1199663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199689 : Nat.Prime 1199689 := by norm_num
theorem hc11199689 : (K28Cubic.c1 : ZMod 1199689) ≠ 0 := by decide
theorem hpExp1199689 : ¬ 1199689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199699 : Nat.Prime 1199699 := by norm_num
theorem hc11199699 : (K28Cubic.c1 : ZMod 1199699) ≠ 0 := by decide
theorem hpExp1199699 : ¬ 1199699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199711 : Nat.Prime 1199711 := by norm_num
theorem hc11199711 : (K28Cubic.c1 : ZMod 1199711) ≠ 0 := by decide
theorem hpExp1199711 : ¬ 1199711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199767 : Nat.Prime 1199767 := by norm_num
theorem hc11199767 : (K28Cubic.c1 : ZMod 1199767) ≠ 0 := by decide
theorem hpExp1199767 : ¬ 1199767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199777 : Nat.Prime 1199777 := by norm_num
theorem hc11199777 : (K28Cubic.c1 : ZMod 1199777) ≠ 0 := by decide
theorem hpExp1199777 : ¬ 1199777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199789 : Nat.Prime 1199789 := by norm_num
theorem hc11199789 : (K28Cubic.c1 : ZMod 1199789) ≠ 0 := by decide
theorem hpExp1199789 : ¬ 1199789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199813 : Nat.Prime 1199813 := by norm_num
theorem hc11199813 : (K28Cubic.c1 : ZMod 1199813) ≠ 0 := by decide
theorem hpExp1199813 : ¬ 1199813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199833 : Nat.Prime 1199833 := by norm_num
theorem hc11199833 : (K28Cubic.c1 : ZMod 1199833) ≠ 0 := by decide
theorem hpExp1199833 : ¬ 1199833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199851 : Nat.Prime 1199851 := by norm_num
theorem hc11199851 : (K28Cubic.c1 : ZMod 1199851) ≠ 0 := by decide
theorem hpExp1199851 : ¬ 1199851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199857 : Nat.Prime 1199857 := by norm_num
theorem hc11199857 : (K28Cubic.c1 : ZMod 1199857) ≠ 0 := by decide
theorem hpExp1199857 : ¬ 1199857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199899 : Nat.Prime 1199899 := by norm_num
theorem hc11199899 : (K28Cubic.c1 : ZMod 1199899) ≠ 0 := by decide
theorem hpExp1199899 : ¬ 1199899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199923 : Nat.Prime 1199923 := by norm_num
theorem hc11199923 : (K28Cubic.c1 : ZMod 1199923) ≠ 0 := by decide
theorem hpExp1199923 : ¬ 1199923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199929 : Nat.Prime 1199929 := by norm_num
theorem hc11199929 : (K28Cubic.c1 : ZMod 1199929) ≠ 0 := by decide
theorem hpExp1199929 : ¬ 1199929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199953 : Nat.Prime 1199953 := by norm_num
theorem hc11199953 : (K28Cubic.c1 : ZMod 1199953) ≠ 0 := by decide
theorem hpExp1199953 : ¬ 1199953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199993 : Nat.Prime 1199993 := by norm_num
theorem hc11199993 : (K28Cubic.c1 : ZMod 1199993) ≠ 0 := by decide
theorem hpExp1199993 : ¬ 1199993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1199999 : Nat.Prime 1199999 := by norm_num
theorem hc11199999 : (K28Cubic.c1 : ZMod 1199999) ≠ 0 := by decide
theorem hpExp1199999 : ¬ 1199999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1199999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200007 : Nat.Prime 1200007 := by norm_num
theorem hc11200007 : (K28Cubic.c1 : ZMod 1200007) ≠ 0 := by decide
theorem hpExp1200007 : ¬ 1200007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200083 : Nat.Prime 1200083 := by norm_num
theorem hc11200083 : (K28Cubic.c1 : ZMod 1200083) ≠ 0 := by decide
theorem hpExp1200083 : ¬ 1200083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200109 : Nat.Prime 1200109 := by norm_num
theorem hc11200109 : (K28Cubic.c1 : ZMod 1200109) ≠ 0 := by decide
theorem hpExp1200109 : ¬ 1200109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200139 : Nat.Prime 1200139 := by norm_num
theorem hc11200139 : (K28Cubic.c1 : ZMod 1200139) ≠ 0 := by decide
theorem hpExp1200139 : ¬ 1200139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200161 : Nat.Prime 1200161 := by norm_num
theorem hc11200161 : (K28Cubic.c1 : ZMod 1200161) ≠ 0 := by decide
theorem hpExp1200161 : ¬ 1200161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200187 : Nat.Prime 1200187 := by norm_num
theorem hc11200187 : (K28Cubic.c1 : ZMod 1200187) ≠ 0 := by decide
theorem hpExp1200187 : ¬ 1200187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200191 : Nat.Prime 1200191 := by norm_num
theorem hc11200191 : (K28Cubic.c1 : ZMod 1200191) ≠ 0 := by decide
theorem hpExp1200191 : ¬ 1200191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200307 : Nat.Prime 1200307 := by norm_num
theorem hc11200307 : (K28Cubic.c1 : ZMod 1200307) ≠ 0 := by decide
theorem hpExp1200307 : ¬ 1200307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200313 : Nat.Prime 1200313 := by norm_num
theorem hc11200313 : (K28Cubic.c1 : ZMod 1200313) ≠ 0 := by decide
theorem hpExp1200313 : ¬ 1200313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200341 : Nat.Prime 1200341 := by norm_num
theorem hc11200341 : (K28Cubic.c1 : ZMod 1200341) ≠ 0 := by decide
theorem hpExp1200341 : ¬ 1200341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200361 : Nat.Prime 1200361 := by norm_num
theorem hc11200361 : (K28Cubic.c1 : ZMod 1200361) ≠ 0 := by decide
theorem hpExp1200361 : ¬ 1200361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200377 : Nat.Prime 1200377 := by norm_num
theorem hc11200377 : (K28Cubic.c1 : ZMod 1200377) ≠ 0 := by decide
theorem hpExp1200377 : ¬ 1200377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200383 : Nat.Prime 1200383 := by norm_num
theorem hc11200383 : (K28Cubic.c1 : ZMod 1200383) ≠ 0 := by decide
theorem hpExp1200383 : ¬ 1200383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200403 : Nat.Prime 1200403 := by norm_num
theorem hc11200403 : (K28Cubic.c1 : ZMod 1200403) ≠ 0 := by decide
theorem hpExp1200403 : ¬ 1200403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200491 : Nat.Prime 1200491 := by norm_num
theorem hc11200491 : (K28Cubic.c1 : ZMod 1200491) ≠ 0 := by decide
theorem hpExp1200491 : ¬ 1200491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200509 : Nat.Prime 1200509 := by norm_num
theorem hc11200509 : (K28Cubic.c1 : ZMod 1200509) ≠ 0 := by decide
theorem hpExp1200509 : ¬ 1200509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200581 : Nat.Prime 1200581 := by norm_num
theorem hc11200581 : (K28Cubic.c1 : ZMod 1200581) ≠ 0 := by decide
theorem hpExp1200581 : ¬ 1200581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200583 : Nat.Prime 1200583 := by norm_num
theorem hc11200583 : (K28Cubic.c1 : ZMod 1200583) ≠ 0 := by decide
theorem hpExp1200583 : ¬ 1200583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200611 : Nat.Prime 1200611 := by norm_num
theorem hc11200611 : (K28Cubic.c1 : ZMod 1200611) ≠ 0 := by decide
theorem hpExp1200611 : ¬ 1200611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200673 : Nat.Prime 1200673 := by norm_num
theorem hc11200673 : (K28Cubic.c1 : ZMod 1200673) ≠ 0 := by decide
theorem hpExp1200673 : ¬ 1200673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200691 : Nat.Prime 1200691 := by norm_num
theorem hc11200691 : (K28Cubic.c1 : ZMod 1200691) ≠ 0 := by decide
theorem hpExp1200691 : ¬ 1200691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200697 : Nat.Prime 1200697 := by norm_num
theorem hc11200697 : (K28Cubic.c1 : ZMod 1200697) ≠ 0 := by decide
theorem hpExp1200697 : ¬ 1200697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200701 : Nat.Prime 1200701 := by norm_num
theorem hc11200701 : (K28Cubic.c1 : ZMod 1200701) ≠ 0 := by decide
theorem hpExp1200701 : ¬ 1200701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200739 : Nat.Prime 1200739 := by norm_num
theorem hc11200739 : (K28Cubic.c1 : ZMod 1200739) ≠ 0 := by decide
theorem hpExp1200739 : ¬ 1200739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200751 : Nat.Prime 1200751 := by norm_num
theorem hc11200751 : (K28Cubic.c1 : ZMod 1200751) ≠ 0 := by decide
theorem hpExp1200751 : ¬ 1200751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200779 : Nat.Prime 1200779 := by norm_num
theorem hc11200779 : (K28Cubic.c1 : ZMod 1200779) ≠ 0 := by decide
theorem hpExp1200779 : ¬ 1200779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200799 : Nat.Prime 1200799 := by norm_num
theorem hc11200799 : (K28Cubic.c1 : ZMod 1200799) ≠ 0 := by decide
theorem hpExp1200799 : ¬ 1200799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200809 : Nat.Prime 1200809 := by norm_num
theorem hc11200809 : (K28Cubic.c1 : ZMod 1200809) ≠ 0 := by decide
theorem hpExp1200809 : ¬ 1200809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200811 : Nat.Prime 1200811 := by norm_num
theorem hc11200811 : (K28Cubic.c1 : ZMod 1200811) ≠ 0 := by decide
theorem hpExp1200811 : ¬ 1200811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200833 : Nat.Prime 1200833 := by norm_num
theorem hc11200833 : (K28Cubic.c1 : ZMod 1200833) ≠ 0 := by decide
theorem hpExp1200833 : ¬ 1200833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200883 : Nat.Prime 1200883 := by norm_num
theorem hc11200883 : (K28Cubic.c1 : ZMod 1200883) ≠ 0 := by decide
theorem hpExp1200883 : ¬ 1200883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200889 : Nat.Prime 1200889 := by norm_num
theorem hc11200889 : (K28Cubic.c1 : ZMod 1200889) ≠ 0 := by decide
theorem hpExp1200889 : ¬ 1200889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200929 : Nat.Prime 1200929 := by norm_num
theorem hc11200929 : (K28Cubic.c1 : ZMod 1200929) ≠ 0 := by decide
theorem hpExp1200929 : ¬ 1200929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200937 : Nat.Prime 1200937 := by norm_num
theorem hc11200937 : (K28Cubic.c1 : ZMod 1200937) ≠ 0 := by decide
theorem hpExp1200937 : ¬ 1200937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200959 : Nat.Prime 1200959 := by norm_num
theorem hc11200959 : (K28Cubic.c1 : ZMod 1200959) ≠ 0 := by decide
theorem hpExp1200959 : ¬ 1200959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1200989 : Nat.Prime 1200989 := by norm_num
theorem hc11200989 : (K28Cubic.c1 : ZMod 1200989) ≠ 0 := by decide
theorem hpExp1200989 : ¬ 1200989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1200989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201001 : Nat.Prime 1201001 := by norm_num
theorem hc11201001 : (K28Cubic.c1 : ZMod 1201001) ≠ 0 := by decide
theorem hpExp1201001 : ¬ 1201001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201003 : Nat.Prime 1201003 := by norm_num
theorem hc11201003 : (K28Cubic.c1 : ZMod 1201003) ≠ 0 := by decide
theorem hpExp1201003 : ¬ 1201003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201019 : Nat.Prime 1201019 := by norm_num
theorem hc11201019 : (K28Cubic.c1 : ZMod 1201019) ≠ 0 := by decide
theorem hpExp1201019 : ¬ 1201019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201021 : Nat.Prime 1201021 := by norm_num
theorem hc11201021 : (K28Cubic.c1 : ZMod 1201021) ≠ 0 := by decide
theorem hpExp1201021 : ¬ 1201021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201027 : Nat.Prime 1201027 := by norm_num
theorem hc11201027 : (K28Cubic.c1 : ZMod 1201027) ≠ 0 := by decide
theorem hpExp1201027 : ¬ 1201027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201043 : Nat.Prime 1201043 := by norm_num
theorem hc11201043 : (K28Cubic.c1 : ZMod 1201043) ≠ 0 := by decide
theorem hpExp1201043 : ¬ 1201043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201049 : Nat.Prime 1201049 := by norm_num
theorem hc11201049 : (K28Cubic.c1 : ZMod 1201049) ≠ 0 := by decide
theorem hpExp1201049 : ¬ 1201049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201061 : Nat.Prime 1201061 := by norm_num
theorem hc11201061 : (K28Cubic.c1 : ZMod 1201061) ≠ 0 := by decide
theorem hpExp1201061 : ¬ 1201061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201073 : Nat.Prime 1201073 := by norm_num
theorem hc11201073 : (K28Cubic.c1 : ZMod 1201073) ≠ 0 := by decide
theorem hpExp1201073 : ¬ 1201073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201087 : Nat.Prime 1201087 := by norm_num
theorem hc11201087 : (K28Cubic.c1 : ZMod 1201087) ≠ 0 := by decide
theorem hpExp1201087 : ¬ 1201087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201097 : Nat.Prime 1201097 := by norm_num
theorem hc11201097 : (K28Cubic.c1 : ZMod 1201097) ≠ 0 := by decide
theorem hpExp1201097 : ¬ 1201097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201103 : Nat.Prime 1201103 := by norm_num
theorem hc11201103 : (K28Cubic.c1 : ZMod 1201103) ≠ 0 := by decide
theorem hpExp1201103 : ¬ 1201103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201141 : Nat.Prime 1201141 := by norm_num
theorem hc11201141 : (K28Cubic.c1 : ZMod 1201141) ≠ 0 := by decide
theorem hpExp1201141 : ¬ 1201141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201153 : Nat.Prime 1201153 := by norm_num
theorem hc11201153 : (K28Cubic.c1 : ZMod 1201153) ≠ 0 := by decide
theorem hpExp1201153 : ¬ 1201153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201171 : Nat.Prime 1201171 := by norm_num
theorem hc11201171 : (K28Cubic.c1 : ZMod 1201171) ≠ 0 := by decide
theorem hpExp1201171 : ¬ 1201171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201183 : Nat.Prime 1201183 := by norm_num
theorem hc11201183 : (K28Cubic.c1 : ZMod 1201183) ≠ 0 := by decide
theorem hpExp1201183 : ¬ 1201183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201201 : Nat.Prime 1201201 := by norm_num
theorem hc11201201 : (K28Cubic.c1 : ZMod 1201201) ≠ 0 := by decide
theorem hpExp1201201 : ¬ 1201201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201217 : Nat.Prime 1201217 := by norm_num
theorem hc11201217 : (K28Cubic.c1 : ZMod 1201217) ≠ 0 := by decide
theorem hpExp1201217 : ¬ 1201217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201229 : Nat.Prime 1201229 := by norm_num
theorem hc11201229 : (K28Cubic.c1 : ZMod 1201229) ≠ 0 := by decide
theorem hpExp1201229 : ¬ 1201229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201241 : Nat.Prime 1201241 := by norm_num
theorem hc11201241 : (K28Cubic.c1 : ZMod 1201241) ≠ 0 := by decide
theorem hpExp1201241 : ¬ 1201241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201247 : Nat.Prime 1201247 := by norm_num
theorem hc11201247 : (K28Cubic.c1 : ZMod 1201247) ≠ 0 := by decide
theorem hpExp1201247 : ¬ 1201247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201261 : Nat.Prime 1201261 := by norm_num
theorem hc11201261 : (K28Cubic.c1 : ZMod 1201261) ≠ 0 := by decide
theorem hpExp1201261 : ¬ 1201261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201283 : Nat.Prime 1201283 := by norm_num
theorem hc11201283 : (K28Cubic.c1 : ZMod 1201283) ≠ 0 := by decide
theorem hpExp1201283 : ¬ 1201283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201307 : Nat.Prime 1201307 := by norm_num
theorem hc11201307 : (K28Cubic.c1 : ZMod 1201307) ≠ 0 := by decide
theorem hpExp1201307 : ¬ 1201307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201309 : Nat.Prime 1201309 := by norm_num
theorem hc11201309 : (K28Cubic.c1 : ZMod 1201309) ≠ 0 := by decide
theorem hpExp1201309 : ¬ 1201309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201327 : Nat.Prime 1201327 := by norm_num
theorem hc11201327 : (K28Cubic.c1 : ZMod 1201327) ≠ 0 := by decide
theorem hpExp1201327 : ¬ 1201327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201337 : Nat.Prime 1201337 := by norm_num
theorem hc11201337 : (K28Cubic.c1 : ZMod 1201337) ≠ 0 := by decide
theorem hpExp1201337 : ¬ 1201337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201381 : Nat.Prime 1201381 := by norm_num
theorem hc11201381 : (K28Cubic.c1 : ZMod 1201381) ≠ 0 := by decide
theorem hpExp1201381 : ¬ 1201381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201439 : Nat.Prime 1201439 := by norm_num
theorem hc11201439 : (K28Cubic.c1 : ZMod 1201439) ≠ 0 := by decide
theorem hpExp1201439 : ¬ 1201439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201469 : Nat.Prime 1201469 := by norm_num
theorem hc11201469 : (K28Cubic.c1 : ZMod 1201469) ≠ 0 := by decide
theorem hpExp1201469 : ¬ 1201469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201489 : Nat.Prime 1201489 := by norm_num
theorem hc11201489 : (K28Cubic.c1 : ZMod 1201489) ≠ 0 := by decide
theorem hpExp1201489 : ¬ 1201489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201513 : Nat.Prime 1201513 := by norm_num
theorem hc11201513 : (K28Cubic.c1 : ZMod 1201513) ≠ 0 := by decide
theorem hpExp1201513 : ¬ 1201513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201523 : Nat.Prime 1201523 := by norm_num
theorem hc11201523 : (K28Cubic.c1 : ZMod 1201523) ≠ 0 := by decide
theorem hpExp1201523 : ¬ 1201523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201531 : Nat.Prime 1201531 := by norm_num
theorem hc11201531 : (K28Cubic.c1 : ZMod 1201531) ≠ 0 := by decide
theorem hpExp1201531 : ¬ 1201531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201559 : Nat.Prime 1201559 := by norm_num
theorem hc11201559 : (K28Cubic.c1 : ZMod 1201559) ≠ 0 := by decide
theorem hpExp1201559 : ¬ 1201559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201567 : Nat.Prime 1201567 := by norm_num
theorem hc11201567 : (K28Cubic.c1 : ZMod 1201567) ≠ 0 := by decide
theorem hpExp1201567 : ¬ 1201567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201583 : Nat.Prime 1201583 := by norm_num
theorem hc11201583 : (K28Cubic.c1 : ZMod 1201583) ≠ 0 := by decide
theorem hpExp1201583 : ¬ 1201583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201633 : Nat.Prime 1201633 := by norm_num
theorem hc11201633 : (K28Cubic.c1 : ZMod 1201633) ≠ 0 := by decide
theorem hpExp1201633 : ¬ 1201633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201687 : Nat.Prime 1201687 := by norm_num
theorem hc11201687 : (K28Cubic.c1 : ZMod 1201687) ≠ 0 := by decide
theorem hpExp1201687 : ¬ 1201687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201691 : Nat.Prime 1201691 := by norm_num
theorem hc11201691 : (K28Cubic.c1 : ZMod 1201691) ≠ 0 := by decide
theorem hpExp1201691 : ¬ 1201691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201703 : Nat.Prime 1201703 := by norm_num
theorem hc11201703 : (K28Cubic.c1 : ZMod 1201703) ≠ 0 := by decide
theorem hpExp1201703 : ¬ 1201703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201709 : Nat.Prime 1201709 := by norm_num
theorem hc11201709 : (K28Cubic.c1 : ZMod 1201709) ≠ 0 := by decide
theorem hpExp1201709 : ¬ 1201709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201787 : Nat.Prime 1201787 := by norm_num
theorem hc11201787 : (K28Cubic.c1 : ZMod 1201787) ≠ 0 := by decide
theorem hpExp1201787 : ¬ 1201787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201841 : Nat.Prime 1201841 := by norm_num
theorem hc11201841 : (K28Cubic.c1 : ZMod 1201841) ≠ 0 := by decide
theorem hpExp1201841 : ¬ 1201841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201853 : Nat.Prime 1201853 := by norm_num
theorem hc11201853 : (K28Cubic.c1 : ZMod 1201853) ≠ 0 := by decide
theorem hpExp1201853 : ¬ 1201853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201919 : Nat.Prime 1201919 := by norm_num
theorem hc11201919 : (K28Cubic.c1 : ZMod 1201919) ≠ 0 := by decide
theorem hpExp1201919 : ¬ 1201919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201961 : Nat.Prime 1201961 := by norm_num
theorem hc11201961 : (K28Cubic.c1 : ZMod 1201961) ≠ 0 := by decide
theorem hpExp1201961 : ¬ 1201961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1201969 : Nat.Prime 1201969 := by norm_num
theorem hc11201969 : (K28Cubic.c1 : ZMod 1201969) ≠ 0 := by decide
theorem hpExp1201969 : ¬ 1201969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202027 : Nat.Prime 1202027 := by norm_num
theorem hc11202027 : (K28Cubic.c1 : ZMod 1202027) ≠ 0 := by decide
theorem hpExp1202027 : ¬ 1202027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202029 : Nat.Prime 1202029 := by norm_num
theorem hc11202029 : (K28Cubic.c1 : ZMod 1202029) ≠ 0 := by decide
theorem hpExp1202029 : ¬ 1202029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202041 : Nat.Prime 1202041 := by norm_num
theorem hc11202041 : (K28Cubic.c1 : ZMod 1202041) ≠ 0 := by decide
theorem hpExp1202041 : ¬ 1202041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202077 : Nat.Prime 1202077 := by norm_num
theorem hc11202077 : (K28Cubic.c1 : ZMod 1202077) ≠ 0 := by decide
theorem hpExp1202077 : ¬ 1202077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202081 : Nat.Prime 1202081 := by norm_num
theorem hc11202081 : (K28Cubic.c1 : ZMod 1202081) ≠ 0 := by decide
theorem hpExp1202081 : ¬ 1202081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202099 : Nat.Prime 1202099 := by norm_num
theorem hc11202099 : (K28Cubic.c1 : ZMod 1202099) ≠ 0 := by decide
theorem hpExp1202099 : ¬ 1202099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202107 : Nat.Prime 1202107 := by norm_num
theorem hc11202107 : (K28Cubic.c1 : ZMod 1202107) ≠ 0 := by decide
theorem hpExp1202107 : ¬ 1202107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202129 : Nat.Prime 1202129 := by norm_num
theorem hc11202129 : (K28Cubic.c1 : ZMod 1202129) ≠ 0 := by decide
theorem hpExp1202129 : ¬ 1202129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202153 : Nat.Prime 1202153 := by norm_num
theorem hc11202153 : (K28Cubic.c1 : ZMod 1202153) ≠ 0 := by decide
theorem hpExp1202153 : ¬ 1202153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202183 : Nat.Prime 1202183 := by norm_num
theorem hc11202183 : (K28Cubic.c1 : ZMod 1202183) ≠ 0 := by decide
theorem hpExp1202183 : ¬ 1202183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202219 : Nat.Prime 1202219 := by norm_num
theorem hc11202219 : (K28Cubic.c1 : ZMod 1202219) ≠ 0 := by decide
theorem hpExp1202219 : ¬ 1202219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202221 : Nat.Prime 1202221 := by norm_num
theorem hc11202221 : (K28Cubic.c1 : ZMod 1202221) ≠ 0 := by decide
theorem hpExp1202221 : ¬ 1202221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202231 : Nat.Prime 1202231 := by norm_num
theorem hc11202231 : (K28Cubic.c1 : ZMod 1202231) ≠ 0 := by decide
theorem hpExp1202231 : ¬ 1202231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202239 : Nat.Prime 1202239 := by norm_num
theorem hc11202239 : (K28Cubic.c1 : ZMod 1202239) ≠ 0 := by decide
theorem hpExp1202239 : ¬ 1202239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202261 : Nat.Prime 1202261 := by norm_num
theorem hc11202261 : (K28Cubic.c1 : ZMod 1202261) ≠ 0 := by decide
theorem hpExp1202261 : ¬ 1202261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202269 : Nat.Prime 1202269 := by norm_num
theorem hc11202269 : (K28Cubic.c1 : ZMod 1202269) ≠ 0 := by decide
theorem hpExp1202269 : ¬ 1202269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202293 : Nat.Prime 1202293 := by norm_num
theorem hc11202293 : (K28Cubic.c1 : ZMod 1202293) ≠ 0 := by decide
theorem hpExp1202293 : ¬ 1202293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202303 : Nat.Prime 1202303 := by norm_num
theorem hc11202303 : (K28Cubic.c1 : ZMod 1202303) ≠ 0 := by decide
theorem hpExp1202303 : ¬ 1202303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202317 : Nat.Prime 1202317 := by norm_num
theorem hc11202317 : (K28Cubic.c1 : ZMod 1202317) ≠ 0 := by decide
theorem hpExp1202317 : ¬ 1202317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202321 : Nat.Prime 1202321 := by norm_num
theorem hc11202321 : (K28Cubic.c1 : ZMod 1202321) ≠ 0 := by decide
theorem hpExp1202321 : ¬ 1202321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202329 : Nat.Prime 1202329 := by norm_num
theorem hc11202329 : (K28Cubic.c1 : ZMod 1202329) ≠ 0 := by decide
theorem hpExp1202329 : ¬ 1202329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202347 : Nat.Prime 1202347 := by norm_num
theorem hc11202347 : (K28Cubic.c1 : ZMod 1202347) ≠ 0 := by decide
theorem hpExp1202347 : ¬ 1202347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202363 : Nat.Prime 1202363 := by norm_num
theorem hc11202363 : (K28Cubic.c1 : ZMod 1202363) ≠ 0 := by decide
theorem hpExp1202363 : ¬ 1202363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202387 : Nat.Prime 1202387 := by norm_num
theorem hc11202387 : (K28Cubic.c1 : ZMod 1202387) ≠ 0 := by decide
theorem hpExp1202387 : ¬ 1202387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202429 : Nat.Prime 1202429 := by norm_num
theorem hc11202429 : (K28Cubic.c1 : ZMod 1202429) ≠ 0 := by decide
theorem hpExp1202429 : ¬ 1202429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202437 : Nat.Prime 1202437 := by norm_num
theorem hc11202437 : (K28Cubic.c1 : ZMod 1202437) ≠ 0 := by decide
theorem hpExp1202437 : ¬ 1202437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202447 : Nat.Prime 1202447 := by norm_num
theorem hc11202447 : (K28Cubic.c1 : ZMod 1202447) ≠ 0 := by decide
theorem hpExp1202447 : ¬ 1202447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202471 : Nat.Prime 1202471 := by norm_num
theorem hc11202471 : (K28Cubic.c1 : ZMod 1202471) ≠ 0 := by decide
theorem hpExp1202471 : ¬ 1202471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202473 : Nat.Prime 1202473 := by norm_num
theorem hc11202473 : (K28Cubic.c1 : ZMod 1202473) ≠ 0 := by decide
theorem hpExp1202473 : ¬ 1202473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202477 : Nat.Prime 1202477 := by norm_num
theorem hc11202477 : (K28Cubic.c1 : ZMod 1202477) ≠ 0 := by decide
theorem hpExp1202477 : ¬ 1202477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202483 : Nat.Prime 1202483 := by norm_num
theorem hc11202483 : (K28Cubic.c1 : ZMod 1202483) ≠ 0 := by decide
theorem hpExp1202483 : ¬ 1202483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202497 : Nat.Prime 1202497 := by norm_num
theorem hc11202497 : (K28Cubic.c1 : ZMod 1202497) ≠ 0 := by decide
theorem hpExp1202497 : ¬ 1202497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202501 : Nat.Prime 1202501 := by norm_num
theorem hc11202501 : (K28Cubic.c1 : ZMod 1202501) ≠ 0 := by decide
theorem hpExp1202501 : ¬ 1202501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202507 : Nat.Prime 1202507 := by norm_num
theorem hc11202507 : (K28Cubic.c1 : ZMod 1202507) ≠ 0 := by decide
theorem hpExp1202507 : ¬ 1202507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202561 : Nat.Prime 1202561 := by norm_num
theorem hc11202561 : (K28Cubic.c1 : ZMod 1202561) ≠ 0 := by decide
theorem hpExp1202561 : ¬ 1202561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202569 : Nat.Prime 1202569 := by norm_num
theorem hc11202569 : (K28Cubic.c1 : ZMod 1202569) ≠ 0 := by decide
theorem hpExp1202569 : ¬ 1202569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202603 : Nat.Prime 1202603 := by norm_num
theorem hc11202603 : (K28Cubic.c1 : ZMod 1202603) ≠ 0 := by decide
theorem hpExp1202603 : ¬ 1202603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1202629 : Nat.Prime 1202629 := by norm_num
theorem hc11202629 : (K28Cubic.c1 : ZMod 1202629) ≠ 0 := by decide
theorem hpExp1202629 : ¬ 1202629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block92672

/-- Raw-root certificates 92672 through 92927; original columns are stored explicitly. -/
def cert92672 : Fin 256 → RootCert := ![
  { original := ⟨92689, by norm_num⟩, p := 1199087, hp := Block92672.hp1199087, r := 375831, t := 447500, hrt := by decide, hc1 := Block92672.hc11199087, hpExp := Block92672.hpExp1199087, ht := by decide },
  { original := ⟨92690, by norm_num⟩, p := 1199089, hp := Block92672.hp1199089, r := 657133, t := 1004805, hrt := by decide, hc1 := Block92672.hc11199089, hpExp := Block92672.hpExp1199089, ht := by decide },
  { original := ⟨92691, by norm_num⟩, p := 1199117, hp := Block92672.hp1199117, r := 759512, t := 610745, hrt := by decide, hc1 := Block92672.hc11199117, hpExp := Block92672.hpExp1199117, ht := by decide },
  { original := ⟨92692, by norm_num⟩, p := 1199117, hp := Block92672.hp1199117, r := 1045929, t := 1053118, hrt := by decide, hc1 := Block92672.hc11199117, hpExp := Block92672.hpExp1199117, ht := by decide },
  { original := ⟨92693, by norm_num⟩, p := 1199117, hp := Block92672.hp1199117, r := 1132700, t := 734371, hrt := by decide, hc1 := Block92672.hc11199117, hpExp := Block92672.hpExp1199117, ht := by decide },
  { original := ⟨92694, by norm_num⟩, p := 1199123, hp := Block92672.hp1199123, r := 709460, t := 658449, hrt := by decide, hc1 := Block92672.hc11199123, hpExp := Block92672.hpExp1199123, ht := by decide },
  { original := ⟨92695, by norm_num⟩, p := 1199123, hp := Block92672.hp1199123, r := 864482, t := 947650, hrt := by decide, hc1 := Block92672.hc11199123, hpExp := Block92672.hpExp1199123, ht := by decide },
  { original := ⟨92696, by norm_num⟩, p := 1199123, hp := Block92672.hp1199123, r := 1090779, t := 792147, hrt := by decide, hc1 := Block92672.hc11199123, hpExp := Block92672.hpExp1199123, ht := by decide },
  { original := ⟨92697, by norm_num⟩, p := 1199183, hp := Block92672.hp1199183, r := 1092365, t := 88144, hrt := by decide, hc1 := Block92672.hc11199183, hpExp := Block92672.hpExp1199183, ht := by decide },
  { original := ⟨92698, by norm_num⟩, p := 1199203, hp := Block92672.hp1199203, r := 723377, t := 1181143, hrt := by decide, hc1 := Block92672.hc11199203, hpExp := Block92672.hpExp1199203, ht := by decide },
  { original := ⟨92699, by norm_num⟩, p := 1199257, hp := Block92672.hp1199257, r := 28026, t := 889975, hrt := by decide, hc1 := Block92672.hc11199257, hpExp := Block92672.hpExp1199257, ht := by decide },
  { original := ⟨92700, by norm_num⟩, p := 1199309, hp := Block92672.hp1199309, r := 99435, t := 412146, hrt := by decide, hc1 := Block92672.hc11199309, hpExp := Block92672.hpExp1199309, ht := by decide },
  { original := ⟨92701, by norm_num⟩, p := 1199329, hp := Block92672.hp1199329, r := 142190, t := 196601, hrt := by decide, hc1 := Block92672.hc11199329, hpExp := Block92672.hpExp1199329, ht := by decide },
  { original := ⟨92702, by norm_num⟩, p := 1199357, hp := Block92672.hp1199357, r := 333734, t := 158670, hrt := by decide, hc1 := Block92672.hc11199357, hpExp := Block92672.hpExp1199357, ht := by decide },
  { original := ⟨92703, by norm_num⟩, p := 1199369, hp := Block92672.hp1199369, r := 56321, t := 959481, hrt := by decide, hc1 := Block92672.hc11199369, hpExp := Block92672.hpExp1199369, ht := by decide },
  { original := ⟨92704, by norm_num⟩, p := 1199371, hp := Block92672.hp1199371, r := 587581, t := 1197838, hrt := by decide, hc1 := Block92672.hc11199371, hpExp := Block92672.hpExp1199371, ht := by decide },
  { original := ⟨92705, by norm_num⟩, p := 1199389, hp := Block92672.hp1199389, r := 929952, t := 5787, hrt := by decide, hc1 := Block92672.hc11199389, hpExp := Block92672.hpExp1199389, ht := by decide },
  { original := ⟨92706, by norm_num⟩, p := 1199423, hp := Block92672.hp1199423, r := 11904, t := 1091668, hrt := by decide, hc1 := Block92672.hc11199423, hpExp := Block92672.hpExp1199423, ht := by decide },
  { original := ⟨92707, by norm_num⟩, p := 1199441, hp := Block92672.hp1199441, r := 947914, t := 223435, hrt := by decide, hc1 := Block92672.hc11199441, hpExp := Block92672.hpExp1199441, ht := by decide },
  { original := ⟨92708, by norm_num⟩, p := 1199447, hp := Block92672.hp1199447, r := 133609, t := 940637, hrt := by decide, hc1 := Block92672.hc11199447, hpExp := Block92672.hpExp1199447, ht := by decide },
  { original := ⟨92709, by norm_num⟩, p := 1199459, hp := Block92672.hp1199459, r := 212789, t := 811882, hrt := by decide, hc1 := Block92672.hc11199459, hpExp := Block92672.hpExp1199459, ht := by decide },
  { original := ⟨92710, by norm_num⟩, p := 1199461, hp := Block92672.hp1199461, r := 75940, t := 78180, hrt := by decide, hc1 := Block92672.hc11199461, hpExp := Block92672.hpExp1199461, ht := by decide },
  { original := ⟨92711, by norm_num⟩, p := 1199491, hp := Block92672.hp1199491, r := 10898, t := 973051, hrt := by decide, hc1 := Block92672.hc11199491, hpExp := Block92672.hpExp1199491, ht := by decide },
  { original := ⟨92712, by norm_num⟩, p := 1199491, hp := Block92672.hp1199491, r := 611168, t := 851934, hrt := by decide, hc1 := Block92672.hc11199491, hpExp := Block92672.hpExp1199491, ht := by decide },
  { original := ⟨92713, by norm_num⟩, p := 1199491, hp := Block92672.hp1199491, r := 703123, t := 573997, hrt := by decide, hc1 := Block92672.hc11199491, hpExp := Block92672.hpExp1199491, ht := by decide },
  { original := ⟨92714, by norm_num⟩, p := 1199507, hp := Block92672.hp1199507, r := 491632, t := 709613, hrt := by decide, hc1 := Block92672.hc11199507, hpExp := Block92672.hpExp1199507, ht := by decide },
  { original := ⟨92715, by norm_num⟩, p := 1199509, hp := Block92672.hp1199509, r := 642968, t := 1029043, hrt := by decide, hc1 := Block92672.hc11199509, hpExp := Block92672.hpExp1199509, ht := by decide },
  { original := ⟨92716, by norm_num⟩, p := 1199521, hp := Block92672.hp1199521, r := 1077589, t := 395113, hrt := by decide, hc1 := Block92672.hc11199521, hpExp := Block92672.hpExp1199521, ht := by decide },
  { original := ⟨92717, by norm_num⟩, p := 1199587, hp := Block92672.hp1199587, r := 63857, t := 895320, hrt := by decide, hc1 := Block92672.hc11199587, hpExp := Block92672.hpExp1199587, ht := by decide },
  { original := ⟨92718, by norm_num⟩, p := 1199591, hp := Block92672.hp1199591, r := 137270, t := 437013, hrt := by decide, hc1 := Block92672.hc11199591, hpExp := Block92672.hpExp1199591, ht := by decide },
  { original := ⟨92719, by norm_num⟩, p := 1199591, hp := Block92672.hp1199591, r := 308110, t := 442008, hrt := by decide, hc1 := Block92672.hc11199591, hpExp := Block92672.hpExp1199591, ht := by decide },
  { original := ⟨92720, by norm_num⟩, p := 1199591, hp := Block92672.hp1199591, r := 451096, t := 320570, hrt := by decide, hc1 := Block92672.hc11199591, hpExp := Block92672.hpExp1199591, ht := by decide },
  { original := ⟨92721, by norm_num⟩, p := 1199623, hp := Block92672.hp1199623, r := 1160769, t := 104612, hrt := by decide, hc1 := Block92672.hc11199623, hpExp := Block92672.hpExp1199623, ht := by decide },
  { original := ⟨92722, by norm_num⟩, p := 1199629, hp := Block92672.hp1199629, r := 742217, t := 975581, hrt := by decide, hc1 := Block92672.hc11199629, hpExp := Block92672.hpExp1199629, ht := by decide },
  { original := ⟨92723, by norm_num⟩, p := 1199659, hp := Block92672.hp1199659, r := 945956, t := 904101, hrt := by decide, hc1 := Block92672.hc11199659, hpExp := Block92672.hpExp1199659, ht := by decide },
  { original := ⟨92724, by norm_num⟩, p := 1199663, hp := Block92672.hp1199663, r := 273670, t := 1075578, hrt := by decide, hc1 := Block92672.hc11199663, hpExp := Block92672.hpExp1199663, ht := by decide },
  { original := ⟨92725, by norm_num⟩, p := 1199689, hp := Block92672.hp1199689, r := 327505, t := 841972, hrt := by decide, hc1 := Block92672.hc11199689, hpExp := Block92672.hpExp1199689, ht := by decide },
  { original := ⟨92726, by norm_num⟩, p := 1199699, hp := Block92672.hp1199699, r := 597430, t := 234435, hrt := by decide, hc1 := Block92672.hc11199699, hpExp := Block92672.hpExp1199699, ht := by decide },
  { original := ⟨92727, by norm_num⟩, p := 1199699, hp := Block92672.hp1199699, r := 965775, t := 701098, hrt := by decide, hc1 := Block92672.hc11199699, hpExp := Block92672.hpExp1199699, ht := by decide },
  { original := ⟨92728, by norm_num⟩, p := 1199699, hp := Block92672.hp1199699, r := 1034866, t := 264166, hrt := by decide, hc1 := Block92672.hc11199699, hpExp := Block92672.hpExp1199699, ht := by decide },
  { original := ⟨92729, by norm_num⟩, p := 1199711, hp := Block92672.hp1199711, r := 315506, t := 160652, hrt := by decide, hc1 := Block92672.hc11199711, hpExp := Block92672.hpExp1199711, ht := by decide },
  { original := ⟨92730, by norm_num⟩, p := 1199767, hp := Block92672.hp1199767, r := 801305, t := 316246, hrt := by decide, hc1 := Block92672.hc11199767, hpExp := Block92672.hpExp1199767, ht := by decide },
  { original := ⟨92731, by norm_num⟩, p := 1199777, hp := Block92672.hp1199777, r := 652177, t := 999491, hrt := by decide, hc1 := Block92672.hc11199777, hpExp := Block92672.hpExp1199777, ht := by decide },
  { original := ⟨92732, by norm_num⟩, p := 1199789, hp := Block92672.hp1199789, r := 344221, t := 495261, hrt := by decide, hc1 := Block92672.hc11199789, hpExp := Block92672.hpExp1199789, ht := by decide },
  { original := ⟨92733, by norm_num⟩, p := 1199789, hp := Block92672.hp1199789, r := 362148, t := 649298, hrt := by decide, hc1 := Block92672.hc11199789, hpExp := Block92672.hpExp1199789, ht := by decide },
  { original := ⟨92734, by norm_num⟩, p := 1199789, hp := Block92672.hp1199789, r := 668064, t := 55230, hrt := by decide, hc1 := Block92672.hc11199789, hpExp := Block92672.hpExp1199789, ht := by decide },
  { original := ⟨92735, by norm_num⟩, p := 1199813, hp := Block92672.hp1199813, r := 683473, t := 974414, hrt := by decide, hc1 := Block92672.hc11199813, hpExp := Block92672.hpExp1199813, ht := by decide },
  { original := ⟨92736, by norm_num⟩, p := 1199833, hp := Block92672.hp1199833, r := 312434, t := 820234, hrt := by decide, hc1 := Block92672.hc11199833, hpExp := Block92672.hpExp1199833, ht := by decide },
  { original := ⟨92737, by norm_num⟩, p := 1199851, hp := Block92672.hp1199851, r := 1012636, t := 434179, hrt := by decide, hc1 := Block92672.hc11199851, hpExp := Block92672.hpExp1199851, ht := by decide },
  { original := ⟨92738, by norm_num⟩, p := 1199857, hp := Block92672.hp1199857, r := 431128, t := 42313, hrt := by decide, hc1 := Block92672.hc11199857, hpExp := Block92672.hpExp1199857, ht := by decide },
  { original := ⟨92739, by norm_num⟩, p := 1199899, hp := Block92672.hp1199899, r := 273475, t := 503262, hrt := by decide, hc1 := Block92672.hc11199899, hpExp := Block92672.hpExp1199899, ht := by decide },
  { original := ⟨92740, by norm_num⟩, p := 1199923, hp := Block92672.hp1199923, r := 88466, t := 493385, hrt := by decide, hc1 := Block92672.hc11199923, hpExp := Block92672.hpExp1199923, ht := by decide },
  { original := ⟨92741, by norm_num⟩, p := 1199923, hp := Block92672.hp1199923, r := 140505, t := 58150, hrt := by decide, hc1 := Block92672.hc11199923, hpExp := Block92672.hpExp1199923, ht := by decide },
  { original := ⟨92742, by norm_num⟩, p := 1199923, hp := Block92672.hp1199923, r := 624147, t := 648388, hrt := by decide, hc1 := Block92672.hc11199923, hpExp := Block92672.hpExp1199923, ht := by decide },
  { original := ⟨92743, by norm_num⟩, p := 1199929, hp := Block92672.hp1199929, r := 639328, t := 534524, hrt := by decide, hc1 := Block92672.hc11199929, hpExp := Block92672.hpExp1199929, ht := by decide },
  { original := ⟨92744, by norm_num⟩, p := 1199953, hp := Block92672.hp1199953, r := 963856, t := 634850, hrt := by decide, hc1 := Block92672.hc11199953, hpExp := Block92672.hpExp1199953, ht := by decide },
  { original := ⟨92745, by norm_num⟩, p := 1199993, hp := Block92672.hp1199993, r := 918430, t := 278354, hrt := by decide, hc1 := Block92672.hc11199993, hpExp := Block92672.hpExp1199993, ht := by decide },
  { original := ⟨92746, by norm_num⟩, p := 1199999, hp := Block92672.hp1199999, r := 1185710, t := 1011329, hrt := by decide, hc1 := Block92672.hc11199999, hpExp := Block92672.hpExp1199999, ht := by decide },
  { original := ⟨92747, by norm_num⟩, p := 1200007, hp := Block92672.hp1200007, r := 944891, t := 1145409, hrt := by decide, hc1 := Block92672.hc11200007, hpExp := Block92672.hpExp1200007, ht := by decide },
  { original := ⟨92748, by norm_num⟩, p := 1200007, hp := Block92672.hp1200007, r := 998958, t := 531754, hrt := by decide, hc1 := Block92672.hc11200007, hpExp := Block92672.hpExp1200007, ht := by decide },
  { original := ⟨92749, by norm_num⟩, p := 1200007, hp := Block92672.hp1200007, r := 1010167, t := 722851, hrt := by decide, hc1 := Block92672.hc11200007, hpExp := Block92672.hpExp1200007, ht := by decide },
  { original := ⟨92750, by norm_num⟩, p := 1200083, hp := Block92672.hp1200083, r := 830557, t := 592338, hrt := by decide, hc1 := Block92672.hc11200083, hpExp := Block92672.hpExp1200083, ht := by decide },
  { original := ⟨92751, by norm_num⟩, p := 1200109, hp := Block92672.hp1200109, r := 14608, t := 698070, hrt := by decide, hc1 := Block92672.hc11200109, hpExp := Block92672.hpExp1200109, ht := by decide },
  { original := ⟨92752, by norm_num⟩, p := 1200139, hp := Block92672.hp1200139, r := 198581, t := 1067233, hrt := by decide, hc1 := Block92672.hc11200139, hpExp := Block92672.hpExp1200139, ht := by decide },
  { original := ⟨92753, by norm_num⟩, p := 1200161, hp := Block92672.hp1200161, r := 360937, t := 660856, hrt := by decide, hc1 := Block92672.hc11200161, hpExp := Block92672.hpExp1200161, ht := by decide },
  { original := ⟨92754, by norm_num⟩, p := 1200187, hp := Block92672.hp1200187, r := 483902, t := 638205, hrt := by decide, hc1 := Block92672.hc11200187, hpExp := Block92672.hpExp1200187, ht := by decide },
  { original := ⟨92755, by norm_num⟩, p := 1200191, hp := Block92672.hp1200191, r := 436735, t := 1129551, hrt := by decide, hc1 := Block92672.hc11200191, hpExp := Block92672.hpExp1200191, ht := by decide },
  { original := ⟨92756, by norm_num⟩, p := 1200307, hp := Block92672.hp1200307, r := 92231, t := 417429, hrt := by decide, hc1 := Block92672.hc11200307, hpExp := Block92672.hpExp1200307, ht := by decide },
  { original := ⟨92757, by norm_num⟩, p := 1200307, hp := Block92672.hp1200307, r := 456354, t := 92997, hrt := by decide, hc1 := Block92672.hc11200307, hpExp := Block92672.hpExp1200307, ht := by decide },
  { original := ⟨92758, by norm_num⟩, p := 1200307, hp := Block92672.hp1200307, r := 1102733, t := 689881, hrt := by decide, hc1 := Block92672.hc11200307, hpExp := Block92672.hpExp1200307, ht := by decide },
  { original := ⟨92759, by norm_num⟩, p := 1200313, hp := Block92672.hp1200313, r := 368299, t := 386331, hrt := by decide, hc1 := Block92672.hc11200313, hpExp := Block92672.hpExp1200313, ht := by decide },
  { original := ⟨92760, by norm_num⟩, p := 1200313, hp := Block92672.hp1200313, r := 900422, t := 753748, hrt := by decide, hc1 := Block92672.hc11200313, hpExp := Block92672.hpExp1200313, ht := by decide },
  { original := ⟨92761, by norm_num⟩, p := 1200313, hp := Block92672.hp1200313, r := 1189102, t := 60234, hrt := by decide, hc1 := Block92672.hc11200313, hpExp := Block92672.hpExp1200313, ht := by decide },
  { original := ⟨92762, by norm_num⟩, p := 1200341, hp := Block92672.hp1200341, r := 962904, t := 871134, hrt := by decide, hc1 := Block92672.hc11200341, hpExp := Block92672.hpExp1200341, ht := by decide },
  { original := ⟨92763, by norm_num⟩, p := 1200361, hp := Block92672.hp1200361, r := 271853, t := 500672, hrt := by decide, hc1 := Block92672.hc11200361, hpExp := Block92672.hpExp1200361, ht := by decide },
  { original := ⟨92764, by norm_num⟩, p := 1200361, hp := Block92672.hp1200361, r := 294902, t := 401694, hrt := by decide, hc1 := Block92672.hc11200361, hpExp := Block92672.hpExp1200361, ht := by decide },
  { original := ⟨92765, by norm_num⟩, p := 1200361, hp := Block92672.hp1200361, r := 912682, t := 297995, hrt := by decide, hc1 := Block92672.hc11200361, hpExp := Block92672.hpExp1200361, ht := by decide },
  { original := ⟨92766, by norm_num⟩, p := 1200377, hp := Block92672.hp1200377, r := 34901, t := 963970, hrt := by decide, hc1 := Block92672.hc11200377, hpExp := Block92672.hpExp1200377, ht := by decide },
  { original := ⟨92767, by norm_num⟩, p := 1200377, hp := Block92672.hp1200377, r := 36523, t := 499785, hrt := by decide, hc1 := Block92672.hc11200377, hpExp := Block92672.hpExp1200377, ht := by decide },
  { original := ⟨92768, by norm_num⟩, p := 1200377, hp := Block92672.hp1200377, r := 59107, t := 936999, hrt := by decide, hc1 := Block92672.hc11200377, hpExp := Block92672.hpExp1200377, ht := by decide },
  { original := ⟨92769, by norm_num⟩, p := 1200383, hp := Block92672.hp1200383, r := 100794, t := 1170642, hrt := by decide, hc1 := Block92672.hc11200383, hpExp := Block92672.hpExp1200383, ht := by decide },
  { original := ⟨92770, by norm_num⟩, p := 1200383, hp := Block92672.hp1200383, r := 221545, t := 357383, hrt := by decide, hc1 := Block92672.hc11200383, hpExp := Block92672.hpExp1200383, ht := by decide },
  { original := ⟨92771, by norm_num⟩, p := 1200383, hp := Block92672.hp1200383, r := 861035, t := 872741, hrt := by decide, hc1 := Block92672.hc11200383, hpExp := Block92672.hpExp1200383, ht := by decide },
  { original := ⟨92772, by norm_num⟩, p := 1200403, hp := Block92672.hp1200403, r := 649065, t := 297905, hrt := by decide, hc1 := Block92672.hc11200403, hpExp := Block92672.hpExp1200403, ht := by decide },
  { original := ⟨92773, by norm_num⟩, p := 1200491, hp := Block92672.hp1200491, r := 1053387, t := 794969, hrt := by decide, hc1 := Block92672.hc11200491, hpExp := Block92672.hpExp1200491, ht := by decide },
  { original := ⟨92774, by norm_num⟩, p := 1200509, hp := Block92672.hp1200509, r := 760434, t := 970987, hrt := by decide, hc1 := Block92672.hc11200509, hpExp := Block92672.hpExp1200509, ht := by decide },
  { original := ⟨92775, by norm_num⟩, p := 1200509, hp := Block92672.hp1200509, r := 862626, t := 428603, hrt := by decide, hc1 := Block92672.hc11200509, hpExp := Block92672.hpExp1200509, ht := by decide },
  { original := ⟨92776, by norm_num⟩, p := 1200509, hp := Block92672.hp1200509, r := 999730, t := 1001428, hrt := by decide, hc1 := Block92672.hc11200509, hpExp := Block92672.hpExp1200509, ht := by decide },
  { original := ⟨92777, by norm_num⟩, p := 1200581, hp := Block92672.hp1200581, r := 617488, t := 595131, hrt := by decide, hc1 := Block92672.hc11200581, hpExp := Block92672.hpExp1200581, ht := by decide },
  { original := ⟨92778, by norm_num⟩, p := 1200583, hp := Block92672.hp1200583, r := 437762, t := 200648, hrt := by decide, hc1 := Block92672.hc11200583, hpExp := Block92672.hpExp1200583, ht := by decide },
  { original := ⟨92779, by norm_num⟩, p := 1200611, hp := Block92672.hp1200611, r := 418482, t := 1145497, hrt := by decide, hc1 := Block92672.hc11200611, hpExp := Block92672.hpExp1200611, ht := by decide },
  { original := ⟨92780, by norm_num⟩, p := 1200611, hp := Block92672.hp1200611, r := 520099, t := 274024, hrt := by decide, hc1 := Block92672.hc11200611, hpExp := Block92672.hpExp1200611, ht := by decide },
  { original := ⟨92781, by norm_num⟩, p := 1200611, hp := Block92672.hp1200611, r := 1069096, t := 981701, hrt := by decide, hc1 := Block92672.hc11200611, hpExp := Block92672.hpExp1200611, ht := by decide },
  { original := ⟨92782, by norm_num⟩, p := 1200673, hp := Block92672.hp1200673, r := 385981, t := 1103813, hrt := by decide, hc1 := Block92672.hc11200673, hpExp := Block92672.hpExp1200673, ht := by decide },
  { original := ⟨92783, by norm_num⟩, p := 1200691, hp := Block92672.hp1200691, r := 998732, t := 302377, hrt := by decide, hc1 := Block92672.hc11200691, hpExp := Block92672.hpExp1200691, ht := by decide },
  { original := ⟨92784, by norm_num⟩, p := 1200697, hp := Block92672.hp1200697, r := 942867, t := 844200, hrt := by decide, hc1 := Block92672.hc11200697, hpExp := Block92672.hpExp1200697, ht := by decide },
  { original := ⟨92785, by norm_num⟩, p := 1200701, hp := Block92672.hp1200701, r := 770061, t := 455347, hrt := by decide, hc1 := Block92672.hc11200701, hpExp := Block92672.hpExp1200701, ht := by decide },
  { original := ⟨92786, by norm_num⟩, p := 1200739, hp := Block92672.hp1200739, r := 9929, t := 295306, hrt := by decide, hc1 := Block92672.hc11200739, hpExp := Block92672.hpExp1200739, ht := by decide },
  { original := ⟨92787, by norm_num⟩, p := 1200739, hp := Block92672.hp1200739, r := 227720, t := 913657, hrt := by decide, hc1 := Block92672.hc11200739, hpExp := Block92672.hpExp1200739, ht := by decide },
  { original := ⟨92788, by norm_num⟩, p := 1200739, hp := Block92672.hp1200739, r := 444976, t := 1192515, hrt := by decide, hc1 := Block92672.hc11200739, hpExp := Block92672.hpExp1200739, ht := by decide },
  { original := ⟨92789, by norm_num⟩, p := 1200751, hp := Block92672.hp1200751, r := 421548, t := 315889, hrt := by decide, hc1 := Block92672.hc11200751, hpExp := Block92672.hpExp1200751, ht := by decide },
  { original := ⟨92790, by norm_num⟩, p := 1200779, hp := Block92672.hp1200779, r := 515269, t := 1148394, hrt := by decide, hc1 := Block92672.hc11200779, hpExp := Block92672.hpExp1200779, ht := by decide },
  { original := ⟨92791, by norm_num⟩, p := 1200799, hp := Block92672.hp1200799, r := 742669, t := 267005, hrt := by decide, hc1 := Block92672.hc11200799, hpExp := Block92672.hpExp1200799, ht := by decide },
  { original := ⟨92792, by norm_num⟩, p := 1200799, hp := Block92672.hp1200799, r := 790495, t := 512968, hrt := by decide, hc1 := Block92672.hc11200799, hpExp := Block92672.hpExp1200799, ht := by decide },
  { original := ⟨92793, by norm_num⟩, p := 1200799, hp := Block92672.hp1200799, r := 854997, t := 420826, hrt := by decide, hc1 := Block92672.hc11200799, hpExp := Block92672.hpExp1200799, ht := by decide },
  { original := ⟨92794, by norm_num⟩, p := 1200809, hp := Block92672.hp1200809, r := 626818, t := 890031, hrt := by decide, hc1 := Block92672.hc11200809, hpExp := Block92672.hpExp1200809, ht := by decide },
  { original := ⟨92795, by norm_num⟩, p := 1200811, hp := Block92672.hp1200811, r := 617466, t := 86705, hrt := by decide, hc1 := Block92672.hc11200811, hpExp := Block92672.hpExp1200811, ht := by decide },
  { original := ⟨92796, by norm_num⟩, p := 1200833, hp := Block92672.hp1200833, r := 83706, t := 156957, hrt := by decide, hc1 := Block92672.hc11200833, hpExp := Block92672.hpExp1200833, ht := by decide },
  { original := ⟨92797, by norm_num⟩, p := 1200833, hp := Block92672.hp1200833, r := 309647, t := 435545, hrt := by decide, hc1 := Block92672.hc11200833, hpExp := Block92672.hpExp1200833, ht := by decide },
  { original := ⟨92798, by norm_num⟩, p := 1200833, hp := Block92672.hp1200833, r := 1054352, t := 608331, hrt := by decide, hc1 := Block92672.hc11200833, hpExp := Block92672.hpExp1200833, ht := by decide },
  { original := ⟨92799, by norm_num⟩, p := 1200883, hp := Block92672.hp1200883, r := 479201, t := 1008164, hrt := by decide, hc1 := Block92672.hc11200883, hpExp := Block92672.hpExp1200883, ht := by decide },
  { original := ⟨92800, by norm_num⟩, p := 1200889, hp := Block92672.hp1200889, r := 372534, t := 739050, hrt := by decide, hc1 := Block92672.hc11200889, hpExp := Block92672.hpExp1200889, ht := by decide },
  { original := ⟨92801, by norm_num⟩, p := 1200929, hp := Block92672.hp1200929, r := 662137, t := 434601, hrt := by decide, hc1 := Block92672.hc11200929, hpExp := Block92672.hpExp1200929, ht := by decide },
  { original := ⟨92802, by norm_num⟩, p := 1200937, hp := Block92672.hp1200937, r := 955410, t := 1145444, hrt := by decide, hc1 := Block92672.hc11200937, hpExp := Block92672.hpExp1200937, ht := by decide },
  { original := ⟨92803, by norm_num⟩, p := 1200959, hp := Block92672.hp1200959, r := 754421, t := 337375, hrt := by decide, hc1 := Block92672.hc11200959, hpExp := Block92672.hpExp1200959, ht := by decide },
  { original := ⟨92804, by norm_num⟩, p := 1200989, hp := Block92672.hp1200989, r := 732780, t := 310599, hrt := by decide, hc1 := Block92672.hc11200989, hpExp := Block92672.hpExp1200989, ht := by decide },
  { original := ⟨92805, by norm_num⟩, p := 1201001, hp := Block92672.hp1201001, r := 999045, t := 72038, hrt := by decide, hc1 := Block92672.hc11201001, hpExp := Block92672.hpExp1201001, ht := by decide },
  { original := ⟨92806, by norm_num⟩, p := 1201003, hp := Block92672.hp1201003, r := 4656, t := 148786, hrt := by decide, hc1 := Block92672.hc11201003, hpExp := Block92672.hpExp1201003, ht := by decide },
  { original := ⟨92807, by norm_num⟩, p := 1201003, hp := Block92672.hp1201003, r := 551155, t := 1191158, hrt := by decide, hc1 := Block92672.hc11201003, hpExp := Block92672.hpExp1201003, ht := by decide },
  { original := ⟨92808, by norm_num⟩, p := 1201003, hp := Block92672.hp1201003, r := 775790, t := 1062062, hrt := by decide, hc1 := Block92672.hc11201003, hpExp := Block92672.hpExp1201003, ht := by decide },
  { original := ⟨92809, by norm_num⟩, p := 1201019, hp := Block92672.hp1201019, r := 271030, t := 878025, hrt := by decide, hc1 := Block92672.hc11201019, hpExp := Block92672.hpExp1201019, ht := by decide },
  { original := ⟨92810, by norm_num⟩, p := 1201021, hp := Block92672.hp1201021, r := 614457, t := 517114, hrt := by decide, hc1 := Block92672.hc11201021, hpExp := Block92672.hpExp1201021, ht := by decide },
  { original := ⟨92811, by norm_num⟩, p := 1201027, hp := Block92672.hp1201027, r := 582476, t := 474917, hrt := by decide, hc1 := Block92672.hc11201027, hpExp := Block92672.hpExp1201027, ht := by decide },
  { original := ⟨92812, by norm_num⟩, p := 1201043, hp := Block92672.hp1201043, r := 708809, t := 429095, hrt := by decide, hc1 := Block92672.hc11201043, hpExp := Block92672.hpExp1201043, ht := by decide },
  { original := ⟨92813, by norm_num⟩, p := 1201049, hp := Block92672.hp1201049, r := 122799, t := 428411, hrt := by decide, hc1 := Block92672.hc11201049, hpExp := Block92672.hpExp1201049, ht := by decide },
  { original := ⟨92814, by norm_num⟩, p := 1201049, hp := Block92672.hp1201049, r := 330563, t := 1022892, hrt := by decide, hc1 := Block92672.hc11201049, hpExp := Block92672.hpExp1201049, ht := by decide },
  { original := ⟨92815, by norm_num⟩, p := 1201049, hp := Block92672.hp1201049, r := 765141, t := 950795, hrt := by decide, hc1 := Block92672.hc11201049, hpExp := Block92672.hpExp1201049, ht := by decide },
  { original := ⟨92816, by norm_num⟩, p := 1201061, hp := Block92672.hp1201061, r := 78712, t := 672450, hrt := by decide, hc1 := Block92672.hc11201061, hpExp := Block92672.hpExp1201061, ht := by decide },
  { original := ⟨92817, by norm_num⟩, p := 1201073, hp := Block92672.hp1201073, r := 192496, t := 938128, hrt := by decide, hc1 := Block92672.hc11201073, hpExp := Block92672.hpExp1201073, ht := by decide },
  { original := ⟨92818, by norm_num⟩, p := 1201073, hp := Block92672.hp1201073, r := 213361, t := 666505, hrt := by decide, hc1 := Block92672.hc11201073, hpExp := Block92672.hpExp1201073, ht := by decide },
  { original := ⟨92819, by norm_num⟩, p := 1201073, hp := Block92672.hp1201073, r := 853971, t := 797513, hrt := by decide, hc1 := Block92672.hc11201073, hpExp := Block92672.hpExp1201073, ht := by decide },
  { original := ⟨92820, by norm_num⟩, p := 1201087, hp := Block92672.hp1201087, r := 1006033, t := 650119, hrt := by decide, hc1 := Block92672.hc11201087, hpExp := Block92672.hpExp1201087, ht := by decide },
  { original := ⟨92821, by norm_num⟩, p := 1201097, hp := Block92672.hp1201097, r := 855379, t := 1099237, hrt := by decide, hc1 := Block92672.hc11201097, hpExp := Block92672.hpExp1201097, ht := by decide },
  { original := ⟨92822, by norm_num⟩, p := 1201103, hp := Block92672.hp1201103, r := 1115914, t := 465643, hrt := by decide, hc1 := Block92672.hc11201103, hpExp := Block92672.hpExp1201103, ht := by decide },
  { original := ⟨92823, by norm_num⟩, p := 1201141, hp := Block92672.hp1201141, r := 912284, t := 1194335, hrt := by decide, hc1 := Block92672.hc11201141, hpExp := Block92672.hpExp1201141, ht := by decide },
  { original := ⟨92824, by norm_num⟩, p := 1201153, hp := Block92672.hp1201153, r := 235694, t := 11182, hrt := by decide, hc1 := Block92672.hc11201153, hpExp := Block92672.hpExp1201153, ht := by decide },
  { original := ⟨92825, by norm_num⟩, p := 1201171, hp := Block92672.hp1201171, r := 645598, t := 144094, hrt := by decide, hc1 := Block92672.hc11201171, hpExp := Block92672.hpExp1201171, ht := by decide },
  { original := ⟨92826, by norm_num⟩, p := 1201183, hp := Block92672.hp1201183, r := 70022, t := 864918, hrt := by decide, hc1 := Block92672.hc11201183, hpExp := Block92672.hpExp1201183, ht := by decide },
  { original := ⟨92827, by norm_num⟩, p := 1201183, hp := Block92672.hp1201183, r := 560041, t := 4098, hrt := by decide, hc1 := Block92672.hc11201183, hpExp := Block92672.hpExp1201183, ht := by decide },
  { original := ⟨92828, by norm_num⟩, p := 1201183, hp := Block92672.hp1201183, r := 1106899, t := 332167, hrt := by decide, hc1 := Block92672.hc11201183, hpExp := Block92672.hpExp1201183, ht := by decide },
  { original := ⟨92829, by norm_num⟩, p := 1201201, hp := Block92672.hp1201201, r := 78207, t := 554864, hrt := by decide, hc1 := Block92672.hc11201201, hpExp := Block92672.hpExp1201201, ht := by decide },
  { original := ⟨92830, by norm_num⟩, p := 1201201, hp := Block92672.hp1201201, r := 193531, t := 536171, hrt := by decide, hc1 := Block92672.hc11201201, hpExp := Block92672.hpExp1201201, ht := by decide },
  { original := ⟨92831, by norm_num⟩, p := 1201201, hp := Block92672.hp1201201, r := 585357, t := 110166, hrt := by decide, hc1 := Block92672.hc11201201, hpExp := Block92672.hpExp1201201, ht := by decide },
  { original := ⟨92832, by norm_num⟩, p := 1201217, hp := Block92672.hp1201217, r := 449742, t := 608957, hrt := by decide, hc1 := Block92672.hc11201217, hpExp := Block92672.hpExp1201217, ht := by decide },
  { original := ⟨92833, by norm_num⟩, p := 1201217, hp := Block92672.hp1201217, r := 459176, t := 863456, hrt := by decide, hc1 := Block92672.hc11201217, hpExp := Block92672.hpExp1201217, ht := by decide },
  { original := ⟨92834, by norm_num⟩, p := 1201217, hp := Block92672.hp1201217, r := 1040689, t := 930021, hrt := by decide, hc1 := Block92672.hc11201217, hpExp := Block92672.hpExp1201217, ht := by decide },
  { original := ⟨92835, by norm_num⟩, p := 1201229, hp := Block92672.hp1201229, r := 158372, t := 722233, hrt := by decide, hc1 := Block92672.hc11201229, hpExp := Block92672.hpExp1201229, ht := by decide },
  { original := ⟨92836, by norm_num⟩, p := 1201229, hp := Block92672.hp1201229, r := 827905, t := 556739, hrt := by decide, hc1 := Block92672.hc11201229, hpExp := Block92672.hpExp1201229, ht := by decide },
  { original := ⟨92837, by norm_num⟩, p := 1201229, hp := Block92672.hp1201229, r := 1055496, t := 1123486, hrt := by decide, hc1 := Block92672.hc11201229, hpExp := Block92672.hpExp1201229, ht := by decide },
  { original := ⟨92838, by norm_num⟩, p := 1201241, hp := Block92672.hp1201241, r := 296867, t := 929539, hrt := by decide, hc1 := Block92672.hc11201241, hpExp := Block92672.hpExp1201241, ht := by decide },
  { original := ⟨92839, by norm_num⟩, p := 1201241, hp := Block92672.hp1201241, r := 860689, t := 41358, hrt := by decide, hc1 := Block92672.hc11201241, hpExp := Block92672.hpExp1201241, ht := by decide },
  { original := ⟨92840, by norm_num⟩, p := 1201241, hp := Block92672.hp1201241, r := 867487, t := 230344, hrt := by decide, hc1 := Block92672.hc11201241, hpExp := Block92672.hpExp1201241, ht := by decide },
  { original := ⟨92841, by norm_num⟩, p := 1201247, hp := Block92672.hp1201247, r := 754405, t := 241598, hrt := by decide, hc1 := Block92672.hc11201247, hpExp := Block92672.hpExp1201247, ht := by decide },
  { original := ⟨92842, by norm_num⟩, p := 1201261, hp := Block92672.hp1201261, r := 233567, t := 278522, hrt := by decide, hc1 := Block92672.hc11201261, hpExp := Block92672.hpExp1201261, ht := by decide },
  { original := ⟨92843, by norm_num⟩, p := 1201261, hp := Block92672.hp1201261, r := 431723, t := 1161857, hrt := by decide, hc1 := Block92672.hc11201261, hpExp := Block92672.hpExp1201261, ht := by decide },
  { original := ⟨92844, by norm_num⟩, p := 1201261, hp := Block92672.hp1201261, r := 731081, t := 962143, hrt := by decide, hc1 := Block92672.hc11201261, hpExp := Block92672.hpExp1201261, ht := by decide },
  { original := ⟨92845, by norm_num⟩, p := 1201283, hp := Block92672.hp1201283, r := 121204, t := 809790, hrt := by decide, hc1 := Block92672.hc11201283, hpExp := Block92672.hpExp1201283, ht := by decide },
  { original := ⟨92846, by norm_num⟩, p := 1201283, hp := Block92672.hp1201283, r := 420859, t := 413898, hrt := by decide, hc1 := Block92672.hc11201283, hpExp := Block92672.hpExp1201283, ht := by decide },
  { original := ⟨92847, by norm_num⟩, p := 1201283, hp := Block92672.hp1201283, r := 995602, t := 1178878, hrt := by decide, hc1 := Block92672.hc11201283, hpExp := Block92672.hpExp1201283, ht := by decide },
  { original := ⟨92848, by norm_num⟩, p := 1201307, hp := Block92672.hp1201307, r := 342827, t := 925021, hrt := by decide, hc1 := Block92672.hc11201307, hpExp := Block92672.hpExp1201307, ht := by decide },
  { original := ⟨92849, by norm_num⟩, p := 1201307, hp := Block92672.hp1201307, r := 423590, t := 1029082, hrt := by decide, hc1 := Block92672.hc11201307, hpExp := Block92672.hpExp1201307, ht := by decide },
  { original := ⟨92850, by norm_num⟩, p := 1201307, hp := Block92672.hp1201307, r := 440475, t := 448511, hrt := by decide, hc1 := Block92672.hc11201307, hpExp := Block92672.hpExp1201307, ht := by decide },
  { original := ⟨92851, by norm_num⟩, p := 1201309, hp := Block92672.hp1201309, r := 613618, t := 558505, hrt := by decide, hc1 := Block92672.hc11201309, hpExp := Block92672.hpExp1201309, ht := by decide },
  { original := ⟨92852, by norm_num⟩, p := 1201327, hp := Block92672.hp1201327, r := 36557, t := 1036377, hrt := by decide, hc1 := Block92672.hc11201327, hpExp := Block92672.hpExp1201327, ht := by decide },
  { original := ⟨92853, by norm_num⟩, p := 1201337, hp := Block92672.hp1201337, r := 486394, t := 303716, hrt := by decide, hc1 := Block92672.hc11201337, hpExp := Block92672.hpExp1201337, ht := by decide },
  { original := ⟨92854, by norm_num⟩, p := 1201381, hp := Block92672.hp1201381, r := 339846, t := 544588, hrt := by decide, hc1 := Block92672.hc11201381, hpExp := Block92672.hpExp1201381, ht := by decide },
  { original := ⟨92855, by norm_num⟩, p := 1201381, hp := Block92672.hp1201381, r := 512979, t := 1192058, hrt := by decide, hc1 := Block92672.hc11201381, hpExp := Block92672.hpExp1201381, ht := by decide },
  { original := ⟨92856, by norm_num⟩, p := 1201381, hp := Block92672.hp1201381, r := 1167046, t := 666116, hrt := by decide, hc1 := Block92672.hc11201381, hpExp := Block92672.hpExp1201381, ht := by decide },
  { original := ⟨92857, by norm_num⟩, p := 1201439, hp := Block92672.hp1201439, r := 1000827, t := 806172, hrt := by decide, hc1 := Block92672.hc11201439, hpExp := Block92672.hpExp1201439, ht := by decide },
  { original := ⟨92858, by norm_num⟩, p := 1201469, hp := Block92672.hp1201469, r := 143521, t := 277819, hrt := by decide, hc1 := Block92672.hc11201469, hpExp := Block92672.hpExp1201469, ht := by decide },
  { original := ⟨92859, by norm_num⟩, p := 1201469, hp := Block92672.hp1201469, r := 452188, t := 491741, hrt := by decide, hc1 := Block92672.hc11201469, hpExp := Block92672.hpExp1201469, ht := by decide },
  { original := ⟨92860, by norm_num⟩, p := 1201469, hp := Block92672.hp1201469, r := 521206, t := 431909, hrt := by decide, hc1 := Block92672.hc11201469, hpExp := Block92672.hpExp1201469, ht := by decide },
  { original := ⟨92861, by norm_num⟩, p := 1201489, hp := Block92672.hp1201489, r := 683730, t := 722390, hrt := by decide, hc1 := Block92672.hc11201489, hpExp := Block92672.hpExp1201489, ht := by decide },
  { original := ⟨92862, by norm_num⟩, p := 1201489, hp := Block92672.hp1201489, r := 933946, t := 149953, hrt := by decide, hc1 := Block92672.hc11201489, hpExp := Block92672.hpExp1201489, ht := by decide },
  { original := ⟨92863, by norm_num⟩, p := 1201489, hp := Block92672.hp1201489, r := 952232, t := 329146, hrt := by decide, hc1 := Block92672.hc11201489, hpExp := Block92672.hpExp1201489, ht := by decide },
  { original := ⟨92864, by norm_num⟩, p := 1201513, hp := Block92672.hp1201513, r := 113551, t := 617331, hrt := by decide, hc1 := Block92672.hc11201513, hpExp := Block92672.hpExp1201513, ht := by decide },
  { original := ⟨92865, by norm_num⟩, p := 1201523, hp := Block92672.hp1201523, r := 8858, t := 810054, hrt := by decide, hc1 := Block92672.hc11201523, hpExp := Block92672.hpExp1201523, ht := by decide },
  { original := ⟨92866, by norm_num⟩, p := 1201531, hp := Block92672.hp1201531, r := 1008884, t := 780081, hrt := by decide, hc1 := Block92672.hc11201531, hpExp := Block92672.hpExp1201531, ht := by decide },
  { original := ⟨92867, by norm_num⟩, p := 1201559, hp := Block92672.hp1201559, r := 902315, t := 455760, hrt := by decide, hc1 := Block92672.hc11201559, hpExp := Block92672.hpExp1201559, ht := by decide },
  { original := ⟨92868, by norm_num⟩, p := 1201567, hp := Block92672.hp1201567, r := 120440, t := 141198, hrt := by decide, hc1 := Block92672.hc11201567, hpExp := Block92672.hpExp1201567, ht := by decide },
  { original := ⟨92869, by norm_num⟩, p := 1201583, hp := Block92672.hp1201583, r := 349434, t := 257835, hrt := by decide, hc1 := Block92672.hc11201583, hpExp := Block92672.hpExp1201583, ht := by decide },
  { original := ⟨92870, by norm_num⟩, p := 1201583, hp := Block92672.hp1201583, r := 773330, t := 757088, hrt := by decide, hc1 := Block92672.hc11201583, hpExp := Block92672.hpExp1201583, ht := by decide },
  { original := ⟨92871, by norm_num⟩, p := 1201583, hp := Block92672.hp1201583, r := 1063628, t := 186660, hrt := by decide, hc1 := Block92672.hc11201583, hpExp := Block92672.hpExp1201583, ht := by decide },
  { original := ⟨92872, by norm_num⟩, p := 1201633, hp := Block92672.hp1201633, r := 832353, t := 705124, hrt := by decide, hc1 := Block92672.hc11201633, hpExp := Block92672.hpExp1201633, ht := by decide },
  { original := ⟨92873, by norm_num⟩, p := 1201687, hp := Block92672.hp1201687, r := 1182040, t := 951312, hrt := by decide, hc1 := Block92672.hc11201687, hpExp := Block92672.hpExp1201687, ht := by decide },
  { original := ⟨92874, by norm_num⟩, p := 1201691, hp := Block92672.hp1201691, r := 716091, t := 1000310, hrt := by decide, hc1 := Block92672.hc11201691, hpExp := Block92672.hpExp1201691, ht := by decide },
  { original := ⟨92875, by norm_num⟩, p := 1201703, hp := Block92672.hp1201703, r := 184393, t := 1117834, hrt := by decide, hc1 := Block92672.hc11201703, hpExp := Block92672.hpExp1201703, ht := by decide },
  { original := ⟨92876, by norm_num⟩, p := 1201703, hp := Block92672.hp1201703, r := 561527, t := 887373, hrt := by decide, hc1 := Block92672.hc11201703, hpExp := Block92672.hpExp1201703, ht := by decide },
  { original := ⟨92877, by norm_num⟩, p := 1201703, hp := Block92672.hp1201703, r := 1094370, t := 398199, hrt := by decide, hc1 := Block92672.hc11201703, hpExp := Block92672.hpExp1201703, ht := by decide },
  { original := ⟨92878, by norm_num⟩, p := 1201709, hp := Block92672.hp1201709, r := 932794, t := 294775, hrt := by decide, hc1 := Block92672.hc11201709, hpExp := Block92672.hpExp1201709, ht := by decide },
  { original := ⟨92879, by norm_num⟩, p := 1201787, hp := Block92672.hp1201787, r := 303196, t := 1047326, hrt := by decide, hc1 := Block92672.hc11201787, hpExp := Block92672.hpExp1201787, ht := by decide },
  { original := ⟨92880, by norm_num⟩, p := 1201841, hp := Block92672.hp1201841, r := 531118, t := 1183725, hrt := by decide, hc1 := Block92672.hc11201841, hpExp := Block92672.hpExp1201841, ht := by decide },
  { original := ⟨92881, by norm_num⟩, p := 1201853, hp := Block92672.hp1201853, r := 115584, t := 1062725, hrt := by decide, hc1 := Block92672.hc11201853, hpExp := Block92672.hpExp1201853, ht := by decide },
  { original := ⟨92882, by norm_num⟩, p := 1201919, hp := Block92672.hp1201919, r := 857490, t := 248285, hrt := by decide, hc1 := Block92672.hc11201919, hpExp := Block92672.hpExp1201919, ht := by decide },
  { original := ⟨92883, by norm_num⟩, p := 1201919, hp := Block92672.hp1201919, r := 1109939, t := 703776, hrt := by decide, hc1 := Block92672.hc11201919, hpExp := Block92672.hpExp1201919, ht := by decide },
  { original := ⟨92884, by norm_num⟩, p := 1201919, hp := Block92672.hp1201919, r := 1152723, t := 249858, hrt := by decide, hc1 := Block92672.hc11201919, hpExp := Block92672.hpExp1201919, ht := by decide },
  { original := ⟨92885, by norm_num⟩, p := 1201961, hp := Block92672.hp1201961, r := 192115, t := 52913, hrt := by decide, hc1 := Block92672.hc11201961, hpExp := Block92672.hpExp1201961, ht := by decide },
  { original := ⟨92886, by norm_num⟩, p := 1201969, hp := Block92672.hp1201969, r := 693507, t := 1127733, hrt := by decide, hc1 := Block92672.hc11201969, hpExp := Block92672.hpExp1201969, ht := by decide },
  { original := ⟨92887, by norm_num⟩, p := 1202027, hp := Block92672.hp1202027, r := 617192, t := 551933, hrt := by decide, hc1 := Block92672.hc11202027, hpExp := Block92672.hpExp1202027, ht := by decide },
  { original := ⟨92888, by norm_num⟩, p := 1202027, hp := Block92672.hp1202027, r := 701404, t := 266468, hrt := by decide, hc1 := Block92672.hc11202027, hpExp := Block92672.hpExp1202027, ht := by decide },
  { original := ⟨92889, by norm_num⟩, p := 1202027, hp := Block92672.hp1202027, r := 1025002, t := 383626, hrt := by decide, hc1 := Block92672.hc11202027, hpExp := Block92672.hpExp1202027, ht := by decide },
  { original := ⟨92890, by norm_num⟩, p := 1202029, hp := Block92672.hp1202029, r := 1020583, t := 532927, hrt := by decide, hc1 := Block92672.hc11202029, hpExp := Block92672.hpExp1202029, ht := by decide },
  { original := ⟨92891, by norm_num⟩, p := 1202041, hp := Block92672.hp1202041, r := 684037, t := 975048, hrt := by decide, hc1 := Block92672.hc11202041, hpExp := Block92672.hpExp1202041, ht := by decide },
  { original := ⟨92892, by norm_num⟩, p := 1202077, hp := Block92672.hp1202077, r := 1144431, t := 895709, hrt := by decide, hc1 := Block92672.hc11202077, hpExp := Block92672.hpExp1202077, ht := by decide },
  { original := ⟨92893, by norm_num⟩, p := 1202081, hp := Block92672.hp1202081, r := 166181, t := 500086, hrt := by decide, hc1 := Block92672.hc11202081, hpExp := Block92672.hpExp1202081, ht := by decide },
  { original := ⟨92894, by norm_num⟩, p := 1202081, hp := Block92672.hp1202081, r := 285172, t := 668516, hrt := by decide, hc1 := Block92672.hc11202081, hpExp := Block92672.hpExp1202081, ht := by decide },
  { original := ⟨92895, by norm_num⟩, p := 1202081, hp := Block92672.hp1202081, r := 339886, t := 33479, hrt := by decide, hc1 := Block92672.hc11202081, hpExp := Block92672.hpExp1202081, ht := by decide },
  { original := ⟨92896, by norm_num⟩, p := 1202099, hp := Block92672.hp1202099, r := 90077, t := 230152, hrt := by decide, hc1 := Block92672.hc11202099, hpExp := Block92672.hpExp1202099, ht := by decide },
  { original := ⟨92897, by norm_num⟩, p := 1202099, hp := Block92672.hp1202099, r := 1172047, t := 586544, hrt := by decide, hc1 := Block92672.hc11202099, hpExp := Block92672.hpExp1202099, ht := by decide },
  { original := ⟨92898, by norm_num⟩, p := 1202099, hp := Block92672.hp1202099, r := 1194921, t := 385403, hrt := by decide, hc1 := Block92672.hc11202099, hpExp := Block92672.hpExp1202099, ht := by decide },
  { original := ⟨92899, by norm_num⟩, p := 1202107, hp := Block92672.hp1202107, r := 910448, t := 1141375, hrt := by decide, hc1 := Block92672.hc11202107, hpExp := Block92672.hpExp1202107, ht := by decide },
  { original := ⟨92900, by norm_num⟩, p := 1202129, hp := Block92672.hp1202129, r := 793460, t := 1174376, hrt := by decide, hc1 := Block92672.hc11202129, hpExp := Block92672.hpExp1202129, ht := by decide },
  { original := ⟨92901, by norm_num⟩, p := 1202153, hp := Block92672.hp1202153, r := 36034, t := 136747, hrt := by decide, hc1 := Block92672.hc11202153, hpExp := Block92672.hpExp1202153, ht := by decide },
  { original := ⟨92902, by norm_num⟩, p := 1202183, hp := Block92672.hp1202183, r := 143087, t := 180142, hrt := by decide, hc1 := Block92672.hc11202183, hpExp := Block92672.hpExp1202183, ht := by decide },
  { original := ⟨92903, by norm_num⟩, p := 1202219, hp := Block92672.hp1202219, r := 57415, t := 566330, hrt := by decide, hc1 := Block92672.hc11202219, hpExp := Block92672.hpExp1202219, ht := by decide },
  { original := ⟨92904, by norm_num⟩, p := 1202221, hp := Block92672.hp1202221, r := 632608, t := 979407, hrt := by decide, hc1 := Block92672.hc11202221, hpExp := Block92672.hpExp1202221, ht := by decide },
  { original := ⟨92905, by norm_num⟩, p := 1202231, hp := Block92672.hp1202231, r := 439001, t := 939037, hrt := by decide, hc1 := Block92672.hc11202231, hpExp := Block92672.hpExp1202231, ht := by decide },
  { original := ⟨92906, by norm_num⟩, p := 1202239, hp := Block92672.hp1202239, r := 550576, t := 812532, hrt := by decide, hc1 := Block92672.hc11202239, hpExp := Block92672.hpExp1202239, ht := by decide },
  { original := ⟨92907, by norm_num⟩, p := 1202261, hp := Block92672.hp1202261, r := 652544, t := 1035303, hrt := by decide, hc1 := Block92672.hc11202261, hpExp := Block92672.hpExp1202261, ht := by decide },
  { original := ⟨92908, by norm_num⟩, p := 1202269, hp := Block92672.hp1202269, r := 469843, t := 84930, hrt := by decide, hc1 := Block92672.hc11202269, hpExp := Block92672.hpExp1202269, ht := by decide },
  { original := ⟨92909, by norm_num⟩, p := 1202293, hp := Block92672.hp1202293, r := 190767, t := 187275, hrt := by decide, hc1 := Block92672.hc11202293, hpExp := Block92672.hpExp1202293, ht := by decide },
  { original := ⟨92910, by norm_num⟩, p := 1202303, hp := Block92672.hp1202303, r := 35403, t := 225928, hrt := by decide, hc1 := Block92672.hc11202303, hpExp := Block92672.hpExp1202303, ht := by decide },
  { original := ⟨92911, by norm_num⟩, p := 1202317, hp := Block92672.hp1202317, r := 79138, t := 404914, hrt := by decide, hc1 := Block92672.hc11202317, hpExp := Block92672.hpExp1202317, ht := by decide },
  { original := ⟨92912, by norm_num⟩, p := 1202321, hp := Block92672.hp1202321, r := 131721, t := 1093873, hrt := by decide, hc1 := Block92672.hc11202321, hpExp := Block92672.hpExp1202321, ht := by decide },
  { original := ⟨92913, by norm_num⟩, p := 1202329, hp := Block92672.hp1202329, r := 179089, t := 547919, hrt := by decide, hc1 := Block92672.hc11202329, hpExp := Block92672.hpExp1202329, ht := by decide },
  { original := ⟨92914, by norm_num⟩, p := 1202329, hp := Block92672.hp1202329, r := 530903, t := 1019722, hrt := by decide, hc1 := Block92672.hc11202329, hpExp := Block92672.hpExp1202329, ht := by decide },
  { original := ⟨92915, by norm_num⟩, p := 1202329, hp := Block92672.hp1202329, r := 1159185, t := 837017, hrt := by decide, hc1 := Block92672.hc11202329, hpExp := Block92672.hpExp1202329, ht := by decide },
  { original := ⟨92916, by norm_num⟩, p := 1202347, hp := Block92672.hp1202347, r := 1059002, t := 599743, hrt := by decide, hc1 := Block92672.hc11202347, hpExp := Block92672.hpExp1202347, ht := by decide },
  { original := ⟨92917, by norm_num⟩, p := 1202363, hp := Block92672.hp1202363, r := 243362, t := 989896, hrt := by decide, hc1 := Block92672.hc11202363, hpExp := Block92672.hpExp1202363, ht := by decide },
  { original := ⟨92918, by norm_num⟩, p := 1202387, hp := Block92672.hp1202387, r := 200379, t := 1179782, hrt := by decide, hc1 := Block92672.hc11202387, hpExp := Block92672.hpExp1202387, ht := by decide },
  { original := ⟨92919, by norm_num⟩, p := 1202429, hp := Block92672.hp1202429, r := 121818, t := 401951, hrt := by decide, hc1 := Block92672.hc11202429, hpExp := Block92672.hpExp1202429, ht := by decide },
  { original := ⟨92920, by norm_num⟩, p := 1202429, hp := Block92672.hp1202429, r := 358765, t := 1170982, hrt := by decide, hc1 := Block92672.hc11202429, hpExp := Block92672.hpExp1202429, ht := by decide },
  { original := ⟨92921, by norm_num⟩, p := 1202429, hp := Block92672.hp1202429, r := 646352, t := 831925, hrt := by decide, hc1 := Block92672.hc11202429, hpExp := Block92672.hpExp1202429, ht := by decide },
  { original := ⟨92922, by norm_num⟩, p := 1202437, hp := Block92672.hp1202437, r := 112574, t := 624358, hrt := by decide, hc1 := Block92672.hc11202437, hpExp := Block92672.hpExp1202437, ht := by decide },
  { original := ⟨92923, by norm_num⟩, p := 1202447, hp := Block92672.hp1202447, r := 1029491, t := 478876, hrt := by decide, hc1 := Block92672.hc11202447, hpExp := Block92672.hpExp1202447, ht := by decide },
  { original := ⟨92924, by norm_num⟩, p := 1202471, hp := Block92672.hp1202471, r := 278047, t := 843380, hrt := by decide, hc1 := Block92672.hc11202471, hpExp := Block92672.hpExp1202471, ht := by decide },
  { original := ⟨92925, by norm_num⟩, p := 1202473, hp := Block92672.hp1202473, r := 97342, t := 412884, hrt := by decide, hc1 := Block92672.hc11202473, hpExp := Block92672.hpExp1202473, ht := by decide },
  { original := ⟨92926, by norm_num⟩, p := 1202477, hp := Block92672.hp1202477, r := 643733, t := 1084283, hrt := by decide, hc1 := Block92672.hc11202477, hpExp := Block92672.hpExp1202477, ht := by decide },
  { original := ⟨92927, by norm_num⟩, p := 1202483, hp := Block92672.hp1202483, r := 472041, t := 929098, hrt := by decide, hc1 := Block92672.hc11202483, hpExp := Block92672.hpExp1202483, ht := by decide },
  { original := ⟨92928, by norm_num⟩, p := 1202483, hp := Block92672.hp1202483, r := 652893, t := 971238, hrt := by decide, hc1 := Block92672.hc11202483, hpExp := Block92672.hpExp1202483, ht := by decide },
  { original := ⟨92929, by norm_num⟩, p := 1202483, hp := Block92672.hp1202483, r := 762889, t := 504630, hrt := by decide, hc1 := Block92672.hc11202483, hpExp := Block92672.hpExp1202483, ht := by decide },
  { original := ⟨92930, by norm_num⟩, p := 1202497, hp := Block92672.hp1202497, r := 1109708, t := 1057477, hrt := by decide, hc1 := Block92672.hc11202497, hpExp := Block92672.hpExp1202497, ht := by decide },
  { original := ⟨92931, by norm_num⟩, p := 1202501, hp := Block92672.hp1202501, r := 506060, t := 139963, hrt := by decide, hc1 := Block92672.hc11202501, hpExp := Block92672.hpExp1202501, ht := by decide },
  { original := ⟨92932, by norm_num⟩, p := 1202507, hp := Block92672.hp1202507, r := 1129206, t := 25590, hrt := by decide, hc1 := Block92672.hc11202507, hpExp := Block92672.hpExp1202507, ht := by decide },
  { original := ⟨92933, by norm_num⟩, p := 1202561, hp := Block92672.hp1202561, r := 295137, t := 109003, hrt := by decide, hc1 := Block92672.hc11202561, hpExp := Block92672.hpExp1202561, ht := by decide },
  { original := ⟨92934, by norm_num⟩, p := 1202561, hp := Block92672.hp1202561, r := 523165, t := 997704, hrt := by decide, hc1 := Block92672.hc11202561, hpExp := Block92672.hpExp1202561, ht := by decide },
  { original := ⟨92935, by norm_num⟩, p := 1202561, hp := Block92672.hp1202561, r := 761438, t := 95854, hrt := by decide, hc1 := Block92672.hc11202561, hpExp := Block92672.hpExp1202561, ht := by decide },
  { original := ⟨92936, by norm_num⟩, p := 1202569, hp := Block92672.hp1202569, r := 431111, t := 466590, hrt := by decide, hc1 := Block92672.hc11202569, hpExp := Block92672.hpExp1202569, ht := by decide },
  { original := ⟨92937, by norm_num⟩, p := 1202569, hp := Block92672.hp1202569, r := 441909, t := 206206, hrt := by decide, hc1 := Block92672.hc11202569, hpExp := Block92672.hpExp1202569, ht := by decide },
  { original := ⟨92938, by norm_num⟩, p := 1202569, hp := Block92672.hp1202569, r := 864629, t := 529773, hrt := by decide, hc1 := Block92672.hc11202569, hpExp := Block92672.hpExp1202569, ht := by decide },
  { original := ⟨92939, by norm_num⟩, p := 1202603, hp := Block92672.hp1202603, r := 457731, t := 11243, hrt := by decide, hc1 := Block92672.hc11202603, hpExp := Block92672.hpExp1202603, ht := by decide },
  { original := ⟨92940, by norm_num⟩, p := 1202603, hp := Block92672.hp1202603, r := 542890, t := 680381, hrt := by decide, hc1 := Block92672.hc11202603, hpExp := Block92672.hpExp1202603, ht := by decide },
  { original := ⟨92941, by norm_num⟩, p := 1202603, hp := Block92672.hp1202603, r := 997812, t := 510979, hrt := by decide, hc1 := Block92672.hc11202603, hpExp := Block92672.hpExp1202603, ht := by decide },
  { original := ⟨92942, by norm_num⟩, p := 1202629, hp := Block92672.hp1202629, r := 55510, t := 466843, hrt := by decide, hc1 := Block92672.hc11202629, hpExp := Block92672.hpExp1202629, ht := by decide },
  { original := ⟨92943, by norm_num⟩, p := 1202629, hp := Block92672.hp1202629, r := 100227, t := 1180496, hrt := by decide, hc1 := Block92672.hc11202629, hpExp := Block92672.hpExp1202629, ht := by decide },
  { original := ⟨92944, by norm_num⟩, p := 1202629, hp := Block92672.hp1202629, r := 838091, t := 757919, hrt := by decide, hc1 := Block92672.hc11202629, hpExp := Block92672.hpExp1202629, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime92672 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert92672 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert92672_original : CertSeq 92672 cert92672 := by intro i; fin_cases i <;> rfl

theorem cert92672_rawRoot (i : Fin 256) : rawEval (cert92672 i).p (cert92672 i).r = 0 := by
  exact cert_rawRoot (cert92672 i)

@[simp] theorem prime92672_absNorm (i : Fin 256) :
    (prime92672 i).asIdeal.absNorm = (cert92672 i).p := by
  simp [prime92672]

@[simp] theorem prime92672_inertiaDeg (i : Fin 256) :
    (prime92672 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime92672]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert92672_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert92672_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime92672_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime92672_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
