import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block24064
theorem hp275459 : Nat.Prime 275459 := by norm_num
theorem hc1275459 : (K28Cubic.c1 : ZMod 275459) ≠ 0 := by decide
theorem hpExp275459 : ¬ 275459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275489 : Nat.Prime 275489 := by norm_num
theorem hc1275489 : (K28Cubic.c1 : ZMod 275489) ≠ 0 := by decide
theorem hpExp275489 : ¬ 275489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275491 : Nat.Prime 275491 := by norm_num
theorem hc1275491 : (K28Cubic.c1 : ZMod 275491) ≠ 0 := by decide
theorem hpExp275491 : ¬ 275491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275503 : Nat.Prime 275503 := by norm_num
theorem hc1275503 : (K28Cubic.c1 : ZMod 275503) ≠ 0 := by decide
theorem hpExp275503 : ¬ 275503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275521 : Nat.Prime 275521 := by norm_num
theorem hc1275521 : (K28Cubic.c1 : ZMod 275521) ≠ 0 := by decide
theorem hpExp275521 : ¬ 275521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275531 : Nat.Prime 275531 := by norm_num
theorem hc1275531 : (K28Cubic.c1 : ZMod 275531) ≠ 0 := by decide
theorem hpExp275531 : ¬ 275531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275573 : Nat.Prime 275573 := by norm_num
theorem hc1275573 : (K28Cubic.c1 : ZMod 275573) ≠ 0 := by decide
theorem hpExp275573 : ¬ 275573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275579 : Nat.Prime 275579 := by norm_num
theorem hc1275579 : (K28Cubic.c1 : ZMod 275579) ≠ 0 := by decide
theorem hpExp275579 : ¬ 275579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275593 : Nat.Prime 275593 := by norm_num
theorem hc1275593 : (K28Cubic.c1 : ZMod 275593) ≠ 0 := by decide
theorem hpExp275593 : ¬ 275593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275599 : Nat.Prime 275599 := by norm_num
theorem hc1275599 : (K28Cubic.c1 : ZMod 275599) ≠ 0 := by decide
theorem hpExp275599 : ¬ 275599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275641 : Nat.Prime 275641 := by norm_num
theorem hc1275641 : (K28Cubic.c1 : ZMod 275641) ≠ 0 := by decide
theorem hpExp275641 : ¬ 275641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275651 : Nat.Prime 275651 := by norm_num
theorem hc1275651 : (K28Cubic.c1 : ZMod 275651) ≠ 0 := by decide
theorem hpExp275651 : ¬ 275651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275657 : Nat.Prime 275657 := by norm_num
theorem hc1275657 : (K28Cubic.c1 : ZMod 275657) ≠ 0 := by decide
theorem hpExp275657 : ¬ 275657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275677 : Nat.Prime 275677 := by norm_num
theorem hc1275677 : (K28Cubic.c1 : ZMod 275677) ≠ 0 := by decide
theorem hpExp275677 : ¬ 275677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275699 : Nat.Prime 275699 := by norm_num
theorem hc1275699 : (K28Cubic.c1 : ZMod 275699) ≠ 0 := by decide
theorem hpExp275699 : ¬ 275699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275711 : Nat.Prime 275711 := by norm_num
theorem hc1275711 : (K28Cubic.c1 : ZMod 275711) ≠ 0 := by decide
theorem hpExp275711 : ¬ 275711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275719 : Nat.Prime 275719 := by norm_num
theorem hc1275719 : (K28Cubic.c1 : ZMod 275719) ≠ 0 := by decide
theorem hpExp275719 : ¬ 275719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275729 : Nat.Prime 275729 := by norm_num
theorem hc1275729 : (K28Cubic.c1 : ZMod 275729) ≠ 0 := by decide
theorem hpExp275729 : ¬ 275729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275741 : Nat.Prime 275741 := by norm_num
theorem hc1275741 : (K28Cubic.c1 : ZMod 275741) ≠ 0 := by decide
theorem hpExp275741 : ¬ 275741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275767 : Nat.Prime 275767 := by norm_num
theorem hc1275767 : (K28Cubic.c1 : ZMod 275767) ≠ 0 := by decide
theorem hpExp275767 : ¬ 275767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275813 : Nat.Prime 275813 := by norm_num
theorem hc1275813 : (K28Cubic.c1 : ZMod 275813) ≠ 0 := by decide
theorem hpExp275813 : ¬ 275813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275827 : Nat.Prime 275827 := by norm_num
theorem hc1275827 : (K28Cubic.c1 : ZMod 275827) ≠ 0 := by decide
theorem hpExp275827 : ¬ 275827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275837 : Nat.Prime 275837 := by norm_num
theorem hc1275837 : (K28Cubic.c1 : ZMod 275837) ≠ 0 := by decide
theorem hpExp275837 : ¬ 275837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275897 : Nat.Prime 275897 := by norm_num
theorem hc1275897 : (K28Cubic.c1 : ZMod 275897) ≠ 0 := by decide
theorem hpExp275897 : ¬ 275897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275917 : Nat.Prime 275917 := by norm_num
theorem hc1275917 : (K28Cubic.c1 : ZMod 275917) ≠ 0 := by decide
theorem hpExp275917 : ¬ 275917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275921 : Nat.Prime 275921 := by norm_num
theorem hc1275921 : (K28Cubic.c1 : ZMod 275921) ≠ 0 := by decide
theorem hpExp275921 : ¬ 275921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275923 : Nat.Prime 275923 := by norm_num
theorem hc1275923 : (K28Cubic.c1 : ZMod 275923) ≠ 0 := by decide
theorem hpExp275923 : ¬ 275923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275929 : Nat.Prime 275929 := by norm_num
theorem hc1275929 : (K28Cubic.c1 : ZMod 275929) ≠ 0 := by decide
theorem hpExp275929 : ¬ 275929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275941 : Nat.Prime 275941 := by norm_num
theorem hc1275941 : (K28Cubic.c1 : ZMod 275941) ≠ 0 := by decide
theorem hpExp275941 : ¬ 275941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275963 : Nat.Prime 275963 := by norm_num
theorem hc1275963 : (K28Cubic.c1 : ZMod 275963) ≠ 0 := by decide
theorem hpExp275963 : ¬ 275963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275969 : Nat.Prime 275969 := by norm_num
theorem hc1275969 : (K28Cubic.c1 : ZMod 275969) ≠ 0 := by decide
theorem hpExp275969 : ¬ 275969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275981 : Nat.Prime 275981 := by norm_num
theorem hc1275981 : (K28Cubic.c1 : ZMod 275981) ≠ 0 := by decide
theorem hpExp275981 : ¬ 275981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp275999 : Nat.Prime 275999 := by norm_num
theorem hc1275999 : (K28Cubic.c1 : ZMod 275999) ≠ 0 := by decide
theorem hpExp275999 : ¬ 275999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 275999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276007 : Nat.Prime 276007 := by norm_num
theorem hc1276007 : (K28Cubic.c1 : ZMod 276007) ≠ 0 := by decide
theorem hpExp276007 : ¬ 276007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276019 : Nat.Prime 276019 := by norm_num
theorem hc1276019 : (K28Cubic.c1 : ZMod 276019) ≠ 0 := by decide
theorem hpExp276019 : ¬ 276019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276037 : Nat.Prime 276037 := by norm_num
theorem hc1276037 : (K28Cubic.c1 : ZMod 276037) ≠ 0 := by decide
theorem hpExp276037 : ¬ 276037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276047 : Nat.Prime 276047 := by norm_num
theorem hc1276047 : (K28Cubic.c1 : ZMod 276047) ≠ 0 := by decide
theorem hpExp276047 : ¬ 276047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276049 : Nat.Prime 276049 := by norm_num
theorem hc1276049 : (K28Cubic.c1 : ZMod 276049) ≠ 0 := by decide
theorem hpExp276049 : ¬ 276049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276079 : Nat.Prime 276079 := by norm_num
theorem hc1276079 : (K28Cubic.c1 : ZMod 276079) ≠ 0 := by decide
theorem hpExp276079 : ¬ 276079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276113 : Nat.Prime 276113 := by norm_num
theorem hc1276113 : (K28Cubic.c1 : ZMod 276113) ≠ 0 := by decide
theorem hpExp276113 : ¬ 276113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276151 : Nat.Prime 276151 := by norm_num
theorem hc1276151 : (K28Cubic.c1 : ZMod 276151) ≠ 0 := by decide
theorem hpExp276151 : ¬ 276151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276173 : Nat.Prime 276173 := by norm_num
theorem hc1276173 : (K28Cubic.c1 : ZMod 276173) ≠ 0 := by decide
theorem hpExp276173 : ¬ 276173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276181 : Nat.Prime 276181 := by norm_num
theorem hc1276181 : (K28Cubic.c1 : ZMod 276181) ≠ 0 := by decide
theorem hpExp276181 : ¬ 276181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276191 : Nat.Prime 276191 := by norm_num
theorem hc1276191 : (K28Cubic.c1 : ZMod 276191) ≠ 0 := by decide
theorem hpExp276191 : ¬ 276191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276209 : Nat.Prime 276209 := by norm_num
theorem hc1276209 : (K28Cubic.c1 : ZMod 276209) ≠ 0 := by decide
theorem hpExp276209 : ¬ 276209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276229 : Nat.Prime 276229 := by norm_num
theorem hc1276229 : (K28Cubic.c1 : ZMod 276229) ≠ 0 := by decide
theorem hpExp276229 : ¬ 276229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276239 : Nat.Prime 276239 := by norm_num
theorem hc1276239 : (K28Cubic.c1 : ZMod 276239) ≠ 0 := by decide
theorem hpExp276239 : ¬ 276239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276251 : Nat.Prime 276251 := by norm_num
theorem hc1276251 : (K28Cubic.c1 : ZMod 276251) ≠ 0 := by decide
theorem hpExp276251 : ¬ 276251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276257 : Nat.Prime 276257 := by norm_num
theorem hc1276257 : (K28Cubic.c1 : ZMod 276257) ≠ 0 := by decide
theorem hpExp276257 : ¬ 276257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276293 : Nat.Prime 276293 := by norm_num
theorem hc1276293 : (K28Cubic.c1 : ZMod 276293) ≠ 0 := by decide
theorem hpExp276293 : ¬ 276293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276319 : Nat.Prime 276319 := by norm_num
theorem hc1276319 : (K28Cubic.c1 : ZMod 276319) ≠ 0 := by decide
theorem hpExp276319 : ¬ 276319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276323 : Nat.Prime 276323 := by norm_num
theorem hc1276323 : (K28Cubic.c1 : ZMod 276323) ≠ 0 := by decide
theorem hpExp276323 : ¬ 276323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276371 : Nat.Prime 276371 := by norm_num
theorem hc1276371 : (K28Cubic.c1 : ZMod 276371) ≠ 0 := by decide
theorem hpExp276371 : ¬ 276371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276373 : Nat.Prime 276373 := by norm_num
theorem hc1276373 : (K28Cubic.c1 : ZMod 276373) ≠ 0 := by decide
theorem hpExp276373 : ¬ 276373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276401 : Nat.Prime 276401 := by norm_num
theorem hc1276401 : (K28Cubic.c1 : ZMod 276401) ≠ 0 := by decide
theorem hpExp276401 : ¬ 276401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276449 : Nat.Prime 276449 := by norm_num
theorem hc1276449 : (K28Cubic.c1 : ZMod 276449) ≠ 0 := by decide
theorem hpExp276449 : ¬ 276449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276461 : Nat.Prime 276461 := by norm_num
theorem hc1276461 : (K28Cubic.c1 : ZMod 276461) ≠ 0 := by decide
theorem hpExp276461 : ¬ 276461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276467 : Nat.Prime 276467 := by norm_num
theorem hc1276467 : (K28Cubic.c1 : ZMod 276467) ≠ 0 := by decide
theorem hpExp276467 : ¬ 276467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276503 : Nat.Prime 276503 := by norm_num
theorem hc1276503 : (K28Cubic.c1 : ZMod 276503) ≠ 0 := by decide
theorem hpExp276503 : ¬ 276503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276517 : Nat.Prime 276517 := by norm_num
theorem hc1276517 : (K28Cubic.c1 : ZMod 276517) ≠ 0 := by decide
theorem hpExp276517 : ¬ 276517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276527 : Nat.Prime 276527 := by norm_num
theorem hc1276527 : (K28Cubic.c1 : ZMod 276527) ≠ 0 := by decide
theorem hpExp276527 : ¬ 276527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276553 : Nat.Prime 276553 := by norm_num
theorem hc1276553 : (K28Cubic.c1 : ZMod 276553) ≠ 0 := by decide
theorem hpExp276553 : ¬ 276553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276557 : Nat.Prime 276557 := by norm_num
theorem hc1276557 : (K28Cubic.c1 : ZMod 276557) ≠ 0 := by decide
theorem hpExp276557 : ¬ 276557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276581 : Nat.Prime 276581 := by norm_num
theorem hc1276581 : (K28Cubic.c1 : ZMod 276581) ≠ 0 := by decide
theorem hpExp276581 : ¬ 276581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276587 : Nat.Prime 276587 := by norm_num
theorem hc1276587 : (K28Cubic.c1 : ZMod 276587) ≠ 0 := by decide
theorem hpExp276587 : ¬ 276587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276589 : Nat.Prime 276589 := by norm_num
theorem hc1276589 : (K28Cubic.c1 : ZMod 276589) ≠ 0 := by decide
theorem hpExp276589 : ¬ 276589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276593 : Nat.Prime 276593 := by norm_num
theorem hc1276593 : (K28Cubic.c1 : ZMod 276593) ≠ 0 := by decide
theorem hpExp276593 : ¬ 276593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276623 : Nat.Prime 276623 := by norm_num
theorem hc1276623 : (K28Cubic.c1 : ZMod 276623) ≠ 0 := by decide
theorem hpExp276623 : ¬ 276623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276671 : Nat.Prime 276671 := by norm_num
theorem hc1276671 : (K28Cubic.c1 : ZMod 276671) ≠ 0 := by decide
theorem hpExp276671 : ¬ 276671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276707 : Nat.Prime 276707 := by norm_num
theorem hc1276707 : (K28Cubic.c1 : ZMod 276707) ≠ 0 := by decide
theorem hpExp276707 : ¬ 276707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276721 : Nat.Prime 276721 := by norm_num
theorem hc1276721 : (K28Cubic.c1 : ZMod 276721) ≠ 0 := by decide
theorem hpExp276721 : ¬ 276721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276767 : Nat.Prime 276767 := by norm_num
theorem hc1276767 : (K28Cubic.c1 : ZMod 276767) ≠ 0 := by decide
theorem hpExp276767 : ¬ 276767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276779 : Nat.Prime 276779 := by norm_num
theorem hc1276779 : (K28Cubic.c1 : ZMod 276779) ≠ 0 := by decide
theorem hpExp276779 : ¬ 276779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276781 : Nat.Prime 276781 := by norm_num
theorem hc1276781 : (K28Cubic.c1 : ZMod 276781) ≠ 0 := by decide
theorem hpExp276781 : ¬ 276781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276823 : Nat.Prime 276823 := by norm_num
theorem hc1276823 : (K28Cubic.c1 : ZMod 276823) ≠ 0 := by decide
theorem hpExp276823 : ¬ 276823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276833 : Nat.Prime 276833 := by norm_num
theorem hc1276833 : (K28Cubic.c1 : ZMod 276833) ≠ 0 := by decide
theorem hpExp276833 : ¬ 276833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276847 : Nat.Prime 276847 := by norm_num
theorem hc1276847 : (K28Cubic.c1 : ZMod 276847) ≠ 0 := by decide
theorem hpExp276847 : ¬ 276847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276883 : Nat.Prime 276883 := by norm_num
theorem hc1276883 : (K28Cubic.c1 : ZMod 276883) ≠ 0 := by decide
theorem hpExp276883 : ¬ 276883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276901 : Nat.Prime 276901 := by norm_num
theorem hc1276901 : (K28Cubic.c1 : ZMod 276901) ≠ 0 := by decide
theorem hpExp276901 : ¬ 276901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276907 : Nat.Prime 276907 := by norm_num
theorem hc1276907 : (K28Cubic.c1 : ZMod 276907) ≠ 0 := by decide
theorem hpExp276907 : ¬ 276907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276917 : Nat.Prime 276917 := by norm_num
theorem hc1276917 : (K28Cubic.c1 : ZMod 276917) ≠ 0 := by decide
theorem hpExp276917 : ¬ 276917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276919 : Nat.Prime 276919 := by norm_num
theorem hc1276919 : (K28Cubic.c1 : ZMod 276919) ≠ 0 := by decide
theorem hpExp276919 : ¬ 276919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276953 : Nat.Prime 276953 := by norm_num
theorem hc1276953 : (K28Cubic.c1 : ZMod 276953) ≠ 0 := by decide
theorem hpExp276953 : ¬ 276953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp276961 : Nat.Prime 276961 := by norm_num
theorem hc1276961 : (K28Cubic.c1 : ZMod 276961) ≠ 0 := by decide
theorem hpExp276961 : ¬ 276961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 276961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277007 : Nat.Prime 277007 := by norm_num
theorem hc1277007 : (K28Cubic.c1 : ZMod 277007) ≠ 0 := by decide
theorem hpExp277007 : ¬ 277007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277063 : Nat.Prime 277063 := by norm_num
theorem hc1277063 : (K28Cubic.c1 : ZMod 277063) ≠ 0 := by decide
theorem hpExp277063 : ¬ 277063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277087 : Nat.Prime 277087 := by norm_num
theorem hc1277087 : (K28Cubic.c1 : ZMod 277087) ≠ 0 := by decide
theorem hpExp277087 : ¬ 277087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277097 : Nat.Prime 277097 := by norm_num
theorem hc1277097 : (K28Cubic.c1 : ZMod 277097) ≠ 0 := by decide
theorem hpExp277097 : ¬ 277097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277099 : Nat.Prime 277099 := by norm_num
theorem hc1277099 : (K28Cubic.c1 : ZMod 277099) ≠ 0 := by decide
theorem hpExp277099 : ¬ 277099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277157 : Nat.Prime 277157 := by norm_num
theorem hc1277157 : (K28Cubic.c1 : ZMod 277157) ≠ 0 := by decide
theorem hpExp277157 : ¬ 277157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277163 : Nat.Prime 277163 := by norm_num
theorem hc1277163 : (K28Cubic.c1 : ZMod 277163) ≠ 0 := by decide
theorem hpExp277163 : ¬ 277163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277169 : Nat.Prime 277169 := by norm_num
theorem hc1277169 : (K28Cubic.c1 : ZMod 277169) ≠ 0 := by decide
theorem hpExp277169 : ¬ 277169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277177 : Nat.Prime 277177 := by norm_num
theorem hc1277177 : (K28Cubic.c1 : ZMod 277177) ≠ 0 := by decide
theorem hpExp277177 : ¬ 277177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277183 : Nat.Prime 277183 := by norm_num
theorem hc1277183 : (K28Cubic.c1 : ZMod 277183) ≠ 0 := by decide
theorem hpExp277183 : ¬ 277183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277247 : Nat.Prime 277247 := by norm_num
theorem hc1277247 : (K28Cubic.c1 : ZMod 277247) ≠ 0 := by decide
theorem hpExp277247 : ¬ 277247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277261 : Nat.Prime 277261 := by norm_num
theorem hc1277261 : (K28Cubic.c1 : ZMod 277261) ≠ 0 := by decide
theorem hpExp277261 : ¬ 277261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277273 : Nat.Prime 277273 := by norm_num
theorem hc1277273 : (K28Cubic.c1 : ZMod 277273) ≠ 0 := by decide
theorem hpExp277273 : ¬ 277273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277297 : Nat.Prime 277297 := by norm_num
theorem hc1277297 : (K28Cubic.c1 : ZMod 277297) ≠ 0 := by decide
theorem hpExp277297 : ¬ 277297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277301 : Nat.Prime 277301 := by norm_num
theorem hc1277301 : (K28Cubic.c1 : ZMod 277301) ≠ 0 := by decide
theorem hpExp277301 : ¬ 277301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277331 : Nat.Prime 277331 := by norm_num
theorem hc1277331 : (K28Cubic.c1 : ZMod 277331) ≠ 0 := by decide
theorem hpExp277331 : ¬ 277331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277363 : Nat.Prime 277363 := by norm_num
theorem hc1277363 : (K28Cubic.c1 : ZMod 277363) ≠ 0 := by decide
theorem hpExp277363 : ¬ 277363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277373 : Nat.Prime 277373 := by norm_num
theorem hc1277373 : (K28Cubic.c1 : ZMod 277373) ≠ 0 := by decide
theorem hpExp277373 : ¬ 277373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277421 : Nat.Prime 277421 := by norm_num
theorem hc1277421 : (K28Cubic.c1 : ZMod 277421) ≠ 0 := by decide
theorem hpExp277421 : ¬ 277421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277427 : Nat.Prime 277427 := by norm_num
theorem hc1277427 : (K28Cubic.c1 : ZMod 277427) ≠ 0 := by decide
theorem hpExp277427 : ¬ 277427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277429 : Nat.Prime 277429 := by norm_num
theorem hc1277429 : (K28Cubic.c1 : ZMod 277429) ≠ 0 := by decide
theorem hpExp277429 : ¬ 277429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277531 : Nat.Prime 277531 := by norm_num
theorem hc1277531 : (K28Cubic.c1 : ZMod 277531) ≠ 0 := by decide
theorem hpExp277531 : ¬ 277531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277547 : Nat.Prime 277547 := by norm_num
theorem hc1277547 : (K28Cubic.c1 : ZMod 277547) ≠ 0 := by decide
theorem hpExp277547 : ¬ 277547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277549 : Nat.Prime 277549 := by norm_num
theorem hc1277549 : (K28Cubic.c1 : ZMod 277549) ≠ 0 := by decide
theorem hpExp277549 : ¬ 277549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277577 : Nat.Prime 277577 := by norm_num
theorem hc1277577 : (K28Cubic.c1 : ZMod 277577) ≠ 0 := by decide
theorem hpExp277577 : ¬ 277577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277579 : Nat.Prime 277579 := by norm_num
theorem hc1277579 : (K28Cubic.c1 : ZMod 277579) ≠ 0 := by decide
theorem hpExp277579 : ¬ 277579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277597 : Nat.Prime 277597 := by norm_num
theorem hc1277597 : (K28Cubic.c1 : ZMod 277597) ≠ 0 := by decide
theorem hpExp277597 : ¬ 277597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277601 : Nat.Prime 277601 := by norm_num
theorem hc1277601 : (K28Cubic.c1 : ZMod 277601) ≠ 0 := by decide
theorem hpExp277601 : ¬ 277601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277603 : Nat.Prime 277603 := by norm_num
theorem hc1277603 : (K28Cubic.c1 : ZMod 277603) ≠ 0 := by decide
theorem hpExp277603 : ¬ 277603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277637 : Nat.Prime 277637 := by norm_num
theorem hc1277637 : (K28Cubic.c1 : ZMod 277637) ≠ 0 := by decide
theorem hpExp277637 : ¬ 277637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277657 : Nat.Prime 277657 := by norm_num
theorem hc1277657 : (K28Cubic.c1 : ZMod 277657) ≠ 0 := by decide
theorem hpExp277657 : ¬ 277657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277663 : Nat.Prime 277663 := by norm_num
theorem hc1277663 : (K28Cubic.c1 : ZMod 277663) ≠ 0 := by decide
theorem hpExp277663 : ¬ 277663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277691 : Nat.Prime 277691 := by norm_num
theorem hc1277691 : (K28Cubic.c1 : ZMod 277691) ≠ 0 := by decide
theorem hpExp277691 : ¬ 277691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277703 : Nat.Prime 277703 := by norm_num
theorem hc1277703 : (K28Cubic.c1 : ZMod 277703) ≠ 0 := by decide
theorem hpExp277703 : ¬ 277703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277741 : Nat.Prime 277741 := by norm_num
theorem hc1277741 : (K28Cubic.c1 : ZMod 277741) ≠ 0 := by decide
theorem hpExp277741 : ¬ 277741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277751 : Nat.Prime 277751 := by norm_num
theorem hc1277751 : (K28Cubic.c1 : ZMod 277751) ≠ 0 := by decide
theorem hpExp277751 : ¬ 277751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277787 : Nat.Prime 277787 := by norm_num
theorem hc1277787 : (K28Cubic.c1 : ZMod 277787) ≠ 0 := by decide
theorem hpExp277787 : ¬ 277787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277789 : Nat.Prime 277789 := by norm_num
theorem hc1277789 : (K28Cubic.c1 : ZMod 277789) ≠ 0 := by decide
theorem hpExp277789 : ¬ 277789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277793 : Nat.Prime 277793 := by norm_num
theorem hc1277793 : (K28Cubic.c1 : ZMod 277793) ≠ 0 := by decide
theorem hpExp277793 : ¬ 277793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277813 : Nat.Prime 277813 := by norm_num
theorem hc1277813 : (K28Cubic.c1 : ZMod 277813) ≠ 0 := by decide
theorem hpExp277813 : ¬ 277813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277829 : Nat.Prime 277829 := by norm_num
theorem hc1277829 : (K28Cubic.c1 : ZMod 277829) ≠ 0 := by decide
theorem hpExp277829 : ¬ 277829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277847 : Nat.Prime 277847 := by norm_num
theorem hc1277847 : (K28Cubic.c1 : ZMod 277847) ≠ 0 := by decide
theorem hpExp277847 : ¬ 277847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277883 : Nat.Prime 277883 := by norm_num
theorem hc1277883 : (K28Cubic.c1 : ZMod 277883) ≠ 0 := by decide
theorem hpExp277883 : ¬ 277883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277891 : Nat.Prime 277891 := by norm_num
theorem hc1277891 : (K28Cubic.c1 : ZMod 277891) ≠ 0 := by decide
theorem hpExp277891 : ¬ 277891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277903 : Nat.Prime 277903 := by norm_num
theorem hc1277903 : (K28Cubic.c1 : ZMod 277903) ≠ 0 := by decide
theorem hpExp277903 : ¬ 277903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277919 : Nat.Prime 277919 := by norm_num
theorem hc1277919 : (K28Cubic.c1 : ZMod 277919) ≠ 0 := by decide
theorem hpExp277919 : ¬ 277919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277961 : Nat.Prime 277961 := by norm_num
theorem hc1277961 : (K28Cubic.c1 : ZMod 277961) ≠ 0 := by decide
theorem hpExp277961 : ¬ 277961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp277999 : Nat.Prime 277999 := by norm_num
theorem hc1277999 : (K28Cubic.c1 : ZMod 277999) ≠ 0 := by decide
theorem hpExp277999 : ¬ 277999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 277999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278017 : Nat.Prime 278017 := by norm_num
theorem hc1278017 : (K28Cubic.c1 : ZMod 278017) ≠ 0 := by decide
theorem hpExp278017 : ¬ 278017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278029 : Nat.Prime 278029 := by norm_num
theorem hc1278029 : (K28Cubic.c1 : ZMod 278029) ≠ 0 := by decide
theorem hpExp278029 : ¬ 278029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278051 : Nat.Prime 278051 := by norm_num
theorem hc1278051 : (K28Cubic.c1 : ZMod 278051) ≠ 0 := by decide
theorem hpExp278051 : ¬ 278051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278063 : Nat.Prime 278063 := by norm_num
theorem hc1278063 : (K28Cubic.c1 : ZMod 278063) ≠ 0 := by decide
theorem hpExp278063 : ¬ 278063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278087 : Nat.Prime 278087 := by norm_num
theorem hc1278087 : (K28Cubic.c1 : ZMod 278087) ≠ 0 := by decide
theorem hpExp278087 : ¬ 278087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278111 : Nat.Prime 278111 := by norm_num
theorem hc1278111 : (K28Cubic.c1 : ZMod 278111) ≠ 0 := by decide
theorem hpExp278111 : ¬ 278111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278119 : Nat.Prime 278119 := by norm_num
theorem hc1278119 : (K28Cubic.c1 : ZMod 278119) ≠ 0 := by decide
theorem hpExp278119 : ¬ 278119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278123 : Nat.Prime 278123 := by norm_num
theorem hc1278123 : (K28Cubic.c1 : ZMod 278123) ≠ 0 := by decide
theorem hpExp278123 : ¬ 278123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278143 : Nat.Prime 278143 := by norm_num
theorem hc1278143 : (K28Cubic.c1 : ZMod 278143) ≠ 0 := by decide
theorem hpExp278143 : ¬ 278143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278147 : Nat.Prime 278147 := by norm_num
theorem hc1278147 : (K28Cubic.c1 : ZMod 278147) ≠ 0 := by decide
theorem hpExp278147 : ¬ 278147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278149 : Nat.Prime 278149 := by norm_num
theorem hc1278149 : (K28Cubic.c1 : ZMod 278149) ≠ 0 := by decide
theorem hpExp278149 : ¬ 278149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278177 : Nat.Prime 278177 := by norm_num
theorem hc1278177 : (K28Cubic.c1 : ZMod 278177) ≠ 0 := by decide
theorem hpExp278177 : ¬ 278177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278207 : Nat.Prime 278207 := by norm_num
theorem hc1278207 : (K28Cubic.c1 : ZMod 278207) ≠ 0 := by decide
theorem hpExp278207 : ¬ 278207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278219 : Nat.Prime 278219 := by norm_num
theorem hc1278219 : (K28Cubic.c1 : ZMod 278219) ≠ 0 := by decide
theorem hpExp278219 : ¬ 278219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278227 : Nat.Prime 278227 := by norm_num
theorem hc1278227 : (K28Cubic.c1 : ZMod 278227) ≠ 0 := by decide
theorem hpExp278227 : ¬ 278227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278233 : Nat.Prime 278233 := by norm_num
theorem hc1278233 : (K28Cubic.c1 : ZMod 278233) ≠ 0 := by decide
theorem hpExp278233 : ¬ 278233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278261 : Nat.Prime 278261 := by norm_num
theorem hc1278261 : (K28Cubic.c1 : ZMod 278261) ≠ 0 := by decide
theorem hpExp278261 : ¬ 278261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278269 : Nat.Prime 278269 := by norm_num
theorem hc1278269 : (K28Cubic.c1 : ZMod 278269) ≠ 0 := by decide
theorem hpExp278269 : ¬ 278269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278279 : Nat.Prime 278279 := by norm_num
theorem hc1278279 : (K28Cubic.c1 : ZMod 278279) ≠ 0 := by decide
theorem hpExp278279 : ¬ 278279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278329 : Nat.Prime 278329 := by norm_num
theorem hc1278329 : (K28Cubic.c1 : ZMod 278329) ≠ 0 := by decide
theorem hpExp278329 : ¬ 278329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278347 : Nat.Prime 278347 := by norm_num
theorem hc1278347 : (K28Cubic.c1 : ZMod 278347) ≠ 0 := by decide
theorem hpExp278347 : ¬ 278347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278353 : Nat.Prime 278353 := by norm_num
theorem hc1278353 : (K28Cubic.c1 : ZMod 278353) ≠ 0 := by decide
theorem hpExp278353 : ¬ 278353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278387 : Nat.Prime 278387 := by norm_num
theorem hc1278387 : (K28Cubic.c1 : ZMod 278387) ≠ 0 := by decide
theorem hpExp278387 : ¬ 278387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278413 : Nat.Prime 278413 := by norm_num
theorem hc1278413 : (K28Cubic.c1 : ZMod 278413) ≠ 0 := by decide
theorem hpExp278413 : ¬ 278413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278437 : Nat.Prime 278437 := by norm_num
theorem hc1278437 : (K28Cubic.c1 : ZMod 278437) ≠ 0 := by decide
theorem hpExp278437 : ¬ 278437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278459 : Nat.Prime 278459 := by norm_num
theorem hc1278459 : (K28Cubic.c1 : ZMod 278459) ≠ 0 := by decide
theorem hpExp278459 : ¬ 278459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278489 : Nat.Prime 278489 := by norm_num
theorem hc1278489 : (K28Cubic.c1 : ZMod 278489) ≠ 0 := by decide
theorem hpExp278489 : ¬ 278489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278491 : Nat.Prime 278491 := by norm_num
theorem hc1278491 : (K28Cubic.c1 : ZMod 278491) ≠ 0 := by decide
theorem hpExp278491 : ¬ 278491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278497 : Nat.Prime 278497 := by norm_num
theorem hc1278497 : (K28Cubic.c1 : ZMod 278497) ≠ 0 := by decide
theorem hpExp278497 : ¬ 278497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278501 : Nat.Prime 278501 := by norm_num
theorem hc1278501 : (K28Cubic.c1 : ZMod 278501) ≠ 0 := by decide
theorem hpExp278501 : ¬ 278501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278543 : Nat.Prime 278543 := by norm_num
theorem hc1278543 : (K28Cubic.c1 : ZMod 278543) ≠ 0 := by decide
theorem hpExp278543 : ¬ 278543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278549 : Nat.Prime 278549 := by norm_num
theorem hc1278549 : (K28Cubic.c1 : ZMod 278549) ≠ 0 := by decide
theorem hpExp278549 : ¬ 278549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278561 : Nat.Prime 278561 := by norm_num
theorem hc1278561 : (K28Cubic.c1 : ZMod 278561) ≠ 0 := by decide
theorem hpExp278561 : ¬ 278561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278563 : Nat.Prime 278563 := by norm_num
theorem hc1278563 : (K28Cubic.c1 : ZMod 278563) ≠ 0 := by decide
theorem hpExp278563 : ¬ 278563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278591 : Nat.Prime 278591 := by norm_num
theorem hc1278591 : (K28Cubic.c1 : ZMod 278591) ≠ 0 := by decide
theorem hpExp278591 : ¬ 278591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278609 : Nat.Prime 278609 := by norm_num
theorem hc1278609 : (K28Cubic.c1 : ZMod 278609) ≠ 0 := by decide
theorem hpExp278609 : ¬ 278609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278617 : Nat.Prime 278617 := by norm_num
theorem hc1278617 : (K28Cubic.c1 : ZMod 278617) ≠ 0 := by decide
theorem hpExp278617 : ¬ 278617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278623 : Nat.Prime 278623 := by norm_num
theorem hc1278623 : (K28Cubic.c1 : ZMod 278623) ≠ 0 := by decide
theorem hpExp278623 : ¬ 278623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278627 : Nat.Prime 278627 := by norm_num
theorem hc1278627 : (K28Cubic.c1 : ZMod 278627) ≠ 0 := by decide
theorem hpExp278627 : ¬ 278627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278639 : Nat.Prime 278639 := by norm_num
theorem hc1278639 : (K28Cubic.c1 : ZMod 278639) ≠ 0 := by decide
theorem hpExp278639 : ¬ 278639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278651 : Nat.Prime 278651 := by norm_num
theorem hc1278651 : (K28Cubic.c1 : ZMod 278651) ≠ 0 := by decide
theorem hpExp278651 : ¬ 278651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278671 : Nat.Prime 278671 := by norm_num
theorem hc1278671 : (K28Cubic.c1 : ZMod 278671) ≠ 0 := by decide
theorem hpExp278671 : ¬ 278671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278687 : Nat.Prime 278687 := by norm_num
theorem hc1278687 : (K28Cubic.c1 : ZMod 278687) ≠ 0 := by decide
theorem hpExp278687 : ¬ 278687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp278717 : Nat.Prime 278717 := by norm_num
theorem hc1278717 : (K28Cubic.c1 : ZMod 278717) ≠ 0 := by decide
theorem hpExp278717 : ¬ 278717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 278717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block24064

/-- Raw-root certificates 24064 through 24319; original columns are stored explicitly. -/
def cert24064 : Fin 256 → RootCert := ![
  { original := ⟨24081, by norm_num⟩, p := 275459, hp := Block24064.hp275459, r := 96103, t := 103306, hrt := by decide, hc1 := Block24064.hc1275459, hpExp := Block24064.hpExp275459, ht := by decide },
  { original := ⟨24082, by norm_num⟩, p := 275459, hp := Block24064.hp275459, r := 121008, t := 87904, hrt := by decide, hc1 := Block24064.hc1275459, hpExp := Block24064.hpExp275459, ht := by decide },
  { original := ⟨24083, by norm_num⟩, p := 275459, hp := Block24064.hp275459, r := 243973, t := 84249, hrt := by decide, hc1 := Block24064.hc1275459, hpExp := Block24064.hpExp275459, ht := by decide },
  { original := ⟨24084, by norm_num⟩, p := 275489, hp := Block24064.hp275489, r := 2358, t := 2492, hrt := by decide, hc1 := Block24064.hc1275489, hpExp := Block24064.hpExp275489, ht := by decide },
  { original := ⟨24085, by norm_num⟩, p := 275489, hp := Block24064.hp275489, r := 217896, t := 176627, hrt := by decide, hc1 := Block24064.hc1275489, hpExp := Block24064.hpExp275489, ht := by decide },
  { original := ⟨24086, by norm_num⟩, p := 275489, hp := Block24064.hp275489, r := 243940, t := 96370, hrt := by decide, hc1 := Block24064.hc1275489, hpExp := Block24064.hpExp275489, ht := by decide },
  { original := ⟨24087, by norm_num⟩, p := 275491, hp := Block24064.hp275491, r := 8669, t := 154602, hrt := by decide, hc1 := Block24064.hc1275491, hpExp := Block24064.hpExp275491, ht := by decide },
  { original := ⟨24088, by norm_num⟩, p := 275503, hp := Block24064.hp275503, r := 63856, t := 166666, hrt := by decide, hc1 := Block24064.hc1275503, hpExp := Block24064.hpExp275503, ht := by decide },
  { original := ⟨24089, by norm_num⟩, p := 275503, hp := Block24064.hp275503, r := 234794, t := 213780, hrt := by decide, hc1 := Block24064.hc1275503, hpExp := Block24064.hpExp275503, ht := by decide },
  { original := ⟨24090, by norm_num⟩, p := 275503, hp := Block24064.hp275503, r := 245915, t := 170560, hrt := by decide, hc1 := Block24064.hc1275503, hpExp := Block24064.hpExp275503, ht := by decide },
  { original := ⟨24091, by norm_num⟩, p := 275521, hp := Block24064.hp275521, r := 1340, t := 25631, hrt := by decide, hc1 := Block24064.hc1275521, hpExp := Block24064.hpExp275521, ht := by decide },
  { original := ⟨24092, by norm_num⟩, p := 275531, hp := Block24064.hp275531, r := 158048, t := 67770, hrt := by decide, hc1 := Block24064.hc1275531, hpExp := Block24064.hpExp275531, ht := by decide },
  { original := ⟨24093, by norm_num⟩, p := 275573, hp := Block24064.hp275573, r := 17023, t := 179432, hrt := by decide, hc1 := Block24064.hc1275573, hpExp := Block24064.hpExp275573, ht := by decide },
  { original := ⟨24094, by norm_num⟩, p := 275573, hp := Block24064.hp275573, r := 166146, t := 269217, hrt := by decide, hc1 := Block24064.hc1275573, hpExp := Block24064.hpExp275573, ht := by decide },
  { original := ⟨24095, by norm_num⟩, p := 275573, hp := Block24064.hp275573, r := 198301, t := 102497, hrt := by decide, hc1 := Block24064.hc1275573, hpExp := Block24064.hpExp275573, ht := by decide },
  { original := ⟨24096, by norm_num⟩, p := 275579, hp := Block24064.hp275579, r := 255223, t := 699, hrt := by decide, hc1 := Block24064.hc1275579, hpExp := Block24064.hpExp275579, ht := by decide },
  { original := ⟨24097, by norm_num⟩, p := 275593, hp := Block24064.hp275593, r := 148788, t := 14554, hrt := by decide, hc1 := Block24064.hc1275593, hpExp := Block24064.hpExp275593, ht := by decide },
  { original := ⟨24098, by norm_num⟩, p := 275599, hp := Block24064.hp275599, r := 133768, t := 264064, hrt := by decide, hc1 := Block24064.hc1275599, hpExp := Block24064.hpExp275599, ht := by decide },
  { original := ⟨24099, by norm_num⟩, p := 275599, hp := Block24064.hp275599, r := 184296, t := 55723, hrt := by decide, hc1 := Block24064.hc1275599, hpExp := Block24064.hpExp275599, ht := by decide },
  { original := ⟨24100, by norm_num⟩, p := 275599, hp := Block24064.hp275599, r := 229380, t := 231411, hrt := by decide, hc1 := Block24064.hc1275599, hpExp := Block24064.hpExp275599, ht := by decide },
  { original := ⟨24101, by norm_num⟩, p := 275641, hp := Block24064.hp275641, r := 229614, t := 274956, hrt := by decide, hc1 := Block24064.hc1275641, hpExp := Block24064.hpExp275641, ht := by decide },
  { original := ⟨24102, by norm_num⟩, p := 275651, hp := Block24064.hp275651, r := 158192, t := 75836, hrt := by decide, hc1 := Block24064.hc1275651, hpExp := Block24064.hpExp275651, ht := by decide },
  { original := ⟨24103, by norm_num⟩, p := 275657, hp := Block24064.hp275657, r := 95972, t := 238405, hrt := by decide, hc1 := Block24064.hc1275657, hpExp := Block24064.hpExp275657, ht := by decide },
  { original := ⟨24104, by norm_num⟩, p := 275677, hp := Block24064.hp275677, r := 29855, t := 16868, hrt := by decide, hc1 := Block24064.hc1275677, hpExp := Block24064.hpExp275677, ht := by decide },
  { original := ⟨24105, by norm_num⟩, p := 275699, hp := Block24064.hp275699, r := 7896, t := 167407, hrt := by decide, hc1 := Block24064.hc1275699, hpExp := Block24064.hpExp275699, ht := by decide },
  { original := ⟨24106, by norm_num⟩, p := 275699, hp := Block24064.hp275699, r := 232823, t := 129255, hrt := by decide, hc1 := Block24064.hc1275699, hpExp := Block24064.hpExp275699, ht := by decide },
  { original := ⟨24107, by norm_num⟩, p := 275699, hp := Block24064.hp275699, r := 250168, t := 254736, hrt := by decide, hc1 := Block24064.hc1275699, hpExp := Block24064.hpExp275699, ht := by decide },
  { original := ⟨24108, by norm_num⟩, p := 275711, hp := Block24064.hp275711, r := 122322, t := 218143, hrt := by decide, hc1 := Block24064.hc1275711, hpExp := Block24064.hpExp275711, ht := by decide },
  { original := ⟨24109, by norm_num⟩, p := 275711, hp := Block24064.hp275711, r := 132217, t := 28668, hrt := by decide, hc1 := Block24064.hc1275711, hpExp := Block24064.hpExp275711, ht := by decide },
  { original := ⟨24110, by norm_num⟩, p := 275711, hp := Block24064.hp275711, r := 135428, t := 28900, hrt := by decide, hc1 := Block24064.hc1275711, hpExp := Block24064.hpExp275711, ht := by decide },
  { original := ⟨24111, by norm_num⟩, p := 275719, hp := Block24064.hp275719, r := 108756, t := 173782, hrt := by decide, hc1 := Block24064.hc1275719, hpExp := Block24064.hpExp275719, ht := by decide },
  { original := ⟨24112, by norm_num⟩, p := 275729, hp := Block24064.hp275729, r := 54058, t := 111955, hrt := by decide, hc1 := Block24064.hc1275729, hpExp := Block24064.hpExp275729, ht := by decide },
  { original := ⟨24113, by norm_num⟩, p := 275741, hp := Block24064.hp275741, r := 192666, t := 13884, hrt := by decide, hc1 := Block24064.hc1275741, hpExp := Block24064.hpExp275741, ht := by decide },
  { original := ⟨24114, by norm_num⟩, p := 275767, hp := Block24064.hp275767, r := 252371, t := 94200, hrt := by decide, hc1 := Block24064.hc1275767, hpExp := Block24064.hpExp275767, ht := by decide },
  { original := ⟨24115, by norm_num⟩, p := 275813, hp := Block24064.hp275813, r := 240910, t := 50785, hrt := by decide, hc1 := Block24064.hc1275813, hpExp := Block24064.hpExp275813, ht := by decide },
  { original := ⟨24116, by norm_num⟩, p := 275827, hp := Block24064.hp275827, r := 94338, t := 33943, hrt := by decide, hc1 := Block24064.hc1275827, hpExp := Block24064.hpExp275827, ht := by decide },
  { original := ⟨24117, by norm_num⟩, p := 275837, hp := Block24064.hp275837, r := 14745, t := 80720, hrt := by decide, hc1 := Block24064.hc1275837, hpExp := Block24064.hpExp275837, ht := by decide },
  { original := ⟨24118, by norm_num⟩, p := 275837, hp := Block24064.hp275837, r := 16786, t := 66116, hrt := by decide, hc1 := Block24064.hc1275837, hpExp := Block24064.hpExp275837, ht := by decide },
  { original := ⟨24119, by norm_num⟩, p := 275837, hp := Block24064.hp275837, r := 69666, t := 129001, hrt := by decide, hc1 := Block24064.hc1275837, hpExp := Block24064.hpExp275837, ht := by decide },
  { original := ⟨24120, by norm_num⟩, p := 275897, hp := Block24064.hp275897, r := 3386, t := 38161, hrt := by decide, hc1 := Block24064.hc1275897, hpExp := Block24064.hpExp275897, ht := by decide },
  { original := ⟨24121, by norm_num⟩, p := 275917, hp := Block24064.hp275917, r := 163216, t := 111442, hrt := by decide, hc1 := Block24064.hc1275917, hpExp := Block24064.hpExp275917, ht := by decide },
  { original := ⟨24122, by norm_num⟩, p := 275917, hp := Block24064.hp275917, r := 168301, t := 152652, hrt := by decide, hc1 := Block24064.hc1275917, hpExp := Block24064.hpExp275917, ht := by decide },
  { original := ⟨24123, by norm_num⟩, p := 275917, hp := Block24064.hp275917, r := 186175, t := 11823, hrt := by decide, hc1 := Block24064.hc1275917, hpExp := Block24064.hpExp275917, ht := by decide },
  { original := ⟨24124, by norm_num⟩, p := 275921, hp := Block24064.hp275921, r := 108326, t := 102584, hrt := by decide, hc1 := Block24064.hc1275921, hpExp := Block24064.hpExp275921, ht := by decide },
  { original := ⟨24125, by norm_num⟩, p := 275923, hp := Block24064.hp275923, r := 67415, t := 185325, hrt := by decide, hc1 := Block24064.hc1275923, hpExp := Block24064.hpExp275923, ht := by decide },
  { original := ⟨24126, by norm_num⟩, p := 275929, hp := Block24064.hp275929, r := 8288, t := 242482, hrt := by decide, hc1 := Block24064.hc1275929, hpExp := Block24064.hpExp275929, ht := by decide },
  { original := ⟨24127, by norm_num⟩, p := 275929, hp := Block24064.hp275929, r := 31050, t := 269277, hrt := by decide, hc1 := Block24064.hc1275929, hpExp := Block24064.hpExp275929, ht := by decide },
  { original := ⟨24128, by norm_num⟩, p := 275929, hp := Block24064.hp275929, r := 212019, t := 40099, hrt := by decide, hc1 := Block24064.hc1275929, hpExp := Block24064.hpExp275929, ht := by decide },
  { original := ⟨24129, by norm_num⟩, p := 275941, hp := Block24064.hp275941, r := 223487, t := 66993, hrt := by decide, hc1 := Block24064.hc1275941, hpExp := Block24064.hpExp275941, ht := by decide },
  { original := ⟨24130, by norm_num⟩, p := 275963, hp := Block24064.hp275963, r := 268280, t := 96710, hrt := by decide, hc1 := Block24064.hc1275963, hpExp := Block24064.hpExp275963, ht := by decide },
  { original := ⟨24131, by norm_num⟩, p := 275969, hp := Block24064.hp275969, r := 14420, t := 93650, hrt := by decide, hc1 := Block24064.hc1275969, hpExp := Block24064.hpExp275969, ht := by decide },
  { original := ⟨24132, by norm_num⟩, p := 275969, hp := Block24064.hp275969, r := 95442, t := 178448, hrt := by decide, hc1 := Block24064.hc1275969, hpExp := Block24064.hpExp275969, ht := by decide },
  { original := ⟨24133, by norm_num⟩, p := 275969, hp := Block24064.hp275969, r := 119869, t := 3871, hrt := by decide, hc1 := Block24064.hc1275969, hpExp := Block24064.hpExp275969, ht := by decide },
  { original := ⟨24134, by norm_num⟩, p := 275981, hp := Block24064.hp275981, r := 16346, t := 122137, hrt := by decide, hc1 := Block24064.hc1275981, hpExp := Block24064.hpExp275981, ht := by decide },
  { original := ⟨24135, by norm_num⟩, p := 275981, hp := Block24064.hp275981, r := 236881, t := 204312, hrt := by decide, hc1 := Block24064.hc1275981, hpExp := Block24064.hpExp275981, ht := by decide },
  { original := ⟨24136, by norm_num⟩, p := 275981, hp := Block24064.hp275981, r := 259069, t := 225513, hrt := by decide, hc1 := Block24064.hc1275981, hpExp := Block24064.hpExp275981, ht := by decide },
  { original := ⟨24137, by norm_num⟩, p := 275999, hp := Block24064.hp275999, r := 12596, t := 8016, hrt := by decide, hc1 := Block24064.hc1275999, hpExp := Block24064.hpExp275999, ht := by decide },
  { original := ⟨24138, by norm_num⟩, p := 276007, hp := Block24064.hp276007, r := 269365, t := 15521, hrt := by decide, hc1 := Block24064.hc1276007, hpExp := Block24064.hpExp276007, ht := by decide },
  { original := ⟨24139, by norm_num⟩, p := 276019, hp := Block24064.hp276019, r := 47184, t := 107238, hrt := by decide, hc1 := Block24064.hc1276019, hpExp := Block24064.hpExp276019, ht := by decide },
  { original := ⟨24140, by norm_num⟩, p := 276019, hp := Block24064.hp276019, r := 101860, t := 102941, hrt := by decide, hc1 := Block24064.hc1276019, hpExp := Block24064.hpExp276019, ht := by decide },
  { original := ⟨24141, by norm_num⟩, p := 276019, hp := Block24064.hp276019, r := 236899, t := 65840, hrt := by decide, hc1 := Block24064.hc1276019, hpExp := Block24064.hpExp276019, ht := by decide },
  { original := ⟨24142, by norm_num⟩, p := 276037, hp := Block24064.hp276037, r := 244825, t := 212460, hrt := by decide, hc1 := Block24064.hc1276037, hpExp := Block24064.hpExp276037, ht := by decide },
  { original := ⟨24143, by norm_num⟩, p := 276047, hp := Block24064.hp276047, r := 68048, t := 254175, hrt := by decide, hc1 := Block24064.hc1276047, hpExp := Block24064.hpExp276047, ht := by decide },
  { original := ⟨24144, by norm_num⟩, p := 276049, hp := Block24064.hp276049, r := 253614, t := 81060, hrt := by decide, hc1 := Block24064.hc1276049, hpExp := Block24064.hpExp276049, ht := by decide },
  { original := ⟨24145, by norm_num⟩, p := 276079, hp := Block24064.hp276079, r := 64364, t := 134244, hrt := by decide, hc1 := Block24064.hc1276079, hpExp := Block24064.hpExp276079, ht := by decide },
  { original := ⟨24146, by norm_num⟩, p := 276113, hp := Block24064.hp276113, r := 236733, t := 157652, hrt := by decide, hc1 := Block24064.hc1276113, hpExp := Block24064.hpExp276113, ht := by decide },
  { original := ⟨24147, by norm_num⟩, p := 276151, hp := Block24064.hp276151, r := 198049, t := 29642, hrt := by decide, hc1 := Block24064.hc1276151, hpExp := Block24064.hpExp276151, ht := by decide },
  { original := ⟨24148, by norm_num⟩, p := 276173, hp := Block24064.hp276173, r := 140500, t := 75322, hrt := by decide, hc1 := Block24064.hc1276173, hpExp := Block24064.hpExp276173, ht := by decide },
  { original := ⟨24149, by norm_num⟩, p := 276173, hp := Block24064.hp276173, r := 188444, t := 188641, hrt := by decide, hc1 := Block24064.hc1276173, hpExp := Block24064.hpExp276173, ht := by decide },
  { original := ⟨24150, by norm_num⟩, p := 276173, hp := Block24064.hp276173, r := 241138, t := 12210, hrt := by decide, hc1 := Block24064.hc1276173, hpExp := Block24064.hpExp276173, ht := by decide },
  { original := ⟨24151, by norm_num⟩, p := 276181, hp := Block24064.hp276181, r := 193135, t := 184803, hrt := by decide, hc1 := Block24064.hc1276181, hpExp := Block24064.hpExp276181, ht := by decide },
  { original := ⟨24152, by norm_num⟩, p := 276191, hp := Block24064.hp276191, r := 41763, t := 204238, hrt := by decide, hc1 := Block24064.hc1276191, hpExp := Block24064.hpExp276191, ht := by decide },
  { original := ⟨24153, by norm_num⟩, p := 276209, hp := Block24064.hp276209, r := 56687, t := 195622, hrt := by decide, hc1 := Block24064.hc1276209, hpExp := Block24064.hpExp276209, ht := by decide },
  { original := ⟨24154, by norm_num⟩, p := 276229, hp := Block24064.hp276229, r := 52404, t := 120007, hrt := by decide, hc1 := Block24064.hc1276229, hpExp := Block24064.hpExp276229, ht := by decide },
  { original := ⟨24155, by norm_num⟩, p := 276239, hp := Block24064.hp276239, r := 198130, t := 123211, hrt := by decide, hc1 := Block24064.hc1276239, hpExp := Block24064.hpExp276239, ht := by decide },
  { original := ⟨24156, by norm_num⟩, p := 276251, hp := Block24064.hp276251, r := 213872, t := 121838, hrt := by decide, hc1 := Block24064.hc1276251, hpExp := Block24064.hpExp276251, ht := by decide },
  { original := ⟨24157, by norm_num⟩, p := 276257, hp := Block24064.hp276257, r := 171006, t := 20023, hrt := by decide, hc1 := Block24064.hc1276257, hpExp := Block24064.hpExp276257, ht := by decide },
  { original := ⟨24158, by norm_num⟩, p := 276293, hp := Block24064.hp276293, r := 156910, t := 226529, hrt := by decide, hc1 := Block24064.hc1276293, hpExp := Block24064.hpExp276293, ht := by decide },
  { original := ⟨24159, by norm_num⟩, p := 276319, hp := Block24064.hp276319, r := 32526, t := 134128, hrt := by decide, hc1 := Block24064.hc1276319, hpExp := Block24064.hpExp276319, ht := by decide },
  { original := ⟨24160, by norm_num⟩, p := 276323, hp := Block24064.hp276323, r := 58430, t := 165681, hrt := by decide, hc1 := Block24064.hc1276323, hpExp := Block24064.hpExp276323, ht := by decide },
  { original := ⟨24161, by norm_num⟩, p := 276323, hp := Block24064.hp276323, r := 94213, t := 97101, hrt := by decide, hc1 := Block24064.hc1276323, hpExp := Block24064.hpExp276323, ht := by decide },
  { original := ⟨24162, by norm_num⟩, p := 276323, hp := Block24064.hp276323, r := 167870, t := 13541, hrt := by decide, hc1 := Block24064.hc1276323, hpExp := Block24064.hpExp276323, ht := by decide },
  { original := ⟨24163, by norm_num⟩, p := 276371, hp := Block24064.hp276371, r := 88159, t := 217900, hrt := by decide, hc1 := Block24064.hc1276371, hpExp := Block24064.hpExp276371, ht := by decide },
  { original := ⟨24164, by norm_num⟩, p := 276373, hp := Block24064.hp276373, r := 44380, t := 99534, hrt := by decide, hc1 := Block24064.hc1276373, hpExp := Block24064.hpExp276373, ht := by decide },
  { original := ⟨24165, by norm_num⟩, p := 276401, hp := Block24064.hp276401, r := 17863, t := 50145, hrt := by decide, hc1 := Block24064.hc1276401, hpExp := Block24064.hpExp276401, ht := by decide },
  { original := ⟨24166, by norm_num⟩, p := 276449, hp := Block24064.hp276449, r := 155156, t := 40175, hrt := by decide, hc1 := Block24064.hc1276449, hpExp := Block24064.hpExp276449, ht := by decide },
  { original := ⟨24167, by norm_num⟩, p := 276461, hp := Block24064.hp276461, r := 175234, t := 201670, hrt := by decide, hc1 := Block24064.hc1276461, hpExp := Block24064.hpExp276461, ht := by decide },
  { original := ⟨24168, by norm_num⟩, p := 276467, hp := Block24064.hp276467, r := 25449, t := 72848, hrt := by decide, hc1 := Block24064.hc1276467, hpExp := Block24064.hpExp276467, ht := by decide },
  { original := ⟨24169, by norm_num⟩, p := 276503, hp := Block24064.hp276503, r := 40944, t := 263179, hrt := by decide, hc1 := Block24064.hc1276503, hpExp := Block24064.hpExp276503, ht := by decide },
  { original := ⟨24170, by norm_num⟩, p := 276517, hp := Block24064.hp276517, r := 227067, t := 269086, hrt := by decide, hc1 := Block24064.hc1276517, hpExp := Block24064.hpExp276517, ht := by decide },
  { original := ⟨24171, by norm_num⟩, p := 276527, hp := Block24064.hp276527, r := 75031, t := 225674, hrt := by decide, hc1 := Block24064.hc1276527, hpExp := Block24064.hpExp276527, ht := by decide },
  { original := ⟨24172, by norm_num⟩, p := 276553, hp := Block24064.hp276553, r := 122281, t := 191179, hrt := by decide, hc1 := Block24064.hc1276553, hpExp := Block24064.hpExp276553, ht := by decide },
  { original := ⟨24173, by norm_num⟩, p := 276557, hp := Block24064.hp276557, r := 5637, t := 103487, hrt := by decide, hc1 := Block24064.hc1276557, hpExp := Block24064.hpExp276557, ht := by decide },
  { original := ⟨24174, by norm_num⟩, p := 276557, hp := Block24064.hp276557, r := 212362, t := 28953, hrt := by decide, hc1 := Block24064.hc1276557, hpExp := Block24064.hpExp276557, ht := by decide },
  { original := ⟨24175, by norm_num⟩, p := 276557, hp := Block24064.hp276557, r := 242645, t := 144117, hrt := by decide, hc1 := Block24064.hc1276557, hpExp := Block24064.hpExp276557, ht := by decide },
  { original := ⟨24176, by norm_num⟩, p := 276581, hp := Block24064.hp276581, r := 72028, t := 211225, hrt := by decide, hc1 := Block24064.hc1276581, hpExp := Block24064.hpExp276581, ht := by decide },
  { original := ⟨24177, by norm_num⟩, p := 276581, hp := Block24064.hp276581, r := 163502, t := 126733, hrt := by decide, hc1 := Block24064.hc1276581, hpExp := Block24064.hpExp276581, ht := by decide },
  { original := ⟨24178, by norm_num⟩, p := 276581, hp := Block24064.hp276581, r := 224892, t := 215204, hrt := by decide, hc1 := Block24064.hc1276581, hpExp := Block24064.hpExp276581, ht := by decide },
  { original := ⟨24179, by norm_num⟩, p := 276587, hp := Block24064.hp276587, r := 226074, t := 42883, hrt := by decide, hc1 := Block24064.hc1276587, hpExp := Block24064.hpExp276587, ht := by decide },
  { original := ⟨24180, by norm_num⟩, p := 276589, hp := Block24064.hp276589, r := 229733, t := 224746, hrt := by decide, hc1 := Block24064.hc1276589, hpExp := Block24064.hpExp276589, ht := by decide },
  { original := ⟨24181, by norm_num⟩, p := 276593, hp := Block24064.hp276593, r := 122085, t := 4109, hrt := by decide, hc1 := Block24064.hc1276593, hpExp := Block24064.hpExp276593, ht := by decide },
  { original := ⟨24182, by norm_num⟩, p := 276593, hp := Block24064.hp276593, r := 184355, t := 144114, hrt := by decide, hc1 := Block24064.hc1276593, hpExp := Block24064.hpExp276593, ht := by decide },
  { original := ⟨24183, by norm_num⟩, p := 276593, hp := Block24064.hp276593, r := 211313, t := 128370, hrt := by decide, hc1 := Block24064.hc1276593, hpExp := Block24064.hpExp276593, ht := by decide },
  { original := ⟨24184, by norm_num⟩, p := 276623, hp := Block24064.hp276623, r := 175510, t := 84387, hrt := by decide, hc1 := Block24064.hc1276623, hpExp := Block24064.hpExp276623, ht := by decide },
  { original := ⟨24185, by norm_num⟩, p := 276671, hp := Block24064.hp276671, r := 11312, t := 78027, hrt := by decide, hc1 := Block24064.hc1276671, hpExp := Block24064.hpExp276671, ht := by decide },
  { original := ⟨24186, by norm_num⟩, p := 276671, hp := Block24064.hp276671, r := 20200, t := 189540, hrt := by decide, hc1 := Block24064.hc1276671, hpExp := Block24064.hpExp276671, ht := by decide },
  { original := ⟨24187, by norm_num⟩, p := 276671, hp := Block24064.hp276671, r := 253739, t := 9104, hrt := by decide, hc1 := Block24064.hc1276671, hpExp := Block24064.hpExp276671, ht := by decide },
  { original := ⟨24188, by norm_num⟩, p := 276707, hp := Block24064.hp276707, r := 107177, t := 180577, hrt := by decide, hc1 := Block24064.hc1276707, hpExp := Block24064.hpExp276707, ht := by decide },
  { original := ⟨24189, by norm_num⟩, p := 276707, hp := Block24064.hp276707, r := 196524, t := 28640, hrt := by decide, hc1 := Block24064.hc1276707, hpExp := Block24064.hpExp276707, ht := by decide },
  { original := ⟨24190, by norm_num⟩, p := 276707, hp := Block24064.hp276707, r := 269453, t := 67490, hrt := by decide, hc1 := Block24064.hc1276707, hpExp := Block24064.hpExp276707, ht := by decide },
  { original := ⟨24191, by norm_num⟩, p := 276721, hp := Block24064.hp276721, r := 142312, t := 111475, hrt := by decide, hc1 := Block24064.hc1276721, hpExp := Block24064.hpExp276721, ht := by decide },
  { original := ⟨24192, by norm_num⟩, p := 276767, hp := Block24064.hp276767, r := 115358, t := 49496, hrt := by decide, hc1 := Block24064.hc1276767, hpExp := Block24064.hpExp276767, ht := by decide },
  { original := ⟨24193, by norm_num⟩, p := 276779, hp := Block24064.hp276779, r := 93844, t := 185059, hrt := by decide, hc1 := Block24064.hc1276779, hpExp := Block24064.hpExp276779, ht := by decide },
  { original := ⟨24194, by norm_num⟩, p := 276781, hp := Block24064.hp276781, r := 2026, t := 146545, hrt := by decide, hc1 := Block24064.hc1276781, hpExp := Block24064.hpExp276781, ht := by decide },
  { original := ⟨24195, by norm_num⟩, p := 276781, hp := Block24064.hp276781, r := 81721, t := 5702, hrt := by decide, hc1 := Block24064.hc1276781, hpExp := Block24064.hpExp276781, ht := by decide },
  { original := ⟨24196, by norm_num⟩, p := 276781, hp := Block24064.hp276781, r := 85003, t := 124534, hrt := by decide, hc1 := Block24064.hc1276781, hpExp := Block24064.hpExp276781, ht := by decide },
  { original := ⟨24197, by norm_num⟩, p := 276823, hp := Block24064.hp276823, r := 100999, t := 120049, hrt := by decide, hc1 := Block24064.hc1276823, hpExp := Block24064.hpExp276823, ht := by decide },
  { original := ⟨24198, by norm_num⟩, p := 276833, hp := Block24064.hp276833, r := 16359, t := 218286, hrt := by decide, hc1 := Block24064.hc1276833, hpExp := Block24064.hpExp276833, ht := by decide },
  { original := ⟨24199, by norm_num⟩, p := 276833, hp := Block24064.hp276833, r := 183061, t := 172395, hrt := by decide, hc1 := Block24064.hc1276833, hpExp := Block24064.hpExp276833, ht := by decide },
  { original := ⟨24200, by norm_num⟩, p := 276833, hp := Block24064.hp276833, r := 245089, t := 162985, hrt := by decide, hc1 := Block24064.hc1276833, hpExp := Block24064.hpExp276833, ht := by decide },
  { original := ⟨24201, by norm_num⟩, p := 276847, hp := Block24064.hp276847, r := 145399, t := 123786, hrt := by decide, hc1 := Block24064.hc1276847, hpExp := Block24064.hpExp276847, ht := by decide },
  { original := ⟨24202, by norm_num⟩, p := 276883, hp := Block24064.hp276883, r := 35677, t := 17352, hrt := by decide, hc1 := Block24064.hc1276883, hpExp := Block24064.hpExp276883, ht := by decide },
  { original := ⟨24203, by norm_num⟩, p := 276901, hp := Block24064.hp276901, r := 71403, t := 56153, hrt := by decide, hc1 := Block24064.hc1276901, hpExp := Block24064.hpExp276901, ht := by decide },
  { original := ⟨24204, by norm_num⟩, p := 276901, hp := Block24064.hp276901, r := 134455, t := 81513, hrt := by decide, hc1 := Block24064.hc1276901, hpExp := Block24064.hpExp276901, ht := by decide },
  { original := ⟨24205, by norm_num⟩, p := 276901, hp := Block24064.hp276901, r := 210446, t := 139235, hrt := by decide, hc1 := Block24064.hc1276901, hpExp := Block24064.hpExp276901, ht := by decide },
  { original := ⟨24206, by norm_num⟩, p := 276907, hp := Block24064.hp276907, r := 32024, t := 201843, hrt := by decide, hc1 := Block24064.hc1276907, hpExp := Block24064.hpExp276907, ht := by decide },
  { original := ⟨24207, by norm_num⟩, p := 276917, hp := Block24064.hp276917, r := 230964, t := 208727, hrt := by decide, hc1 := Block24064.hc1276917, hpExp := Block24064.hpExp276917, ht := by decide },
  { original := ⟨24208, by norm_num⟩, p := 276919, hp := Block24064.hp276919, r := 226762, t := 207299, hrt := by decide, hc1 := Block24064.hc1276919, hpExp := Block24064.hpExp276919, ht := by decide },
  { original := ⟨24209, by norm_num⟩, p := 276953, hp := Block24064.hp276953, r := 15272, t := 77354, hrt := by decide, hc1 := Block24064.hc1276953, hpExp := Block24064.hpExp276953, ht := by decide },
  { original := ⟨24210, by norm_num⟩, p := 276961, hp := Block24064.hp276961, r := 155739, t := 149358, hrt := by decide, hc1 := Block24064.hc1276961, hpExp := Block24064.hpExp276961, ht := by decide },
  { original := ⟨24211, by norm_num⟩, p := 277007, hp := Block24064.hp277007, r := 189959, t := 76728, hrt := by decide, hc1 := Block24064.hc1277007, hpExp := Block24064.hpExp277007, ht := by decide },
  { original := ⟨24212, by norm_num⟩, p := 277063, hp := Block24064.hp277063, r := 100321, t := 183928, hrt := by decide, hc1 := Block24064.hc1277063, hpExp := Block24064.hpExp277063, ht := by decide },
  { original := ⟨24213, by norm_num⟩, p := 277063, hp := Block24064.hp277063, r := 109214, t := 129515, hrt := by decide, hc1 := Block24064.hc1277063, hpExp := Block24064.hpExp277063, ht := by decide },
  { original := ⟨24214, by norm_num⟩, p := 277063, hp := Block24064.hp277063, r := 119692, t := 240683, hrt := by decide, hc1 := Block24064.hc1277063, hpExp := Block24064.hpExp277063, ht := by decide },
  { original := ⟨24215, by norm_num⟩, p := 277087, hp := Block24064.hp277087, r := 247085, t := 53248, hrt := by decide, hc1 := Block24064.hc1277087, hpExp := Block24064.hpExp277087, ht := by decide },
  { original := ⟨24216, by norm_num⟩, p := 277097, hp := Block24064.hp277097, r := 134284, t := 179052, hrt := by decide, hc1 := Block24064.hc1277097, hpExp := Block24064.hpExp277097, ht := by decide },
  { original := ⟨24217, by norm_num⟩, p := 277099, hp := Block24064.hp277099, r := 23474, t := 127562, hrt := by decide, hc1 := Block24064.hc1277099, hpExp := Block24064.hpExp277099, ht := by decide },
  { original := ⟨24218, by norm_num⟩, p := 277099, hp := Block24064.hp277099, r := 193874, t := 79381, hrt := by decide, hc1 := Block24064.hc1277099, hpExp := Block24064.hpExp277099, ht := by decide },
  { original := ⟨24219, by norm_num⟩, p := 277099, hp := Block24064.hp277099, r := 230192, t := 70156, hrt := by decide, hc1 := Block24064.hc1277099, hpExp := Block24064.hpExp277099, ht := by decide },
  { original := ⟨24220, by norm_num⟩, p := 277157, hp := Block24064.hp277157, r := 113544, t := 35863, hrt := by decide, hc1 := Block24064.hc1277157, hpExp := Block24064.hpExp277157, ht := by decide },
  { original := ⟨24221, by norm_num⟩, p := 277157, hp := Block24064.hp277157, r := 218025, t := 32054, hrt := by decide, hc1 := Block24064.hc1277157, hpExp := Block24064.hpExp277157, ht := by decide },
  { original := ⟨24222, by norm_num⟩, p := 277157, hp := Block24064.hp277157, r := 240689, t := 209240, hrt := by decide, hc1 := Block24064.hc1277157, hpExp := Block24064.hpExp277157, ht := by decide },
  { original := ⟨24223, by norm_num⟩, p := 277163, hp := Block24064.hp277163, r := 190147, t := 211521, hrt := by decide, hc1 := Block24064.hc1277163, hpExp := Block24064.hpExp277163, ht := by decide },
  { original := ⟨24224, by norm_num⟩, p := 277169, hp := Block24064.hp277169, r := 154282, t := 169831, hrt := by decide, hc1 := Block24064.hc1277169, hpExp := Block24064.hpExp277169, ht := by decide },
  { original := ⟨24225, by norm_num⟩, p := 277177, hp := Block24064.hp277177, r := 271726, t := 45986, hrt := by decide, hc1 := Block24064.hc1277177, hpExp := Block24064.hpExp277177, ht := by decide },
  { original := ⟨24226, by norm_num⟩, p := 277183, hp := Block24064.hp277183, r := 123755, t := 121207, hrt := by decide, hc1 := Block24064.hc1277183, hpExp := Block24064.hpExp277183, ht := by decide },
  { original := ⟨24227, by norm_num⟩, p := 277183, hp := Block24064.hp277183, r := 149659, t := 136669, hrt := by decide, hc1 := Block24064.hc1277183, hpExp := Block24064.hpExp277183, ht := by decide },
  { original := ⟨24228, by norm_num⟩, p := 277183, hp := Block24064.hp277183, r := 209319, t := 19307, hrt := by decide, hc1 := Block24064.hc1277183, hpExp := Block24064.hpExp277183, ht := by decide },
  { original := ⟨24229, by norm_num⟩, p := 277247, hp := Block24064.hp277247, r := 189175, t := 97997, hrt := by decide, hc1 := Block24064.hc1277247, hpExp := Block24064.hpExp277247, ht := by decide },
  { original := ⟨24230, by norm_num⟩, p := 277261, hp := Block24064.hp277261, r := 196850, t := 23069, hrt := by decide, hc1 := Block24064.hc1277261, hpExp := Block24064.hpExp277261, ht := by decide },
  { original := ⟨24231, by norm_num⟩, p := 277273, hp := Block24064.hp277273, r := 265740, t := 245823, hrt := by decide, hc1 := Block24064.hc1277273, hpExp := Block24064.hpExp277273, ht := by decide },
  { original := ⟨24232, by norm_num⟩, p := 277297, hp := Block24064.hp277297, r := 140143, t := 36325, hrt := by decide, hc1 := Block24064.hc1277297, hpExp := Block24064.hpExp277297, ht := by decide },
  { original := ⟨24233, by norm_num⟩, p := 277301, hp := Block24064.hp277301, r := 256719, t := 31449, hrt := by decide, hc1 := Block24064.hc1277301, hpExp := Block24064.hpExp277301, ht := by decide },
  { original := ⟨24234, by norm_num⟩, p := 277331, hp := Block24064.hp277331, r := 71050, t := 171654, hrt := by decide, hc1 := Block24064.hc1277331, hpExp := Block24064.hpExp277331, ht := by decide },
  { original := ⟨24235, by norm_num⟩, p := 277363, hp := Block24064.hp277363, r := 258730, t := 168393, hrt := by decide, hc1 := Block24064.hc1277363, hpExp := Block24064.hpExp277363, ht := by decide },
  { original := ⟨24236, by norm_num⟩, p := 277373, hp := Block24064.hp277373, r := 238510, t := 160547, hrt := by decide, hc1 := Block24064.hc1277373, hpExp := Block24064.hpExp277373, ht := by decide },
  { original := ⟨24237, by norm_num⟩, p := 277421, hp := Block24064.hp277421, r := 216240, t := 123503, hrt := by decide, hc1 := Block24064.hc1277421, hpExp := Block24064.hpExp277421, ht := by decide },
  { original := ⟨24238, by norm_num⟩, p := 277427, hp := Block24064.hp277427, r := 26111, t := 151619, hrt := by decide, hc1 := Block24064.hc1277427, hpExp := Block24064.hpExp277427, ht := by decide },
  { original := ⟨24239, by norm_num⟩, p := 277427, hp := Block24064.hp277427, r := 112178, t := 158450, hrt := by decide, hc1 := Block24064.hc1277427, hpExp := Block24064.hpExp277427, ht := by decide },
  { original := ⟨24240, by norm_num⟩, p := 277427, hp := Block24064.hp277427, r := 245590, t := 244785, hrt := by decide, hc1 := Block24064.hc1277427, hpExp := Block24064.hpExp277427, ht := by decide },
  { original := ⟨24241, by norm_num⟩, p := 277429, hp := Block24064.hp277429, r := 86441, t := 129691, hrt := by decide, hc1 := Block24064.hc1277429, hpExp := Block24064.hpExp277429, ht := by decide },
  { original := ⟨24242, by norm_num⟩, p := 277531, hp := Block24064.hp277531, r := 62564, t := 201233, hrt := by decide, hc1 := Block24064.hc1277531, hpExp := Block24064.hpExp277531, ht := by decide },
  { original := ⟨24243, by norm_num⟩, p := 277547, hp := Block24064.hp277547, r := 267956, t := 152587, hrt := by decide, hc1 := Block24064.hc1277547, hpExp := Block24064.hpExp277547, ht := by decide },
  { original := ⟨24244, by norm_num⟩, p := 277549, hp := Block24064.hp277549, r := 8663, t := 108570, hrt := by decide, hc1 := Block24064.hc1277549, hpExp := Block24064.hpExp277549, ht := by decide },
  { original := ⟨24245, by norm_num⟩, p := 277577, hp := Block24064.hp277577, r := 213985, t := 250916, hrt := by decide, hc1 := Block24064.hc1277577, hpExp := Block24064.hpExp277577, ht := by decide },
  { original := ⟨24246, by norm_num⟩, p := 277579, hp := Block24064.hp277579, r := 160628, t := 108462, hrt := by decide, hc1 := Block24064.hc1277579, hpExp := Block24064.hpExp277579, ht := by decide },
  { original := ⟨24247, by norm_num⟩, p := 277597, hp := Block24064.hp277597, r := 46703, t := 190856, hrt := by decide, hc1 := Block24064.hc1277597, hpExp := Block24064.hpExp277597, ht := by decide },
  { original := ⟨24248, by norm_num⟩, p := 277597, hp := Block24064.hp277597, r := 249343, t := 105097, hrt := by decide, hc1 := Block24064.hc1277597, hpExp := Block24064.hpExp277597, ht := by decide },
  { original := ⟨24249, by norm_num⟩, p := 277597, hp := Block24064.hp277597, r := 272918, t := 259241, hrt := by decide, hc1 := Block24064.hc1277597, hpExp := Block24064.hpExp277597, ht := by decide },
  { original := ⟨24250, by norm_num⟩, p := 277601, hp := Block24064.hp277601, r := 240728, t := 176706, hrt := by decide, hc1 := Block24064.hc1277601, hpExp := Block24064.hpExp277601, ht := by decide },
  { original := ⟨24251, by norm_num⟩, p := 277603, hp := Block24064.hp277603, r := 44811, t := 105448, hrt := by decide, hc1 := Block24064.hc1277603, hpExp := Block24064.hpExp277603, ht := by decide },
  { original := ⟨24252, by norm_num⟩, p := 277637, hp := Block24064.hp277637, r := 253699, t := 164580, hrt := by decide, hc1 := Block24064.hc1277637, hpExp := Block24064.hpExp277637, ht := by decide },
  { original := ⟨24253, by norm_num⟩, p := 277657, hp := Block24064.hp277657, r := 230689, t := 191395, hrt := by decide, hc1 := Block24064.hc1277657, hpExp := Block24064.hpExp277657, ht := by decide },
  { original := ⟨24254, by norm_num⟩, p := 277663, hp := Block24064.hp277663, r := 199803, t := 229708, hrt := by decide, hc1 := Block24064.hc1277663, hpExp := Block24064.hpExp277663, ht := by decide },
  { original := ⟨24255, by norm_num⟩, p := 277691, hp := Block24064.hp277691, r := 198342, t := 27951, hrt := by decide, hc1 := Block24064.hc1277691, hpExp := Block24064.hpExp277691, ht := by decide },
  { original := ⟨24256, by norm_num⟩, p := 277703, hp := Block24064.hp277703, r := 241090, t := 178351, hrt := by decide, hc1 := Block24064.hc1277703, hpExp := Block24064.hpExp277703, ht := by decide },
  { original := ⟨24257, by norm_num⟩, p := 277741, hp := Block24064.hp277741, r := 235970, t := 244177, hrt := by decide, hc1 := Block24064.hc1277741, hpExp := Block24064.hpExp277741, ht := by decide },
  { original := ⟨24258, by norm_num⟩, p := 277751, hp := Block24064.hp277751, r := 274623, t := 33502, hrt := by decide, hc1 := Block24064.hc1277751, hpExp := Block24064.hpExp277751, ht := by decide },
  { original := ⟨24259, by norm_num⟩, p := 277787, hp := Block24064.hp277787, r := 238358, t := 241967, hrt := by decide, hc1 := Block24064.hc1277787, hpExp := Block24064.hpExp277787, ht := by decide },
  { original := ⟨24260, by norm_num⟩, p := 277789, hp := Block24064.hp277789, r := 80755, t := 66504, hrt := by decide, hc1 := Block24064.hc1277789, hpExp := Block24064.hpExp277789, ht := by decide },
  { original := ⟨24261, by norm_num⟩, p := 277793, hp := Block24064.hp277793, r := 7698, t := 37262, hrt := by decide, hc1 := Block24064.hc1277793, hpExp := Block24064.hpExp277793, ht := by decide },
  { original := ⟨24262, by norm_num⟩, p := 277793, hp := Block24064.hp277793, r := 116959, t := 120902, hrt := by decide, hc1 := Block24064.hc1277793, hpExp := Block24064.hpExp277793, ht := by decide },
  { original := ⟨24263, by norm_num⟩, p := 277793, hp := Block24064.hp277793, r := 184183, t := 119629, hrt := by decide, hc1 := Block24064.hc1277793, hpExp := Block24064.hpExp277793, ht := by decide },
  { original := ⟨24264, by norm_num⟩, p := 277813, hp := Block24064.hp277813, r := 85409, t := 95116, hrt := by decide, hc1 := Block24064.hc1277813, hpExp := Block24064.hpExp277813, ht := by decide },
  { original := ⟨24265, by norm_num⟩, p := 277813, hp := Block24064.hp277813, r := 117449, t := 233694, hrt := by decide, hc1 := Block24064.hc1277813, hpExp := Block24064.hpExp277813, ht := by decide },
  { original := ⟨24266, by norm_num⟩, p := 277813, hp := Block24064.hp277813, r := 183190, t := 226816, hrt := by decide, hc1 := Block24064.hc1277813, hpExp := Block24064.hpExp277813, ht := by decide },
  { original := ⟨24267, by norm_num⟩, p := 277829, hp := Block24064.hp277829, r := 112298, t := 183067, hrt := by decide, hc1 := Block24064.hc1277829, hpExp := Block24064.hpExp277829, ht := by decide },
  { original := ⟨24268, by norm_num⟩, p := 277847, hp := Block24064.hp277847, r := 64450, t := 20688, hrt := by decide, hc1 := Block24064.hc1277847, hpExp := Block24064.hpExp277847, ht := by decide },
  { original := ⟨24269, by norm_num⟩, p := 277883, hp := Block24064.hp277883, r := 46908, t := 166683, hrt := by decide, hc1 := Block24064.hc1277883, hpExp := Block24064.hpExp277883, ht := by decide },
  { original := ⟨24270, by norm_num⟩, p := 277883, hp := Block24064.hp277883, r := 56266, t := 221097, hrt := by decide, hc1 := Block24064.hc1277883, hpExp := Block24064.hpExp277883, ht := by decide },
  { original := ⟨24271, by norm_num⟩, p := 277883, hp := Block24064.hp277883, r := 125287, t := 167986, hrt := by decide, hc1 := Block24064.hc1277883, hpExp := Block24064.hpExp277883, ht := by decide },
  { original := ⟨24272, by norm_num⟩, p := 277891, hp := Block24064.hp277891, r := 89572, t := 74632, hrt := by decide, hc1 := Block24064.hc1277891, hpExp := Block24064.hpExp277891, ht := by decide },
  { original := ⟨24273, by norm_num⟩, p := 277903, hp := Block24064.hp277903, r := 112425, t := 18656, hrt := by decide, hc1 := Block24064.hc1277903, hpExp := Block24064.hpExp277903, ht := by decide },
  { original := ⟨24274, by norm_num⟩, p := 277919, hp := Block24064.hp277919, r := 109230, t := 223581, hrt := by decide, hc1 := Block24064.hc1277919, hpExp := Block24064.hpExp277919, ht := by decide },
  { original := ⟨24275, by norm_num⟩, p := 277961, hp := Block24064.hp277961, r := 176946, t := 114904, hrt := by decide, hc1 := Block24064.hc1277961, hpExp := Block24064.hpExp277961, ht := by decide },
  { original := ⟨24276, by norm_num⟩, p := 277999, hp := Block24064.hp277999, r := 5063, t := 129816, hrt := by decide, hc1 := Block24064.hc1277999, hpExp := Block24064.hpExp277999, ht := by decide },
  { original := ⟨24277, by norm_num⟩, p := 277999, hp := Block24064.hp277999, r := 125780, t := 120715, hrt := by decide, hc1 := Block24064.hc1277999, hpExp := Block24064.hpExp277999, ht := by decide },
  { original := ⟨24278, by norm_num⟩, p := 277999, hp := Block24064.hp277999, r := 251359, t := 27468, hrt := by decide, hc1 := Block24064.hc1277999, hpExp := Block24064.hpExp277999, ht := by decide },
  { original := ⟨24279, by norm_num⟩, p := 278017, hp := Block24064.hp278017, r := 257322, t := 73448, hrt := by decide, hc1 := Block24064.hc1278017, hpExp := Block24064.hpExp278017, ht := by decide },
  { original := ⟨24280, by norm_num⟩, p := 278029, hp := Block24064.hp278029, r := 122595, t := 18370, hrt := by decide, hc1 := Block24064.hc1278029, hpExp := Block24064.hpExp278029, ht := by decide },
  { original := ⟨24281, by norm_num⟩, p := 278051, hp := Block24064.hp278051, r := 67616, t := 111484, hrt := by decide, hc1 := Block24064.hc1278051, hpExp := Block24064.hpExp278051, ht := by decide },
  { original := ⟨24282, by norm_num⟩, p := 278063, hp := Block24064.hp278063, r := 222722, t := 146965, hrt := by decide, hc1 := Block24064.hc1278063, hpExp := Block24064.hpExp278063, ht := by decide },
  { original := ⟨24283, by norm_num⟩, p := 278087, hp := Block24064.hp278087, r := 95401, t := 73698, hrt := by decide, hc1 := Block24064.hc1278087, hpExp := Block24064.hpExp278087, ht := by decide },
  { original := ⟨24284, by norm_num⟩, p := 278111, hp := Block24064.hp278111, r := 5005, t := 4679, hrt := by decide, hc1 := Block24064.hc1278111, hpExp := Block24064.hpExp278111, ht := by decide },
  { original := ⟨24285, by norm_num⟩, p := 278119, hp := Block24064.hp278119, r := 180314, t := 946, hrt := by decide, hc1 := Block24064.hc1278119, hpExp := Block24064.hpExp278119, ht := by decide },
  { original := ⟨24286, by norm_num⟩, p := 278123, hp := Block24064.hp278123, r := 148580, t := 223651, hrt := by decide, hc1 := Block24064.hc1278123, hpExp := Block24064.hpExp278123, ht := by decide },
  { original := ⟨24287, by norm_num⟩, p := 278123, hp := Block24064.hp278123, r := 161246, t := 225285, hrt := by decide, hc1 := Block24064.hc1278123, hpExp := Block24064.hpExp278123, ht := by decide },
  { original := ⟨24288, by norm_num⟩, p := 278123, hp := Block24064.hp278123, r := 179850, t := 107310, hrt := by decide, hc1 := Block24064.hc1278123, hpExp := Block24064.hpExp278123, ht := by decide },
  { original := ⟨24289, by norm_num⟩, p := 278143, hp := Block24064.hp278143, r := 254485, t := 218283, hrt := by decide, hc1 := Block24064.hc1278143, hpExp := Block24064.hpExp278143, ht := by decide },
  { original := ⟨24290, by norm_num⟩, p := 278147, hp := Block24064.hp278147, r := 161981, t := 46489, hrt := by decide, hc1 := Block24064.hc1278147, hpExp := Block24064.hpExp278147, ht := by decide },
  { original := ⟨24291, by norm_num⟩, p := 278149, hp := Block24064.hp278149, r := 82418, t := 6156, hrt := by decide, hc1 := Block24064.hc1278149, hpExp := Block24064.hpExp278149, ht := by decide },
  { original := ⟨24292, by norm_num⟩, p := 278177, hp := Block24064.hp278177, r := 44926, t := 79952, hrt := by decide, hc1 := Block24064.hc1278177, hpExp := Block24064.hpExp278177, ht := by decide },
  { original := ⟨24293, by norm_num⟩, p := 278177, hp := Block24064.hp278177, r := 141005, t := 204104, hrt := by decide, hc1 := Block24064.hc1278177, hpExp := Block24064.hpExp278177, ht := by decide },
  { original := ⟨24294, by norm_num⟩, p := 278177, hp := Block24064.hp278177, r := 185090, t := 272298, hrt := by decide, hc1 := Block24064.hc1278177, hpExp := Block24064.hpExp278177, ht := by decide },
  { original := ⟨24295, by norm_num⟩, p := 278207, hp := Block24064.hp278207, r := 14241, t := 16893, hrt := by decide, hc1 := Block24064.hc1278207, hpExp := Block24064.hpExp278207, ht := by decide },
  { original := ⟨24296, by norm_num⟩, p := 278219, hp := Block24064.hp278219, r := 105946, t := 192006, hrt := by decide, hc1 := Block24064.hc1278219, hpExp := Block24064.hpExp278219, ht := by decide },
  { original := ⟨24297, by norm_num⟩, p := 278227, hp := Block24064.hp278227, r := 219658, t := 257262, hrt := by decide, hc1 := Block24064.hc1278227, hpExp := Block24064.hpExp278227, ht := by decide },
  { original := ⟨24298, by norm_num⟩, p := 278233, hp := Block24064.hp278233, r := 27891, t := 105543, hrt := by decide, hc1 := Block24064.hc1278233, hpExp := Block24064.hpExp278233, ht := by decide },
  { original := ⟨24299, by norm_num⟩, p := 278261, hp := Block24064.hp278261, r := 144271, t := 225749, hrt := by decide, hc1 := Block24064.hc1278261, hpExp := Block24064.hpExp278261, ht := by decide },
  { original := ⟨24300, by norm_num⟩, p := 278261, hp := Block24064.hp278261, r := 145422, t := 145474, hrt := by decide, hc1 := Block24064.hc1278261, hpExp := Block24064.hpExp278261, ht := by decide },
  { original := ⟨24301, by norm_num⟩, p := 278261, hp := Block24064.hp278261, r := 188007, t := 185299, hrt := by decide, hc1 := Block24064.hc1278261, hpExp := Block24064.hpExp278261, ht := by decide },
  { original := ⟨24302, by norm_num⟩, p := 278269, hp := Block24064.hp278269, r := 185243, t := 114942, hrt := by decide, hc1 := Block24064.hc1278269, hpExp := Block24064.hpExp278269, ht := by decide },
  { original := ⟨24303, by norm_num⟩, p := 278279, hp := Block24064.hp278279, r := 141276, t := 22227, hrt := by decide, hc1 := Block24064.hc1278279, hpExp := Block24064.hpExp278279, ht := by decide },
  { original := ⟨24304, by norm_num⟩, p := 278329, hp := Block24064.hp278329, r := 200101, t := 120907, hrt := by decide, hc1 := Block24064.hc1278329, hpExp := Block24064.hpExp278329, ht := by decide },
  { original := ⟨24305, by norm_num⟩, p := 278347, hp := Block24064.hp278347, r := 190018, t := 115043, hrt := by decide, hc1 := Block24064.hc1278347, hpExp := Block24064.hpExp278347, ht := by decide },
  { original := ⟨24306, by norm_num⟩, p := 278353, hp := Block24064.hp278353, r := 277187, t := 121844, hrt := by decide, hc1 := Block24064.hc1278353, hpExp := Block24064.hpExp278353, ht := by decide },
  { original := ⟨24307, by norm_num⟩, p := 278387, hp := Block24064.hp278387, r := 122209, t := 99552, hrt := by decide, hc1 := Block24064.hc1278387, hpExp := Block24064.hpExp278387, ht := by decide },
  { original := ⟨24308, by norm_num⟩, p := 278413, hp := Block24064.hp278413, r := 71767, t := 194049, hrt := by decide, hc1 := Block24064.hc1278413, hpExp := Block24064.hpExp278413, ht := by decide },
  { original := ⟨24309, by norm_num⟩, p := 278437, hp := Block24064.hp278437, r := 235707, t := 258226, hrt := by decide, hc1 := Block24064.hc1278437, hpExp := Block24064.hpExp278437, ht := by decide },
  { original := ⟨24310, by norm_num⟩, p := 278459, hp := Block24064.hp278459, r := 215754, t := 9282, hrt := by decide, hc1 := Block24064.hc1278459, hpExp := Block24064.hpExp278459, ht := by decide },
  { original := ⟨24311, by norm_num⟩, p := 278489, hp := Block24064.hp278489, r := 2059, t := 64379, hrt := by decide, hc1 := Block24064.hc1278489, hpExp := Block24064.hpExp278489, ht := by decide },
  { original := ⟨24312, by norm_num⟩, p := 278489, hp := Block24064.hp278489, r := 15958, t := 205704, hrt := by decide, hc1 := Block24064.hc1278489, hpExp := Block24064.hpExp278489, ht := by decide },
  { original := ⟨24313, by norm_num⟩, p := 278489, hp := Block24064.hp278489, r := 196749, t := 8406, hrt := by decide, hc1 := Block24064.hc1278489, hpExp := Block24064.hpExp278489, ht := by decide },
  { original := ⟨24314, by norm_num⟩, p := 278491, hp := Block24064.hp278491, r := 23403, t := 239301, hrt := by decide, hc1 := Block24064.hc1278491, hpExp := Block24064.hpExp278491, ht := by decide },
  { original := ⟨24315, by norm_num⟩, p := 278491, hp := Block24064.hp278491, r := 46501, t := 135844, hrt := by decide, hc1 := Block24064.hc1278491, hpExp := Block24064.hpExp278491, ht := by decide },
  { original := ⟨24316, by norm_num⟩, p := 278491, hp := Block24064.hp278491, r := 250897, t := 181837, hrt := by decide, hc1 := Block24064.hc1278491, hpExp := Block24064.hpExp278491, ht := by decide },
  { original := ⟨24317, by norm_num⟩, p := 278497, hp := Block24064.hp278497, r := 6885, t := 162696, hrt := by decide, hc1 := Block24064.hc1278497, hpExp := Block24064.hpExp278497, ht := by decide },
  { original := ⟨24318, by norm_num⟩, p := 278497, hp := Block24064.hp278497, r := 69659, t := 46925, hrt := by decide, hc1 := Block24064.hc1278497, hpExp := Block24064.hpExp278497, ht := by decide },
  { original := ⟨24319, by norm_num⟩, p := 278497, hp := Block24064.hp278497, r := 191791, t := 68876, hrt := by decide, hc1 := Block24064.hc1278497, hpExp := Block24064.hpExp278497, ht := by decide },
  { original := ⟨24320, by norm_num⟩, p := 278501, hp := Block24064.hp278501, r := 107676, t := 228141, hrt := by decide, hc1 := Block24064.hc1278501, hpExp := Block24064.hpExp278501, ht := by decide },
  { original := ⟨24321, by norm_num⟩, p := 278543, hp := Block24064.hp278543, r := 47789, t := 176949, hrt := by decide, hc1 := Block24064.hc1278543, hpExp := Block24064.hpExp278543, ht := by decide },
  { original := ⟨24322, by norm_num⟩, p := 278549, hp := Block24064.hp278549, r := 87112, t := 207596, hrt := by decide, hc1 := Block24064.hc1278549, hpExp := Block24064.hpExp278549, ht := by decide },
  { original := ⟨24323, by norm_num⟩, p := 278561, hp := Block24064.hp278561, r := 112538, t := 158024, hrt := by decide, hc1 := Block24064.hc1278561, hpExp := Block24064.hpExp278561, ht := by decide },
  { original := ⟨24324, by norm_num⟩, p := 278563, hp := Block24064.hp278563, r := 53966, t := 175653, hrt := by decide, hc1 := Block24064.hc1278563, hpExp := Block24064.hpExp278563, ht := by decide },
  { original := ⟨24325, by norm_num⟩, p := 278591, hp := Block24064.hp278591, r := 198344, t := 215471, hrt := by decide, hc1 := Block24064.hc1278591, hpExp := Block24064.hpExp278591, ht := by decide },
  { original := ⟨24326, by norm_num⟩, p := 278609, hp := Block24064.hp278609, r := 240712, t := 272036, hrt := by decide, hc1 := Block24064.hc1278609, hpExp := Block24064.hpExp278609, ht := by decide },
  { original := ⟨24327, by norm_num⟩, p := 278617, hp := Block24064.hp278617, r := 145233, t := 276626, hrt := by decide, hc1 := Block24064.hc1278617, hpExp := Block24064.hpExp278617, ht := by decide },
  { original := ⟨24328, by norm_num⟩, p := 278623, hp := Block24064.hp278623, r := 76947, t := 27286, hrt := by decide, hc1 := Block24064.hc1278623, hpExp := Block24064.hpExp278623, ht := by decide },
  { original := ⟨24329, by norm_num⟩, p := 278627, hp := Block24064.hp278627, r := 267520, t := 136082, hrt := by decide, hc1 := Block24064.hc1278627, hpExp := Block24064.hpExp278627, ht := by decide },
  { original := ⟨24330, by norm_num⟩, p := 278639, hp := Block24064.hp278639, r := 167009, t := 53905, hrt := by decide, hc1 := Block24064.hc1278639, hpExp := Block24064.hpExp278639, ht := by decide },
  { original := ⟨24331, by norm_num⟩, p := 278651, hp := Block24064.hp278651, r := 214107, t := 273549, hrt := by decide, hc1 := Block24064.hc1278651, hpExp := Block24064.hpExp278651, ht := by decide },
  { original := ⟨24332, by norm_num⟩, p := 278671, hp := Block24064.hp278671, r := 140883, t := 84058, hrt := by decide, hc1 := Block24064.hc1278671, hpExp := Block24064.hpExp278671, ht := by decide },
  { original := ⟨24333, by norm_num⟩, p := 278687, hp := Block24064.hp278687, r := 60507, t := 114156, hrt := by decide, hc1 := Block24064.hc1278687, hpExp := Block24064.hpExp278687, ht := by decide },
  { original := ⟨24334, by norm_num⟩, p := 278717, hp := Block24064.hp278717, r := 54926, t := 200068, hrt := by decide, hc1 := Block24064.hc1278717, hpExp := Block24064.hpExp278717, ht := by decide },
  { original := ⟨24335, by norm_num⟩, p := 278717, hp := Block24064.hp278717, r := 78338, t := 160389, hrt := by decide, hc1 := Block24064.hc1278717, hpExp := Block24064.hpExp278717, ht := by decide },
  { original := ⟨24336, by norm_num⟩, p := 278717, hp := Block24064.hp278717, r := 268448, t := 196977, hrt := by decide, hc1 := Block24064.hc1278717, hpExp := Block24064.hpExp278717, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime24064 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert24064 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert24064_original : CertSeq 24064 cert24064 := by intro i; fin_cases i <;> rfl

theorem cert24064_rawRoot (i : Fin 256) : rawEval (cert24064 i).p (cert24064 i).r = 0 := by
  exact cert_rawRoot (cert24064 i)

@[simp] theorem prime24064_absNorm (i : Fin 256) :
    (prime24064 i).asIdeal.absNorm = (cert24064 i).p := by
  simp [prime24064]

@[simp] theorem prime24064_inertiaDeg (i : Fin 256) :
    (prime24064 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime24064]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert24064_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert24064_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24064_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime24064_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
