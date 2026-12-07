import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block19456
theorem hp218149 : Nat.Prime 218149 := by norm_num
theorem hc1218149 : (K28Cubic.c1 : ZMod 218149) ≠ 0 := by decide
theorem hpExp218149 : ¬ 218149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218171 : Nat.Prime 218171 := by norm_num
theorem hc1218171 : (K28Cubic.c1 : ZMod 218171) ≠ 0 := by decide
theorem hpExp218171 : ¬ 218171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218191 : Nat.Prime 218191 := by norm_num
theorem hc1218191 : (K28Cubic.c1 : ZMod 218191) ≠ 0 := by decide
theorem hpExp218191 : ¬ 218191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218213 : Nat.Prime 218213 := by norm_num
theorem hc1218213 : (K28Cubic.c1 : ZMod 218213) ≠ 0 := by decide
theorem hpExp218213 : ¬ 218213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218357 : Nat.Prime 218357 := by norm_num
theorem hc1218357 : (K28Cubic.c1 : ZMod 218357) ≠ 0 := by decide
theorem hpExp218357 : ¬ 218357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218371 : Nat.Prime 218371 := by norm_num
theorem hc1218371 : (K28Cubic.c1 : ZMod 218371) ≠ 0 := by decide
theorem hpExp218371 : ¬ 218371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218401 : Nat.Prime 218401 := by norm_num
theorem hc1218401 : (K28Cubic.c1 : ZMod 218401) ≠ 0 := by decide
theorem hpExp218401 : ¬ 218401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218417 : Nat.Prime 218417 := by norm_num
theorem hc1218417 : (K28Cubic.c1 : ZMod 218417) ≠ 0 := by decide
theorem hpExp218417 : ¬ 218417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218437 : Nat.Prime 218437 := by norm_num
theorem hc1218437 : (K28Cubic.c1 : ZMod 218437) ≠ 0 := by decide
theorem hpExp218437 : ¬ 218437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218453 : Nat.Prime 218453 := by norm_num
theorem hc1218453 : (K28Cubic.c1 : ZMod 218453) ≠ 0 := by decide
theorem hpExp218453 : ¬ 218453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218459 : Nat.Prime 218459 := by norm_num
theorem hc1218459 : (K28Cubic.c1 : ZMod 218459) ≠ 0 := by decide
theorem hpExp218459 : ¬ 218459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218479 : Nat.Prime 218479 := by norm_num
theorem hc1218479 : (K28Cubic.c1 : ZMod 218479) ≠ 0 := by decide
theorem hpExp218479 : ¬ 218479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218509 : Nat.Prime 218509 := by norm_num
theorem hc1218509 : (K28Cubic.c1 : ZMod 218509) ≠ 0 := by decide
theorem hpExp218509 : ¬ 218509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218513 : Nat.Prime 218513 := by norm_num
theorem hc1218513 : (K28Cubic.c1 : ZMod 218513) ≠ 0 := by decide
theorem hpExp218513 : ¬ 218513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218521 : Nat.Prime 218521 := by norm_num
theorem hc1218521 : (K28Cubic.c1 : ZMod 218521) ≠ 0 := by decide
theorem hpExp218521 : ¬ 218521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218527 : Nat.Prime 218527 := by norm_num
theorem hc1218527 : (K28Cubic.c1 : ZMod 218527) ≠ 0 := by decide
theorem hpExp218527 : ¬ 218527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218531 : Nat.Prime 218531 := by norm_num
theorem hc1218531 : (K28Cubic.c1 : ZMod 218531) ≠ 0 := by decide
theorem hpExp218531 : ¬ 218531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218549 : Nat.Prime 218549 := by norm_num
theorem hc1218549 : (K28Cubic.c1 : ZMod 218549) ≠ 0 := by decide
theorem hpExp218549 : ¬ 218549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218551 : Nat.Prime 218551 := by norm_num
theorem hc1218551 : (K28Cubic.c1 : ZMod 218551) ≠ 0 := by decide
theorem hpExp218551 : ¬ 218551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218579 : Nat.Prime 218579 := by norm_num
theorem hc1218579 : (K28Cubic.c1 : ZMod 218579) ≠ 0 := by decide
theorem hpExp218579 : ¬ 218579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218591 : Nat.Prime 218591 := by norm_num
theorem hc1218591 : (K28Cubic.c1 : ZMod 218591) ≠ 0 := by decide
theorem hpExp218591 : ¬ 218591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218599 : Nat.Prime 218599 := by norm_num
theorem hc1218599 : (K28Cubic.c1 : ZMod 218599) ≠ 0 := by decide
theorem hpExp218599 : ¬ 218599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218623 : Nat.Prime 218623 := by norm_num
theorem hc1218623 : (K28Cubic.c1 : ZMod 218623) ≠ 0 := by decide
theorem hpExp218623 : ¬ 218623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218627 : Nat.Prime 218627 := by norm_num
theorem hc1218627 : (K28Cubic.c1 : ZMod 218627) ≠ 0 := by decide
theorem hpExp218627 : ¬ 218627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218629 : Nat.Prime 218629 := by norm_num
theorem hc1218629 : (K28Cubic.c1 : ZMod 218629) ≠ 0 := by decide
theorem hpExp218629 : ¬ 218629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218641 : Nat.Prime 218641 := by norm_num
theorem hc1218641 : (K28Cubic.c1 : ZMod 218641) ≠ 0 := by decide
theorem hpExp218641 : ¬ 218641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218651 : Nat.Prime 218651 := by norm_num
theorem hc1218651 : (K28Cubic.c1 : ZMod 218651) ≠ 0 := by decide
theorem hpExp218651 : ¬ 218651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218711 : Nat.Prime 218711 := by norm_num
theorem hc1218711 : (K28Cubic.c1 : ZMod 218711) ≠ 0 := by decide
theorem hpExp218711 : ¬ 218711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218717 : Nat.Prime 218717 := by norm_num
theorem hc1218717 : (K28Cubic.c1 : ZMod 218717) ≠ 0 := by decide
theorem hpExp218717 : ¬ 218717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218719 : Nat.Prime 218719 := by norm_num
theorem hc1218719 : (K28Cubic.c1 : ZMod 218719) ≠ 0 := by decide
theorem hpExp218719 : ¬ 218719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218723 : Nat.Prime 218723 := by norm_num
theorem hc1218723 : (K28Cubic.c1 : ZMod 218723) ≠ 0 := by decide
theorem hpExp218723 : ¬ 218723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218737 : Nat.Prime 218737 := by norm_num
theorem hc1218737 : (K28Cubic.c1 : ZMod 218737) ≠ 0 := by decide
theorem hpExp218737 : ¬ 218737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218749 : Nat.Prime 218749 := by norm_num
theorem hc1218749 : (K28Cubic.c1 : ZMod 218749) ≠ 0 := by decide
theorem hpExp218749 : ¬ 218749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218761 : Nat.Prime 218761 := by norm_num
theorem hc1218761 : (K28Cubic.c1 : ZMod 218761) ≠ 0 := by decide
theorem hpExp218761 : ¬ 218761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218833 : Nat.Prime 218833 := by norm_num
theorem hc1218833 : (K28Cubic.c1 : ZMod 218833) ≠ 0 := by decide
theorem hpExp218833 : ¬ 218833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218839 : Nat.Prime 218839 := by norm_num
theorem hc1218839 : (K28Cubic.c1 : ZMod 218839) ≠ 0 := by decide
theorem hpExp218839 : ¬ 218839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218843 : Nat.Prime 218843 := by norm_num
theorem hc1218843 : (K28Cubic.c1 : ZMod 218843) ≠ 0 := by decide
theorem hpExp218843 : ¬ 218843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218887 : Nat.Prime 218887 := by norm_num
theorem hc1218887 : (K28Cubic.c1 : ZMod 218887) ≠ 0 := by decide
theorem hpExp218887 : ¬ 218887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218923 : Nat.Prime 218923 := by norm_num
theorem hc1218923 : (K28Cubic.c1 : ZMod 218923) ≠ 0 := by decide
theorem hpExp218923 : ¬ 218923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218941 : Nat.Prime 218941 := by norm_num
theorem hc1218941 : (K28Cubic.c1 : ZMod 218941) ≠ 0 := by decide
theorem hpExp218941 : ¬ 218941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218969 : Nat.Prime 218969 := by norm_num
theorem hc1218969 : (K28Cubic.c1 : ZMod 218969) ≠ 0 := by decide
theorem hpExp218969 : ¬ 218969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218987 : Nat.Prime 218987 := by norm_num
theorem hc1218987 : (K28Cubic.c1 : ZMod 218987) ≠ 0 := by decide
theorem hpExp218987 : ¬ 218987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218989 : Nat.Prime 218989 := by norm_num
theorem hc1218989 : (K28Cubic.c1 : ZMod 218989) ≠ 0 := by decide
theorem hpExp218989 : ¬ 218989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp218993 : Nat.Prime 218993 := by norm_num
theorem hc1218993 : (K28Cubic.c1 : ZMod 218993) ≠ 0 := by decide
theorem hpExp218993 : ¬ 218993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 218993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219017 : Nat.Prime 219017 := by norm_num
theorem hc1219017 : (K28Cubic.c1 : ZMod 219017) ≠ 0 := by decide
theorem hpExp219017 : ¬ 219017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219031 : Nat.Prime 219031 := by norm_num
theorem hc1219031 : (K28Cubic.c1 : ZMod 219031) ≠ 0 := by decide
theorem hpExp219031 : ¬ 219031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219053 : Nat.Prime 219053 := by norm_num
theorem hc1219053 : (K28Cubic.c1 : ZMod 219053) ≠ 0 := by decide
theorem hpExp219053 : ¬ 219053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219059 : Nat.Prime 219059 := by norm_num
theorem hc1219059 : (K28Cubic.c1 : ZMod 219059) ≠ 0 := by decide
theorem hpExp219059 : ¬ 219059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219083 : Nat.Prime 219083 := by norm_num
theorem hc1219083 : (K28Cubic.c1 : ZMod 219083) ≠ 0 := by decide
theorem hpExp219083 : ¬ 219083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219091 : Nat.Prime 219091 := by norm_num
theorem hc1219091 : (K28Cubic.c1 : ZMod 219091) ≠ 0 := by decide
theorem hpExp219091 : ¬ 219091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219119 : Nat.Prime 219119 := by norm_num
theorem hc1219119 : (K28Cubic.c1 : ZMod 219119) ≠ 0 := by decide
theorem hpExp219119 : ¬ 219119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219187 : Nat.Prime 219187 := by norm_num
theorem hc1219187 : (K28Cubic.c1 : ZMod 219187) ≠ 0 := by decide
theorem hpExp219187 : ¬ 219187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219277 : Nat.Prime 219277 := by norm_num
theorem hc1219277 : (K28Cubic.c1 : ZMod 219277) ≠ 0 := by decide
theorem hpExp219277 : ¬ 219277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219281 : Nat.Prime 219281 := by norm_num
theorem hc1219281 : (K28Cubic.c1 : ZMod 219281) ≠ 0 := by decide
theorem hpExp219281 : ¬ 219281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219293 : Nat.Prime 219293 := by norm_num
theorem hc1219293 : (K28Cubic.c1 : ZMod 219293) ≠ 0 := by decide
theorem hpExp219293 : ¬ 219293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219313 : Nat.Prime 219313 := by norm_num
theorem hc1219313 : (K28Cubic.c1 : ZMod 219313) ≠ 0 := by decide
theorem hpExp219313 : ¬ 219313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219353 : Nat.Prime 219353 := by norm_num
theorem hc1219353 : (K28Cubic.c1 : ZMod 219353) ≠ 0 := by decide
theorem hpExp219353 : ¬ 219353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219361 : Nat.Prime 219361 := by norm_num
theorem hc1219361 : (K28Cubic.c1 : ZMod 219361) ≠ 0 := by decide
theorem hpExp219361 : ¬ 219361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219371 : Nat.Prime 219371 := by norm_num
theorem hc1219371 : (K28Cubic.c1 : ZMod 219371) ≠ 0 := by decide
theorem hpExp219371 : ¬ 219371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219389 : Nat.Prime 219389 := by norm_num
theorem hc1219389 : (K28Cubic.c1 : ZMod 219389) ≠ 0 := by decide
theorem hpExp219389 : ¬ 219389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219407 : Nat.Prime 219407 := by norm_num
theorem hc1219407 : (K28Cubic.c1 : ZMod 219407) ≠ 0 := by decide
theorem hpExp219407 : ¬ 219407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219409 : Nat.Prime 219409 := by norm_num
theorem hc1219409 : (K28Cubic.c1 : ZMod 219409) ≠ 0 := by decide
theorem hpExp219409 : ¬ 219409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219433 : Nat.Prime 219433 := by norm_num
theorem hc1219433 : (K28Cubic.c1 : ZMod 219433) ≠ 0 := by decide
theorem hpExp219433 : ¬ 219433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219451 : Nat.Prime 219451 := by norm_num
theorem hc1219451 : (K28Cubic.c1 : ZMod 219451) ≠ 0 := by decide
theorem hpExp219451 : ¬ 219451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219463 : Nat.Prime 219463 := by norm_num
theorem hc1219463 : (K28Cubic.c1 : ZMod 219463) ≠ 0 := by decide
theorem hpExp219463 : ¬ 219463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219467 : Nat.Prime 219467 := by norm_num
theorem hc1219467 : (K28Cubic.c1 : ZMod 219467) ≠ 0 := by decide
theorem hpExp219467 : ¬ 219467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219503 : Nat.Prime 219503 := by norm_num
theorem hc1219503 : (K28Cubic.c1 : ZMod 219503) ≠ 0 := by decide
theorem hpExp219503 : ¬ 219503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219517 : Nat.Prime 219517 := by norm_num
theorem hc1219517 : (K28Cubic.c1 : ZMod 219517) ≠ 0 := by decide
theorem hpExp219517 : ¬ 219517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219533 : Nat.Prime 219533 := by norm_num
theorem hc1219533 : (K28Cubic.c1 : ZMod 219533) ≠ 0 := by decide
theorem hpExp219533 : ¬ 219533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219547 : Nat.Prime 219547 := by norm_num
theorem hc1219547 : (K28Cubic.c1 : ZMod 219547) ≠ 0 := by decide
theorem hpExp219547 : ¬ 219547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219577 : Nat.Prime 219577 := by norm_num
theorem hc1219577 : (K28Cubic.c1 : ZMod 219577) ≠ 0 := by decide
theorem hpExp219577 : ¬ 219577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219607 : Nat.Prime 219607 := by norm_num
theorem hc1219607 : (K28Cubic.c1 : ZMod 219607) ≠ 0 := by decide
theorem hpExp219607 : ¬ 219607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219613 : Nat.Prime 219613 := by norm_num
theorem hc1219613 : (K28Cubic.c1 : ZMod 219613) ≠ 0 := by decide
theorem hpExp219613 : ¬ 219613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219629 : Nat.Prime 219629 := by norm_num
theorem hc1219629 : (K28Cubic.c1 : ZMod 219629) ≠ 0 := by decide
theorem hpExp219629 : ¬ 219629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219647 : Nat.Prime 219647 := by norm_num
theorem hc1219647 : (K28Cubic.c1 : ZMod 219647) ≠ 0 := by decide
theorem hpExp219647 : ¬ 219647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219649 : Nat.Prime 219649 := by norm_num
theorem hc1219649 : (K28Cubic.c1 : ZMod 219649) ≠ 0 := by decide
theorem hpExp219649 : ¬ 219649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219679 : Nat.Prime 219679 := by norm_num
theorem hc1219679 : (K28Cubic.c1 : ZMod 219679) ≠ 0 := by decide
theorem hpExp219679 : ¬ 219679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219683 : Nat.Prime 219683 := by norm_num
theorem hc1219683 : (K28Cubic.c1 : ZMod 219683) ≠ 0 := by decide
theorem hpExp219683 : ¬ 219683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219689 : Nat.Prime 219689 := by norm_num
theorem hc1219689 : (K28Cubic.c1 : ZMod 219689) ≠ 0 := by decide
theorem hpExp219689 : ¬ 219689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219721 : Nat.Prime 219721 := by norm_num
theorem hc1219721 : (K28Cubic.c1 : ZMod 219721) ≠ 0 := by decide
theorem hpExp219721 : ¬ 219721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219727 : Nat.Prime 219727 := by norm_num
theorem hc1219727 : (K28Cubic.c1 : ZMod 219727) ≠ 0 := by decide
theorem hpExp219727 : ¬ 219727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219731 : Nat.Prime 219731 := by norm_num
theorem hc1219731 : (K28Cubic.c1 : ZMod 219731) ≠ 0 := by decide
theorem hpExp219731 : ¬ 219731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219749 : Nat.Prime 219749 := by norm_num
theorem hc1219749 : (K28Cubic.c1 : ZMod 219749) ≠ 0 := by decide
theorem hpExp219749 : ¬ 219749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219757 : Nat.Prime 219757 := by norm_num
theorem hc1219757 : (K28Cubic.c1 : ZMod 219757) ≠ 0 := by decide
theorem hpExp219757 : ¬ 219757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219761 : Nat.Prime 219761 := by norm_num
theorem hc1219761 : (K28Cubic.c1 : ZMod 219761) ≠ 0 := by decide
theorem hpExp219761 : ¬ 219761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219763 : Nat.Prime 219763 := by norm_num
theorem hc1219763 : (K28Cubic.c1 : ZMod 219763) ≠ 0 := by decide
theorem hpExp219763 : ¬ 219763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219767 : Nat.Prime 219767 := by norm_num
theorem hc1219767 : (K28Cubic.c1 : ZMod 219767) ≠ 0 := by decide
theorem hpExp219767 : ¬ 219767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219797 : Nat.Prime 219797 := by norm_num
theorem hc1219797 : (K28Cubic.c1 : ZMod 219797) ≠ 0 := by decide
theorem hpExp219797 : ¬ 219797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219799 : Nat.Prime 219799 := by norm_num
theorem hc1219799 : (K28Cubic.c1 : ZMod 219799) ≠ 0 := by decide
theorem hpExp219799 : ¬ 219799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219809 : Nat.Prime 219809 := by norm_num
theorem hc1219809 : (K28Cubic.c1 : ZMod 219809) ≠ 0 := by decide
theorem hpExp219809 : ¬ 219809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219823 : Nat.Prime 219823 := by norm_num
theorem hc1219823 : (K28Cubic.c1 : ZMod 219823) ≠ 0 := by decide
theorem hpExp219823 : ¬ 219823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219851 : Nat.Prime 219851 := by norm_num
theorem hc1219851 : (K28Cubic.c1 : ZMod 219851) ≠ 0 := by decide
theorem hpExp219851 : ¬ 219851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219871 : Nat.Prime 219871 := by norm_num
theorem hc1219871 : (K28Cubic.c1 : ZMod 219871) ≠ 0 := by decide
theorem hpExp219871 : ¬ 219871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219881 : Nat.Prime 219881 := by norm_num
theorem hc1219881 : (K28Cubic.c1 : ZMod 219881) ≠ 0 := by decide
theorem hpExp219881 : ¬ 219881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219889 : Nat.Prime 219889 := by norm_num
theorem hc1219889 : (K28Cubic.c1 : ZMod 219889) ≠ 0 := by decide
theorem hpExp219889 : ¬ 219889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219911 : Nat.Prime 219911 := by norm_num
theorem hc1219911 : (K28Cubic.c1 : ZMod 219911) ≠ 0 := by decide
theorem hpExp219911 : ¬ 219911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219917 : Nat.Prime 219917 := by norm_num
theorem hc1219917 : (K28Cubic.c1 : ZMod 219917) ≠ 0 := by decide
theorem hpExp219917 : ¬ 219917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219931 : Nat.Prime 219931 := by norm_num
theorem hc1219931 : (K28Cubic.c1 : ZMod 219931) ≠ 0 := by decide
theorem hpExp219931 : ¬ 219931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219937 : Nat.Prime 219937 := by norm_num
theorem hc1219937 : (K28Cubic.c1 : ZMod 219937) ≠ 0 := by decide
theorem hpExp219937 : ¬ 219937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219941 : Nat.Prime 219941 := by norm_num
theorem hc1219941 : (K28Cubic.c1 : ZMod 219941) ≠ 0 := by decide
theorem hpExp219941 : ¬ 219941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219943 : Nat.Prime 219943 := by norm_num
theorem hc1219943 : (K28Cubic.c1 : ZMod 219943) ≠ 0 := by decide
theorem hpExp219943 : ¬ 219943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219953 : Nat.Prime 219953 := by norm_num
theorem hc1219953 : (K28Cubic.c1 : ZMod 219953) ≠ 0 := by decide
theorem hpExp219953 : ¬ 219953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219959 : Nat.Prime 219959 := by norm_num
theorem hc1219959 : (K28Cubic.c1 : ZMod 219959) ≠ 0 := by decide
theorem hpExp219959 : ¬ 219959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219971 : Nat.Prime 219971 := by norm_num
theorem hc1219971 : (K28Cubic.c1 : ZMod 219971) ≠ 0 := by decide
theorem hpExp219971 : ¬ 219971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp219983 : Nat.Prime 219983 := by norm_num
theorem hc1219983 : (K28Cubic.c1 : ZMod 219983) ≠ 0 := by decide
theorem hpExp219983 : ¬ 219983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 219983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220009 : Nat.Prime 220009 := by norm_num
theorem hc1220009 : (K28Cubic.c1 : ZMod 220009) ≠ 0 := by decide
theorem hpExp220009 : ¬ 220009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220013 : Nat.Prime 220013 := by norm_num
theorem hc1220013 : (K28Cubic.c1 : ZMod 220013) ≠ 0 := by decide
theorem hpExp220013 : ¬ 220013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220019 : Nat.Prime 220019 := by norm_num
theorem hc1220019 : (K28Cubic.c1 : ZMod 220019) ≠ 0 := by decide
theorem hpExp220019 : ¬ 220019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220057 : Nat.Prime 220057 := by norm_num
theorem hc1220057 : (K28Cubic.c1 : ZMod 220057) ≠ 0 := by decide
theorem hpExp220057 : ¬ 220057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220063 : Nat.Prime 220063 := by norm_num
theorem hc1220063 : (K28Cubic.c1 : ZMod 220063) ≠ 0 := by decide
theorem hpExp220063 : ¬ 220063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220163 : Nat.Prime 220163 := by norm_num
theorem hc1220163 : (K28Cubic.c1 : ZMod 220163) ≠ 0 := by decide
theorem hpExp220163 : ¬ 220163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220169 : Nat.Prime 220169 := by norm_num
theorem hc1220169 : (K28Cubic.c1 : ZMod 220169) ≠ 0 := by decide
theorem hpExp220169 : ¬ 220169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220217 : Nat.Prime 220217 := by norm_num
theorem hc1220217 : (K28Cubic.c1 : ZMod 220217) ≠ 0 := by decide
theorem hpExp220217 : ¬ 220217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220243 : Nat.Prime 220243 := by norm_num
theorem hc1220243 : (K28Cubic.c1 : ZMod 220243) ≠ 0 := by decide
theorem hpExp220243 : ¬ 220243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220291 : Nat.Prime 220291 := by norm_num
theorem hc1220291 : (K28Cubic.c1 : ZMod 220291) ≠ 0 := by decide
theorem hpExp220291 : ¬ 220291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220301 : Nat.Prime 220301 := by norm_num
theorem hc1220301 : (K28Cubic.c1 : ZMod 220301) ≠ 0 := by decide
theorem hpExp220301 : ¬ 220301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220307 : Nat.Prime 220307 := by norm_num
theorem hc1220307 : (K28Cubic.c1 : ZMod 220307) ≠ 0 := by decide
theorem hpExp220307 : ¬ 220307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220327 : Nat.Prime 220327 := by norm_num
theorem hc1220327 : (K28Cubic.c1 : ZMod 220327) ≠ 0 := by decide
theorem hpExp220327 : ¬ 220327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220333 : Nat.Prime 220333 := by norm_num
theorem hc1220333 : (K28Cubic.c1 : ZMod 220333) ≠ 0 := by decide
theorem hpExp220333 : ¬ 220333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220357 : Nat.Prime 220357 := by norm_num
theorem hc1220357 : (K28Cubic.c1 : ZMod 220357) ≠ 0 := by decide
theorem hpExp220357 : ¬ 220357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220373 : Nat.Prime 220373 := by norm_num
theorem hc1220373 : (K28Cubic.c1 : ZMod 220373) ≠ 0 := by decide
theorem hpExp220373 : ¬ 220373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220391 : Nat.Prime 220391 := by norm_num
theorem hc1220391 : (K28Cubic.c1 : ZMod 220391) ≠ 0 := by decide
theorem hpExp220391 : ¬ 220391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220399 : Nat.Prime 220399 := by norm_num
theorem hc1220399 : (K28Cubic.c1 : ZMod 220399) ≠ 0 := by decide
theorem hpExp220399 : ¬ 220399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220421 : Nat.Prime 220421 := by norm_num
theorem hc1220421 : (K28Cubic.c1 : ZMod 220421) ≠ 0 := by decide
theorem hpExp220421 : ¬ 220421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220469 : Nat.Prime 220469 := by norm_num
theorem hc1220469 : (K28Cubic.c1 : ZMod 220469) ≠ 0 := by decide
theorem hpExp220469 : ¬ 220469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220471 : Nat.Prime 220471 := by norm_num
theorem hc1220471 : (K28Cubic.c1 : ZMod 220471) ≠ 0 := by decide
theorem hpExp220471 : ¬ 220471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220511 : Nat.Prime 220511 := by norm_num
theorem hc1220511 : (K28Cubic.c1 : ZMod 220511) ≠ 0 := by decide
theorem hpExp220511 : ¬ 220511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220543 : Nat.Prime 220543 := by norm_num
theorem hc1220543 : (K28Cubic.c1 : ZMod 220543) ≠ 0 := by decide
theorem hpExp220543 : ¬ 220543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220553 : Nat.Prime 220553 := by norm_num
theorem hc1220553 : (K28Cubic.c1 : ZMod 220553) ≠ 0 := by decide
theorem hpExp220553 : ¬ 220553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220573 : Nat.Prime 220573 := by norm_num
theorem hc1220573 : (K28Cubic.c1 : ZMod 220573) ≠ 0 := by decide
theorem hpExp220573 : ¬ 220573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220589 : Nat.Prime 220589 := by norm_num
theorem hc1220589 : (K28Cubic.c1 : ZMod 220589) ≠ 0 := by decide
theorem hpExp220589 : ¬ 220589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220613 : Nat.Prime 220613 := by norm_num
theorem hc1220613 : (K28Cubic.c1 : ZMod 220613) ≠ 0 := by decide
theorem hpExp220613 : ¬ 220613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220663 : Nat.Prime 220663 := by norm_num
theorem hc1220663 : (K28Cubic.c1 : ZMod 220663) ≠ 0 := by decide
theorem hpExp220663 : ¬ 220663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220667 : Nat.Prime 220667 := by norm_num
theorem hc1220667 : (K28Cubic.c1 : ZMod 220667) ≠ 0 := by decide
theorem hpExp220667 : ¬ 220667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220673 : Nat.Prime 220673 := by norm_num
theorem hc1220673 : (K28Cubic.c1 : ZMod 220673) ≠ 0 := by decide
theorem hpExp220673 : ¬ 220673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220681 : Nat.Prime 220681 := by norm_num
theorem hc1220681 : (K28Cubic.c1 : ZMod 220681) ≠ 0 := by decide
theorem hpExp220681 : ¬ 220681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220687 : Nat.Prime 220687 := by norm_num
theorem hc1220687 : (K28Cubic.c1 : ZMod 220687) ≠ 0 := by decide
theorem hpExp220687 : ¬ 220687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220709 : Nat.Prime 220709 := by norm_num
theorem hc1220709 : (K28Cubic.c1 : ZMod 220709) ≠ 0 := by decide
theorem hpExp220709 : ¬ 220709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220721 : Nat.Prime 220721 := by norm_num
theorem hc1220721 : (K28Cubic.c1 : ZMod 220721) ≠ 0 := by decide
theorem hpExp220721 : ¬ 220721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220747 : Nat.Prime 220747 := by norm_num
theorem hc1220747 : (K28Cubic.c1 : ZMod 220747) ≠ 0 := by decide
theorem hpExp220747 : ¬ 220747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220771 : Nat.Prime 220771 := by norm_num
theorem hc1220771 : (K28Cubic.c1 : ZMod 220771) ≠ 0 := by decide
theorem hpExp220771 : ¬ 220771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220783 : Nat.Prime 220783 := by norm_num
theorem hc1220783 : (K28Cubic.c1 : ZMod 220783) ≠ 0 := by decide
theorem hpExp220783 : ¬ 220783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220789 : Nat.Prime 220789 := by norm_num
theorem hc1220789 : (K28Cubic.c1 : ZMod 220789) ≠ 0 := by decide
theorem hpExp220789 : ¬ 220789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220793 : Nat.Prime 220793 := by norm_num
theorem hc1220793 : (K28Cubic.c1 : ZMod 220793) ≠ 0 := by decide
theorem hpExp220793 : ¬ 220793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220841 : Nat.Prime 220841 := by norm_num
theorem hc1220841 : (K28Cubic.c1 : ZMod 220841) ≠ 0 := by decide
theorem hpExp220841 : ¬ 220841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220859 : Nat.Prime 220859 := by norm_num
theorem hc1220859 : (K28Cubic.c1 : ZMod 220859) ≠ 0 := by decide
theorem hpExp220859 : ¬ 220859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220877 : Nat.Prime 220877 := by norm_num
theorem hc1220877 : (K28Cubic.c1 : ZMod 220877) ≠ 0 := by decide
theorem hpExp220877 : ¬ 220877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220879 : Nat.Prime 220879 := by norm_num
theorem hc1220879 : (K28Cubic.c1 : ZMod 220879) ≠ 0 := by decide
theorem hpExp220879 : ¬ 220879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220889 : Nat.Prime 220889 := by norm_num
theorem hc1220889 : (K28Cubic.c1 : ZMod 220889) ≠ 0 := by decide
theorem hpExp220889 : ¬ 220889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220897 : Nat.Prime 220897 := by norm_num
theorem hc1220897 : (K28Cubic.c1 : ZMod 220897) ≠ 0 := by decide
theorem hpExp220897 : ¬ 220897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220919 : Nat.Prime 220919 := by norm_num
theorem hc1220919 : (K28Cubic.c1 : ZMod 220919) ≠ 0 := by decide
theorem hpExp220919 : ¬ 220919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220931 : Nat.Prime 220931 := by norm_num
theorem hc1220931 : (K28Cubic.c1 : ZMod 220931) ≠ 0 := by decide
theorem hpExp220931 : ¬ 220931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220939 : Nat.Prime 220939 := by norm_num
theorem hc1220939 : (K28Cubic.c1 : ZMod 220939) ≠ 0 := by decide
theorem hpExp220939 : ¬ 220939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp220973 : Nat.Prime 220973 := by norm_num
theorem hc1220973 : (K28Cubic.c1 : ZMod 220973) ≠ 0 := by decide
theorem hpExp220973 : ¬ 220973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 220973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221021 : Nat.Prime 221021 := by norm_num
theorem hc1221021 : (K28Cubic.c1 : ZMod 221021) ≠ 0 := by decide
theorem hpExp221021 : ¬ 221021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221059 : Nat.Prime 221059 := by norm_num
theorem hc1221059 : (K28Cubic.c1 : ZMod 221059) ≠ 0 := by decide
theorem hpExp221059 : ¬ 221059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221077 : Nat.Prime 221077 := by norm_num
theorem hc1221077 : (K28Cubic.c1 : ZMod 221077) ≠ 0 := by decide
theorem hpExp221077 : ¬ 221077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221083 : Nat.Prime 221083 := by norm_num
theorem hc1221083 : (K28Cubic.c1 : ZMod 221083) ≠ 0 := by decide
theorem hpExp221083 : ¬ 221083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221087 : Nat.Prime 221087 := by norm_num
theorem hc1221087 : (K28Cubic.c1 : ZMod 221087) ≠ 0 := by decide
theorem hpExp221087 : ¬ 221087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221171 : Nat.Prime 221171 := by norm_num
theorem hc1221171 : (K28Cubic.c1 : ZMod 221171) ≠ 0 := by decide
theorem hpExp221171 : ¬ 221171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221173 : Nat.Prime 221173 := by norm_num
theorem hc1221173 : (K28Cubic.c1 : ZMod 221173) ≠ 0 := by decide
theorem hpExp221173 : ¬ 221173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221197 : Nat.Prime 221197 := by norm_num
theorem hc1221197 : (K28Cubic.c1 : ZMod 221197) ≠ 0 := by decide
theorem hpExp221197 : ¬ 221197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221209 : Nat.Prime 221209 := by norm_num
theorem hc1221209 : (K28Cubic.c1 : ZMod 221209) ≠ 0 := by decide
theorem hpExp221209 : ¬ 221209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221219 : Nat.Prime 221219 := by norm_num
theorem hc1221219 : (K28Cubic.c1 : ZMod 221219) ≠ 0 := by decide
theorem hpExp221219 : ¬ 221219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221227 : Nat.Prime 221227 := by norm_num
theorem hc1221227 : (K28Cubic.c1 : ZMod 221227) ≠ 0 := by decide
theorem hpExp221227 : ¬ 221227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221233 : Nat.Prime 221233 := by norm_num
theorem hc1221233 : (K28Cubic.c1 : ZMod 221233) ≠ 0 := by decide
theorem hpExp221233 : ¬ 221233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221239 : Nat.Prime 221239 := by norm_num
theorem hc1221239 : (K28Cubic.c1 : ZMod 221239) ≠ 0 := by decide
theorem hpExp221239 : ¬ 221239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221261 : Nat.Prime 221261 := by norm_num
theorem hc1221261 : (K28Cubic.c1 : ZMod 221261) ≠ 0 := by decide
theorem hpExp221261 : ¬ 221261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221303 : Nat.Prime 221303 := by norm_num
theorem hc1221303 : (K28Cubic.c1 : ZMod 221303) ≠ 0 := by decide
theorem hpExp221303 : ¬ 221303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221311 : Nat.Prime 221311 := by norm_num
theorem hc1221311 : (K28Cubic.c1 : ZMod 221311) ≠ 0 := by decide
theorem hpExp221311 : ¬ 221311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block19456

/-- Raw-root certificates 19456 through 19711; original columns are stored explicitly. -/
def cert19456 : Fin 256 → RootCert := ![
  { original := ⟨19473, by norm_num⟩, p := 218149, hp := Block19456.hp218149, r := 188219, t := 138065, hrt := by decide, hc1 := Block19456.hc1218149, hpExp := Block19456.hpExp218149, ht := by decide },
  { original := ⟨19474, by norm_num⟩, p := 218171, hp := Block19456.hp218171, r := 79895, t := 105979, hrt := by decide, hc1 := Block19456.hc1218171, hpExp := Block19456.hpExp218171, ht := by decide },
  { original := ⟨19475, by norm_num⟩, p := 218191, hp := Block19456.hp218191, r := 185507, t := 191516, hrt := by decide, hc1 := Block19456.hc1218191, hpExp := Block19456.hpExp218191, ht := by decide },
  { original := ⟨19476, by norm_num⟩, p := 218213, hp := Block19456.hp218213, r := 159938, t := 54229, hrt := by decide, hc1 := Block19456.hc1218213, hpExp := Block19456.hpExp218213, ht := by decide },
  { original := ⟨19477, by norm_num⟩, p := 218357, hp := Block19456.hp218357, r := 109038, t := 20010, hrt := by decide, hc1 := Block19456.hc1218357, hpExp := Block19456.hpExp218357, ht := by decide },
  { original := ⟨19478, by norm_num⟩, p := 218371, hp := Block19456.hp218371, r := 22498, t := 74162, hrt := by decide, hc1 := Block19456.hc1218371, hpExp := Block19456.hpExp218371, ht := by decide },
  { original := ⟨19479, by norm_num⟩, p := 218371, hp := Block19456.hp218371, r := 33109, t := 127152, hrt := by decide, hc1 := Block19456.hc1218371, hpExp := Block19456.hpExp218371, ht := by decide },
  { original := ⟨19480, by norm_num⟩, p := 218371, hp := Block19456.hp218371, r := 114850, t := 17057, hrt := by decide, hc1 := Block19456.hc1218371, hpExp := Block19456.hpExp218371, ht := by decide },
  { original := ⟨19481, by norm_num⟩, p := 218401, hp := Block19456.hp218401, r := 2818, t := 129916, hrt := by decide, hc1 := Block19456.hc1218401, hpExp := Block19456.hpExp218401, ht := by decide },
  { original := ⟨19482, by norm_num⟩, p := 218401, hp := Block19456.hp218401, r := 34369, t := 34075, hrt := by decide, hc1 := Block19456.hc1218401, hpExp := Block19456.hpExp218401, ht := by decide },
  { original := ⟨19483, by norm_num⟩, p := 218401, hp := Block19456.hp218401, r := 218115, t := 54410, hrt := by decide, hc1 := Block19456.hc1218401, hpExp := Block19456.hpExp218401, ht := by decide },
  { original := ⟨19484, by norm_num⟩, p := 218417, hp := Block19456.hp218417, r := 21672, t := 23958, hrt := by decide, hc1 := Block19456.hc1218417, hpExp := Block19456.hpExp218417, ht := by decide },
  { original := ⟨19485, by norm_num⟩, p := 218417, hp := Block19456.hp218417, r := 112011, t := 165414, hrt := by decide, hc1 := Block19456.hc1218417, hpExp := Block19456.hpExp218417, ht := by decide },
  { original := ⟨19486, by norm_num⟩, p := 218417, hp := Block19456.hp218417, r := 169005, t := 29045, hrt := by decide, hc1 := Block19456.hc1218417, hpExp := Block19456.hpExp218417, ht := by decide },
  { original := ⟨19487, by norm_num⟩, p := 218437, hp := Block19456.hp218437, r := 18857, t := 17430, hrt := by decide, hc1 := Block19456.hc1218437, hpExp := Block19456.hpExp218437, ht := by decide },
  { original := ⟨19488, by norm_num⟩, p := 218437, hp := Block19456.hp218437, r := 35258, t := 164419, hrt := by decide, hc1 := Block19456.hc1218437, hpExp := Block19456.hpExp218437, ht := by decide },
  { original := ⟨19489, by norm_num⟩, p := 218437, hp := Block19456.hp218437, r := 215378, t := 36588, hrt := by decide, hc1 := Block19456.hc1218437, hpExp := Block19456.hpExp218437, ht := by decide },
  { original := ⟨19490, by norm_num⟩, p := 218453, hp := Block19456.hp218453, r := 184651, t := 201121, hrt := by decide, hc1 := Block19456.hc1218453, hpExp := Block19456.hpExp218453, ht := by decide },
  { original := ⟨19491, by norm_num⟩, p := 218459, hp := Block19456.hp218459, r := 153115, t := 18750, hrt := by decide, hc1 := Block19456.hc1218459, hpExp := Block19456.hpExp218459, ht := by decide },
  { original := ⟨19492, by norm_num⟩, p := 218479, hp := Block19456.hp218479, r := 107485, t := 33047, hrt := by decide, hc1 := Block19456.hc1218479, hpExp := Block19456.hpExp218479, ht := by decide },
  { original := ⟨19493, by norm_num⟩, p := 218509, hp := Block19456.hp218509, r := 59935, t := 81655, hrt := by decide, hc1 := Block19456.hc1218509, hpExp := Block19456.hpExp218509, ht := by decide },
  { original := ⟨19494, by norm_num⟩, p := 218513, hp := Block19456.hp218513, r := 105204, t := 188139, hrt := by decide, hc1 := Block19456.hc1218513, hpExp := Block19456.hpExp218513, ht := by decide },
  { original := ⟨19495, by norm_num⟩, p := 218513, hp := Block19456.hp218513, r := 153583, t := 59174, hrt := by decide, hc1 := Block19456.hc1218513, hpExp := Block19456.hpExp218513, ht := by decide },
  { original := ⟨19496, by norm_num⟩, p := 218513, hp := Block19456.hp218513, r := 168723, t := 189713, hrt := by decide, hc1 := Block19456.hc1218513, hpExp := Block19456.hpExp218513, ht := by decide },
  { original := ⟨19497, by norm_num⟩, p := 218521, hp := Block19456.hp218521, r := 118870, t := 202281, hrt := by decide, hc1 := Block19456.hc1218521, hpExp := Block19456.hpExp218521, ht := by decide },
  { original := ⟨19498, by norm_num⟩, p := 218527, hp := Block19456.hp218527, r := 83538, t := 94818, hrt := by decide, hc1 := Block19456.hc1218527, hpExp := Block19456.hpExp218527, ht := by decide },
  { original := ⟨19499, by norm_num⟩, p := 218527, hp := Block19456.hp218527, r := 147345, t := 66621, hrt := by decide, hc1 := Block19456.hc1218527, hpExp := Block19456.hpExp218527, ht := by decide },
  { original := ⟨19500, by norm_num⟩, p := 218527, hp := Block19456.hp218527, r := 187587, t := 57088, hrt := by decide, hc1 := Block19456.hc1218527, hpExp := Block19456.hpExp218527, ht := by decide },
  { original := ⟨19501, by norm_num⟩, p := 218531, hp := Block19456.hp218531, r := 41980, t := 79493, hrt := by decide, hc1 := Block19456.hc1218531, hpExp := Block19456.hpExp218531, ht := by decide },
  { original := ⟨19502, by norm_num⟩, p := 218549, hp := Block19456.hp218549, r := 74200, t := 103740, hrt := by decide, hc1 := Block19456.hc1218549, hpExp := Block19456.hpExp218549, ht := by decide },
  { original := ⟨19503, by norm_num⟩, p := 218551, hp := Block19456.hp218551, r := 109613, t := 6522, hrt := by decide, hc1 := Block19456.hc1218551, hpExp := Block19456.hpExp218551, ht := by decide },
  { original := ⟨19504, by norm_num⟩, p := 218579, hp := Block19456.hp218579, r := 107646, t := 175360, hrt := by decide, hc1 := Block19456.hc1218579, hpExp := Block19456.hpExp218579, ht := by decide },
  { original := ⟨19505, by norm_num⟩, p := 218591, hp := Block19456.hp218591, r := 16758, t := 193628, hrt := by decide, hc1 := Block19456.hc1218591, hpExp := Block19456.hpExp218591, ht := by decide },
  { original := ⟨19506, by norm_num⟩, p := 218591, hp := Block19456.hp218591, r := 68157, t := 97182, hrt := by decide, hc1 := Block19456.hc1218591, hpExp := Block19456.hpExp218591, ht := by decide },
  { original := ⟨19507, by norm_num⟩, p := 218591, hp := Block19456.hp218591, r := 214728, t := 146372, hrt := by decide, hc1 := Block19456.hc1218591, hpExp := Block19456.hpExp218591, ht := by decide },
  { original := ⟨19508, by norm_num⟩, p := 218599, hp := Block19456.hp218599, r := 20433, t := 153064, hrt := by decide, hc1 := Block19456.hc1218599, hpExp := Block19456.hpExp218599, ht := by decide },
  { original := ⟨19509, by norm_num⟩, p := 218623, hp := Block19456.hp218623, r := 60816, t := 26249, hrt := by decide, hc1 := Block19456.hc1218623, hpExp := Block19456.hpExp218623, ht := by decide },
  { original := ⟨19510, by norm_num⟩, p := 218627, hp := Block19456.hp218627, r := 68453, t := 121440, hrt := by decide, hc1 := Block19456.hc1218627, hpExp := Block19456.hpExp218627, ht := by decide },
  { original := ⟨19511, by norm_num⟩, p := 218629, hp := Block19456.hp218629, r := 27287, t := 25923, hrt := by decide, hc1 := Block19456.hc1218629, hpExp := Block19456.hpExp218629, ht := by decide },
  { original := ⟨19512, by norm_num⟩, p := 218641, hp := Block19456.hp218641, r := 17591, t := 128278, hrt := by decide, hc1 := Block19456.hc1218641, hpExp := Block19456.hpExp218641, ht := by decide },
  { original := ⟨19513, by norm_num⟩, p := 218651, hp := Block19456.hp218651, r := 34534, t := 9136, hrt := by decide, hc1 := Block19456.hc1218651, hpExp := Block19456.hpExp218651, ht := by decide },
  { original := ⟨19514, by norm_num⟩, p := 218651, hp := Block19456.hp218651, r := 56561, t := 118469, hrt := by decide, hc1 := Block19456.hc1218651, hpExp := Block19456.hpExp218651, ht := by decide },
  { original := ⟨19515, by norm_num⟩, p := 218651, hp := Block19456.hp218651, r := 155527, t := 91046, hrt := by decide, hc1 := Block19456.hc1218651, hpExp := Block19456.hpExp218651, ht := by decide },
  { original := ⟨19516, by norm_num⟩, p := 218711, hp := Block19456.hp218711, r := 18304, t := 171198, hrt := by decide, hc1 := Block19456.hc1218711, hpExp := Block19456.hpExp218711, ht := by decide },
  { original := ⟨19517, by norm_num⟩, p := 218717, hp := Block19456.hp218717, r := 195817, t := 28809, hrt := by decide, hc1 := Block19456.hc1218717, hpExp := Block19456.hpExp218717, ht := by decide },
  { original := ⟨19518, by norm_num⟩, p := 218719, hp := Block19456.hp218719, r := 110687, t := 44135, hrt := by decide, hc1 := Block19456.hc1218719, hpExp := Block19456.hpExp218719, ht := by decide },
  { original := ⟨19519, by norm_num⟩, p := 218723, hp := Block19456.hp218723, r := 130817, t := 41909, hrt := by decide, hc1 := Block19456.hc1218723, hpExp := Block19456.hpExp218723, ht := by decide },
  { original := ⟨19520, by norm_num⟩, p := 218737, hp := Block19456.hp218737, r := 136420, t := 207467, hrt := by decide, hc1 := Block19456.hc1218737, hpExp := Block19456.hpExp218737, ht := by decide },
  { original := ⟨19521, by norm_num⟩, p := 218749, hp := Block19456.hp218749, r := 123567, t := 212186, hrt := by decide, hc1 := Block19456.hc1218749, hpExp := Block19456.hpExp218749, ht := by decide },
  { original := ⟨19522, by norm_num⟩, p := 218749, hp := Block19456.hp218749, r := 140934, t := 82734, hrt := by decide, hc1 := Block19456.hc1218749, hpExp := Block19456.hpExp218749, ht := by decide },
  { original := ⟨19523, by norm_num⟩, p := 218749, hp := Block19456.hp218749, r := 212198, t := 142578, hrt := by decide, hc1 := Block19456.hc1218749, hpExp := Block19456.hpExp218749, ht := by decide },
  { original := ⟨19524, by norm_num⟩, p := 218761, hp := Block19456.hp218761, r := 52929, t := 216419, hrt := by decide, hc1 := Block19456.hc1218761, hpExp := Block19456.hpExp218761, ht := by decide },
  { original := ⟨19525, by norm_num⟩, p := 218761, hp := Block19456.hp218761, r := 116153, t := 213196, hrt := by decide, hc1 := Block19456.hc1218761, hpExp := Block19456.hpExp218761, ht := by decide },
  { original := ⟨19526, by norm_num⟩, p := 218761, hp := Block19456.hp218761, r := 160439, t := 7907, hrt := by decide, hc1 := Block19456.hc1218761, hpExp := Block19456.hpExp218761, ht := by decide },
  { original := ⟨19527, by norm_num⟩, p := 218833, hp := Block19456.hp218833, r := 113032, t := 55340, hrt := by decide, hc1 := Block19456.hc1218833, hpExp := Block19456.hpExp218833, ht := by decide },
  { original := ⟨19528, by norm_num⟩, p := 218839, hp := Block19456.hp218839, r := 84177, t := 155699, hrt := by decide, hc1 := Block19456.hc1218839, hpExp := Block19456.hpExp218839, ht := by decide },
  { original := ⟨19529, by norm_num⟩, p := 218843, hp := Block19456.hp218843, r := 130450, t := 84009, hrt := by decide, hc1 := Block19456.hc1218843, hpExp := Block19456.hpExp218843, ht := by decide },
  { original := ⟨19530, by norm_num⟩, p := 218887, hp := Block19456.hp218887, r := 25494, t := 153597, hrt := by decide, hc1 := Block19456.hc1218887, hpExp := Block19456.hpExp218887, ht := by decide },
  { original := ⟨19531, by norm_num⟩, p := 218923, hp := Block19456.hp218923, r := 127628, t := 184579, hrt := by decide, hc1 := Block19456.hc1218923, hpExp := Block19456.hpExp218923, ht := by decide },
  { original := ⟨19532, by norm_num⟩, p := 218941, hp := Block19456.hp218941, r := 19485, t := 28354, hrt := by decide, hc1 := Block19456.hc1218941, hpExp := Block19456.hpExp218941, ht := by decide },
  { original := ⟨19533, by norm_num⟩, p := 218969, hp := Block19456.hp218969, r := 134898, t := 52631, hrt := by decide, hc1 := Block19456.hc1218969, hpExp := Block19456.hpExp218969, ht := by decide },
  { original := ⟨19534, by norm_num⟩, p := 218969, hp := Block19456.hp218969, r := 189302, t := 150322, hrt := by decide, hc1 := Block19456.hc1218969, hpExp := Block19456.hpExp218969, ht := by decide },
  { original := ⟨19535, by norm_num⟩, p := 218969, hp := Block19456.hp218969, r := 190593, t := 16016, hrt := by decide, hc1 := Block19456.hc1218969, hpExp := Block19456.hpExp218969, ht := by decide },
  { original := ⟨19536, by norm_num⟩, p := 218987, hp := Block19456.hp218987, r := 168797, t := 206556, hrt := by decide, hc1 := Block19456.hc1218987, hpExp := Block19456.hpExp218987, ht := by decide },
  { original := ⟨19537, by norm_num⟩, p := 218987, hp := Block19456.hp218987, r := 173487, t := 46070, hrt := by decide, hc1 := Block19456.hc1218987, hpExp := Block19456.hpExp218987, ht := by decide },
  { original := ⟨19538, by norm_num⟩, p := 218987, hp := Block19456.hp218987, r := 203579, t := 185348, hrt := by decide, hc1 := Block19456.hc1218987, hpExp := Block19456.hpExp218987, ht := by decide },
  { original := ⟨19539, by norm_num⟩, p := 218989, hp := Block19456.hp218989, r := 189535, t := 120599, hrt := by decide, hc1 := Block19456.hc1218989, hpExp := Block19456.hpExp218989, ht := by decide },
  { original := ⟨19540, by norm_num⟩, p := 218993, hp := Block19456.hp218993, r := 2361, t := 18453, hrt := by decide, hc1 := Block19456.hc1218993, hpExp := Block19456.hpExp218993, ht := by decide },
  { original := ⟨19541, by norm_num⟩, p := 218993, hp := Block19456.hp218993, r := 115822, t := 158885, hrt := by decide, hc1 := Block19456.hc1218993, hpExp := Block19456.hpExp218993, ht := by decide },
  { original := ⟨19542, by norm_num⟩, p := 218993, hp := Block19456.hp218993, r := 195622, t := 41655, hrt := by decide, hc1 := Block19456.hc1218993, hpExp := Block19456.hpExp218993, ht := by decide },
  { original := ⟨19543, by norm_num⟩, p := 219017, hp := Block19456.hp219017, r := 167707, t := 31587, hrt := by decide, hc1 := Block19456.hc1219017, hpExp := Block19456.hpExp219017, ht := by decide },
  { original := ⟨19544, by norm_num⟩, p := 219031, hp := Block19456.hp219031, r := 213931, t := 115925, hrt := by decide, hc1 := Block19456.hc1219031, hpExp := Block19456.hpExp219031, ht := by decide },
  { original := ⟨19545, by norm_num⟩, p := 219053, hp := Block19456.hp219053, r := 209007, t := 22920, hrt := by decide, hc1 := Block19456.hc1219053, hpExp := Block19456.hpExp219053, ht := by decide },
  { original := ⟨19546, by norm_num⟩, p := 219059, hp := Block19456.hp219059, r := 70675, t := 139997, hrt := by decide, hc1 := Block19456.hc1219059, hpExp := Block19456.hpExp219059, ht := by decide },
  { original := ⟨19547, by norm_num⟩, p := 219083, hp := Block19456.hp219083, r := 142116, t := 169676, hrt := by decide, hc1 := Block19456.hc1219083, hpExp := Block19456.hpExp219083, ht := by decide },
  { original := ⟨19548, by norm_num⟩, p := 219083, hp := Block19456.hp219083, r := 173635, t := 174882, hrt := by decide, hc1 := Block19456.hc1219083, hpExp := Block19456.hpExp219083, ht := by decide },
  { original := ⟨19549, by norm_num⟩, p := 219083, hp := Block19456.hp219083, r := 177729, t := 93608, hrt := by decide, hc1 := Block19456.hc1219083, hpExp := Block19456.hpExp219083, ht := by decide },
  { original := ⟨19550, by norm_num⟩, p := 219091, hp := Block19456.hp219091, r := 191910, t := 49163, hrt := by decide, hc1 := Block19456.hc1219091, hpExp := Block19456.hpExp219091, ht := by decide },
  { original := ⟨19551, by norm_num⟩, p := 219119, hp := Block19456.hp219119, r := 125470, t := 168363, hrt := by decide, hc1 := Block19456.hc1219119, hpExp := Block19456.hpExp219119, ht := by decide },
  { original := ⟨19552, by norm_num⟩, p := 219187, hp := Block19456.hp219187, r := 198334, t := 82174, hrt := by decide, hc1 := Block19456.hc1219187, hpExp := Block19456.hpExp219187, ht := by decide },
  { original := ⟨19553, by norm_num⟩, p := 219277, hp := Block19456.hp219277, r := 81064, t := 204677, hrt := by decide, hc1 := Block19456.hc1219277, hpExp := Block19456.hpExp219277, ht := by decide },
  { original := ⟨19554, by norm_num⟩, p := 219277, hp := Block19456.hp219277, r := 98050, t := 131469, hrt := by decide, hc1 := Block19456.hc1219277, hpExp := Block19456.hpExp219277, ht := by decide },
  { original := ⟨19555, by norm_num⟩, p := 219277, hp := Block19456.hp219277, r := 157144, t := 102408, hrt := by decide, hc1 := Block19456.hc1219277, hpExp := Block19456.hpExp219277, ht := by decide },
  { original := ⟨19556, by norm_num⟩, p := 219281, hp := Block19456.hp219281, r := 207810, t := 197503, hrt := by decide, hc1 := Block19456.hc1219281, hpExp := Block19456.hpExp219281, ht := by decide },
  { original := ⟨19557, by norm_num⟩, p := 219293, hp := Block19456.hp219293, r := 22072, t := 60856, hrt := by decide, hc1 := Block19456.hc1219293, hpExp := Block19456.hpExp219293, ht := by decide },
  { original := ⟨19558, by norm_num⟩, p := 219293, hp := Block19456.hp219293, r := 165277, t := 94878, hrt := by decide, hc1 := Block19456.hc1219293, hpExp := Block19456.hpExp219293, ht := by decide },
  { original := ⟨19559, by norm_num⟩, p := 219293, hp := Block19456.hp219293, r := 201764, t := 63559, hrt := by decide, hc1 := Block19456.hc1219293, hpExp := Block19456.hpExp219293, ht := by decide },
  { original := ⟨19560, by norm_num⟩, p := 219313, hp := Block19456.hp219313, r := 108875, t := 111224, hrt := by decide, hc1 := Block19456.hc1219313, hpExp := Block19456.hpExp219313, ht := by decide },
  { original := ⟨19561, by norm_num⟩, p := 219353, hp := Block19456.hp219353, r := 3115, t := 72252, hrt := by decide, hc1 := Block19456.hc1219353, hpExp := Block19456.hpExp219353, ht := by decide },
  { original := ⟨19562, by norm_num⟩, p := 219361, hp := Block19456.hp219361, r := 93500, t := 195887, hrt := by decide, hc1 := Block19456.hc1219361, hpExp := Block19456.hpExp219361, ht := by decide },
  { original := ⟨19563, by norm_num⟩, p := 219371, hp := Block19456.hp219371, r := 68565, t := 3224, hrt := by decide, hc1 := Block19456.hc1219371, hpExp := Block19456.hpExp219371, ht := by decide },
  { original := ⟨19564, by norm_num⟩, p := 219371, hp := Block19456.hp219371, r := 129750, t := 65783, hrt := by decide, hc1 := Block19456.hc1219371, hpExp := Block19456.hpExp219371, ht := by decide },
  { original := ⟨19565, by norm_num⟩, p := 219371, hp := Block19456.hp219371, r := 158054, t := 150364, hrt := by decide, hc1 := Block19456.hc1219371, hpExp := Block19456.hpExp219371, ht := by decide },
  { original := ⟨19566, by norm_num⟩, p := 219389, hp := Block19456.hp219389, r := 192144, t := 28034, hrt := by decide, hc1 := Block19456.hc1219389, hpExp := Block19456.hpExp219389, ht := by decide },
  { original := ⟨19567, by norm_num⟩, p := 219407, hp := Block19456.hp219407, r := 131454, t := 88438, hrt := by decide, hc1 := Block19456.hc1219407, hpExp := Block19456.hpExp219407, ht := by decide },
  { original := ⟨19568, by norm_num⟩, p := 219409, hp := Block19456.hp219409, r := 156596, t := 48095, hrt := by decide, hc1 := Block19456.hc1219409, hpExp := Block19456.hpExp219409, ht := by decide },
  { original := ⟨19569, by norm_num⟩, p := 219433, hp := Block19456.hp219433, r := 69720, t := 183262, hrt := by decide, hc1 := Block19456.hc1219433, hpExp := Block19456.hpExp219433, ht := by decide },
  { original := ⟨19570, by norm_num⟩, p := 219451, hp := Block19456.hp219451, r := 61750, t := 57650, hrt := by decide, hc1 := Block19456.hc1219451, hpExp := Block19456.hpExp219451, ht := by decide },
  { original := ⟨19571, by norm_num⟩, p := 219463, hp := Block19456.hp219463, r := 51735, t := 12210, hrt := by decide, hc1 := Block19456.hc1219463, hpExp := Block19456.hpExp219463, ht := by decide },
  { original := ⟨19572, by norm_num⟩, p := 219467, hp := Block19456.hp219467, r := 101322, t := 31838, hrt := by decide, hc1 := Block19456.hc1219467, hpExp := Block19456.hpExp219467, ht := by decide },
  { original := ⟨19573, by norm_num⟩, p := 219503, hp := Block19456.hp219503, r := 70780, t := 100588, hrt := by decide, hc1 := Block19456.hc1219503, hpExp := Block19456.hpExp219503, ht := by decide },
  { original := ⟨19574, by norm_num⟩, p := 219503, hp := Block19456.hp219503, r := 164673, t := 104149, hrt := by decide, hc1 := Block19456.hc1219503, hpExp := Block19456.hpExp219503, ht := by decide },
  { original := ⟨19575, by norm_num⟩, p := 219503, hp := Block19456.hp219503, r := 177752, t := 14766, hrt := by decide, hc1 := Block19456.hc1219503, hpExp := Block19456.hpExp219503, ht := by decide },
  { original := ⟨19576, by norm_num⟩, p := 219517, hp := Block19456.hp219517, r := 36846, t := 148431, hrt := by decide, hc1 := Block19456.hc1219517, hpExp := Block19456.hpExp219517, ht := by decide },
  { original := ⟨19577, by norm_num⟩, p := 219517, hp := Block19456.hp219517, r := 103048, t := 65095, hrt := by decide, hc1 := Block19456.hc1219517, hpExp := Block19456.hpExp219517, ht := by decide },
  { original := ⟨19578, by norm_num⟩, p := 219517, hp := Block19456.hp219517, r := 177690, t := 5991, hrt := by decide, hc1 := Block19456.hc1219517, hpExp := Block19456.hpExp219517, ht := by decide },
  { original := ⟨19579, by norm_num⟩, p := 219533, hp := Block19456.hp219533, r := 176219, t := 193894, hrt := by decide, hc1 := Block19456.hc1219533, hpExp := Block19456.hpExp219533, ht := by decide },
  { original := ⟨19580, by norm_num⟩, p := 219547, hp := Block19456.hp219547, r := 100615, t := 85074, hrt := by decide, hc1 := Block19456.hc1219547, hpExp := Block19456.hpExp219547, ht := by decide },
  { original := ⟨19581, by norm_num⟩, p := 219577, hp := Block19456.hp219577, r := 95084, t := 166860, hrt := by decide, hc1 := Block19456.hc1219577, hpExp := Block19456.hpExp219577, ht := by decide },
  { original := ⟨19582, by norm_num⟩, p := 219577, hp := Block19456.hp219577, r := 178308, t := 103839, hrt := by decide, hc1 := Block19456.hc1219577, hpExp := Block19456.hpExp219577, ht := by decide },
  { original := ⟨19583, by norm_num⟩, p := 219577, hp := Block19456.hp219577, r := 215311, t := 168455, hrt := by decide, hc1 := Block19456.hc1219577, hpExp := Block19456.hpExp219577, ht := by decide },
  { original := ⟨19584, by norm_num⟩, p := 219607, hp := Block19456.hp219607, r := 75693, t := 44420, hrt := by decide, hc1 := Block19456.hc1219607, hpExp := Block19456.hpExp219607, ht := by decide },
  { original := ⟨19585, by norm_num⟩, p := 219613, hp := Block19456.hp219613, r := 99485, t := 198010, hrt := by decide, hc1 := Block19456.hc1219613, hpExp := Block19456.hpExp219613, ht := by decide },
  { original := ⟨19586, by norm_num⟩, p := 219629, hp := Block19456.hp219629, r := 156185, t := 44914, hrt := by decide, hc1 := Block19456.hc1219629, hpExp := Block19456.hpExp219629, ht := by decide },
  { original := ⟨19587, by norm_num⟩, p := 219647, hp := Block19456.hp219647, r := 155218, t := 164875, hrt := by decide, hc1 := Block19456.hc1219647, hpExp := Block19456.hpExp219647, ht := by decide },
  { original := ⟨19588, by norm_num⟩, p := 219649, hp := Block19456.hp219649, r := 96859, t := 172322, hrt := by decide, hc1 := Block19456.hc1219649, hpExp := Block19456.hpExp219649, ht := by decide },
  { original := ⟨19589, by norm_num⟩, p := 219679, hp := Block19456.hp219679, r := 103176, t := 37889, hrt := by decide, hc1 := Block19456.hc1219679, hpExp := Block19456.hpExp219679, ht := by decide },
  { original := ⟨19590, by norm_num⟩, p := 219683, hp := Block19456.hp219683, r := 6614, t := 131595, hrt := by decide, hc1 := Block19456.hc1219683, hpExp := Block19456.hpExp219683, ht := by decide },
  { original := ⟨19591, by norm_num⟩, p := 219683, hp := Block19456.hp219683, r := 89866, t := 29, hrt := by decide, hc1 := Block19456.hc1219683, hpExp := Block19456.hpExp219683, ht := by decide },
  { original := ⟨19592, by norm_num⟩, p := 219683, hp := Block19456.hp219683, r := 130434, t := 88059, hrt := by decide, hc1 := Block19456.hc1219683, hpExp := Block19456.hpExp219683, ht := by decide },
  { original := ⟨19593, by norm_num⟩, p := 219689, hp := Block19456.hp219689, r := 55697, t := 191113, hrt := by decide, hc1 := Block19456.hc1219689, hpExp := Block19456.hpExp219689, ht := by decide },
  { original := ⟨19594, by norm_num⟩, p := 219721, hp := Block19456.hp219721, r := 71345, t := 188356, hrt := by decide, hc1 := Block19456.hc1219721, hpExp := Block19456.hpExp219721, ht := by decide },
  { original := ⟨19595, by norm_num⟩, p := 219727, hp := Block19456.hp219727, r := 39385, t := 31371, hrt := by decide, hc1 := Block19456.hc1219727, hpExp := Block19456.hpExp219727, ht := by decide },
  { original := ⟨19596, by norm_num⟩, p := 219731, hp := Block19456.hp219731, r := 164076, t := 17082, hrt := by decide, hc1 := Block19456.hc1219731, hpExp := Block19456.hpExp219731, ht := by decide },
  { original := ⟨19597, by norm_num⟩, p := 219749, hp := Block19456.hp219749, r := 26256, t := 121406, hrt := by decide, hc1 := Block19456.hc1219749, hpExp := Block19456.hpExp219749, ht := by decide },
  { original := ⟨19598, by norm_num⟩, p := 219757, hp := Block19456.hp219757, r := 59596, t := 59821, hrt := by decide, hc1 := Block19456.hc1219757, hpExp := Block19456.hpExp219757, ht := by decide },
  { original := ⟨19599, by norm_num⟩, p := 219757, hp := Block19456.hp219757, r := 146750, t := 24305, hrt := by decide, hc1 := Block19456.hc1219757, hpExp := Block19456.hpExp219757, ht := by decide },
  { original := ⟨19600, by norm_num⟩, p := 219757, hp := Block19456.hp219757, r := 207270, t := 135631, hrt := by decide, hc1 := Block19456.hc1219757, hpExp := Block19456.hpExp219757, ht := by decide },
  { original := ⟨19601, by norm_num⟩, p := 219761, hp := Block19456.hp219761, r := 47479, t := 30861, hrt := by decide, hc1 := Block19456.hc1219761, hpExp := Block19456.hpExp219761, ht := by decide },
  { original := ⟨19602, by norm_num⟩, p := 219763, hp := Block19456.hp219763, r := 183653, t := 101657, hrt := by decide, hc1 := Block19456.hc1219763, hpExp := Block19456.hpExp219763, ht := by decide },
  { original := ⟨19603, by norm_num⟩, p := 219767, hp := Block19456.hp219767, r := 88215, t := 10699, hrt := by decide, hc1 := Block19456.hc1219767, hpExp := Block19456.hpExp219767, ht := by decide },
  { original := ⟨19604, by norm_num⟩, p := 219767, hp := Block19456.hp219767, r := 115409, t := 191409, hrt := by decide, hc1 := Block19456.hc1219767, hpExp := Block19456.hpExp219767, ht := by decide },
  { original := ⟨19605, by norm_num⟩, p := 219767, hp := Block19456.hp219767, r := 210766, t := 17659, hrt := by decide, hc1 := Block19456.hc1219767, hpExp := Block19456.hpExp219767, ht := by decide },
  { original := ⟨19606, by norm_num⟩, p := 219797, hp := Block19456.hp219797, r := 132688, t := 208318, hrt := by decide, hc1 := Block19456.hc1219797, hpExp := Block19456.hpExp219797, ht := by decide },
  { original := ⟨19607, by norm_num⟩, p := 219799, hp := Block19456.hp219799, r := 88542, t := 169115, hrt := by decide, hc1 := Block19456.hc1219799, hpExp := Block19456.hpExp219799, ht := by decide },
  { original := ⟨19608, by norm_num⟩, p := 219809, hp := Block19456.hp219809, r := 74075, t := 172681, hrt := by decide, hc1 := Block19456.hc1219809, hpExp := Block19456.hpExp219809, ht := by decide },
  { original := ⟨19609, by norm_num⟩, p := 219809, hp := Block19456.hp219809, r := 165460, t := 138454, hrt := by decide, hc1 := Block19456.hc1219809, hpExp := Block19456.hpExp219809, ht := by decide },
  { original := ⟨19610, by norm_num⟩, p := 219809, hp := Block19456.hp219809, r := 179161, t := 128483, hrt := by decide, hc1 := Block19456.hc1219809, hpExp := Block19456.hpExp219809, ht := by decide },
  { original := ⟨19611, by norm_num⟩, p := 219823, hp := Block19456.hp219823, r := 690, t := 176205, hrt := by decide, hc1 := Block19456.hc1219823, hpExp := Block19456.hpExp219823, ht := by decide },
  { original := ⟨19612, by norm_num⟩, p := 219851, hp := Block19456.hp219851, r := 144650, t := 215451, hrt := by decide, hc1 := Block19456.hc1219851, hpExp := Block19456.hpExp219851, ht := by decide },
  { original := ⟨19613, by norm_num⟩, p := 219871, hp := Block19456.hp219871, r := 204271, t := 71877, hrt := by decide, hc1 := Block19456.hc1219871, hpExp := Block19456.hpExp219871, ht := by decide },
  { original := ⟨19614, by norm_num⟩, p := 219881, hp := Block19456.hp219881, r := 16425, t := 39270, hrt := by decide, hc1 := Block19456.hc1219881, hpExp := Block19456.hpExp219881, ht := by decide },
  { original := ⟨19615, by norm_num⟩, p := 219881, hp := Block19456.hp219881, r := 131231, t := 12479, hrt := by decide, hc1 := Block19456.hc1219881, hpExp := Block19456.hpExp219881, ht := by decide },
  { original := ⟨19616, by norm_num⟩, p := 219881, hp := Block19456.hp219881, r := 216925, t := 168132, hrt := by decide, hc1 := Block19456.hc1219881, hpExp := Block19456.hpExp219881, ht := by decide },
  { original := ⟨19617, by norm_num⟩, p := 219889, hp := Block19456.hp219889, r := 30543, t := 105266, hrt := by decide, hc1 := Block19456.hc1219889, hpExp := Block19456.hpExp219889, ht := by decide },
  { original := ⟨19618, by norm_num⟩, p := 219911, hp := Block19456.hp219911, r := 152000, t := 8559, hrt := by decide, hc1 := Block19456.hc1219911, hpExp := Block19456.hpExp219911, ht := by decide },
  { original := ⟨19619, by norm_num⟩, p := 219917, hp := Block19456.hp219917, r := 12844, t := 21389, hrt := by decide, hc1 := Block19456.hc1219917, hpExp := Block19456.hpExp219917, ht := by decide },
  { original := ⟨19620, by norm_num⟩, p := 219931, hp := Block19456.hp219931, r := 29871, t := 184924, hrt := by decide, hc1 := Block19456.hc1219931, hpExp := Block19456.hpExp219931, ht := by decide },
  { original := ⟨19621, by norm_num⟩, p := 219937, hp := Block19456.hp219937, r := 140832, t := 195829, hrt := by decide, hc1 := Block19456.hc1219937, hpExp := Block19456.hpExp219937, ht := by decide },
  { original := ⟨19622, by norm_num⟩, p := 219941, hp := Block19456.hp219941, r := 104325, t := 206235, hrt := by decide, hc1 := Block19456.hc1219941, hpExp := Block19456.hpExp219941, ht := by decide },
  { original := ⟨19623, by norm_num⟩, p := 219943, hp := Block19456.hp219943, r := 196079, t := 179727, hrt := by decide, hc1 := Block19456.hc1219943, hpExp := Block19456.hpExp219943, ht := by decide },
  { original := ⟨19624, by norm_num⟩, p := 219953, hp := Block19456.hp219953, r := 40042, t := 123138, hrt := by decide, hc1 := Block19456.hc1219953, hpExp := Block19456.hpExp219953, ht := by decide },
  { original := ⟨19625, by norm_num⟩, p := 219959, hp := Block19456.hp219959, r := 154643, t := 213497, hrt := by decide, hc1 := Block19456.hc1219959, hpExp := Block19456.hpExp219959, ht := by decide },
  { original := ⟨19626, by norm_num⟩, p := 219971, hp := Block19456.hp219971, r := 80876, t := 209506, hrt := by decide, hc1 := Block19456.hc1219971, hpExp := Block19456.hpExp219971, ht := by decide },
  { original := ⟨19627, by norm_num⟩, p := 219971, hp := Block19456.hp219971, r := 179358, t := 5171, hrt := by decide, hc1 := Block19456.hc1219971, hpExp := Block19456.hpExp219971, ht := by decide },
  { original := ⟨19628, by norm_num⟩, p := 219971, hp := Block19456.hp219971, r := 218539, t := 5294, hrt := by decide, hc1 := Block19456.hc1219971, hpExp := Block19456.hpExp219971, ht := by decide },
  { original := ⟨19629, by norm_num⟩, p := 219983, hp := Block19456.hp219983, r := 3947, t := 134672, hrt := by decide, hc1 := Block19456.hc1219983, hpExp := Block19456.hpExp219983, ht := by decide },
  { original := ⟨19630, by norm_num⟩, p := 220009, hp := Block19456.hp220009, r := 91127, t := 10838, hrt := by decide, hc1 := Block19456.hc1220009, hpExp := Block19456.hpExp220009, ht := by decide },
  { original := ⟨19631, by norm_num⟩, p := 220013, hp := Block19456.hp220013, r := 144896, t := 92927, hrt := by decide, hc1 := Block19456.hc1220013, hpExp := Block19456.hpExp220013, ht := by decide },
  { original := ⟨19632, by norm_num⟩, p := 220019, hp := Block19456.hp220019, r := 186827, t := 216404, hrt := by decide, hc1 := Block19456.hc1220019, hpExp := Block19456.hpExp220019, ht := by decide },
  { original := ⟨19633, by norm_num⟩, p := 220057, hp := Block19456.hp220057, r := 139487, t := 180711, hrt := by decide, hc1 := Block19456.hc1220057, hpExp := Block19456.hpExp220057, ht := by decide },
  { original := ⟨19634, by norm_num⟩, p := 220063, hp := Block19456.hp220063, r := 4257, t := 72918, hrt := by decide, hc1 := Block19456.hc1220063, hpExp := Block19456.hpExp220063, ht := by decide },
  { original := ⟨19635, by norm_num⟩, p := 220063, hp := Block19456.hp220063, r := 35401, t := 73606, hrt := by decide, hc1 := Block19456.hc1220063, hpExp := Block19456.hpExp220063, ht := by decide },
  { original := ⟨19636, by norm_num⟩, p := 220063, hp := Block19456.hp220063, r := 214048, t := 73539, hrt := by decide, hc1 := Block19456.hc1220063, hpExp := Block19456.hpExp220063, ht := by decide },
  { original := ⟨19637, by norm_num⟩, p := 220163, hp := Block19456.hp220163, r := 220007, t := 45359, hrt := by decide, hc1 := Block19456.hc1220163, hpExp := Block19456.hpExp220163, ht := by decide },
  { original := ⟨19638, by norm_num⟩, p := 220169, hp := Block19456.hp220169, r := 22031, t := 67241, hrt := by decide, hc1 := Block19456.hc1220169, hpExp := Block19456.hpExp220169, ht := by decide },
  { original := ⟨19639, by norm_num⟩, p := 220217, hp := Block19456.hp220217, r := 58410, t := 77009, hrt := by decide, hc1 := Block19456.hc1220217, hpExp := Block19456.hpExp220217, ht := by decide },
  { original := ⟨19640, by norm_num⟩, p := 220243, hp := Block19456.hp220243, r := 634, t := 136087, hrt := by decide, hc1 := Block19456.hc1220243, hpExp := Block19456.hpExp220243, ht := by decide },
  { original := ⟨19641, by norm_num⟩, p := 220291, hp := Block19456.hp220291, r := 31099, t := 51800, hrt := by decide, hc1 := Block19456.hc1220291, hpExp := Block19456.hpExp220291, ht := by decide },
  { original := ⟨19642, by norm_num⟩, p := 220291, hp := Block19456.hp220291, r := 98787, t := 15943, hrt := by decide, hc1 := Block19456.hc1220291, hpExp := Block19456.hpExp220291, ht := by decide },
  { original := ⟨19643, by norm_num⟩, p := 220291, hp := Block19456.hp220291, r := 102153, t := 152548, hrt := by decide, hc1 := Block19456.hc1220291, hpExp := Block19456.hpExp220291, ht := by decide },
  { original := ⟨19644, by norm_num⟩, p := 220301, hp := Block19456.hp220301, r := 99563, t := 105411, hrt := by decide, hc1 := Block19456.hc1220301, hpExp := Block19456.hpExp220301, ht := by decide },
  { original := ⟨19645, by norm_num⟩, p := 220307, hp := Block19456.hp220307, r := 162940, t := 56090, hrt := by decide, hc1 := Block19456.hc1220307, hpExp := Block19456.hpExp220307, ht := by decide },
  { original := ⟨19646, by norm_num⟩, p := 220327, hp := Block19456.hp220327, r := 46831, t := 181936, hrt := by decide, hc1 := Block19456.hc1220327, hpExp := Block19456.hpExp220327, ht := by decide },
  { original := ⟨19647, by norm_num⟩, p := 220333, hp := Block19456.hp220333, r := 166780, t := 14526, hrt := by decide, hc1 := Block19456.hc1220333, hpExp := Block19456.hpExp220333, ht := by decide },
  { original := ⟨19648, by norm_num⟩, p := 220357, hp := Block19456.hp220357, r := 23451, t := 65409, hrt := by decide, hc1 := Block19456.hc1220357, hpExp := Block19456.hpExp220357, ht := by decide },
  { original := ⟨19649, by norm_num⟩, p := 220373, hp := Block19456.hp220373, r := 24477, t := 66676, hrt := by decide, hc1 := Block19456.hc1220373, hpExp := Block19456.hpExp220373, ht := by decide },
  { original := ⟨19650, by norm_num⟩, p := 220373, hp := Block19456.hp220373, r := 41462, t := 11234, hrt := by decide, hc1 := Block19456.hc1220373, hpExp := Block19456.hpExp220373, ht := by decide },
  { original := ⟨19651, by norm_num⟩, p := 220373, hp := Block19456.hp220373, r := 204600, t := 142463, hrt := by decide, hc1 := Block19456.hc1220373, hpExp := Block19456.hpExp220373, ht := by decide },
  { original := ⟨19652, by norm_num⟩, p := 220391, hp := Block19456.hp220391, r := 25188, t := 114925, hrt := by decide, hc1 := Block19456.hc1220391, hpExp := Block19456.hpExp220391, ht := by decide },
  { original := ⟨19653, by norm_num⟩, p := 220399, hp := Block19456.hp220399, r := 206340, t := 161586, hrt := by decide, hc1 := Block19456.hc1220399, hpExp := Block19456.hpExp220399, ht := by decide },
  { original := ⟨19654, by norm_num⟩, p := 220421, hp := Block19456.hp220421, r := 121886, t := 91515, hrt := by decide, hc1 := Block19456.hc1220421, hpExp := Block19456.hpExp220421, ht := by decide },
  { original := ⟨19655, by norm_num⟩, p := 220469, hp := Block19456.hp220469, r := 140529, t := 138253, hrt := by decide, hc1 := Block19456.hc1220469, hpExp := Block19456.hpExp220469, ht := by decide },
  { original := ⟨19656, by norm_num⟩, p := 220471, hp := Block19456.hp220471, r := 91460, t := 142901, hrt := by decide, hc1 := Block19456.hc1220471, hpExp := Block19456.hpExp220471, ht := by decide },
  { original := ⟨19657, by norm_num⟩, p := 220471, hp := Block19456.hp220471, r := 97650, t := 49320, hrt := by decide, hc1 := Block19456.hc1220471, hpExp := Block19456.hpExp220471, ht := by decide },
  { original := ⟨19658, by norm_num⟩, p := 220471, hp := Block19456.hp220471, r := 187528, t := 28250, hrt := by decide, hc1 := Block19456.hc1220471, hpExp := Block19456.hpExp220471, ht := by decide },
  { original := ⟨19659, by norm_num⟩, p := 220511, hp := Block19456.hp220511, r := 40603, t := 194831, hrt := by decide, hc1 := Block19456.hc1220511, hpExp := Block19456.hpExp220511, ht := by decide },
  { original := ⟨19660, by norm_num⟩, p := 220543, hp := Block19456.hp220543, r := 181984, t := 131408, hrt := by decide, hc1 := Block19456.hc1220543, hpExp := Block19456.hpExp220543, ht := by decide },
  { original := ⟨19661, by norm_num⟩, p := 220553, hp := Block19456.hp220553, r := 40771, t := 183562, hrt := by decide, hc1 := Block19456.hc1220553, hpExp := Block19456.hpExp220553, ht := by decide },
  { original := ⟨19662, by norm_num⟩, p := 220573, hp := Block19456.hp220573, r := 180395, t := 84444, hrt := by decide, hc1 := Block19456.hc1220573, hpExp := Block19456.hpExp220573, ht := by decide },
  { original := ⟨19663, by norm_num⟩, p := 220589, hp := Block19456.hp220589, r := 52916, t := 134261, hrt := by decide, hc1 := Block19456.hc1220589, hpExp := Block19456.hpExp220589, ht := by decide },
  { original := ⟨19664, by norm_num⟩, p := 220589, hp := Block19456.hp220589, r := 104617, t := 176163, hrt := by decide, hc1 := Block19456.hc1220589, hpExp := Block19456.hpExp220589, ht := by decide },
  { original := ⟨19665, by norm_num⟩, p := 220589, hp := Block19456.hp220589, r := 137731, t := 130754, hrt := by decide, hc1 := Block19456.hc1220589, hpExp := Block19456.hpExp220589, ht := by decide },
  { original := ⟨19666, by norm_num⟩, p := 220613, hp := Block19456.hp220613, r := 34451, t := 192005, hrt := by decide, hc1 := Block19456.hc1220613, hpExp := Block19456.hpExp220613, ht := by decide },
  { original := ⟨19667, by norm_num⟩, p := 220613, hp := Block19456.hp220613, r := 35401, t := 189193, hrt := by decide, hc1 := Block19456.hc1220613, hpExp := Block19456.hpExp220613, ht := by decide },
  { original := ⟨19668, by norm_num⟩, p := 220613, hp := Block19456.hp220613, r := 46244, t := 60028, hrt := by decide, hc1 := Block19456.hc1220613, hpExp := Block19456.hpExp220613, ht := by decide },
  { original := ⟨19669, by norm_num⟩, p := 220663, hp := Block19456.hp220663, r := 78622, t := 65228, hrt := by decide, hc1 := Block19456.hc1220663, hpExp := Block19456.hpExp220663, ht := by decide },
  { original := ⟨19670, by norm_num⟩, p := 220663, hp := Block19456.hp220663, r := 165540, t := 82060, hrt := by decide, hc1 := Block19456.hc1220663, hpExp := Block19456.hpExp220663, ht := by decide },
  { original := ⟨19671, by norm_num⟩, p := 220663, hp := Block19456.hp220663, r := 170640, t := 73375, hrt := by decide, hc1 := Block19456.hc1220663, hpExp := Block19456.hpExp220663, ht := by decide },
  { original := ⟨19672, by norm_num⟩, p := 220667, hp := Block19456.hp220667, r := 5845, t := 73622, hrt := by decide, hc1 := Block19456.hc1220667, hpExp := Block19456.hpExp220667, ht := by decide },
  { original := ⟨19673, by norm_num⟩, p := 220673, hp := Block19456.hp220673, r := 154938, t := 102904, hrt := by decide, hc1 := Block19456.hc1220673, hpExp := Block19456.hpExp220673, ht := by decide },
  { original := ⟨19674, by norm_num⟩, p := 220681, hp := Block19456.hp220681, r := 5819, t := 115014, hrt := by decide, hc1 := Block19456.hc1220681, hpExp := Block19456.hpExp220681, ht := by decide },
  { original := ⟨19675, by norm_num⟩, p := 220687, hp := Block19456.hp220687, r := 108544, t := 9146, hrt := by decide, hc1 := Block19456.hc1220687, hpExp := Block19456.hpExp220687, ht := by decide },
  { original := ⟨19676, by norm_num⟩, p := 220709, hp := Block19456.hp220709, r := 6280, t := 9705, hrt := by decide, hc1 := Block19456.hc1220709, hpExp := Block19456.hpExp220709, ht := by decide },
  { original := ⟨19677, by norm_num⟩, p := 220709, hp := Block19456.hp220709, r := 26195, t := 209091, hrt := by decide, hc1 := Block19456.hc1220709, hpExp := Block19456.hpExp220709, ht := by decide },
  { original := ⟨19678, by norm_num⟩, p := 220709, hp := Block19456.hp220709, r := 139081, t := 1913, hrt := by decide, hc1 := Block19456.hc1220709, hpExp := Block19456.hpExp220709, ht := by decide },
  { original := ⟨19679, by norm_num⟩, p := 220721, hp := Block19456.hp220721, r := 75851, t := 6015, hrt := by decide, hc1 := Block19456.hc1220721, hpExp := Block19456.hpExp220721, ht := by decide },
  { original := ⟨19680, by norm_num⟩, p := 220721, hp := Block19456.hp220721, r := 104874, t := 173042, hrt := by decide, hc1 := Block19456.hc1220721, hpExp := Block19456.hpExp220721, ht := by decide },
  { original := ⟨19681, by norm_num⟩, p := 220721, hp := Block19456.hp220721, r := 106934, t := 41664, hrt := by decide, hc1 := Block19456.hc1220721, hpExp := Block19456.hpExp220721, ht := by decide },
  { original := ⟨19682, by norm_num⟩, p := 220747, hp := Block19456.hp220747, r := 4424, t := 217434, hrt := by decide, hc1 := Block19456.hc1220747, hpExp := Block19456.hpExp220747, ht := by decide },
  { original := ⟨19683, by norm_num⟩, p := 220747, hp := Block19456.hp220747, r := 125713, t := 161338, hrt := by decide, hc1 := Block19456.hc1220747, hpExp := Block19456.hpExp220747, ht := by decide },
  { original := ⟨19684, by norm_num⟩, p := 220747, hp := Block19456.hp220747, r := 166892, t := 62722, hrt := by decide, hc1 := Block19456.hc1220747, hpExp := Block19456.hpExp220747, ht := by decide },
  { original := ⟨19685, by norm_num⟩, p := 220771, hp := Block19456.hp220771, r := 24489, t := 139973, hrt := by decide, hc1 := Block19456.hc1220771, hpExp := Block19456.hpExp220771, ht := by decide },
  { original := ⟨19686, by norm_num⟩, p := 220783, hp := Block19456.hp220783, r := 184485, t := 32719, hrt := by decide, hc1 := Block19456.hc1220783, hpExp := Block19456.hpExp220783, ht := by decide },
  { original := ⟨19687, by norm_num⟩, p := 220789, hp := Block19456.hp220789, r := 19486, t := 89942, hrt := by decide, hc1 := Block19456.hc1220789, hpExp := Block19456.hpExp220789, ht := by decide },
  { original := ⟨19688, by norm_num⟩, p := 220793, hp := Block19456.hp220793, r := 163405, t := 84016, hrt := by decide, hc1 := Block19456.hc1220793, hpExp := Block19456.hpExp220793, ht := by decide },
  { original := ⟨19689, by norm_num⟩, p := 220841, hp := Block19456.hp220841, r := 220817, t := 7840, hrt := by decide, hc1 := Block19456.hc1220841, hpExp := Block19456.hpExp220841, ht := by decide },
  { original := ⟨19690, by norm_num⟩, p := 220859, hp := Block19456.hp220859, r := 183704, t := 65824, hrt := by decide, hc1 := Block19456.hc1220859, hpExp := Block19456.hpExp220859, ht := by decide },
  { original := ⟨19691, by norm_num⟩, p := 220877, hp := Block19456.hp220877, r := 8839, t := 212328, hrt := by decide, hc1 := Block19456.hc1220877, hpExp := Block19456.hpExp220877, ht := by decide },
  { original := ⟨19692, by norm_num⟩, p := 220877, hp := Block19456.hp220877, r := 78228, t := 134162, hrt := by decide, hc1 := Block19456.hc1220877, hpExp := Block19456.hpExp220877, ht := by decide },
  { original := ⟨19693, by norm_num⟩, p := 220877, hp := Block19456.hp220877, r := 121422, t := 95264, hrt := by decide, hc1 := Block19456.hc1220877, hpExp := Block19456.hpExp220877, ht := by decide },
  { original := ⟨19694, by norm_num⟩, p := 220879, hp := Block19456.hp220879, r := 141829, t := 26403, hrt := by decide, hc1 := Block19456.hc1220879, hpExp := Block19456.hpExp220879, ht := by decide },
  { original := ⟨19695, by norm_num⟩, p := 220889, hp := Block19456.hp220889, r := 85669, t := 195687, hrt := by decide, hc1 := Block19456.hc1220889, hpExp := Block19456.hpExp220889, ht := by decide },
  { original := ⟨19696, by norm_num⟩, p := 220889, hp := Block19456.hp220889, r := 148859, t := 44764, hrt := by decide, hc1 := Block19456.hc1220889, hpExp := Block19456.hpExp220889, ht := by decide },
  { original := ⟨19697, by norm_num⟩, p := 220889, hp := Block19456.hp220889, r := 177728, t := 201327, hrt := by decide, hc1 := Block19456.hc1220889, hpExp := Block19456.hpExp220889, ht := by decide },
  { original := ⟨19698, by norm_num⟩, p := 220897, hp := Block19456.hp220897, r := 206610, t := 121983, hrt := by decide, hc1 := Block19456.hc1220897, hpExp := Block19456.hpExp220897, ht := by decide },
  { original := ⟨19699, by norm_num⟩, p := 220919, hp := Block19456.hp220919, r := 110892, t := 155368, hrt := by decide, hc1 := Block19456.hc1220919, hpExp := Block19456.hpExp220919, ht := by decide },
  { original := ⟨19700, by norm_num⟩, p := 220931, hp := Block19456.hp220931, r := 210650, t := 199286, hrt := by decide, hc1 := Block19456.hc1220931, hpExp := Block19456.hpExp220931, ht := by decide },
  { original := ⟨19701, by norm_num⟩, p := 220939, hp := Block19456.hp220939, r := 154094, t := 78196, hrt := by decide, hc1 := Block19456.hc1220939, hpExp := Block19456.hpExp220939, ht := by decide },
  { original := ⟨19702, by norm_num⟩, p := 220973, hp := Block19456.hp220973, r := 63878, t := 75237, hrt := by decide, hc1 := Block19456.hc1220973, hpExp := Block19456.hpExp220973, ht := by decide },
  { original := ⟨19703, by norm_num⟩, p := 221021, hp := Block19456.hp221021, r := 1506, t := 50564, hrt := by decide, hc1 := Block19456.hc1221021, hpExp := Block19456.hpExp221021, ht := by decide },
  { original := ⟨19704, by norm_num⟩, p := 221021, hp := Block19456.hp221021, r := 146692, t := 45696, hrt := by decide, hc1 := Block19456.hc1221021, hpExp := Block19456.hpExp221021, ht := by decide },
  { original := ⟨19705, by norm_num⟩, p := 221021, hp := Block19456.hp221021, r := 167267, t := 124761, hrt := by decide, hc1 := Block19456.hc1221021, hpExp := Block19456.hpExp221021, ht := by decide },
  { original := ⟨19706, by norm_num⟩, p := 221059, hp := Block19456.hp221059, r := 218909, t := 162316, hrt := by decide, hc1 := Block19456.hc1221059, hpExp := Block19456.hpExp221059, ht := by decide },
  { original := ⟨19707, by norm_num⟩, p := 221077, hp := Block19456.hp221077, r := 4757, t := 116826, hrt := by decide, hc1 := Block19456.hc1221077, hpExp := Block19456.hpExp221077, ht := by decide },
  { original := ⟨19708, by norm_num⟩, p := 221083, hp := Block19456.hp221083, r := 216576, t := 170808, hrt := by decide, hc1 := Block19456.hc1221083, hpExp := Block19456.hpExp221083, ht := by decide },
  { original := ⟨19709, by norm_num⟩, p := 221087, hp := Block19456.hp221087, r := 139107, t := 94766, hrt := by decide, hc1 := Block19456.hc1221087, hpExp := Block19456.hpExp221087, ht := by decide },
  { original := ⟨19710, by norm_num⟩, p := 221171, hp := Block19456.hp221171, r := 62227, t := 148852, hrt := by decide, hc1 := Block19456.hc1221171, hpExp := Block19456.hpExp221171, ht := by decide },
  { original := ⟨19711, by norm_num⟩, p := 221171, hp := Block19456.hp221171, r := 73003, t := 107481, hrt := by decide, hc1 := Block19456.hc1221171, hpExp := Block19456.hpExp221171, ht := by decide },
  { original := ⟨19712, by norm_num⟩, p := 221171, hp := Block19456.hp221171, r := 132365, t := 186009, hrt := by decide, hc1 := Block19456.hc1221171, hpExp := Block19456.hpExp221171, ht := by decide },
  { original := ⟨19713, by norm_num⟩, p := 221173, hp := Block19456.hp221173, r := 29246, t := 137669, hrt := by decide, hc1 := Block19456.hc1221173, hpExp := Block19456.hpExp221173, ht := by decide },
  { original := ⟨19714, by norm_num⟩, p := 221197, hp := Block19456.hp221197, r := 99908, t := 33532, hrt := by decide, hc1 := Block19456.hc1221197, hpExp := Block19456.hpExp221197, ht := by decide },
  { original := ⟨19715, by norm_num⟩, p := 221197, hp := Block19456.hp221197, r := 171490, t := 79745, hrt := by decide, hc1 := Block19456.hc1221197, hpExp := Block19456.hpExp221197, ht := by decide },
  { original := ⟨19716, by norm_num⟩, p := 221197, hp := Block19456.hp221197, r := 218985, t := 107920, hrt := by decide, hc1 := Block19456.hc1221197, hpExp := Block19456.hpExp221197, ht := by decide },
  { original := ⟨19717, by norm_num⟩, p := 221209, hp := Block19456.hp221209, r := 72481, t := 154672, hrt := by decide, hc1 := Block19456.hc1221209, hpExp := Block19456.hpExp221209, ht := by decide },
  { original := ⟨19718, by norm_num⟩, p := 221219, hp := Block19456.hp221219, r := 52506, t := 89158, hrt := by decide, hc1 := Block19456.hc1221219, hpExp := Block19456.hpExp221219, ht := by decide },
  { original := ⟨19719, by norm_num⟩, p := 221219, hp := Block19456.hp221219, r := 140107, t := 49033, hrt := by decide, hc1 := Block19456.hc1221219, hpExp := Block19456.hpExp221219, ht := by decide },
  { original := ⟨19720, by norm_num⟩, p := 221219, hp := Block19456.hp221219, r := 177422, t := 83028, hrt := by decide, hc1 := Block19456.hc1221219, hpExp := Block19456.hpExp221219, ht := by decide },
  { original := ⟨19721, by norm_num⟩, p := 221227, hp := Block19456.hp221227, r := 199273, t := 174066, hrt := by decide, hc1 := Block19456.hc1221227, hpExp := Block19456.hpExp221227, ht := by decide },
  { original := ⟨19722, by norm_num⟩, p := 221233, hp := Block19456.hp221233, r := 160965, t := 130660, hrt := by decide, hc1 := Block19456.hc1221233, hpExp := Block19456.hpExp221233, ht := by decide },
  { original := ⟨19723, by norm_num⟩, p := 221239, hp := Block19456.hp221239, r := 3834, t := 176800, hrt := by decide, hc1 := Block19456.hc1221239, hpExp := Block19456.hpExp221239, ht := by decide },
  { original := ⟨19724, by norm_num⟩, p := 221261, hp := Block19456.hp221261, r := 79994, t := 79031, hrt := by decide, hc1 := Block19456.hc1221261, hpExp := Block19456.hpExp221261, ht := by decide },
  { original := ⟨19725, by norm_num⟩, p := 221261, hp := Block19456.hp221261, r := 82470, t := 14592, hrt := by decide, hc1 := Block19456.hc1221261, hpExp := Block19456.hpExp221261, ht := by decide },
  { original := ⟨19726, by norm_num⟩, p := 221261, hp := Block19456.hp221261, r := 97317, t := 127638, hrt := by decide, hc1 := Block19456.hc1221261, hpExp := Block19456.hpExp221261, ht := by decide },
  { original := ⟨19727, by norm_num⟩, p := 221303, hp := Block19456.hp221303, r := 30131, t := 131473, hrt := by decide, hc1 := Block19456.hc1221303, hpExp := Block19456.hpExp221303, ht := by decide },
  { original := ⟨19728, by norm_num⟩, p := 221311, hp := Block19456.hp221311, r := 11644, t := 45675, hrt := by decide, hc1 := Block19456.hc1221311, hpExp := Block19456.hpExp221311, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime19456 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert19456 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert19456_original : CertSeq 19456 cert19456 := by intro i; fin_cases i <;> rfl

theorem cert19456_rawRoot (i : Fin 256) : rawEval (cert19456 i).p (cert19456 i).r = 0 := by
  exact cert_rawRoot (cert19456 i)

@[simp] theorem prime19456_absNorm (i : Fin 256) :
    (prime19456 i).asIdeal.absNorm = (cert19456 i).p := by
  simp [prime19456]

@[simp] theorem prime19456_inertiaDeg (i : Fin 256) :
    (prime19456 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime19456]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert19456_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert19456_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19456_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19456_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
