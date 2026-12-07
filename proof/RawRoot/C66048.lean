import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block66048
theorem hp830957 : Nat.Prime 830957 := by norm_num
theorem hc1830957 : (K28Cubic.c1 : ZMod 830957) ≠ 0 := by decide
theorem hpExp830957 : ¬ 830957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830981 : Nat.Prime 830981 := by norm_num
theorem hc1830981 : (K28Cubic.c1 : ZMod 830981) ≠ 0 := by decide
theorem hpExp830981 : ¬ 830981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp830989 : Nat.Prime 830989 := by norm_num
theorem hc1830989 : (K28Cubic.c1 : ZMod 830989) ≠ 0 := by decide
theorem hpExp830989 : ¬ 830989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 830989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831031 : Nat.Prime 831031 := by norm_num
theorem hc1831031 : (K28Cubic.c1 : ZMod 831031) ≠ 0 := by decide
theorem hpExp831031 : ¬ 831031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831043 : Nat.Prime 831043 := by norm_num
theorem hc1831043 : (K28Cubic.c1 : ZMod 831043) ≠ 0 := by decide
theorem hpExp831043 : ¬ 831043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831067 : Nat.Prime 831067 := by norm_num
theorem hc1831067 : (K28Cubic.c1 : ZMod 831067) ≠ 0 := by decide
theorem hpExp831067 : ¬ 831067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831071 : Nat.Prime 831071 := by norm_num
theorem hc1831071 : (K28Cubic.c1 : ZMod 831071) ≠ 0 := by decide
theorem hpExp831071 : ¬ 831071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831073 : Nat.Prime 831073 := by norm_num
theorem hc1831073 : (K28Cubic.c1 : ZMod 831073) ≠ 0 := by decide
theorem hpExp831073 : ¬ 831073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831109 : Nat.Prime 831109 := by norm_num
theorem hc1831109 : (K28Cubic.c1 : ZMod 831109) ≠ 0 := by decide
theorem hpExp831109 : ¬ 831109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831161 : Nat.Prime 831161 := by norm_num
theorem hc1831161 : (K28Cubic.c1 : ZMod 831161) ≠ 0 := by decide
theorem hpExp831161 : ¬ 831161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831163 : Nat.Prime 831163 := by norm_num
theorem hc1831163 : (K28Cubic.c1 : ZMod 831163) ≠ 0 := by decide
theorem hpExp831163 : ¬ 831163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831167 : Nat.Prime 831167 := by norm_num
theorem hc1831167 : (K28Cubic.c1 : ZMod 831167) ≠ 0 := by decide
theorem hpExp831167 : ¬ 831167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831191 : Nat.Prime 831191 := by norm_num
theorem hc1831191 : (K28Cubic.c1 : ZMod 831191) ≠ 0 := by decide
theorem hpExp831191 : ¬ 831191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831217 : Nat.Prime 831217 := by norm_num
theorem hc1831217 : (K28Cubic.c1 : ZMod 831217) ≠ 0 := by decide
theorem hpExp831217 : ¬ 831217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831239 : Nat.Prime 831239 := by norm_num
theorem hc1831239 : (K28Cubic.c1 : ZMod 831239) ≠ 0 := by decide
theorem hpExp831239 : ¬ 831239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831287 : Nat.Prime 831287 := by norm_num
theorem hc1831287 : (K28Cubic.c1 : ZMod 831287) ≠ 0 := by decide
theorem hpExp831287 : ¬ 831287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831323 : Nat.Prime 831323 := by norm_num
theorem hc1831323 : (K28Cubic.c1 : ZMod 831323) ≠ 0 := by decide
theorem hpExp831323 : ¬ 831323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831329 : Nat.Prime 831329 := by norm_num
theorem hc1831329 : (K28Cubic.c1 : ZMod 831329) ≠ 0 := by decide
theorem hpExp831329 : ¬ 831329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831361 : Nat.Prime 831361 := by norm_num
theorem hc1831361 : (K28Cubic.c1 : ZMod 831361) ≠ 0 := by decide
theorem hpExp831361 : ¬ 831361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831367 : Nat.Prime 831367 := by norm_num
theorem hc1831367 : (K28Cubic.c1 : ZMod 831367) ≠ 0 := by decide
theorem hpExp831367 : ¬ 831367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831373 : Nat.Prime 831373 := by norm_num
theorem hc1831373 : (K28Cubic.c1 : ZMod 831373) ≠ 0 := by decide
theorem hpExp831373 : ¬ 831373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831407 : Nat.Prime 831407 := by norm_num
theorem hc1831407 : (K28Cubic.c1 : ZMod 831407) ≠ 0 := by decide
theorem hpExp831407 : ¬ 831407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831437 : Nat.Prime 831437 := by norm_num
theorem hc1831437 : (K28Cubic.c1 : ZMod 831437) ≠ 0 := by decide
theorem hpExp831437 : ¬ 831437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831443 : Nat.Prime 831443 := by norm_num
theorem hc1831443 : (K28Cubic.c1 : ZMod 831443) ≠ 0 := by decide
theorem hpExp831443 : ¬ 831443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831461 : Nat.Prime 831461 := by norm_num
theorem hc1831461 : (K28Cubic.c1 : ZMod 831461) ≠ 0 := by decide
theorem hpExp831461 : ¬ 831461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831503 : Nat.Prime 831503 := by norm_num
theorem hc1831503 : (K28Cubic.c1 : ZMod 831503) ≠ 0 := by decide
theorem hpExp831503 : ¬ 831503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831529 : Nat.Prime 831529 := by norm_num
theorem hc1831529 : (K28Cubic.c1 : ZMod 831529) ≠ 0 := by decide
theorem hpExp831529 : ¬ 831529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831539 : Nat.Prime 831539 := by norm_num
theorem hc1831539 : (K28Cubic.c1 : ZMod 831539) ≠ 0 := by decide
theorem hpExp831539 : ¬ 831539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831547 : Nat.Prime 831547 := by norm_num
theorem hc1831547 : (K28Cubic.c1 : ZMod 831547) ≠ 0 := by decide
theorem hpExp831547 : ¬ 831547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831553 : Nat.Prime 831553 := by norm_num
theorem hc1831553 : (K28Cubic.c1 : ZMod 831553) ≠ 0 := by decide
theorem hpExp831553 : ¬ 831553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831559 : Nat.Prime 831559 := by norm_num
theorem hc1831559 : (K28Cubic.c1 : ZMod 831559) ≠ 0 := by decide
theorem hpExp831559 : ¬ 831559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831599 : Nat.Prime 831599 := by norm_num
theorem hc1831599 : (K28Cubic.c1 : ZMod 831599) ≠ 0 := by decide
theorem hpExp831599 : ¬ 831599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831643 : Nat.Prime 831643 := by norm_num
theorem hc1831643 : (K28Cubic.c1 : ZMod 831643) ≠ 0 := by decide
theorem hpExp831643 : ¬ 831643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831647 : Nat.Prime 831647 := by norm_num
theorem hc1831647 : (K28Cubic.c1 : ZMod 831647) ≠ 0 := by decide
theorem hpExp831647 : ¬ 831647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831659 : Nat.Prime 831659 := by norm_num
theorem hc1831659 : (K28Cubic.c1 : ZMod 831659) ≠ 0 := by decide
theorem hpExp831659 : ¬ 831659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831679 : Nat.Prime 831679 := by norm_num
theorem hc1831679 : (K28Cubic.c1 : ZMod 831679) ≠ 0 := by decide
theorem hpExp831679 : ¬ 831679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831683 : Nat.Prime 831683 := by norm_num
theorem hc1831683 : (K28Cubic.c1 : ZMod 831683) ≠ 0 := by decide
theorem hpExp831683 : ¬ 831683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831697 : Nat.Prime 831697 := by norm_num
theorem hc1831697 : (K28Cubic.c1 : ZMod 831697) ≠ 0 := by decide
theorem hpExp831697 : ¬ 831697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831707 : Nat.Prime 831707 := by norm_num
theorem hc1831707 : (K28Cubic.c1 : ZMod 831707) ≠ 0 := by decide
theorem hpExp831707 : ¬ 831707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831709 : Nat.Prime 831709 := by norm_num
theorem hc1831709 : (K28Cubic.c1 : ZMod 831709) ≠ 0 := by decide
theorem hpExp831709 : ¬ 831709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831713 : Nat.Prime 831713 := by norm_num
theorem hc1831713 : (K28Cubic.c1 : ZMod 831713) ≠ 0 := by decide
theorem hpExp831713 : ¬ 831713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831751 : Nat.Prime 831751 := by norm_num
theorem hc1831751 : (K28Cubic.c1 : ZMod 831751) ≠ 0 := by decide
theorem hpExp831751 : ¬ 831751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831781 : Nat.Prime 831781 := by norm_num
theorem hc1831781 : (K28Cubic.c1 : ZMod 831781) ≠ 0 := by decide
theorem hpExp831781 : ¬ 831781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831799 : Nat.Prime 831799 := by norm_num
theorem hc1831799 : (K28Cubic.c1 : ZMod 831799) ≠ 0 := by decide
theorem hpExp831799 : ¬ 831799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831821 : Nat.Prime 831821 := by norm_num
theorem hc1831821 : (K28Cubic.c1 : ZMod 831821) ≠ 0 := by decide
theorem hpExp831821 : ¬ 831821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831829 : Nat.Prime 831829 := by norm_num
theorem hc1831829 : (K28Cubic.c1 : ZMod 831829) ≠ 0 := by decide
theorem hpExp831829 : ¬ 831829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831851 : Nat.Prime 831851 := by norm_num
theorem hc1831851 : (K28Cubic.c1 : ZMod 831851) ≠ 0 := by decide
theorem hpExp831851 : ¬ 831851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831863 : Nat.Prime 831863 := by norm_num
theorem hc1831863 : (K28Cubic.c1 : ZMod 831863) ≠ 0 := by decide
theorem hpExp831863 : ¬ 831863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831889 : Nat.Prime 831889 := by norm_num
theorem hc1831889 : (K28Cubic.c1 : ZMod 831889) ≠ 0 := by decide
theorem hpExp831889 : ¬ 831889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831893 : Nat.Prime 831893 := by norm_num
theorem hc1831893 : (K28Cubic.c1 : ZMod 831893) ≠ 0 := by decide
theorem hpExp831893 : ¬ 831893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831913 : Nat.Prime 831913 := by norm_num
theorem hc1831913 : (K28Cubic.c1 : ZMod 831913) ≠ 0 := by decide
theorem hpExp831913 : ¬ 831913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831917 : Nat.Prime 831917 := by norm_num
theorem hc1831917 : (K28Cubic.c1 : ZMod 831917) ≠ 0 := by decide
theorem hpExp831917 : ¬ 831917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp831983 : Nat.Prime 831983 := by norm_num
theorem hc1831983 : (K28Cubic.c1 : ZMod 831983) ≠ 0 := by decide
theorem hpExp831983 : ¬ 831983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 831983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832003 : Nat.Prime 832003 := by norm_num
theorem hc1832003 : (K28Cubic.c1 : ZMod 832003) ≠ 0 := by decide
theorem hpExp832003 : ¬ 832003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832063 : Nat.Prime 832063 := by norm_num
theorem hc1832063 : (K28Cubic.c1 : ZMod 832063) ≠ 0 := by decide
theorem hpExp832063 : ¬ 832063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832079 : Nat.Prime 832079 := by norm_num
theorem hc1832079 : (K28Cubic.c1 : ZMod 832079) ≠ 0 := by decide
theorem hpExp832079 : ¬ 832079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832109 : Nat.Prime 832109 := by norm_num
theorem hc1832109 : (K28Cubic.c1 : ZMod 832109) ≠ 0 := by decide
theorem hpExp832109 : ¬ 832109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832121 : Nat.Prime 832121 := by norm_num
theorem hc1832121 : (K28Cubic.c1 : ZMod 832121) ≠ 0 := by decide
theorem hpExp832121 : ¬ 832121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832123 : Nat.Prime 832123 := by norm_num
theorem hc1832123 : (K28Cubic.c1 : ZMod 832123) ≠ 0 := by decide
theorem hpExp832123 : ¬ 832123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832129 : Nat.Prime 832129 := by norm_num
theorem hc1832129 : (K28Cubic.c1 : ZMod 832129) ≠ 0 := by decide
theorem hpExp832129 : ¬ 832129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832141 : Nat.Prime 832141 := by norm_num
theorem hc1832141 : (K28Cubic.c1 : ZMod 832141) ≠ 0 := by decide
theorem hpExp832141 : ¬ 832141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832151 : Nat.Prime 832151 := by norm_num
theorem hc1832151 : (K28Cubic.c1 : ZMod 832151) ≠ 0 := by decide
theorem hpExp832151 : ¬ 832151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832159 : Nat.Prime 832159 := by norm_num
theorem hc1832159 : (K28Cubic.c1 : ZMod 832159) ≠ 0 := by decide
theorem hpExp832159 : ¬ 832159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832211 : Nat.Prime 832211 := by norm_num
theorem hc1832211 : (K28Cubic.c1 : ZMod 832211) ≠ 0 := by decide
theorem hpExp832211 : ¬ 832211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832217 : Nat.Prime 832217 := by norm_num
theorem hc1832217 : (K28Cubic.c1 : ZMod 832217) ≠ 0 := by decide
theorem hpExp832217 : ¬ 832217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832253 : Nat.Prime 832253 := by norm_num
theorem hc1832253 : (K28Cubic.c1 : ZMod 832253) ≠ 0 := by decide
theorem hpExp832253 : ¬ 832253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832309 : Nat.Prime 832309 := by norm_num
theorem hc1832309 : (K28Cubic.c1 : ZMod 832309) ≠ 0 := by decide
theorem hpExp832309 : ¬ 832309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832327 : Nat.Prime 832327 := by norm_num
theorem hc1832327 : (K28Cubic.c1 : ZMod 832327) ≠ 0 := by decide
theorem hpExp832327 : ¬ 832327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832331 : Nat.Prime 832331 := by norm_num
theorem hc1832331 : (K28Cubic.c1 : ZMod 832331) ≠ 0 := by decide
theorem hpExp832331 : ¬ 832331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832339 : Nat.Prime 832339 := by norm_num
theorem hc1832339 : (K28Cubic.c1 : ZMod 832339) ≠ 0 := by decide
theorem hpExp832339 : ¬ 832339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832361 : Nat.Prime 832361 := by norm_num
theorem hc1832361 : (K28Cubic.c1 : ZMod 832361) ≠ 0 := by decide
theorem hpExp832361 : ¬ 832361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832367 : Nat.Prime 832367 := by norm_num
theorem hc1832367 : (K28Cubic.c1 : ZMod 832367) ≠ 0 := by decide
theorem hpExp832367 : ¬ 832367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832369 : Nat.Prime 832369 := by norm_num
theorem hc1832369 : (K28Cubic.c1 : ZMod 832369) ≠ 0 := by decide
theorem hpExp832369 : ¬ 832369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832373 : Nat.Prime 832373 := by norm_num
theorem hc1832373 : (K28Cubic.c1 : ZMod 832373) ≠ 0 := by decide
theorem hpExp832373 : ¬ 832373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832379 : Nat.Prime 832379 := by norm_num
theorem hc1832379 : (K28Cubic.c1 : ZMod 832379) ≠ 0 := by decide
theorem hpExp832379 : ¬ 832379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832399 : Nat.Prime 832399 := by norm_num
theorem hc1832399 : (K28Cubic.c1 : ZMod 832399) ≠ 0 := by decide
theorem hpExp832399 : ¬ 832399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832421 : Nat.Prime 832421 := by norm_num
theorem hc1832421 : (K28Cubic.c1 : ZMod 832421) ≠ 0 := by decide
theorem hpExp832421 : ¬ 832421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832451 : Nat.Prime 832451 := by norm_num
theorem hc1832451 : (K28Cubic.c1 : ZMod 832451) ≠ 0 := by decide
theorem hpExp832451 : ¬ 832451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832477 : Nat.Prime 832477 := by norm_num
theorem hc1832477 : (K28Cubic.c1 : ZMod 832477) ≠ 0 := by decide
theorem hpExp832477 : ¬ 832477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832483 : Nat.Prime 832483 := by norm_num
theorem hc1832483 : (K28Cubic.c1 : ZMod 832483) ≠ 0 := by decide
theorem hpExp832483 : ¬ 832483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832487 : Nat.Prime 832487 := by norm_num
theorem hc1832487 : (K28Cubic.c1 : ZMod 832487) ≠ 0 := by decide
theorem hpExp832487 : ¬ 832487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832493 : Nat.Prime 832493 := by norm_num
theorem hc1832493 : (K28Cubic.c1 : ZMod 832493) ≠ 0 := by decide
theorem hpExp832493 : ¬ 832493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832499 : Nat.Prime 832499 := by norm_num
theorem hc1832499 : (K28Cubic.c1 : ZMod 832499) ≠ 0 := by decide
theorem hpExp832499 : ¬ 832499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832519 : Nat.Prime 832519 := by norm_num
theorem hc1832519 : (K28Cubic.c1 : ZMod 832519) ≠ 0 := by decide
theorem hpExp832519 : ¬ 832519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832583 : Nat.Prime 832583 := by norm_num
theorem hc1832583 : (K28Cubic.c1 : ZMod 832583) ≠ 0 := by decide
theorem hpExp832583 : ¬ 832583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832597 : Nat.Prime 832597 := by norm_num
theorem hc1832597 : (K28Cubic.c1 : ZMod 832597) ≠ 0 := by decide
theorem hpExp832597 : ¬ 832597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832627 : Nat.Prime 832627 := by norm_num
theorem hc1832627 : (K28Cubic.c1 : ZMod 832627) ≠ 0 := by decide
theorem hpExp832627 : ¬ 832627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832633 : Nat.Prime 832633 := by norm_num
theorem hc1832633 : (K28Cubic.c1 : ZMod 832633) ≠ 0 := by decide
theorem hpExp832633 : ¬ 832633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832639 : Nat.Prime 832639 := by norm_num
theorem hc1832639 : (K28Cubic.c1 : ZMod 832639) ≠ 0 := by decide
theorem hpExp832639 : ¬ 832639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832679 : Nat.Prime 832679 := by norm_num
theorem hc1832679 : (K28Cubic.c1 : ZMod 832679) ≠ 0 := by decide
theorem hpExp832679 : ¬ 832679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832687 : Nat.Prime 832687 := by norm_num
theorem hc1832687 : (K28Cubic.c1 : ZMod 832687) ≠ 0 := by decide
theorem hpExp832687 : ¬ 832687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832703 : Nat.Prime 832703 := by norm_num
theorem hc1832703 : (K28Cubic.c1 : ZMod 832703) ≠ 0 := by decide
theorem hpExp832703 : ¬ 832703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832721 : Nat.Prime 832721 := by norm_num
theorem hc1832721 : (K28Cubic.c1 : ZMod 832721) ≠ 0 := by decide
theorem hpExp832721 : ¬ 832721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832757 : Nat.Prime 832757 := by norm_num
theorem hc1832757 : (K28Cubic.c1 : ZMod 832757) ≠ 0 := by decide
theorem hpExp832757 : ¬ 832757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832763 : Nat.Prime 832763 := by norm_num
theorem hc1832763 : (K28Cubic.c1 : ZMod 832763) ≠ 0 := by decide
theorem hpExp832763 : ¬ 832763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832771 : Nat.Prime 832771 := by norm_num
theorem hc1832771 : (K28Cubic.c1 : ZMod 832771) ≠ 0 := by decide
theorem hpExp832771 : ¬ 832771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832787 : Nat.Prime 832787 := by norm_num
theorem hc1832787 : (K28Cubic.c1 : ZMod 832787) ≠ 0 := by decide
theorem hpExp832787 : ¬ 832787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832801 : Nat.Prime 832801 := by norm_num
theorem hc1832801 : (K28Cubic.c1 : ZMod 832801) ≠ 0 := by decide
theorem hpExp832801 : ¬ 832801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832841 : Nat.Prime 832841 := by norm_num
theorem hc1832841 : (K28Cubic.c1 : ZMod 832841) ≠ 0 := by decide
theorem hpExp832841 : ¬ 832841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832879 : Nat.Prime 832879 := by norm_num
theorem hc1832879 : (K28Cubic.c1 : ZMod 832879) ≠ 0 := by decide
theorem hpExp832879 : ¬ 832879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832883 : Nat.Prime 832883 := by norm_num
theorem hc1832883 : (K28Cubic.c1 : ZMod 832883) ≠ 0 := by decide
theorem hpExp832883 : ¬ 832883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832889 : Nat.Prime 832889 := by norm_num
theorem hc1832889 : (K28Cubic.c1 : ZMod 832889) ≠ 0 := by decide
theorem hpExp832889 : ¬ 832889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832927 : Nat.Prime 832927 := by norm_num
theorem hc1832927 : (K28Cubic.c1 : ZMod 832927) ≠ 0 := by decide
theorem hpExp832927 : ¬ 832927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832933 : Nat.Prime 832933 := by norm_num
theorem hc1832933 : (K28Cubic.c1 : ZMod 832933) ≠ 0 := by decide
theorem hpExp832933 : ¬ 832933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832943 : Nat.Prime 832943 := by norm_num
theorem hc1832943 : (K28Cubic.c1 : ZMod 832943) ≠ 0 := by decide
theorem hpExp832943 : ¬ 832943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832969 : Nat.Prime 832969 := by norm_num
theorem hc1832969 : (K28Cubic.c1 : ZMod 832969) ≠ 0 := by decide
theorem hpExp832969 : ¬ 832969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp832987 : Nat.Prime 832987 := by norm_num
theorem hc1832987 : (K28Cubic.c1 : ZMod 832987) ≠ 0 := by decide
theorem hpExp832987 : ¬ 832987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 832987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833023 : Nat.Prime 833023 := by norm_num
theorem hc1833023 : (K28Cubic.c1 : ZMod 833023) ≠ 0 := by decide
theorem hpExp833023 : ¬ 833023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833033 : Nat.Prime 833033 := by norm_num
theorem hc1833033 : (K28Cubic.c1 : ZMod 833033) ≠ 0 := by decide
theorem hpExp833033 : ¬ 833033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833101 : Nat.Prime 833101 := by norm_num
theorem hc1833101 : (K28Cubic.c1 : ZMod 833101) ≠ 0 := by decide
theorem hpExp833101 : ¬ 833101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833171 : Nat.Prime 833171 := by norm_num
theorem hc1833171 : (K28Cubic.c1 : ZMod 833171) ≠ 0 := by decide
theorem hpExp833171 : ¬ 833171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833191 : Nat.Prime 833191 := by norm_num
theorem hc1833191 : (K28Cubic.c1 : ZMod 833191) ≠ 0 := by decide
theorem hpExp833191 : ¬ 833191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833197 : Nat.Prime 833197 := by norm_num
theorem hc1833197 : (K28Cubic.c1 : ZMod 833197) ≠ 0 := by decide
theorem hpExp833197 : ¬ 833197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833201 : Nat.Prime 833201 := by norm_num
theorem hc1833201 : (K28Cubic.c1 : ZMod 833201) ≠ 0 := by decide
theorem hpExp833201 : ¬ 833201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833219 : Nat.Prime 833219 := by norm_num
theorem hc1833219 : (K28Cubic.c1 : ZMod 833219) ≠ 0 := by decide
theorem hpExp833219 : ¬ 833219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833293 : Nat.Prime 833293 := by norm_num
theorem hc1833293 : (K28Cubic.c1 : ZMod 833293) ≠ 0 := by decide
theorem hpExp833293 : ¬ 833293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833299 : Nat.Prime 833299 := by norm_num
theorem hc1833299 : (K28Cubic.c1 : ZMod 833299) ≠ 0 := by decide
theorem hpExp833299 : ¬ 833299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833309 : Nat.Prime 833309 := by norm_num
theorem hc1833309 : (K28Cubic.c1 : ZMod 833309) ≠ 0 := by decide
theorem hpExp833309 : ¬ 833309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833353 : Nat.Prime 833353 := by norm_num
theorem hc1833353 : (K28Cubic.c1 : ZMod 833353) ≠ 0 := by decide
theorem hpExp833353 : ¬ 833353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833363 : Nat.Prime 833363 := by norm_num
theorem hc1833363 : (K28Cubic.c1 : ZMod 833363) ≠ 0 := by decide
theorem hpExp833363 : ¬ 833363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833429 : Nat.Prime 833429 := by norm_num
theorem hc1833429 : (K28Cubic.c1 : ZMod 833429) ≠ 0 := by decide
theorem hpExp833429 : ¬ 833429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833453 : Nat.Prime 833453 := by norm_num
theorem hc1833453 : (K28Cubic.c1 : ZMod 833453) ≠ 0 := by decide
theorem hpExp833453 : ¬ 833453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833461 : Nat.Prime 833461 := by norm_num
theorem hc1833461 : (K28Cubic.c1 : ZMod 833461) ≠ 0 := by decide
theorem hpExp833461 : ¬ 833461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833491 : Nat.Prime 833491 := by norm_num
theorem hc1833491 : (K28Cubic.c1 : ZMod 833491) ≠ 0 := by decide
theorem hpExp833491 : ¬ 833491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833537 : Nat.Prime 833537 := by norm_num
theorem hc1833537 : (K28Cubic.c1 : ZMod 833537) ≠ 0 := by decide
theorem hpExp833537 : ¬ 833537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833597 : Nat.Prime 833597 := by norm_num
theorem hc1833597 : (K28Cubic.c1 : ZMod 833597) ≠ 0 := by decide
theorem hpExp833597 : ¬ 833597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833617 : Nat.Prime 833617 := by norm_num
theorem hc1833617 : (K28Cubic.c1 : ZMod 833617) ≠ 0 := by decide
theorem hpExp833617 : ¬ 833617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833633 : Nat.Prime 833633 := by norm_num
theorem hc1833633 : (K28Cubic.c1 : ZMod 833633) ≠ 0 := by decide
theorem hpExp833633 : ¬ 833633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833659 : Nat.Prime 833659 := by norm_num
theorem hc1833659 : (K28Cubic.c1 : ZMod 833659) ≠ 0 := by decide
theorem hpExp833659 : ¬ 833659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833669 : Nat.Prime 833669 := by norm_num
theorem hc1833669 : (K28Cubic.c1 : ZMod 833669) ≠ 0 := by decide
theorem hpExp833669 : ¬ 833669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833717 : Nat.Prime 833717 := by norm_num
theorem hc1833717 : (K28Cubic.c1 : ZMod 833717) ≠ 0 := by decide
theorem hpExp833717 : ¬ 833717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833747 : Nat.Prime 833747 := by norm_num
theorem hc1833747 : (K28Cubic.c1 : ZMod 833747) ≠ 0 := by decide
theorem hpExp833747 : ¬ 833747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833783 : Nat.Prime 833783 := by norm_num
theorem hc1833783 : (K28Cubic.c1 : ZMod 833783) ≠ 0 := by decide
theorem hpExp833783 : ¬ 833783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833801 : Nat.Prime 833801 := by norm_num
theorem hc1833801 : (K28Cubic.c1 : ZMod 833801) ≠ 0 := by decide
theorem hpExp833801 : ¬ 833801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833821 : Nat.Prime 833821 := by norm_num
theorem hc1833821 : (K28Cubic.c1 : ZMod 833821) ≠ 0 := by decide
theorem hpExp833821 : ¬ 833821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833843 : Nat.Prime 833843 := by norm_num
theorem hc1833843 : (K28Cubic.c1 : ZMod 833843) ≠ 0 := by decide
theorem hpExp833843 : ¬ 833843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833873 : Nat.Prime 833873 := by norm_num
theorem hc1833873 : (K28Cubic.c1 : ZMod 833873) ≠ 0 := by decide
theorem hpExp833873 : ¬ 833873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833887 : Nat.Prime 833887 := by norm_num
theorem hc1833887 : (K28Cubic.c1 : ZMod 833887) ≠ 0 := by decide
theorem hpExp833887 : ¬ 833887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833893 : Nat.Prime 833893 := by norm_num
theorem hc1833893 : (K28Cubic.c1 : ZMod 833893) ≠ 0 := by decide
theorem hpExp833893 : ¬ 833893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833927 : Nat.Prime 833927 := by norm_num
theorem hc1833927 : (K28Cubic.c1 : ZMod 833927) ≠ 0 := by decide
theorem hpExp833927 : ¬ 833927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833933 : Nat.Prime 833933 := by norm_num
theorem hc1833933 : (K28Cubic.c1 : ZMod 833933) ≠ 0 := by decide
theorem hpExp833933 : ¬ 833933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833977 : Nat.Prime 833977 := by norm_num
theorem hc1833977 : (K28Cubic.c1 : ZMod 833977) ≠ 0 := by decide
theorem hpExp833977 : ¬ 833977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp833999 : Nat.Prime 833999 := by norm_num
theorem hc1833999 : (K28Cubic.c1 : ZMod 833999) ≠ 0 := by decide
theorem hpExp833999 : ¬ 833999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 833999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834007 : Nat.Prime 834007 := by norm_num
theorem hc1834007 : (K28Cubic.c1 : ZMod 834007) ≠ 0 := by decide
theorem hpExp834007 : ¬ 834007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834023 : Nat.Prime 834023 := by norm_num
theorem hc1834023 : (K28Cubic.c1 : ZMod 834023) ≠ 0 := by decide
theorem hpExp834023 : ¬ 834023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834059 : Nat.Prime 834059 := by norm_num
theorem hc1834059 : (K28Cubic.c1 : ZMod 834059) ≠ 0 := by decide
theorem hpExp834059 : ¬ 834059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834107 : Nat.Prime 834107 := by norm_num
theorem hc1834107 : (K28Cubic.c1 : ZMod 834107) ≠ 0 := by decide
theorem hpExp834107 : ¬ 834107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834131 : Nat.Prime 834131 := by norm_num
theorem hc1834131 : (K28Cubic.c1 : ZMod 834131) ≠ 0 := by decide
theorem hpExp834131 : ¬ 834131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834137 : Nat.Prime 834137 := by norm_num
theorem hc1834137 : (K28Cubic.c1 : ZMod 834137) ≠ 0 := by decide
theorem hpExp834137 : ¬ 834137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834149 : Nat.Prime 834149 := by norm_num
theorem hc1834149 : (K28Cubic.c1 : ZMod 834149) ≠ 0 := by decide
theorem hpExp834149 : ¬ 834149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834181 : Nat.Prime 834181 := by norm_num
theorem hc1834181 : (K28Cubic.c1 : ZMod 834181) ≠ 0 := by decide
theorem hpExp834181 : ¬ 834181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834221 : Nat.Prime 834221 := by norm_num
theorem hc1834221 : (K28Cubic.c1 : ZMod 834221) ≠ 0 := by decide
theorem hpExp834221 : ¬ 834221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834257 : Nat.Prime 834257 := by norm_num
theorem hc1834257 : (K28Cubic.c1 : ZMod 834257) ≠ 0 := by decide
theorem hpExp834257 : ¬ 834257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834259 : Nat.Prime 834259 := by norm_num
theorem hc1834259 : (K28Cubic.c1 : ZMod 834259) ≠ 0 := by decide
theorem hpExp834259 : ¬ 834259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834269 : Nat.Prime 834269 := by norm_num
theorem hc1834269 : (K28Cubic.c1 : ZMod 834269) ≠ 0 := by decide
theorem hpExp834269 : ¬ 834269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834277 : Nat.Prime 834277 := by norm_num
theorem hc1834277 : (K28Cubic.c1 : ZMod 834277) ≠ 0 := by decide
theorem hpExp834277 : ¬ 834277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834283 : Nat.Prime 834283 := by norm_num
theorem hc1834283 : (K28Cubic.c1 : ZMod 834283) ≠ 0 := by decide
theorem hpExp834283 : ¬ 834283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834287 : Nat.Prime 834287 := by norm_num
theorem hc1834287 : (K28Cubic.c1 : ZMod 834287) ≠ 0 := by decide
theorem hpExp834287 : ¬ 834287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834299 : Nat.Prime 834299 := by norm_num
theorem hc1834299 : (K28Cubic.c1 : ZMod 834299) ≠ 0 := by decide
theorem hpExp834299 : ¬ 834299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834311 : Nat.Prime 834311 := by norm_num
theorem hc1834311 : (K28Cubic.c1 : ZMod 834311) ≠ 0 := by decide
theorem hpExp834311 : ¬ 834311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834341 : Nat.Prime 834341 := by norm_num
theorem hc1834341 : (K28Cubic.c1 : ZMod 834341) ≠ 0 := by decide
theorem hpExp834341 : ¬ 834341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834367 : Nat.Prime 834367 := by norm_num
theorem hc1834367 : (K28Cubic.c1 : ZMod 834367) ≠ 0 := by decide
theorem hpExp834367 : ¬ 834367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834433 : Nat.Prime 834433 := by norm_num
theorem hc1834433 : (K28Cubic.c1 : ZMod 834433) ≠ 0 := by decide
theorem hpExp834433 : ¬ 834433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834439 : Nat.Prime 834439 := by norm_num
theorem hc1834439 : (K28Cubic.c1 : ZMod 834439) ≠ 0 := by decide
theorem hpExp834439 : ¬ 834439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834469 : Nat.Prime 834469 := by norm_num
theorem hc1834469 : (K28Cubic.c1 : ZMod 834469) ≠ 0 := by decide
theorem hpExp834469 : ¬ 834469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834497 : Nat.Prime 834497 := by norm_num
theorem hc1834497 : (K28Cubic.c1 : ZMod 834497) ≠ 0 := by decide
theorem hpExp834497 : ¬ 834497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834503 : Nat.Prime 834503 := by norm_num
theorem hc1834503 : (K28Cubic.c1 : ZMod 834503) ≠ 0 := by decide
theorem hpExp834503 : ¬ 834503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp834511 : Nat.Prime 834511 := by norm_num
theorem hc1834511 : (K28Cubic.c1 : ZMod 834511) ≠ 0 := by decide
theorem hpExp834511 : ¬ 834511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 834511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block66048

/-- Raw-root certificates 66048 through 66303; original columns are stored explicitly. -/
def cert66048 : Fin 256 → RootCert := ![
  { original := ⟨66065, by norm_num⟩, p := 830957, hp := Block66048.hp830957, r := 275577, t := 391770, hrt := by decide, hc1 := Block66048.hc1830957, hpExp := Block66048.hpExp830957, ht := by decide },
  { original := ⟨66066, by norm_num⟩, p := 830981, hp := Block66048.hp830981, r := 423170, t := 395417, hrt := by decide, hc1 := Block66048.hc1830981, hpExp := Block66048.hpExp830981, ht := by decide },
  { original := ⟨66067, by norm_num⟩, p := 830989, hp := Block66048.hp830989, r := 38750, t := 62612, hrt := by decide, hc1 := Block66048.hc1830989, hpExp := Block66048.hpExp830989, ht := by decide },
  { original := ⟨66068, by norm_num⟩, p := 830989, hp := Block66048.hp830989, r := 418645, t := 644879, hrt := by decide, hc1 := Block66048.hc1830989, hpExp := Block66048.hpExp830989, ht := by decide },
  { original := ⟨66069, by norm_num⟩, p := 830989, hp := Block66048.hp830989, r := 691379, t := 123498, hrt := by decide, hc1 := Block66048.hc1830989, hpExp := Block66048.hpExp830989, ht := by decide },
  { original := ⟨66070, by norm_num⟩, p := 831031, hp := Block66048.hp831031, r := 289500, t := 535615, hrt := by decide, hc1 := Block66048.hc1831031, hpExp := Block66048.hpExp831031, ht := by decide },
  { original := ⟨66071, by norm_num⟩, p := 831031, hp := Block66048.hp831031, r := 329664, t := 200558, hrt := by decide, hc1 := Block66048.hc1831031, hpExp := Block66048.hpExp831031, ht := by decide },
  { original := ⟨66072, by norm_num⟩, p := 831031, hp := Block66048.hp831031, r := 384189, t := 94858, hrt := by decide, hc1 := Block66048.hc1831031, hpExp := Block66048.hpExp831031, ht := by decide },
  { original := ⟨66073, by norm_num⟩, p := 831043, hp := Block66048.hp831043, r := 756110, t := 86920, hrt := by decide, hc1 := Block66048.hc1831043, hpExp := Block66048.hpExp831043, ht := by decide },
  { original := ⟨66074, by norm_num⟩, p := 831067, hp := Block66048.hp831067, r := 491669, t := 45059, hrt := by decide, hc1 := Block66048.hc1831067, hpExp := Block66048.hpExp831067, ht := by decide },
  { original := ⟨66075, by norm_num⟩, p := 831071, hp := Block66048.hp831071, r := 9140, t := 281041, hrt := by decide, hc1 := Block66048.hc1831071, hpExp := Block66048.hpExp831071, ht := by decide },
  { original := ⟨66076, by norm_num⟩, p := 831073, hp := Block66048.hp831073, r := 351229, t := 829892, hrt := by decide, hc1 := Block66048.hc1831073, hpExp := Block66048.hpExp831073, ht := by decide },
  { original := ⟨66077, by norm_num⟩, p := 831109, hp := Block66048.hp831109, r := 178601, t := 118648, hrt := by decide, hc1 := Block66048.hc1831109, hpExp := Block66048.hpExp831109, ht := by decide },
  { original := ⟨66078, by norm_num⟩, p := 831109, hp := Block66048.hp831109, r := 348254, t := 556103, hrt := by decide, hc1 := Block66048.hc1831109, hpExp := Block66048.hpExp831109, ht := by decide },
  { original := ⟨66079, by norm_num⟩, p := 831109, hp := Block66048.hp831109, r := 681759, t := 156358, hrt := by decide, hc1 := Block66048.hc1831109, hpExp := Block66048.hpExp831109, ht := by decide },
  { original := ⟨66080, by norm_num⟩, p := 831161, hp := Block66048.hp831161, r := 181955, t := 400643, hrt := by decide, hc1 := Block66048.hc1831161, hpExp := Block66048.hpExp831161, ht := by decide },
  { original := ⟨66081, by norm_num⟩, p := 831163, hp := Block66048.hp831163, r := 276224, t := 682966, hrt := by decide, hc1 := Block66048.hc1831163, hpExp := Block66048.hpExp831163, ht := by decide },
  { original := ⟨66082, by norm_num⟩, p := 831167, hp := Block66048.hp831167, r := 99962, t := 618422, hrt := by decide, hc1 := Block66048.hc1831167, hpExp := Block66048.hpExp831167, ht := by decide },
  { original := ⟨66083, by norm_num⟩, p := 831167, hp := Block66048.hp831167, r := 409715, t := 764253, hrt := by decide, hc1 := Block66048.hc1831167, hpExp := Block66048.hpExp831167, ht := by decide },
  { original := ⟨66084, by norm_num⟩, p := 831167, hp := Block66048.hp831167, r := 673148, t := 279659, hrt := by decide, hc1 := Block66048.hc1831167, hpExp := Block66048.hpExp831167, ht := by decide },
  { original := ⟨66085, by norm_num⟩, p := 831191, hp := Block66048.hp831191, r := 51452, t := 455626, hrt := by decide, hc1 := Block66048.hc1831191, hpExp := Block66048.hpExp831191, ht := by decide },
  { original := ⟨66086, by norm_num⟩, p := 831217, hp := Block66048.hp831217, r := 517462, t := 729088, hrt := by decide, hc1 := Block66048.hc1831217, hpExp := Block66048.hpExp831217, ht := by decide },
  { original := ⟨66087, by norm_num⟩, p := 831239, hp := Block66048.hp831239, r := 534451, t := 786000, hrt := by decide, hc1 := Block66048.hc1831239, hpExp := Block66048.hpExp831239, ht := by decide },
  { original := ⟨66088, by norm_num⟩, p := 831287, hp := Block66048.hp831287, r := 470346, t := 92892, hrt := by decide, hc1 := Block66048.hc1831287, hpExp := Block66048.hpExp831287, ht := by decide },
  { original := ⟨66089, by norm_num⟩, p := 831323, hp := Block66048.hp831323, r := 707842, t := 571311, hrt := by decide, hc1 := Block66048.hc1831323, hpExp := Block66048.hpExp831323, ht := by decide },
  { original := ⟨66090, by norm_num⟩, p := 831329, hp := Block66048.hp831329, r := 216032, t := 7002, hrt := by decide, hc1 := Block66048.hc1831329, hpExp := Block66048.hpExp831329, ht := by decide },
  { original := ⟨66091, by norm_num⟩, p := 831329, hp := Block66048.hp831329, r := 245476, t := 336276, hrt := by decide, hc1 := Block66048.hc1831329, hpExp := Block66048.hpExp831329, ht := by decide },
  { original := ⟨66092, by norm_num⟩, p := 831329, hp := Block66048.hp831329, r := 381760, t := 488051, hrt := by decide, hc1 := Block66048.hc1831329, hpExp := Block66048.hpExp831329, ht := by decide },
  { original := ⟨66093, by norm_num⟩, p := 831361, hp := Block66048.hp831361, r := 328928, t := 289083, hrt := by decide, hc1 := Block66048.hc1831361, hpExp := Block66048.hpExp831361, ht := by decide },
  { original := ⟨66094, by norm_num⟩, p := 831367, hp := Block66048.hp831367, r := 181498, t := 49075, hrt := by decide, hc1 := Block66048.hc1831367, hpExp := Block66048.hpExp831367, ht := by decide },
  { original := ⟨66095, by norm_num⟩, p := 831367, hp := Block66048.hp831367, r := 433011, t := 348117, hrt := by decide, hc1 := Block66048.hc1831367, hpExp := Block66048.hpExp831367, ht := by decide },
  { original := ⟨66096, by norm_num⟩, p := 831367, hp := Block66048.hp831367, r := 555066, t := 434175, hrt := by decide, hc1 := Block66048.hc1831367, hpExp := Block66048.hpExp831367, ht := by decide },
  { original := ⟨66097, by norm_num⟩, p := 831373, hp := Block66048.hp831373, r := 722268, t := 570864, hrt := by decide, hc1 := Block66048.hc1831373, hpExp := Block66048.hpExp831373, ht := by decide },
  { original := ⟨66098, by norm_num⟩, p := 831407, hp := Block66048.hp831407, r := 68790, t := 546816, hrt := by decide, hc1 := Block66048.hc1831407, hpExp := Block66048.hpExp831407, ht := by decide },
  { original := ⟨66099, by norm_num⟩, p := 831437, hp := Block66048.hp831437, r := 422193, t := 402595, hrt := by decide, hc1 := Block66048.hc1831437, hpExp := Block66048.hpExp831437, ht := by decide },
  { original := ⟨66100, by norm_num⟩, p := 831443, hp := Block66048.hp831443, r := 638193, t := 539453, hrt := by decide, hc1 := Block66048.hc1831443, hpExp := Block66048.hpExp831443, ht := by decide },
  { original := ⟨66101, by norm_num⟩, p := 831461, hp := Block66048.hp831461, r := 139687, t := 114378, hrt := by decide, hc1 := Block66048.hc1831461, hpExp := Block66048.hpExp831461, ht := by decide },
  { original := ⟨66102, by norm_num⟩, p := 831503, hp := Block66048.hp831503, r := 310488, t := 593587, hrt := by decide, hc1 := Block66048.hc1831503, hpExp := Block66048.hpExp831503, ht := by decide },
  { original := ⟨66103, by norm_num⟩, p := 831503, hp := Block66048.hp831503, r := 421842, t := 784327, hrt := by decide, hc1 := Block66048.hc1831503, hpExp := Block66048.hpExp831503, ht := by decide },
  { original := ⟨66104, by norm_num⟩, p := 831503, hp := Block66048.hp831503, r := 710139, t := 285092, hrt := by decide, hc1 := Block66048.hc1831503, hpExp := Block66048.hpExp831503, ht := by decide },
  { original := ⟨66105, by norm_num⟩, p := 831529, hp := Block66048.hp831529, r := 366937, t := 755873, hrt := by decide, hc1 := Block66048.hc1831529, hpExp := Block66048.hpExp831529, ht := by decide },
  { original := ⟨66106, by norm_num⟩, p := 831529, hp := Block66048.hp831529, r := 561848, t := 330491, hrt := by decide, hc1 := Block66048.hc1831529, hpExp := Block66048.hpExp831529, ht := by decide },
  { original := ⟨66107, by norm_num⟩, p := 831529, hp := Block66048.hp831529, r := 585135, t := 576694, hrt := by decide, hc1 := Block66048.hc1831529, hpExp := Block66048.hpExp831529, ht := by decide },
  { original := ⟨66108, by norm_num⟩, p := 831539, hp := Block66048.hp831539, r := 289258, t := 675754, hrt := by decide, hc1 := Block66048.hc1831539, hpExp := Block66048.hpExp831539, ht := by decide },
  { original := ⟨66109, by norm_num⟩, p := 831547, hp := Block66048.hp831547, r := 64962, t := 7373, hrt := by decide, hc1 := Block66048.hc1831547, hpExp := Block66048.hpExp831547, ht := by decide },
  { original := ⟨66110, by norm_num⟩, p := 831547, hp := Block66048.hp831547, r := 283293, t := 611976, hrt := by decide, hc1 := Block66048.hc1831547, hpExp := Block66048.hpExp831547, ht := by decide },
  { original := ⟨66111, by norm_num⟩, p := 831547, hp := Block66048.hp831547, r := 791826, t := 212198, hrt := by decide, hc1 := Block66048.hc1831547, hpExp := Block66048.hpExp831547, ht := by decide },
  { original := ⟨66112, by norm_num⟩, p := 831553, hp := Block66048.hp831553, r := 142556, t := 289817, hrt := by decide, hc1 := Block66048.hc1831553, hpExp := Block66048.hpExp831553, ht := by decide },
  { original := ⟨66113, by norm_num⟩, p := 831559, hp := Block66048.hp831559, r := 631551, t := 799947, hrt := by decide, hc1 := Block66048.hc1831559, hpExp := Block66048.hpExp831559, ht := by decide },
  { original := ⟨66114, by norm_num⟩, p := 831599, hp := Block66048.hp831599, r := 369984, t := 256099, hrt := by decide, hc1 := Block66048.hc1831599, hpExp := Block66048.hpExp831599, ht := by decide },
  { original := ⟨66115, by norm_num⟩, p := 831643, hp := Block66048.hp831643, r := 410534, t := 656605, hrt := by decide, hc1 := Block66048.hc1831643, hpExp := Block66048.hpExp831643, ht := by decide },
  { original := ⟨66116, by norm_num⟩, p := 831647, hp := Block66048.hp831647, r := 803279, t := 161270, hrt := by decide, hc1 := Block66048.hc1831647, hpExp := Block66048.hpExp831647, ht := by decide },
  { original := ⟨66117, by norm_num⟩, p := 831659, hp := Block66048.hp831659, r := 673062, t := 451465, hrt := by decide, hc1 := Block66048.hc1831659, hpExp := Block66048.hpExp831659, ht := by decide },
  { original := ⟨66118, by norm_num⟩, p := 831679, hp := Block66048.hp831679, r := 607930, t := 647509, hrt := by decide, hc1 := Block66048.hc1831679, hpExp := Block66048.hpExp831679, ht := by decide },
  { original := ⟨66119, by norm_num⟩, p := 831683, hp := Block66048.hp831683, r := 425895, t := 297, hrt := by decide, hc1 := Block66048.hc1831683, hpExp := Block66048.hpExp831683, ht := by decide },
  { original := ⟨66120, by norm_num⟩, p := 831697, hp := Block66048.hp831697, r := 1008, t := 71285, hrt := by decide, hc1 := Block66048.hc1831697, hpExp := Block66048.hpExp831697, ht := by decide },
  { original := ⟨66121, by norm_num⟩, p := 831697, hp := Block66048.hp831697, r := 32072, t := 49167, hrt := by decide, hc1 := Block66048.hc1831697, hpExp := Block66048.hpExp831697, ht := by decide },
  { original := ⟨66122, by norm_num⟩, p := 831697, hp := Block66048.hp831697, r := 81305, t := 711245, hrt := by decide, hc1 := Block66048.hc1831697, hpExp := Block66048.hpExp831697, ht := by decide },
  { original := ⟨66123, by norm_num⟩, p := 831707, hp := Block66048.hp831707, r := 483233, t := 646400, hrt := by decide, hc1 := Block66048.hc1831707, hpExp := Block66048.hpExp831707, ht := by decide },
  { original := ⟨66124, by norm_num⟩, p := 831709, hp := Block66048.hp831709, r := 249837, t := 505313, hrt := by decide, hc1 := Block66048.hc1831709, hpExp := Block66048.hpExp831709, ht := by decide },
  { original := ⟨66125, by norm_num⟩, p := 831709, hp := Block66048.hp831709, r := 303099, t := 523638, hrt := by decide, hc1 := Block66048.hc1831709, hpExp := Block66048.hpExp831709, ht := by decide },
  { original := ⟨66126, by norm_num⟩, p := 831709, hp := Block66048.hp831709, r := 787619, t := 634467, hrt := by decide, hc1 := Block66048.hc1831709, hpExp := Block66048.hpExp831709, ht := by decide },
  { original := ⟨66127, by norm_num⟩, p := 831713, hp := Block66048.hp831713, r := 209804, t := 394740, hrt := by decide, hc1 := Block66048.hc1831713, hpExp := Block66048.hpExp831713, ht := by decide },
  { original := ⟨66128, by norm_num⟩, p := 831713, hp := Block66048.hp831713, r := 348328, t := 135652, hrt := by decide, hc1 := Block66048.hc1831713, hpExp := Block66048.hpExp831713, ht := by decide },
  { original := ⟨66129, by norm_num⟩, p := 831713, hp := Block66048.hp831713, r := 470633, t := 301321, hrt := by decide, hc1 := Block66048.hc1831713, hpExp := Block66048.hpExp831713, ht := by decide },
  { original := ⟨66130, by norm_num⟩, p := 831751, hp := Block66048.hp831751, r := 751546, t := 375729, hrt := by decide, hc1 := Block66048.hc1831751, hpExp := Block66048.hpExp831751, ht := by decide },
  { original := ⟨66131, by norm_num⟩, p := 831781, hp := Block66048.hp831781, r := 434901, t := 173428, hrt := by decide, hc1 := Block66048.hc1831781, hpExp := Block66048.hpExp831781, ht := by decide },
  { original := ⟨66132, by norm_num⟩, p := 831799, hp := Block66048.hp831799, r := 136384, t := 478999, hrt := by decide, hc1 := Block66048.hc1831799, hpExp := Block66048.hpExp831799, ht := by decide },
  { original := ⟨66133, by norm_num⟩, p := 831821, hp := Block66048.hp831821, r := 466279, t := 763699, hrt := by decide, hc1 := Block66048.hc1831821, hpExp := Block66048.hpExp831821, ht := by decide },
  { original := ⟨66134, by norm_num⟩, p := 831829, hp := Block66048.hp831829, r := 441223, t := 546340, hrt := by decide, hc1 := Block66048.hc1831829, hpExp := Block66048.hpExp831829, ht := by decide },
  { original := ⟨66135, by norm_num⟩, p := 831851, hp := Block66048.hp831851, r := 217220, t := 357791, hrt := by decide, hc1 := Block66048.hc1831851, hpExp := Block66048.hpExp831851, ht := by decide },
  { original := ⟨66136, by norm_num⟩, p := 831851, hp := Block66048.hp831851, r := 406432, t := 137334, hrt := by decide, hc1 := Block66048.hc1831851, hpExp := Block66048.hpExp831851, ht := by decide },
  { original := ⟨66137, by norm_num⟩, p := 831851, hp := Block66048.hp831851, r := 475274, t := 336726, hrt := by decide, hc1 := Block66048.hc1831851, hpExp := Block66048.hpExp831851, ht := by decide },
  { original := ⟨66138, by norm_num⟩, p := 831863, hp := Block66048.hp831863, r := 659498, t := 349562, hrt := by decide, hc1 := Block66048.hc1831863, hpExp := Block66048.hpExp831863, ht := by decide },
  { original := ⟨66139, by norm_num⟩, p := 831889, hp := Block66048.hp831889, r := 247292, t := 20063, hrt := by decide, hc1 := Block66048.hc1831889, hpExp := Block66048.hpExp831889, ht := by decide },
  { original := ⟨66140, by norm_num⟩, p := 831893, hp := Block66048.hp831893, r := 576381, t := 96006, hrt := by decide, hc1 := Block66048.hc1831893, hpExp := Block66048.hpExp831893, ht := by decide },
  { original := ⟨66141, by norm_num⟩, p := 831913, hp := Block66048.hp831913, r := 106822, t := 412071, hrt := by decide, hc1 := Block66048.hc1831913, hpExp := Block66048.hpExp831913, ht := by decide },
  { original := ⟨66142, by norm_num⟩, p := 831913, hp := Block66048.hp831913, r := 445611, t := 170947, hrt := by decide, hc1 := Block66048.hc1831913, hpExp := Block66048.hpExp831913, ht := by decide },
  { original := ⟨66143, by norm_num⟩, p := 831913, hp := Block66048.hp831913, r := 796989, t := 248895, hrt := by decide, hc1 := Block66048.hc1831913, hpExp := Block66048.hpExp831913, ht := by decide },
  { original := ⟨66144, by norm_num⟩, p := 831917, hp := Block66048.hp831917, r := 89158, t := 287220, hrt := by decide, hc1 := Block66048.hc1831917, hpExp := Block66048.hpExp831917, ht := by decide },
  { original := ⟨66145, by norm_num⟩, p := 831917, hp := Block66048.hp831917, r := 627735, t := 796431, hrt := by decide, hc1 := Block66048.hc1831917, hpExp := Block66048.hpExp831917, ht := by decide },
  { original := ⟨66146, by norm_num⟩, p := 831917, hp := Block66048.hp831917, r := 806163, t := 580183, hrt := by decide, hc1 := Block66048.hc1831917, hpExp := Block66048.hpExp831917, ht := by decide },
  { original := ⟨66147, by norm_num⟩, p := 831983, hp := Block66048.hp831983, r := 178095, t := 544974, hrt := by decide, hc1 := Block66048.hc1831983, hpExp := Block66048.hpExp831983, ht := by decide },
  { original := ⟨66148, by norm_num⟩, p := 832003, hp := Block66048.hp832003, r := 296213, t := 160724, hrt := by decide, hc1 := Block66048.hc1832003, hpExp := Block66048.hpExp832003, ht := by decide },
  { original := ⟨66149, by norm_num⟩, p := 832063, hp := Block66048.hp832063, r := 503830, t := 801217, hrt := by decide, hc1 := Block66048.hc1832063, hpExp := Block66048.hpExp832063, ht := by decide },
  { original := ⟨66150, by norm_num⟩, p := 832063, hp := Block66048.hp832063, r := 545182, t := 659498, hrt := by decide, hc1 := Block66048.hc1832063, hpExp := Block66048.hpExp832063, ht := by decide },
  { original := ⟨66151, by norm_num⟩, p := 832063, hp := Block66048.hp832063, r := 704296, t := 203411, hrt := by decide, hc1 := Block66048.hc1832063, hpExp := Block66048.hpExp832063, ht := by decide },
  { original := ⟨66152, by norm_num⟩, p := 832079, hp := Block66048.hp832079, r := 479706, t := 623144, hrt := by decide, hc1 := Block66048.hc1832079, hpExp := Block66048.hpExp832079, ht := by decide },
  { original := ⟨66153, by norm_num⟩, p := 832109, hp := Block66048.hp832109, r := 734784, t := 420892, hrt := by decide, hc1 := Block66048.hc1832109, hpExp := Block66048.hpExp832109, ht := by decide },
  { original := ⟨66154, by norm_num⟩, p := 832121, hp := Block66048.hp832121, r := 271086, t := 147566, hrt := by decide, hc1 := Block66048.hc1832121, hpExp := Block66048.hpExp832121, ht := by decide },
  { original := ⟨66155, by norm_num⟩, p := 832123, hp := Block66048.hp832123, r := 693413, t := 371504, hrt := by decide, hc1 := Block66048.hc1832123, hpExp := Block66048.hpExp832123, ht := by decide },
  { original := ⟨66156, by norm_num⟩, p := 832129, hp := Block66048.hp832129, r := 401468, t := 218081, hrt := by decide, hc1 := Block66048.hc1832129, hpExp := Block66048.hpExp832129, ht := by decide },
  { original := ⟨66157, by norm_num⟩, p := 832141, hp := Block66048.hp832141, r := 38812, t := 132441, hrt := by decide, hc1 := Block66048.hc1832141, hpExp := Block66048.hpExp832141, ht := by decide },
  { original := ⟨66158, by norm_num⟩, p := 832151, hp := Block66048.hp832151, r := 215044, t := 793074, hrt := by decide, hc1 := Block66048.hc1832151, hpExp := Block66048.hpExp832151, ht := by decide },
  { original := ⟨66159, by norm_num⟩, p := 832159, hp := Block66048.hp832159, r := 8649, t := 55751, hrt := by decide, hc1 := Block66048.hc1832159, hpExp := Block66048.hpExp832159, ht := by decide },
  { original := ⟨66160, by norm_num⟩, p := 832159, hp := Block66048.hp832159, r := 518951, t := 642149, hrt := by decide, hc1 := Block66048.hc1832159, hpExp := Block66048.hpExp832159, ht := by decide },
  { original := ⟨66161, by norm_num⟩, p := 832159, hp := Block66048.hp832159, r := 703608, t := 134259, hrt := by decide, hc1 := Block66048.hc1832159, hpExp := Block66048.hpExp832159, ht := by decide },
  { original := ⟨66162, by norm_num⟩, p := 832211, hp := Block66048.hp832211, r := 75635, t := 763098, hrt := by decide, hc1 := Block66048.hc1832211, hpExp := Block66048.hpExp832211, ht := by decide },
  { original := ⟨66163, by norm_num⟩, p := 832211, hp := Block66048.hp832211, r := 461017, t := 336626, hrt := by decide, hc1 := Block66048.hc1832211, hpExp := Block66048.hpExp832211, ht := by decide },
  { original := ⟨66164, by norm_num⟩, p := 832211, hp := Block66048.hp832211, r := 784135, t := 564698, hrt := by decide, hc1 := Block66048.hc1832211, hpExp := Block66048.hpExp832211, ht := by decide },
  { original := ⟨66165, by norm_num⟩, p := 832217, hp := Block66048.hp832217, r := 133465, t := 426419, hrt := by decide, hc1 := Block66048.hc1832217, hpExp := Block66048.hpExp832217, ht := by decide },
  { original := ⟨66166, by norm_num⟩, p := 832253, hp := Block66048.hp832253, r := 23378, t := 423827, hrt := by decide, hc1 := Block66048.hc1832253, hpExp := Block66048.hpExp832253, ht := by decide },
  { original := ⟨66167, by norm_num⟩, p := 832309, hp := Block66048.hp832309, r := 191358, t := 525311, hrt := by decide, hc1 := Block66048.hc1832309, hpExp := Block66048.hpExp832309, ht := by decide },
  { original := ⟨66168, by norm_num⟩, p := 832327, hp := Block66048.hp832327, r := 27068, t := 692157, hrt := by decide, hc1 := Block66048.hc1832327, hpExp := Block66048.hpExp832327, ht := by decide },
  { original := ⟨66169, by norm_num⟩, p := 832327, hp := Block66048.hp832327, r := 225950, t := 567526, hrt := by decide, hc1 := Block66048.hc1832327, hpExp := Block66048.hpExp832327, ht := by decide },
  { original := ⟨66170, by norm_num⟩, p := 832327, hp := Block66048.hp832327, r := 285414, t := 404971, hrt := by decide, hc1 := Block66048.hc1832327, hpExp := Block66048.hpExp832327, ht := by decide },
  { original := ⟨66171, by norm_num⟩, p := 832331, hp := Block66048.hp832331, r := 513262, t := 124778, hrt := by decide, hc1 := Block66048.hc1832331, hpExp := Block66048.hpExp832331, ht := by decide },
  { original := ⟨66172, by norm_num⟩, p := 832339, hp := Block66048.hp832339, r := 655652, t := 169689, hrt := by decide, hc1 := Block66048.hc1832339, hpExp := Block66048.hpExp832339, ht := by decide },
  { original := ⟨66173, by norm_num⟩, p := 832361, hp := Block66048.hp832361, r := 309621, t := 781577, hrt := by decide, hc1 := Block66048.hc1832361, hpExp := Block66048.hpExp832361, ht := by decide },
  { original := ⟨66174, by norm_num⟩, p := 832367, hp := Block66048.hp832367, r := 312398, t := 668962, hrt := by decide, hc1 := Block66048.hc1832367, hpExp := Block66048.hpExp832367, ht := by decide },
  { original := ⟨66175, by norm_num⟩, p := 832367, hp := Block66048.hp832367, r := 591570, t := 56488, hrt := by decide, hc1 := Block66048.hc1832367, hpExp := Block66048.hpExp832367, ht := by decide },
  { original := ⟨66176, by norm_num⟩, p := 832367, hp := Block66048.hp832367, r := 765936, t := 106917, hrt := by decide, hc1 := Block66048.hc1832367, hpExp := Block66048.hpExp832367, ht := by decide },
  { original := ⟨66177, by norm_num⟩, p := 832369, hp := Block66048.hp832369, r := 587324, t := 558216, hrt := by decide, hc1 := Block66048.hc1832369, hpExp := Block66048.hpExp832369, ht := by decide },
  { original := ⟨66178, by norm_num⟩, p := 832373, hp := Block66048.hp832373, r := 59240, t := 123214, hrt := by decide, hc1 := Block66048.hc1832373, hpExp := Block66048.hpExp832373, ht := by decide },
  { original := ⟨66179, by norm_num⟩, p := 832373, hp := Block66048.hp832373, r := 220713, t := 52347, hrt := by decide, hc1 := Block66048.hc1832373, hpExp := Block66048.hpExp832373, ht := by decide },
  { original := ⟨66180, by norm_num⟩, p := 832373, hp := Block66048.hp832373, r := 251441, t := 656812, hrt := by decide, hc1 := Block66048.hc1832373, hpExp := Block66048.hpExp832373, ht := by decide },
  { original := ⟨66181, by norm_num⟩, p := 832379, hp := Block66048.hp832379, r := 455409, t := 169859, hrt := by decide, hc1 := Block66048.hc1832379, hpExp := Block66048.hpExp832379, ht := by decide },
  { original := ⟨66182, by norm_num⟩, p := 832399, hp := Block66048.hp832399, r := 163014, t := 613835, hrt := by decide, hc1 := Block66048.hc1832399, hpExp := Block66048.hpExp832399, ht := by decide },
  { original := ⟨66183, by norm_num⟩, p := 832399, hp := Block66048.hp832399, r := 379182, t := 415191, hrt := by decide, hc1 := Block66048.hc1832399, hpExp := Block66048.hpExp832399, ht := by decide },
  { original := ⟨66184, by norm_num⟩, p := 832399, hp := Block66048.hp832399, r := 675916, t := 635772, hrt := by decide, hc1 := Block66048.hc1832399, hpExp := Block66048.hpExp832399, ht := by decide },
  { original := ⟨66185, by norm_num⟩, p := 832421, hp := Block66048.hp832421, r := 384029, t := 420992, hrt := by decide, hc1 := Block66048.hc1832421, hpExp := Block66048.hpExp832421, ht := by decide },
  { original := ⟨66186, by norm_num⟩, p := 832451, hp := Block66048.hp832451, r := 593601, t := 520908, hrt := by decide, hc1 := Block66048.hc1832451, hpExp := Block66048.hpExp832451, ht := by decide },
  { original := ⟨66187, by norm_num⟩, p := 832477, hp := Block66048.hp832477, r := 35173, t := 417478, hrt := by decide, hc1 := Block66048.hc1832477, hpExp := Block66048.hpExp832477, ht := by decide },
  { original := ⟨66188, by norm_num⟩, p := 832477, hp := Block66048.hp832477, r := 66199, t := 497637, hrt := by decide, hc1 := Block66048.hc1832477, hpExp := Block66048.hpExp832477, ht := by decide },
  { original := ⟨66189, by norm_num⟩, p := 832477, hp := Block66048.hp832477, r := 680755, t := 749839, hrt := by decide, hc1 := Block66048.hc1832477, hpExp := Block66048.hpExp832477, ht := by decide },
  { original := ⟨66190, by norm_num⟩, p := 832483, hp := Block66048.hp832483, r := 432726, t := 345322, hrt := by decide, hc1 := Block66048.hc1832483, hpExp := Block66048.hpExp832483, ht := by decide },
  { original := ⟨66191, by norm_num⟩, p := 832487, hp := Block66048.hp832487, r := 34739, t := 290985, hrt := by decide, hc1 := Block66048.hc1832487, hpExp := Block66048.hpExp832487, ht := by decide },
  { original := ⟨66192, by norm_num⟩, p := 832487, hp := Block66048.hp832487, r := 105787, t := 388514, hrt := by decide, hc1 := Block66048.hc1832487, hpExp := Block66048.hpExp832487, ht := by decide },
  { original := ⟨66193, by norm_num⟩, p := 832487, hp := Block66048.hp832487, r := 508678, t := 152988, hrt := by decide, hc1 := Block66048.hc1832487, hpExp := Block66048.hpExp832487, ht := by decide },
  { original := ⟨66194, by norm_num⟩, p := 832493, hp := Block66048.hp832493, r := 77541, t := 722487, hrt := by decide, hc1 := Block66048.hc1832493, hpExp := Block66048.hpExp832493, ht := by decide },
  { original := ⟨66195, by norm_num⟩, p := 832493, hp := Block66048.hp832493, r := 452409, t := 337888, hrt := by decide, hc1 := Block66048.hc1832493, hpExp := Block66048.hpExp832493, ht := by decide },
  { original := ⟨66196, by norm_num⟩, p := 832493, hp := Block66048.hp832493, r := 784478, t := 604611, hrt := by decide, hc1 := Block66048.hc1832493, hpExp := Block66048.hpExp832493, ht := by decide },
  { original := ⟨66197, by norm_num⟩, p := 832499, hp := Block66048.hp832499, r := 83219, t := 379234, hrt := by decide, hc1 := Block66048.hc1832499, hpExp := Block66048.hpExp832499, ht := by decide },
  { original := ⟨66198, by norm_num⟩, p := 832519, hp := Block66048.hp832519, r := 635830, t := 441126, hrt := by decide, hc1 := Block66048.hc1832519, hpExp := Block66048.hpExp832519, ht := by decide },
  { original := ⟨66199, by norm_num⟩, p := 832519, hp := Block66048.hp832519, r := 747087, t := 292074, hrt := by decide, hc1 := Block66048.hc1832519, hpExp := Block66048.hpExp832519, ht := by decide },
  { original := ⟨66200, by norm_num⟩, p := 832519, hp := Block66048.hp832519, r := 747727, t := 99319, hrt := by decide, hc1 := Block66048.hc1832519, hpExp := Block66048.hpExp832519, ht := by decide },
  { original := ⟨66201, by norm_num⟩, p := 832583, hp := Block66048.hp832583, r := 70516, t := 140779, hrt := by decide, hc1 := Block66048.hc1832583, hpExp := Block66048.hpExp832583, ht := by decide },
  { original := ⟨66202, by norm_num⟩, p := 832583, hp := Block66048.hp832583, r := 75673, t := 743098, hrt := by decide, hc1 := Block66048.hc1832583, hpExp := Block66048.hpExp832583, ht := by decide },
  { original := ⟨66203, by norm_num⟩, p := 832583, hp := Block66048.hp832583, r := 92770, t := 781289, hrt := by decide, hc1 := Block66048.hc1832583, hpExp := Block66048.hpExp832583, ht := by decide },
  { original := ⟨66204, by norm_num⟩, p := 832597, hp := Block66048.hp832597, r := 554921, t := 302404, hrt := by decide, hc1 := Block66048.hc1832597, hpExp := Block66048.hpExp832597, ht := by decide },
  { original := ⟨66205, by norm_num⟩, p := 832627, hp := Block66048.hp832627, r := 559568, t := 730407, hrt := by decide, hc1 := Block66048.hc1832627, hpExp := Block66048.hpExp832627, ht := by decide },
  { original := ⟨66206, by norm_num⟩, p := 832627, hp := Block66048.hp832627, r := 576135, t := 366667, hrt := by decide, hc1 := Block66048.hc1832627, hpExp := Block66048.hpExp832627, ht := by decide },
  { original := ⟨66207, by norm_num⟩, p := 832627, hp := Block66048.hp832627, r := 636025, t := 568180, hrt := by decide, hc1 := Block66048.hc1832627, hpExp := Block66048.hpExp832627, ht := by decide },
  { original := ⟨66208, by norm_num⟩, p := 832633, hp := Block66048.hp832633, r := 108455, t := 326369, hrt := by decide, hc1 := Block66048.hc1832633, hpExp := Block66048.hpExp832633, ht := by decide },
  { original := ⟨66209, by norm_num⟩, p := 832639, hp := Block66048.hp832639, r := 359530, t := 236573, hrt := by decide, hc1 := Block66048.hc1832639, hpExp := Block66048.hpExp832639, ht := by decide },
  { original := ⟨66210, by norm_num⟩, p := 832639, hp := Block66048.hp832639, r := 386040, t := 46780, hrt := by decide, hc1 := Block66048.hc1832639, hpExp := Block66048.hpExp832639, ht := by decide },
  { original := ⟨66211, by norm_num⟩, p := 832639, hp := Block66048.hp832639, r := 685485, t := 549286, hrt := by decide, hc1 := Block66048.hc1832639, hpExp := Block66048.hpExp832639, ht := by decide },
  { original := ⟨66212, by norm_num⟩, p := 832679, hp := Block66048.hp832679, r := 269707, t := 639042, hrt := by decide, hc1 := Block66048.hc1832679, hpExp := Block66048.hpExp832679, ht := by decide },
  { original := ⟨66213, by norm_num⟩, p := 832679, hp := Block66048.hp832679, r := 389648, t := 183690, hrt := by decide, hc1 := Block66048.hc1832679, hpExp := Block66048.hpExp832679, ht := by decide },
  { original := ⟨66214, by norm_num⟩, p := 832679, hp := Block66048.hp832679, r := 711500, t := 9947, hrt := by decide, hc1 := Block66048.hc1832679, hpExp := Block66048.hpExp832679, ht := by decide },
  { original := ⟨66215, by norm_num⟩, p := 832687, hp := Block66048.hp832687, r := 740300, t := 231023, hrt := by decide, hc1 := Block66048.hc1832687, hpExp := Block66048.hpExp832687, ht := by decide },
  { original := ⟨66216, by norm_num⟩, p := 832703, hp := Block66048.hp832703, r := 270267, t := 203438, hrt := by decide, hc1 := Block66048.hc1832703, hpExp := Block66048.hpExp832703, ht := by decide },
  { original := ⟨66217, by norm_num⟩, p := 832703, hp := Block66048.hp832703, r := 282551, t := 811213, hrt := by decide, hc1 := Block66048.hc1832703, hpExp := Block66048.hpExp832703, ht := by decide },
  { original := ⟨66218, by norm_num⟩, p := 832703, hp := Block66048.hp832703, r := 761953, t := 650755, hrt := by decide, hc1 := Block66048.hc1832703, hpExp := Block66048.hpExp832703, ht := by decide },
  { original := ⟨66219, by norm_num⟩, p := 832721, hp := Block66048.hp832721, r := 409565, t := 614007, hrt := by decide, hc1 := Block66048.hc1832721, hpExp := Block66048.hpExp832721, ht := by decide },
  { original := ⟨66220, by norm_num⟩, p := 832757, hp := Block66048.hp832757, r := 130755, t := 818865, hrt := by decide, hc1 := Block66048.hc1832757, hpExp := Block66048.hpExp832757, ht := by decide },
  { original := ⟨66221, by norm_num⟩, p := 832757, hp := Block66048.hp832757, r := 182040, t := 110416, hrt := by decide, hc1 := Block66048.hc1832757, hpExp := Block66048.hpExp832757, ht := by decide },
  { original := ⟨66222, by norm_num⟩, p := 832757, hp := Block66048.hp832757, r := 748303, t := 736233, hrt := by decide, hc1 := Block66048.hc1832757, hpExp := Block66048.hpExp832757, ht := by decide },
  { original := ⟨66223, by norm_num⟩, p := 832763, hp := Block66048.hp832763, r := 165449, t := 552790, hrt := by decide, hc1 := Block66048.hc1832763, hpExp := Block66048.hpExp832763, ht := by decide },
  { original := ⟨66224, by norm_num⟩, p := 832763, hp := Block66048.hp832763, r := 392537, t := 780495, hrt := by decide, hc1 := Block66048.hc1832763, hpExp := Block66048.hpExp832763, ht := by decide },
  { original := ⟨66225, by norm_num⟩, p := 832763, hp := Block66048.hp832763, r := 539460, t := 332241, hrt := by decide, hc1 := Block66048.hc1832763, hpExp := Block66048.hpExp832763, ht := by decide },
  { original := ⟨66226, by norm_num⟩, p := 832771, hp := Block66048.hp832771, r := 437744, t := 162186, hrt := by decide, hc1 := Block66048.hc1832771, hpExp := Block66048.hpExp832771, ht := by decide },
  { original := ⟨66227, by norm_num⟩, p := 832787, hp := Block66048.hp832787, r := 521461, t := 352516, hrt := by decide, hc1 := Block66048.hc1832787, hpExp := Block66048.hpExp832787, ht := by decide },
  { original := ⟨66228, by norm_num⟩, p := 832801, hp := Block66048.hp832801, r := 317343, t := 210887, hrt := by decide, hc1 := Block66048.hc1832801, hpExp := Block66048.hpExp832801, ht := by decide },
  { original := ⟨66229, by norm_num⟩, p := 832841, hp := Block66048.hp832841, r := 393723, t := 560190, hrt := by decide, hc1 := Block66048.hc1832841, hpExp := Block66048.hpExp832841, ht := by decide },
  { original := ⟨66230, by norm_num⟩, p := 832879, hp := Block66048.hp832879, r := 143973, t := 442361, hrt := by decide, hc1 := Block66048.hc1832879, hpExp := Block66048.hpExp832879, ht := by decide },
  { original := ⟨66231, by norm_num⟩, p := 832879, hp := Block66048.hp832879, r := 467558, t := 66449, hrt := by decide, hc1 := Block66048.hc1832879, hpExp := Block66048.hpExp832879, ht := by decide },
  { original := ⟨66232, by norm_num⟩, p := 832879, hp := Block66048.hp832879, r := 510282, t := 324069, hrt := by decide, hc1 := Block66048.hc1832879, hpExp := Block66048.hpExp832879, ht := by decide },
  { original := ⟨66233, by norm_num⟩, p := 832883, hp := Block66048.hp832883, r := 419540, t := 764913, hrt := by decide, hc1 := Block66048.hc1832883, hpExp := Block66048.hpExp832883, ht := by decide },
  { original := ⟨66234, by norm_num⟩, p := 832889, hp := Block66048.hp832889, r := 254106, t := 199098, hrt := by decide, hc1 := Block66048.hc1832889, hpExp := Block66048.hpExp832889, ht := by decide },
  { original := ⟨66235, by norm_num⟩, p := 832927, hp := Block66048.hp832927, r := 379430, t := 536007, hrt := by decide, hc1 := Block66048.hc1832927, hpExp := Block66048.hpExp832927, ht := by decide },
  { original := ⟨66236, by norm_num⟩, p := 832933, hp := Block66048.hp832933, r := 447468, t := 234812, hrt := by decide, hc1 := Block66048.hc1832933, hpExp := Block66048.hpExp832933, ht := by decide },
  { original := ⟨66237, by norm_num⟩, p := 832943, hp := Block66048.hp832943, r := 117555, t := 155896, hrt := by decide, hc1 := Block66048.hc1832943, hpExp := Block66048.hpExp832943, ht := by decide },
  { original := ⟨66238, by norm_num⟩, p := 832969, hp := Block66048.hp832969, r := 374630, t := 364071, hrt := by decide, hc1 := Block66048.hc1832969, hpExp := Block66048.hpExp832969, ht := by decide },
  { original := ⟨66239, by norm_num⟩, p := 832987, hp := Block66048.hp832987, r := 54439, t := 436193, hrt := by decide, hc1 := Block66048.hc1832987, hpExp := Block66048.hpExp832987, ht := by decide },
  { original := ⟨66240, by norm_num⟩, p := 833023, hp := Block66048.hp833023, r := 348453, t := 564241, hrt := by decide, hc1 := Block66048.hc1833023, hpExp := Block66048.hpExp833023, ht := by decide },
  { original := ⟨66241, by norm_num⟩, p := 833033, hp := Block66048.hp833033, r := 27328, t := 272750, hrt := by decide, hc1 := Block66048.hc1833033, hpExp := Block66048.hpExp833033, ht := by decide },
  { original := ⟨66242, by norm_num⟩, p := 833101, hp := Block66048.hp833101, r := 183018, t := 334873, hrt := by decide, hc1 := Block66048.hc1833101, hpExp := Block66048.hpExp833101, ht := by decide },
  { original := ⟨66243, by norm_num⟩, p := 833171, hp := Block66048.hp833171, r := 716139, t := 436239, hrt := by decide, hc1 := Block66048.hc1833171, hpExp := Block66048.hpExp833171, ht := by decide },
  { original := ⟨66244, by norm_num⟩, p := 833191, hp := Block66048.hp833191, r := 17737, t := 641123, hrt := by decide, hc1 := Block66048.hc1833191, hpExp := Block66048.hpExp833191, ht := by decide },
  { original := ⟨66245, by norm_num⟩, p := 833197, hp := Block66048.hp833197, r := 269024, t := 262466, hrt := by decide, hc1 := Block66048.hc1833197, hpExp := Block66048.hpExp833197, ht := by decide },
  { original := ⟨66246, by norm_num⟩, p := 833201, hp := Block66048.hp833201, r := 73218, t := 217893, hrt := by decide, hc1 := Block66048.hc1833201, hpExp := Block66048.hpExp833201, ht := by decide },
  { original := ⟨66247, by norm_num⟩, p := 833219, hp := Block66048.hp833219, r := 141871, t := 111535, hrt := by decide, hc1 := Block66048.hc1833219, hpExp := Block66048.hpExp833219, ht := by decide },
  { original := ⟨66248, by norm_num⟩, p := 833293, hp := Block66048.hp833293, r := 665320, t := 632862, hrt := by decide, hc1 := Block66048.hc1833293, hpExp := Block66048.hpExp833293, ht := by decide },
  { original := ⟨66249, by norm_num⟩, p := 833299, hp := Block66048.hp833299, r := 388786, t := 475375, hrt := by decide, hc1 := Block66048.hc1833299, hpExp := Block66048.hpExp833299, ht := by decide },
  { original := ⟨66250, by norm_num⟩, p := 833309, hp := Block66048.hp833309, r := 177007, t := 476398, hrt := by decide, hc1 := Block66048.hc1833309, hpExp := Block66048.hpExp833309, ht := by decide },
  { original := ⟨66251, by norm_num⟩, p := 833353, hp := Block66048.hp833353, r := 297800, t := 28465, hrt := by decide, hc1 := Block66048.hc1833353, hpExp := Block66048.hpExp833353, ht := by decide },
  { original := ⟨66252, by norm_num⟩, p := 833363, hp := Block66048.hp833363, r := 826097, t := 642940, hrt := by decide, hc1 := Block66048.hc1833363, hpExp := Block66048.hpExp833363, ht := by decide },
  { original := ⟨66253, by norm_num⟩, p := 833429, hp := Block66048.hp833429, r := 223121, t := 452662, hrt := by decide, hc1 := Block66048.hc1833429, hpExp := Block66048.hpExp833429, ht := by decide },
  { original := ⟨66254, by norm_num⟩, p := 833429, hp := Block66048.hp833429, r := 229468, t := 83270, hrt := by decide, hc1 := Block66048.hc1833429, hpExp := Block66048.hpExp833429, ht := by decide },
  { original := ⟨66255, by norm_num⟩, p := 833429, hp := Block66048.hp833429, r := 604825, t := 297497, hrt := by decide, hc1 := Block66048.hc1833429, hpExp := Block66048.hpExp833429, ht := by decide },
  { original := ⟨66256, by norm_num⟩, p := 833453, hp := Block66048.hp833453, r := 208889, t := 431635, hrt := by decide, hc1 := Block66048.hc1833453, hpExp := Block66048.hpExp833453, ht := by decide },
  { original := ⟨66257, by norm_num⟩, p := 833461, hp := Block66048.hp833461, r := 20186, t := 200631, hrt := by decide, hc1 := Block66048.hc1833461, hpExp := Block66048.hpExp833461, ht := by decide },
  { original := ⟨66258, by norm_num⟩, p := 833491, hp := Block66048.hp833491, r := 295853, t := 718967, hrt := by decide, hc1 := Block66048.hc1833491, hpExp := Block66048.hpExp833491, ht := by decide },
  { original := ⟨66259, by norm_num⟩, p := 833537, hp := Block66048.hp833537, r := 199060, t := 425017, hrt := by decide, hc1 := Block66048.hc1833537, hpExp := Block66048.hpExp833537, ht := by decide },
  { original := ⟨66260, by norm_num⟩, p := 833597, hp := Block66048.hp833597, r := 783336, t := 188632, hrt := by decide, hc1 := Block66048.hc1833597, hpExp := Block66048.hpExp833597, ht := by decide },
  { original := ⟨66261, by norm_num⟩, p := 833617, hp := Block66048.hp833617, r := 322120, t := 100144, hrt := by decide, hc1 := Block66048.hc1833617, hpExp := Block66048.hpExp833617, ht := by decide },
  { original := ⟨66262, by norm_num⟩, p := 833633, hp := Block66048.hp833633, r := 319283, t := 112814, hrt := by decide, hc1 := Block66048.hc1833633, hpExp := Block66048.hpExp833633, ht := by decide },
  { original := ⟨66263, by norm_num⟩, p := 833659, hp := Block66048.hp833659, r := 832573, t := 558503, hrt := by decide, hc1 := Block66048.hc1833659, hpExp := Block66048.hpExp833659, ht := by decide },
  { original := ⟨66264, by norm_num⟩, p := 833669, hp := Block66048.hp833669, r := 400416, t := 3189, hrt := by decide, hc1 := Block66048.hc1833669, hpExp := Block66048.hpExp833669, ht := by decide },
  { original := ⟨66265, by norm_num⟩, p := 833717, hp := Block66048.hp833717, r := 244176, t := 210623, hrt := by decide, hc1 := Block66048.hc1833717, hpExp := Block66048.hpExp833717, ht := by decide },
  { original := ⟨66266, by norm_num⟩, p := 833717, hp := Block66048.hp833717, r := 526225, t := 116607, hrt := by decide, hc1 := Block66048.hc1833717, hpExp := Block66048.hpExp833717, ht := by decide },
  { original := ⟨66267, by norm_num⟩, p := 833717, hp := Block66048.hp833717, r := 685406, t := 506487, hrt := by decide, hc1 := Block66048.hc1833717, hpExp := Block66048.hpExp833717, ht := by decide },
  { original := ⟨66268, by norm_num⟩, p := 833747, hp := Block66048.hp833747, r := 747415, t := 241889, hrt := by decide, hc1 := Block66048.hc1833747, hpExp := Block66048.hpExp833747, ht := by decide },
  { original := ⟨66269, by norm_num⟩, p := 833783, hp := Block66048.hp833783, r := 441178, t := 159639, hrt := by decide, hc1 := Block66048.hc1833783, hpExp := Block66048.hpExp833783, ht := by decide },
  { original := ⟨66270, by norm_num⟩, p := 833801, hp := Block66048.hp833801, r := 115315, t := 23901, hrt := by decide, hc1 := Block66048.hc1833801, hpExp := Block66048.hpExp833801, ht := by decide },
  { original := ⟨66271, by norm_num⟩, p := 833821, hp := Block66048.hp833821, r := 318320, t := 804373, hrt := by decide, hc1 := Block66048.hc1833821, hpExp := Block66048.hpExp833821, ht := by decide },
  { original := ⟨66272, by norm_num⟩, p := 833843, hp := Block66048.hp833843, r := 188776, t := 158710, hrt := by decide, hc1 := Block66048.hc1833843, hpExp := Block66048.hpExp833843, ht := by decide },
  { original := ⟨66273, by norm_num⟩, p := 833843, hp := Block66048.hp833843, r := 223538, t := 526988, hrt := by decide, hc1 := Block66048.hc1833843, hpExp := Block66048.hpExp833843, ht := by decide },
  { original := ⟨66274, by norm_num⟩, p := 833843, hp := Block66048.hp833843, r := 445441, t := 148145, hrt := by decide, hc1 := Block66048.hc1833843, hpExp := Block66048.hpExp833843, ht := by decide },
  { original := ⟨66275, by norm_num⟩, p := 833873, hp := Block66048.hp833873, r := 679872, t := 801777, hrt := by decide, hc1 := Block66048.hc1833873, hpExp := Block66048.hpExp833873, ht := by decide },
  { original := ⟨66276, by norm_num⟩, p := 833887, hp := Block66048.hp833887, r := 322914, t := 186952, hrt := by decide, hc1 := Block66048.hc1833887, hpExp := Block66048.hpExp833887, ht := by decide },
  { original := ⟨66277, by norm_num⟩, p := 833893, hp := Block66048.hp833893, r := 660520, t := 664227, hrt := by decide, hc1 := Block66048.hc1833893, hpExp := Block66048.hpExp833893, ht := by decide },
  { original := ⟨66278, by norm_num⟩, p := 833927, hp := Block66048.hp833927, r := 425765, t := 766196, hrt := by decide, hc1 := Block66048.hc1833927, hpExp := Block66048.hpExp833927, ht := by decide },
  { original := ⟨66279, by norm_num⟩, p := 833933, hp := Block66048.hp833933, r := 829329, t := 775264, hrt := by decide, hc1 := Block66048.hc1833933, hpExp := Block66048.hpExp833933, ht := by decide },
  { original := ⟨66280, by norm_num⟩, p := 833977, hp := Block66048.hp833977, r := 391916, t := 87115, hrt := by decide, hc1 := Block66048.hc1833977, hpExp := Block66048.hpExp833977, ht := by decide },
  { original := ⟨66281, by norm_num⟩, p := 833999, hp := Block66048.hp833999, r := 404181, t := 429139, hrt := by decide, hc1 := Block66048.hc1833999, hpExp := Block66048.hpExp833999, ht := by decide },
  { original := ⟨66282, by norm_num⟩, p := 834007, hp := Block66048.hp834007, r := 75484, t := 388989, hrt := by decide, hc1 := Block66048.hc1834007, hpExp := Block66048.hpExp834007, ht := by decide },
  { original := ⟨66283, by norm_num⟩, p := 834007, hp := Block66048.hp834007, r := 562577, t := 497700, hrt := by decide, hc1 := Block66048.hc1834007, hpExp := Block66048.hpExp834007, ht := by decide },
  { original := ⟨66284, by norm_num⟩, p := 834007, hp := Block66048.hp834007, r := 602863, t := 781325, hrt := by decide, hc1 := Block66048.hc1834007, hpExp := Block66048.hpExp834007, ht := by decide },
  { original := ⟨66285, by norm_num⟩, p := 834023, hp := Block66048.hp834023, r := 218534, t := 191528, hrt := by decide, hc1 := Block66048.hc1834023, hpExp := Block66048.hpExp834023, ht := by decide },
  { original := ⟨66286, by norm_num⟩, p := 834059, hp := Block66048.hp834059, r := 256353, t := 302528, hrt := by decide, hc1 := Block66048.hc1834059, hpExp := Block66048.hpExp834059, ht := by decide },
  { original := ⟨66287, by norm_num⟩, p := 834107, hp := Block66048.hp834107, r := 94496, t := 376256, hrt := by decide, hc1 := Block66048.hc1834107, hpExp := Block66048.hpExp834107, ht := by decide },
  { original := ⟨66288, by norm_num⟩, p := 834131, hp := Block66048.hp834131, r := 620160, t := 628456, hrt := by decide, hc1 := Block66048.hc1834131, hpExp := Block66048.hpExp834131, ht := by decide },
  { original := ⟨66289, by norm_num⟩, p := 834131, hp := Block66048.hp834131, r := 630211, t := 829895, hrt := by decide, hc1 := Block66048.hc1834131, hpExp := Block66048.hpExp834131, ht := by decide },
  { original := ⟨66290, by norm_num⟩, p := 834131, hp := Block66048.hp834131, r := 738285, t := 209911, hrt := by decide, hc1 := Block66048.hc1834131, hpExp := Block66048.hpExp834131, ht := by decide },
  { original := ⟨66291, by norm_num⟩, p := 834137, hp := Block66048.hp834137, r := 642028, t := 707125, hrt := by decide, hc1 := Block66048.hc1834137, hpExp := Block66048.hpExp834137, ht := by decide },
  { original := ⟨66292, by norm_num⟩, p := 834149, hp := Block66048.hp834149, r := 262967, t := 824981, hrt := by decide, hc1 := Block66048.hc1834149, hpExp := Block66048.hpExp834149, ht := by decide },
  { original := ⟨66293, by norm_num⟩, p := 834181, hp := Block66048.hp834181, r := 691108, t := 296578, hrt := by decide, hc1 := Block66048.hc1834181, hpExp := Block66048.hpExp834181, ht := by decide },
  { original := ⟨66294, by norm_num⟩, p := 834221, hp := Block66048.hp834221, r := 5582, t := 638755, hrt := by decide, hc1 := Block66048.hc1834221, hpExp := Block66048.hpExp834221, ht := by decide },
  { original := ⟨66295, by norm_num⟩, p := 834221, hp := Block66048.hp834221, r := 187477, t := 563727, hrt := by decide, hc1 := Block66048.hc1834221, hpExp := Block66048.hpExp834221, ht := by decide },
  { original := ⟨66296, by norm_num⟩, p := 834221, hp := Block66048.hp834221, r := 311477, t := 465960, hrt := by decide, hc1 := Block66048.hc1834221, hpExp := Block66048.hpExp834221, ht := by decide },
  { original := ⟨66297, by norm_num⟩, p := 834257, hp := Block66048.hp834257, r := 258698, t := 715243, hrt := by decide, hc1 := Block66048.hc1834257, hpExp := Block66048.hpExp834257, ht := by decide },
  { original := ⟨66298, by norm_num⟩, p := 834259, hp := Block66048.hp834259, r := 80330, t := 720827, hrt := by decide, hc1 := Block66048.hc1834259, hpExp := Block66048.hpExp834259, ht := by decide },
  { original := ⟨66299, by norm_num⟩, p := 834259, hp := Block66048.hp834259, r := 221145, t := 79091, hrt := by decide, hc1 := Block66048.hc1834259, hpExp := Block66048.hpExp834259, ht := by decide },
  { original := ⟨66300, by norm_num⟩, p := 834259, hp := Block66048.hp834259, r := 832515, t := 34341, hrt := by decide, hc1 := Block66048.hc1834259, hpExp := Block66048.hpExp834259, ht := by decide },
  { original := ⟨66301, by norm_num⟩, p := 834269, hp := Block66048.hp834269, r := 545557, t := 410210, hrt := by decide, hc1 := Block66048.hc1834269, hpExp := Block66048.hpExp834269, ht := by decide },
  { original := ⟨66302, by norm_num⟩, p := 834269, hp := Block66048.hp834269, r := 616002, t := 234031, hrt := by decide, hc1 := Block66048.hc1834269, hpExp := Block66048.hpExp834269, ht := by decide },
  { original := ⟨66303, by norm_num⟩, p := 834269, hp := Block66048.hp834269, r := 804751, t := 190028, hrt := by decide, hc1 := Block66048.hc1834269, hpExp := Block66048.hpExp834269, ht := by decide },
  { original := ⟨66304, by norm_num⟩, p := 834277, hp := Block66048.hp834277, r := 141768, t := 460325, hrt := by decide, hc1 := Block66048.hc1834277, hpExp := Block66048.hpExp834277, ht := by decide },
  { original := ⟨66305, by norm_num⟩, p := 834283, hp := Block66048.hp834283, r := 336576, t := 573046, hrt := by decide, hc1 := Block66048.hc1834283, hpExp := Block66048.hpExp834283, ht := by decide },
  { original := ⟨66306, by norm_num⟩, p := 834287, hp := Block66048.hp834287, r := 712788, t := 452593, hrt := by decide, hc1 := Block66048.hc1834287, hpExp := Block66048.hpExp834287, ht := by decide },
  { original := ⟨66307, by norm_num⟩, p := 834299, hp := Block66048.hp834299, r := 175135, t := 808986, hrt := by decide, hc1 := Block66048.hc1834299, hpExp := Block66048.hpExp834299, ht := by decide },
  { original := ⟨66308, by norm_num⟩, p := 834311, hp := Block66048.hp834311, r := 132832, t := 370146, hrt := by decide, hc1 := Block66048.hc1834311, hpExp := Block66048.hpExp834311, ht := by decide },
  { original := ⟨66309, by norm_num⟩, p := 834311, hp := Block66048.hp834311, r := 319154, t := 17121, hrt := by decide, hc1 := Block66048.hc1834311, hpExp := Block66048.hpExp834311, ht := by decide },
  { original := ⟨66310, by norm_num⟩, p := 834311, hp := Block66048.hp834311, r := 698192, t := 447044, hrt := by decide, hc1 := Block66048.hc1834311, hpExp := Block66048.hpExp834311, ht := by decide },
  { original := ⟨66311, by norm_num⟩, p := 834341, hp := Block66048.hp834341, r := 103256, t := 105512, hrt := by decide, hc1 := Block66048.hc1834341, hpExp := Block66048.hpExp834341, ht := by decide },
  { original := ⟨66312, by norm_num⟩, p := 834367, hp := Block66048.hp834367, r := 82225, t := 498666, hrt := by decide, hc1 := Block66048.hc1834367, hpExp := Block66048.hpExp834367, ht := by decide },
  { original := ⟨66313, by norm_num⟩, p := 834433, hp := Block66048.hp834433, r := 82651, t := 312921, hrt := by decide, hc1 := Block66048.hc1834433, hpExp := Block66048.hpExp834433, ht := by decide },
  { original := ⟨66314, by norm_num⟩, p := 834439, hp := Block66048.hp834439, r := 257987, t := 544102, hrt := by decide, hc1 := Block66048.hc1834439, hpExp := Block66048.hpExp834439, ht := by decide },
  { original := ⟨66315, by norm_num⟩, p := 834439, hp := Block66048.hp834439, r := 641036, t := 322043, hrt := by decide, hc1 := Block66048.hc1834439, hpExp := Block66048.hpExp834439, ht := by decide },
  { original := ⟨66316, by norm_num⟩, p := 834439, hp := Block66048.hp834439, r := 743928, t := 802733, hrt := by decide, hc1 := Block66048.hc1834439, hpExp := Block66048.hpExp834439, ht := by decide },
  { original := ⟨66317, by norm_num⟩, p := 834469, hp := Block66048.hp834469, r := 325129, t := 368296, hrt := by decide, hc1 := Block66048.hc1834469, hpExp := Block66048.hpExp834469, ht := by decide },
  { original := ⟨66318, by norm_num⟩, p := 834497, hp := Block66048.hp834497, r := 33249, t := 820098, hrt := by decide, hc1 := Block66048.hc1834497, hpExp := Block66048.hpExp834497, ht := by decide },
  { original := ⟨66319, by norm_num⟩, p := 834503, hp := Block66048.hp834503, r := 798460, t := 488962, hrt := by decide, hc1 := Block66048.hc1834503, hpExp := Block66048.hpExp834503, ht := by decide },
  { original := ⟨66320, by norm_num⟩, p := 834511, hp := Block66048.hp834511, r := 391684, t := 369603, hrt := by decide, hc1 := Block66048.hc1834511, hpExp := Block66048.hpExp834511, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime66048 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert66048 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert66048_original : CertSeq 66048 cert66048 := by intro i; fin_cases i <;> rfl

theorem cert66048_rawRoot (i : Fin 256) : rawEval (cert66048 i).p (cert66048 i).r = 0 := by
  exact cert_rawRoot (cert66048 i)

@[simp] theorem prime66048_absNorm (i : Fin 256) :
    (prime66048 i).asIdeal.absNorm = (cert66048 i).p := by
  simp [prime66048]

@[simp] theorem prime66048_inertiaDeg (i : Fin 256) :
    (prime66048 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime66048]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert66048_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert66048_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66048_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime66048_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
