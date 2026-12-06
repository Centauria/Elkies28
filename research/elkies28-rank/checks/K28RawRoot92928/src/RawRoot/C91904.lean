import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block91904
theorem hp1187819 : Nat.Prime 1187819 := by norm_num
theorem hc11187819 : (K28Cubic.c1 : ZMod 1187819) ≠ 0 := by decide
theorem hpExp1187819 : ¬ 1187819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187863 : Nat.Prime 1187863 := by norm_num
theorem hc11187863 : (K28Cubic.c1 : ZMod 1187863) ≠ 0 := by decide
theorem hpExp1187863 : ¬ 1187863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187867 : Nat.Prime 1187867 := by norm_num
theorem hc11187867 : (K28Cubic.c1 : ZMod 1187867) ≠ 0 := by decide
theorem hpExp1187867 : ¬ 1187867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187873 : Nat.Prime 1187873 := by norm_num
theorem hc11187873 : (K28Cubic.c1 : ZMod 1187873) ≠ 0 := by decide
theorem hpExp1187873 : ¬ 1187873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187897 : Nat.Prime 1187897 := by norm_num
theorem hc11187897 : (K28Cubic.c1 : ZMod 1187897) ≠ 0 := by decide
theorem hpExp1187897 : ¬ 1187897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187911 : Nat.Prime 1187911 := by norm_num
theorem hc11187911 : (K28Cubic.c1 : ZMod 1187911) ≠ 0 := by decide
theorem hpExp1187911 : ¬ 1187911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187941 : Nat.Prime 1187941 := by norm_num
theorem hc11187941 : (K28Cubic.c1 : ZMod 1187941) ≠ 0 := by decide
theorem hpExp1187941 : ¬ 1187941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187981 : Nat.Prime 1187981 := by norm_num
theorem hc11187981 : (K28Cubic.c1 : ZMod 1187981) ≠ 0 := by decide
theorem hpExp1187981 : ¬ 1187981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187993 : Nat.Prime 1187993 := by norm_num
theorem hc11187993 : (K28Cubic.c1 : ZMod 1187993) ≠ 0 := by decide
theorem hpExp1187993 : ¬ 1187993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1187999 : Nat.Prime 1187999 := by norm_num
theorem hc11187999 : (K28Cubic.c1 : ZMod 1187999) ≠ 0 := by decide
theorem hpExp1187999 : ¬ 1187999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1187999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188001 : Nat.Prime 1188001 := by norm_num
theorem hc11188001 : (K28Cubic.c1 : ZMod 1188001) ≠ 0 := by decide
theorem hpExp1188001 : ¬ 1188001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188029 : Nat.Prime 1188029 := by norm_num
theorem hc11188029 : (K28Cubic.c1 : ZMod 1188029) ≠ 0 := by decide
theorem hpExp1188029 : ¬ 1188029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188037 : Nat.Prime 1188037 := by norm_num
theorem hc11188037 : (K28Cubic.c1 : ZMod 1188037) ≠ 0 := by decide
theorem hpExp1188037 : ¬ 1188037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188041 : Nat.Prime 1188041 := by norm_num
theorem hc11188041 : (K28Cubic.c1 : ZMod 1188041) ≠ 0 := by decide
theorem hpExp1188041 : ¬ 1188041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188059 : Nat.Prime 1188059 := by norm_num
theorem hc11188059 : (K28Cubic.c1 : ZMod 1188059) ≠ 0 := by decide
theorem hpExp1188059 : ¬ 1188059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188149 : Nat.Prime 1188149 := by norm_num
theorem hc11188149 : (K28Cubic.c1 : ZMod 1188149) ≠ 0 := by decide
theorem hpExp1188149 : ¬ 1188149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188151 : Nat.Prime 1188151 := by norm_num
theorem hc11188151 : (K28Cubic.c1 : ZMod 1188151) ≠ 0 := by decide
theorem hpExp1188151 : ¬ 1188151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188169 : Nat.Prime 1188169 := by norm_num
theorem hc11188169 : (K28Cubic.c1 : ZMod 1188169) ≠ 0 := by decide
theorem hpExp1188169 : ¬ 1188169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188179 : Nat.Prime 1188179 := by norm_num
theorem hc11188179 : (K28Cubic.c1 : ZMod 1188179) ≠ 0 := by decide
theorem hpExp1188179 : ¬ 1188179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188223 : Nat.Prime 1188223 := by norm_num
theorem hc11188223 : (K28Cubic.c1 : ZMod 1188223) ≠ 0 := by decide
theorem hpExp1188223 : ¬ 1188223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188227 : Nat.Prime 1188227 := by norm_num
theorem hc11188227 : (K28Cubic.c1 : ZMod 1188227) ≠ 0 := by decide
theorem hpExp1188227 : ¬ 1188227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188247 : Nat.Prime 1188247 := by norm_num
theorem hc11188247 : (K28Cubic.c1 : ZMod 1188247) ≠ 0 := by decide
theorem hpExp1188247 : ¬ 1188247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188259 : Nat.Prime 1188259 := by norm_num
theorem hc11188259 : (K28Cubic.c1 : ZMod 1188259) ≠ 0 := by decide
theorem hpExp1188259 : ¬ 1188259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188263 : Nat.Prime 1188263 := by norm_num
theorem hc11188263 : (K28Cubic.c1 : ZMod 1188263) ≠ 0 := by decide
theorem hpExp1188263 : ¬ 1188263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188269 : Nat.Prime 1188269 := by norm_num
theorem hc11188269 : (K28Cubic.c1 : ZMod 1188269) ≠ 0 := by decide
theorem hpExp1188269 : ¬ 1188269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188277 : Nat.Prime 1188277 := by norm_num
theorem hc11188277 : (K28Cubic.c1 : ZMod 1188277) ≠ 0 := by decide
theorem hpExp1188277 : ¬ 1188277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188287 : Nat.Prime 1188287 := by norm_num
theorem hc11188287 : (K28Cubic.c1 : ZMod 1188287) ≠ 0 := by decide
theorem hpExp1188287 : ¬ 1188287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188307 : Nat.Prime 1188307 := by norm_num
theorem hc11188307 : (K28Cubic.c1 : ZMod 1188307) ≠ 0 := by decide
theorem hpExp1188307 : ¬ 1188307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188359 : Nat.Prime 1188359 := by norm_num
theorem hc11188359 : (K28Cubic.c1 : ZMod 1188359) ≠ 0 := by decide
theorem hpExp1188359 : ¬ 1188359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188361 : Nat.Prime 1188361 := by norm_num
theorem hc11188361 : (K28Cubic.c1 : ZMod 1188361) ≠ 0 := by decide
theorem hpExp1188361 : ¬ 1188361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188377 : Nat.Prime 1188377 := by norm_num
theorem hc11188377 : (K28Cubic.c1 : ZMod 1188377) ≠ 0 := by decide
theorem hpExp1188377 : ¬ 1188377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188409 : Nat.Prime 1188409 := by norm_num
theorem hc11188409 : (K28Cubic.c1 : ZMod 1188409) ≠ 0 := by decide
theorem hpExp1188409 : ¬ 1188409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188457 : Nat.Prime 1188457 := by norm_num
theorem hc11188457 : (K28Cubic.c1 : ZMod 1188457) ≠ 0 := by decide
theorem hpExp1188457 : ¬ 1188457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188491 : Nat.Prime 1188491 := by norm_num
theorem hc11188491 : (K28Cubic.c1 : ZMod 1188491) ≠ 0 := by decide
theorem hpExp1188491 : ¬ 1188491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188511 : Nat.Prime 1188511 := by norm_num
theorem hc11188511 : (K28Cubic.c1 : ZMod 1188511) ≠ 0 := by decide
theorem hpExp1188511 : ¬ 1188511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188529 : Nat.Prime 1188529 := by norm_num
theorem hc11188529 : (K28Cubic.c1 : ZMod 1188529) ≠ 0 := by decide
theorem hpExp1188529 : ¬ 1188529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188557 : Nat.Prime 1188557 := by norm_num
theorem hc11188557 : (K28Cubic.c1 : ZMod 1188557) ≠ 0 := by decide
theorem hpExp1188557 : ¬ 1188557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188613 : Nat.Prime 1188613 := by norm_num
theorem hc11188613 : (K28Cubic.c1 : ZMod 1188613) ≠ 0 := by decide
theorem hpExp1188613 : ¬ 1188613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188619 : Nat.Prime 1188619 := by norm_num
theorem hc11188619 : (K28Cubic.c1 : ZMod 1188619) ≠ 0 := by decide
theorem hpExp1188619 : ¬ 1188619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188637 : Nat.Prime 1188637 := by norm_num
theorem hc11188637 : (K28Cubic.c1 : ZMod 1188637) ≠ 0 := by decide
theorem hpExp1188637 : ¬ 1188637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188653 : Nat.Prime 1188653 := by norm_num
theorem hc11188653 : (K28Cubic.c1 : ZMod 1188653) ≠ 0 := by decide
theorem hpExp1188653 : ¬ 1188653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188661 : Nat.Prime 1188661 := by norm_num
theorem hc11188661 : (K28Cubic.c1 : ZMod 1188661) ≠ 0 := by decide
theorem hpExp1188661 : ¬ 1188661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188667 : Nat.Prime 1188667 := by norm_num
theorem hc11188667 : (K28Cubic.c1 : ZMod 1188667) ≠ 0 := by decide
theorem hpExp1188667 : ¬ 1188667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188679 : Nat.Prime 1188679 := by norm_num
theorem hc11188679 : (K28Cubic.c1 : ZMod 1188679) ≠ 0 := by decide
theorem hpExp1188679 : ¬ 1188679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188689 : Nat.Prime 1188689 := by norm_num
theorem hc11188689 : (K28Cubic.c1 : ZMod 1188689) ≠ 0 := by decide
theorem hpExp1188689 : ¬ 1188689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188727 : Nat.Prime 1188727 := by norm_num
theorem hc11188727 : (K28Cubic.c1 : ZMod 1188727) ≠ 0 := by decide
theorem hpExp1188727 : ¬ 1188727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188769 : Nat.Prime 1188769 := by norm_num
theorem hc11188769 : (K28Cubic.c1 : ZMod 1188769) ≠ 0 := by decide
theorem hpExp1188769 : ¬ 1188769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188839 : Nat.Prime 1188839 := by norm_num
theorem hc11188839 : (K28Cubic.c1 : ZMod 1188839) ≠ 0 := by decide
theorem hpExp1188839 : ¬ 1188839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188851 : Nat.Prime 1188851 := by norm_num
theorem hc11188851 : (K28Cubic.c1 : ZMod 1188851) ≠ 0 := by decide
theorem hpExp1188851 : ¬ 1188851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188917 : Nat.Prime 1188917 := by norm_num
theorem hc11188917 : (K28Cubic.c1 : ZMod 1188917) ≠ 0 := by decide
theorem hpExp1188917 : ¬ 1188917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188947 : Nat.Prime 1188947 := by norm_num
theorem hc11188947 : (K28Cubic.c1 : ZMod 1188947) ≠ 0 := by decide
theorem hpExp1188947 : ¬ 1188947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188977 : Nat.Prime 1188977 := by norm_num
theorem hc11188977 : (K28Cubic.c1 : ZMod 1188977) ≠ 0 := by decide
theorem hpExp1188977 : ¬ 1188977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1188991 : Nat.Prime 1188991 := by norm_num
theorem hc11188991 : (K28Cubic.c1 : ZMod 1188991) ≠ 0 := by decide
theorem hpExp1188991 : ¬ 1188991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1188991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189003 : Nat.Prime 1189003 := by norm_num
theorem hc11189003 : (K28Cubic.c1 : ZMod 1189003) ≠ 0 := by decide
theorem hpExp1189003 : ¬ 1189003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189007 : Nat.Prime 1189007 := by norm_num
theorem hc11189007 : (K28Cubic.c1 : ZMod 1189007) ≠ 0 := by decide
theorem hpExp1189007 : ¬ 1189007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189021 : Nat.Prime 1189021 := by norm_num
theorem hc11189021 : (K28Cubic.c1 : ZMod 1189021) ≠ 0 := by decide
theorem hpExp1189021 : ¬ 1189021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189033 : Nat.Prime 1189033 := by norm_num
theorem hc11189033 : (K28Cubic.c1 : ZMod 1189033) ≠ 0 := by decide
theorem hpExp1189033 : ¬ 1189033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189057 : Nat.Prime 1189057 := by norm_num
theorem hc11189057 : (K28Cubic.c1 : ZMod 1189057) ≠ 0 := by decide
theorem hpExp1189057 : ¬ 1189057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189061 : Nat.Prime 1189061 := by norm_num
theorem hc11189061 : (K28Cubic.c1 : ZMod 1189061) ≠ 0 := by decide
theorem hpExp1189061 : ¬ 1189061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189063 : Nat.Prime 1189063 := by norm_num
theorem hc11189063 : (K28Cubic.c1 : ZMod 1189063) ≠ 0 := by decide
theorem hpExp1189063 : ¬ 1189063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189121 : Nat.Prime 1189121 := by norm_num
theorem hc11189121 : (K28Cubic.c1 : ZMod 1189121) ≠ 0 := by decide
theorem hpExp1189121 : ¬ 1189121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189127 : Nat.Prime 1189127 := by norm_num
theorem hc11189127 : (K28Cubic.c1 : ZMod 1189127) ≠ 0 := by decide
theorem hpExp1189127 : ¬ 1189127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189151 : Nat.Prime 1189151 := by norm_num
theorem hc11189151 : (K28Cubic.c1 : ZMod 1189151) ≠ 0 := by decide
theorem hpExp1189151 : ¬ 1189151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189163 : Nat.Prime 1189163 := by norm_num
theorem hc11189163 : (K28Cubic.c1 : ZMod 1189163) ≠ 0 := by decide
theorem hpExp1189163 : ¬ 1189163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189189 : Nat.Prime 1189189 := by norm_num
theorem hc11189189 : (K28Cubic.c1 : ZMod 1189189) ≠ 0 := by decide
theorem hpExp1189189 : ¬ 1189189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189193 : Nat.Prime 1189193 := by norm_num
theorem hc11189193 : (K28Cubic.c1 : ZMod 1189193) ≠ 0 := by decide
theorem hpExp1189193 : ¬ 1189193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189219 : Nat.Prime 1189219 := by norm_num
theorem hc11189219 : (K28Cubic.c1 : ZMod 1189219) ≠ 0 := by decide
theorem hpExp1189219 : ¬ 1189219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189231 : Nat.Prime 1189231 := by norm_num
theorem hc11189231 : (K28Cubic.c1 : ZMod 1189231) ≠ 0 := by decide
theorem hpExp1189231 : ¬ 1189231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189277 : Nat.Prime 1189277 := by norm_num
theorem hc11189277 : (K28Cubic.c1 : ZMod 1189277) ≠ 0 := by decide
theorem hpExp1189277 : ¬ 1189277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189301 : Nat.Prime 1189301 := by norm_num
theorem hc11189301 : (K28Cubic.c1 : ZMod 1189301) ≠ 0 := by decide
theorem hpExp1189301 : ¬ 1189301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189333 : Nat.Prime 1189333 := by norm_num
theorem hc11189333 : (K28Cubic.c1 : ZMod 1189333) ≠ 0 := by decide
theorem hpExp1189333 : ¬ 1189333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189339 : Nat.Prime 1189339 := by norm_num
theorem hc11189339 : (K28Cubic.c1 : ZMod 1189339) ≠ 0 := by decide
theorem hpExp1189339 : ¬ 1189339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189387 : Nat.Prime 1189387 := by norm_num
theorem hc11189387 : (K28Cubic.c1 : ZMod 1189387) ≠ 0 := by decide
theorem hpExp1189387 : ¬ 1189387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189403 : Nat.Prime 1189403 := by norm_num
theorem hc11189403 : (K28Cubic.c1 : ZMod 1189403) ≠ 0 := by decide
theorem hpExp1189403 : ¬ 1189403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189417 : Nat.Prime 1189417 := by norm_num
theorem hc11189417 : (K28Cubic.c1 : ZMod 1189417) ≠ 0 := by decide
theorem hpExp1189417 : ¬ 1189417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189469 : Nat.Prime 1189469 := by norm_num
theorem hc11189469 : (K28Cubic.c1 : ZMod 1189469) ≠ 0 := by decide
theorem hpExp1189469 : ¬ 1189469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189471 : Nat.Prime 1189471 := by norm_num
theorem hc11189471 : (K28Cubic.c1 : ZMod 1189471) ≠ 0 := by decide
theorem hpExp1189471 : ¬ 1189471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189553 : Nat.Prime 1189553 := by norm_num
theorem hc11189553 : (K28Cubic.c1 : ZMod 1189553) ≠ 0 := by decide
theorem hpExp1189553 : ¬ 1189553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189567 : Nat.Prime 1189567 := by norm_num
theorem hc11189567 : (K28Cubic.c1 : ZMod 1189567) ≠ 0 := by decide
theorem hpExp1189567 : ¬ 1189567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189577 : Nat.Prime 1189577 := by norm_num
theorem hc11189577 : (K28Cubic.c1 : ZMod 1189577) ≠ 0 := by decide
theorem hpExp1189577 : ¬ 1189577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189603 : Nat.Prime 1189603 := by norm_num
theorem hc11189603 : (K28Cubic.c1 : ZMod 1189603) ≠ 0 := by decide
theorem hpExp1189603 : ¬ 1189603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189607 : Nat.Prime 1189607 := by norm_num
theorem hc11189607 : (K28Cubic.c1 : ZMod 1189607) ≠ 0 := by decide
theorem hpExp1189607 : ¬ 1189607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189613 : Nat.Prime 1189613 := by norm_num
theorem hc11189613 : (K28Cubic.c1 : ZMod 1189613) ≠ 0 := by decide
theorem hpExp1189613 : ¬ 1189613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189621 : Nat.Prime 1189621 := by norm_num
theorem hc11189621 : (K28Cubic.c1 : ZMod 1189621) ≠ 0 := by decide
theorem hpExp1189621 : ¬ 1189621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189633 : Nat.Prime 1189633 := by norm_num
theorem hc11189633 : (K28Cubic.c1 : ZMod 1189633) ≠ 0 := by decide
theorem hpExp1189633 : ¬ 1189633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189649 : Nat.Prime 1189649 := by norm_num
theorem hc11189649 : (K28Cubic.c1 : ZMod 1189649) ≠ 0 := by decide
theorem hpExp1189649 : ¬ 1189649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189651 : Nat.Prime 1189651 := by norm_num
theorem hc11189651 : (K28Cubic.c1 : ZMod 1189651) ≠ 0 := by decide
theorem hpExp1189651 : ¬ 1189651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189703 : Nat.Prime 1189703 := by norm_num
theorem hc11189703 : (K28Cubic.c1 : ZMod 1189703) ≠ 0 := by decide
theorem hpExp1189703 : ¬ 1189703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189709 : Nat.Prime 1189709 := by norm_num
theorem hc11189709 : (K28Cubic.c1 : ZMod 1189709) ≠ 0 := by decide
theorem hpExp1189709 : ¬ 1189709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189751 : Nat.Prime 1189751 := by norm_num
theorem hc11189751 : (K28Cubic.c1 : ZMod 1189751) ≠ 0 := by decide
theorem hpExp1189751 : ¬ 1189751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189759 : Nat.Prime 1189759 := by norm_num
theorem hc11189759 : (K28Cubic.c1 : ZMod 1189759) ≠ 0 := by decide
theorem hpExp1189759 : ¬ 1189759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189763 : Nat.Prime 1189763 := by norm_num
theorem hc11189763 : (K28Cubic.c1 : ZMod 1189763) ≠ 0 := by decide
theorem hpExp1189763 : ¬ 1189763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189801 : Nat.Prime 1189801 := by norm_num
theorem hc11189801 : (K28Cubic.c1 : ZMod 1189801) ≠ 0 := by decide
theorem hpExp1189801 : ¬ 1189801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189843 : Nat.Prime 1189843 := by norm_num
theorem hc11189843 : (K28Cubic.c1 : ZMod 1189843) ≠ 0 := by decide
theorem hpExp1189843 : ¬ 1189843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189871 : Nat.Prime 1189871 := by norm_num
theorem hc11189871 : (K28Cubic.c1 : ZMod 1189871) ≠ 0 := by decide
theorem hpExp1189871 : ¬ 1189871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189879 : Nat.Prime 1189879 := by norm_num
theorem hc11189879 : (K28Cubic.c1 : ZMod 1189879) ≠ 0 := by decide
theorem hpExp1189879 : ¬ 1189879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189891 : Nat.Prime 1189891 := by norm_num
theorem hc11189891 : (K28Cubic.c1 : ZMod 1189891) ≠ 0 := by decide
theorem hpExp1189891 : ¬ 1189891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189907 : Nat.Prime 1189907 := by norm_num
theorem hc11189907 : (K28Cubic.c1 : ZMod 1189907) ≠ 0 := by decide
theorem hpExp1189907 : ¬ 1189907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189919 : Nat.Prime 1189919 := by norm_num
theorem hc11189919 : (K28Cubic.c1 : ZMod 1189919) ≠ 0 := by decide
theorem hpExp1189919 : ¬ 1189919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1189999 : Nat.Prime 1189999 := by norm_num
theorem hc11189999 : (K28Cubic.c1 : ZMod 1189999) ≠ 0 := by decide
theorem hpExp1189999 : ¬ 1189999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1189999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190023 : Nat.Prime 1190023 := by norm_num
theorem hc11190023 : (K28Cubic.c1 : ZMod 1190023) ≠ 0 := by decide
theorem hpExp1190023 : ¬ 1190023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190029 : Nat.Prime 1190029 := by norm_num
theorem hc11190029 : (K28Cubic.c1 : ZMod 1190029) ≠ 0 := by decide
theorem hpExp1190029 : ¬ 1190029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190041 : Nat.Prime 1190041 := by norm_num
theorem hc11190041 : (K28Cubic.c1 : ZMod 1190041) ≠ 0 := by decide
theorem hpExp1190041 : ¬ 1190041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190047 : Nat.Prime 1190047 := by norm_num
theorem hc11190047 : (K28Cubic.c1 : ZMod 1190047) ≠ 0 := by decide
theorem hpExp1190047 : ¬ 1190047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190069 : Nat.Prime 1190069 := by norm_num
theorem hc11190069 : (K28Cubic.c1 : ZMod 1190069) ≠ 0 := by decide
theorem hpExp1190069 : ¬ 1190069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190071 : Nat.Prime 1190071 := by norm_num
theorem hc11190071 : (K28Cubic.c1 : ZMod 1190071) ≠ 0 := by decide
theorem hpExp1190071 : ¬ 1190071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190081 : Nat.Prime 1190081 := by norm_num
theorem hc11190081 : (K28Cubic.c1 : ZMod 1190081) ≠ 0 := by decide
theorem hpExp1190081 : ¬ 1190081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190143 : Nat.Prime 1190143 := by norm_num
theorem hc11190143 : (K28Cubic.c1 : ZMod 1190143) ≠ 0 := by decide
theorem hpExp1190143 : ¬ 1190143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190159 : Nat.Prime 1190159 := by norm_num
theorem hc11190159 : (K28Cubic.c1 : ZMod 1190159) ≠ 0 := by decide
theorem hpExp1190159 : ¬ 1190159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190201 : Nat.Prime 1190201 := by norm_num
theorem hc11190201 : (K28Cubic.c1 : ZMod 1190201) ≠ 0 := by decide
theorem hpExp1190201 : ¬ 1190201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190237 : Nat.Prime 1190237 := by norm_num
theorem hc11190237 : (K28Cubic.c1 : ZMod 1190237) ≠ 0 := by decide
theorem hpExp1190237 : ¬ 1190237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190261 : Nat.Prime 1190261 := by norm_num
theorem hc11190261 : (K28Cubic.c1 : ZMod 1190261) ≠ 0 := by decide
theorem hpExp1190261 : ¬ 1190261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190263 : Nat.Prime 1190263 := by norm_num
theorem hc11190263 : (K28Cubic.c1 : ZMod 1190263) ≠ 0 := by decide
theorem hpExp1190263 : ¬ 1190263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190291 : Nat.Prime 1190291 := by norm_num
theorem hc11190291 : (K28Cubic.c1 : ZMod 1190291) ≠ 0 := by decide
theorem hpExp1190291 : ¬ 1190291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190311 : Nat.Prime 1190311 := by norm_num
theorem hc11190311 : (K28Cubic.c1 : ZMod 1190311) ≠ 0 := by decide
theorem hpExp1190311 : ¬ 1190311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190359 : Nat.Prime 1190359 := by norm_num
theorem hc11190359 : (K28Cubic.c1 : ZMod 1190359) ≠ 0 := by decide
theorem hpExp1190359 : ¬ 1190359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190429 : Nat.Prime 1190429 := by norm_num
theorem hc11190429 : (K28Cubic.c1 : ZMod 1190429) ≠ 0 := by decide
theorem hpExp1190429 : ¬ 1190429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190447 : Nat.Prime 1190447 := by norm_num
theorem hc11190447 : (K28Cubic.c1 : ZMod 1190447) ≠ 0 := by decide
theorem hpExp1190447 : ¬ 1190447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190467 : Nat.Prime 1190467 := by norm_num
theorem hc11190467 : (K28Cubic.c1 : ZMod 1190467) ≠ 0 := by decide
theorem hpExp1190467 : ¬ 1190467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190473 : Nat.Prime 1190473 := by norm_num
theorem hc11190473 : (K28Cubic.c1 : ZMod 1190473) ≠ 0 := by decide
theorem hpExp1190473 : ¬ 1190473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190489 : Nat.Prime 1190489 := by norm_num
theorem hc11190489 : (K28Cubic.c1 : ZMod 1190489) ≠ 0 := by decide
theorem hpExp1190489 : ¬ 1190489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190509 : Nat.Prime 1190509 := by norm_num
theorem hc11190509 : (K28Cubic.c1 : ZMod 1190509) ≠ 0 := by decide
theorem hpExp1190509 : ¬ 1190509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190513 : Nat.Prime 1190513 := by norm_num
theorem hc11190513 : (K28Cubic.c1 : ZMod 1190513) ≠ 0 := by decide
theorem hpExp1190513 : ¬ 1190513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190573 : Nat.Prime 1190573 := by norm_num
theorem hc11190573 : (K28Cubic.c1 : ZMod 1190573) ≠ 0 := by decide
theorem hpExp1190573 : ¬ 1190573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190587 : Nat.Prime 1190587 := by norm_num
theorem hc11190587 : (K28Cubic.c1 : ZMod 1190587) ≠ 0 := by decide
theorem hpExp1190587 : ¬ 1190587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190591 : Nat.Prime 1190591 := by norm_num
theorem hc11190591 : (K28Cubic.c1 : ZMod 1190591) ≠ 0 := by decide
theorem hpExp1190591 : ¬ 1190591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190611 : Nat.Prime 1190611 := by norm_num
theorem hc11190611 : (K28Cubic.c1 : ZMod 1190611) ≠ 0 := by decide
theorem hpExp1190611 : ¬ 1190611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190633 : Nat.Prime 1190633 := by norm_num
theorem hc11190633 : (K28Cubic.c1 : ZMod 1190633) ≠ 0 := by decide
theorem hpExp1190633 : ¬ 1190633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190639 : Nat.Prime 1190639 := by norm_num
theorem hc11190639 : (K28Cubic.c1 : ZMod 1190639) ≠ 0 := by decide
theorem hpExp1190639 : ¬ 1190639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190647 : Nat.Prime 1190647 := by norm_num
theorem hc11190647 : (K28Cubic.c1 : ZMod 1190647) ≠ 0 := by decide
theorem hpExp1190647 : ¬ 1190647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190671 : Nat.Prime 1190671 := by norm_num
theorem hc11190671 : (K28Cubic.c1 : ZMod 1190671) ≠ 0 := by decide
theorem hpExp1190671 : ¬ 1190671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190701 : Nat.Prime 1190701 := by norm_num
theorem hc11190701 : (K28Cubic.c1 : ZMod 1190701) ≠ 0 := by decide
theorem hpExp1190701 : ¬ 1190701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190723 : Nat.Prime 1190723 := by norm_num
theorem hc11190723 : (K28Cubic.c1 : ZMod 1190723) ≠ 0 := by decide
theorem hpExp1190723 : ¬ 1190723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190737 : Nat.Prime 1190737 := by norm_num
theorem hc11190737 : (K28Cubic.c1 : ZMod 1190737) ≠ 0 := by decide
theorem hpExp1190737 : ¬ 1190737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190743 : Nat.Prime 1190743 := by norm_num
theorem hc11190743 : (K28Cubic.c1 : ZMod 1190743) ≠ 0 := by decide
theorem hpExp1190743 : ¬ 1190743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190753 : Nat.Prime 1190753 := by norm_num
theorem hc11190753 : (K28Cubic.c1 : ZMod 1190753) ≠ 0 := by decide
theorem hpExp1190753 : ¬ 1190753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190773 : Nat.Prime 1190773 := by norm_num
theorem hc11190773 : (K28Cubic.c1 : ZMod 1190773) ≠ 0 := by decide
theorem hpExp1190773 : ¬ 1190773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190789 : Nat.Prime 1190789 := by norm_num
theorem hc11190789 : (K28Cubic.c1 : ZMod 1190789) ≠ 0 := by decide
theorem hpExp1190789 : ¬ 1190789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190807 : Nat.Prime 1190807 := by norm_num
theorem hc11190807 : (K28Cubic.c1 : ZMod 1190807) ≠ 0 := by decide
theorem hpExp1190807 : ¬ 1190807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190809 : Nat.Prime 1190809 := by norm_num
theorem hc11190809 : (K28Cubic.c1 : ZMod 1190809) ≠ 0 := by decide
theorem hpExp1190809 : ¬ 1190809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190831 : Nat.Prime 1190831 := by norm_num
theorem hc11190831 : (K28Cubic.c1 : ZMod 1190831) ≠ 0 := by decide
theorem hpExp1190831 : ¬ 1190831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190851 : Nat.Prime 1190851 := by norm_num
theorem hc11190851 : (K28Cubic.c1 : ZMod 1190851) ≠ 0 := by decide
theorem hpExp1190851 : ¬ 1190851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190873 : Nat.Prime 1190873 := by norm_num
theorem hc11190873 : (K28Cubic.c1 : ZMod 1190873) ≠ 0 := by decide
theorem hpExp1190873 : ¬ 1190873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190897 : Nat.Prime 1190897 := by norm_num
theorem hc11190897 : (K28Cubic.c1 : ZMod 1190897) ≠ 0 := by decide
theorem hpExp1190897 : ¬ 1190897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190923 : Nat.Prime 1190923 := by norm_num
theorem hc11190923 : (K28Cubic.c1 : ZMod 1190923) ≠ 0 := by decide
theorem hpExp1190923 : ¬ 1190923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190951 : Nat.Prime 1190951 := by norm_num
theorem hc11190951 : (K28Cubic.c1 : ZMod 1190951) ≠ 0 := by decide
theorem hpExp1190951 : ¬ 1190951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190953 : Nat.Prime 1190953 := by norm_num
theorem hc11190953 : (K28Cubic.c1 : ZMod 1190953) ≠ 0 := by decide
theorem hpExp1190953 : ¬ 1190953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1190983 : Nat.Prime 1190983 := by norm_num
theorem hc11190983 : (K28Cubic.c1 : ZMod 1190983) ≠ 0 := by decide
theorem hpExp1190983 : ¬ 1190983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1190983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191013 : Nat.Prime 1191013 := by norm_num
theorem hc11191013 : (K28Cubic.c1 : ZMod 1191013) ≠ 0 := by decide
theorem hpExp1191013 : ¬ 1191013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191031 : Nat.Prime 1191031 := by norm_num
theorem hc11191031 : (K28Cubic.c1 : ZMod 1191031) ≠ 0 := by decide
theorem hpExp1191031 : ¬ 1191031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191077 : Nat.Prime 1191077 := by norm_num
theorem hc11191077 : (K28Cubic.c1 : ZMod 1191077) ≠ 0 := by decide
theorem hpExp1191077 : ¬ 1191077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191079 : Nat.Prime 1191079 := by norm_num
theorem hc11191079 : (K28Cubic.c1 : ZMod 1191079) ≠ 0 := by decide
theorem hpExp1191079 : ¬ 1191079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191089 : Nat.Prime 1191089 := by norm_num
theorem hc11191089 : (K28Cubic.c1 : ZMod 1191089) ≠ 0 := by decide
theorem hpExp1191089 : ¬ 1191089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191097 : Nat.Prime 1191097 := by norm_num
theorem hc11191097 : (K28Cubic.c1 : ZMod 1191097) ≠ 0 := by decide
theorem hpExp1191097 : ¬ 1191097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191103 : Nat.Prime 1191103 := by norm_num
theorem hc11191103 : (K28Cubic.c1 : ZMod 1191103) ≠ 0 := by decide
theorem hpExp1191103 : ¬ 1191103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191107 : Nat.Prime 1191107 := by norm_num
theorem hc11191107 : (K28Cubic.c1 : ZMod 1191107) ≠ 0 := by decide
theorem hpExp1191107 : ¬ 1191107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191119 : Nat.Prime 1191119 := by norm_num
theorem hc11191119 : (K28Cubic.c1 : ZMod 1191119) ≠ 0 := by decide
theorem hpExp1191119 : ¬ 1191119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191131 : Nat.Prime 1191131 := by norm_num
theorem hc11191131 : (K28Cubic.c1 : ZMod 1191131) ≠ 0 := by decide
theorem hpExp1191131 : ¬ 1191131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191149 : Nat.Prime 1191149 := by norm_num
theorem hc11191149 : (K28Cubic.c1 : ZMod 1191149) ≠ 0 := by decide
theorem hpExp1191149 : ¬ 1191149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191163 : Nat.Prime 1191163 := by norm_num
theorem hc11191163 : (K28Cubic.c1 : ZMod 1191163) ≠ 0 := by decide
theorem hpExp1191163 : ¬ 1191163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191221 : Nat.Prime 1191221 := by norm_num
theorem hc11191221 : (K28Cubic.c1 : ZMod 1191221) ≠ 0 := by decide
theorem hpExp1191221 : ¬ 1191221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191247 : Nat.Prime 1191247 := by norm_num
theorem hc11191247 : (K28Cubic.c1 : ZMod 1191247) ≠ 0 := by decide
theorem hpExp1191247 : ¬ 1191247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191277 : Nat.Prime 1191277 := by norm_num
theorem hc11191277 : (K28Cubic.c1 : ZMod 1191277) ≠ 0 := by decide
theorem hpExp1191277 : ¬ 1191277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191283 : Nat.Prime 1191283 := by norm_num
theorem hc11191283 : (K28Cubic.c1 : ZMod 1191283) ≠ 0 := by decide
theorem hpExp1191283 : ¬ 1191283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191353 : Nat.Prime 1191353 := by norm_num
theorem hc11191353 : (K28Cubic.c1 : ZMod 1191353) ≠ 0 := by decide
theorem hpExp1191353 : ¬ 1191353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191373 : Nat.Prime 1191373 := by norm_num
theorem hc11191373 : (K28Cubic.c1 : ZMod 1191373) ≠ 0 := by decide
theorem hpExp1191373 : ¬ 1191373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191409 : Nat.Prime 1191409 := by norm_num
theorem hc11191409 : (K28Cubic.c1 : ZMod 1191409) ≠ 0 := by decide
theorem hpExp1191409 : ¬ 1191409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191439 : Nat.Prime 1191439 := by norm_num
theorem hc11191439 : (K28Cubic.c1 : ZMod 1191439) ≠ 0 := by decide
theorem hpExp1191439 : ¬ 1191439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191481 : Nat.Prime 1191481 := by norm_num
theorem hc11191481 : (K28Cubic.c1 : ZMod 1191481) ≠ 0 := by decide
theorem hpExp1191481 : ¬ 1191481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191529 : Nat.Prime 1191529 := by norm_num
theorem hc11191529 : (K28Cubic.c1 : ZMod 1191529) ≠ 0 := by decide
theorem hpExp1191529 : ¬ 1191529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191539 : Nat.Prime 1191539 := by norm_num
theorem hc11191539 : (K28Cubic.c1 : ZMod 1191539) ≠ 0 := by decide
theorem hpExp1191539 : ¬ 1191539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191559 : Nat.Prime 1191559 := by norm_num
theorem hc11191559 : (K28Cubic.c1 : ZMod 1191559) ≠ 0 := by decide
theorem hpExp1191559 : ¬ 1191559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191563 : Nat.Prime 1191563 := by norm_num
theorem hc11191563 : (K28Cubic.c1 : ZMod 1191563) ≠ 0 := by decide
theorem hpExp1191563 : ¬ 1191563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191577 : Nat.Prime 1191577 := by norm_num
theorem hc11191577 : (K28Cubic.c1 : ZMod 1191577) ≠ 0 := by decide
theorem hpExp1191577 : ¬ 1191577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191601 : Nat.Prime 1191601 := by norm_num
theorem hc11191601 : (K28Cubic.c1 : ZMod 1191601) ≠ 0 := by decide
theorem hpExp1191601 : ¬ 1191601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191613 : Nat.Prime 1191613 := by norm_num
theorem hc11191613 : (K28Cubic.c1 : ZMod 1191613) ≠ 0 := by decide
theorem hpExp1191613 : ¬ 1191613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191679 : Nat.Prime 1191679 := by norm_num
theorem hc11191679 : (K28Cubic.c1 : ZMod 1191679) ≠ 0 := by decide
theorem hpExp1191679 : ¬ 1191679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191691 : Nat.Prime 1191691 := by norm_num
theorem hc11191691 : (K28Cubic.c1 : ZMod 1191691) ≠ 0 := by decide
theorem hpExp1191691 : ¬ 1191691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191703 : Nat.Prime 1191703 := by norm_num
theorem hc11191703 : (K28Cubic.c1 : ZMod 1191703) ≠ 0 := by decide
theorem hpExp1191703 : ¬ 1191703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191719 : Nat.Prime 1191719 := by norm_num
theorem hc11191719 : (K28Cubic.c1 : ZMod 1191719) ≠ 0 := by decide
theorem hpExp1191719 : ¬ 1191719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191727 : Nat.Prime 1191727 := by norm_num
theorem hc11191727 : (K28Cubic.c1 : ZMod 1191727) ≠ 0 := by decide
theorem hpExp1191727 : ¬ 1191727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191739 : Nat.Prime 1191739 := by norm_num
theorem hc11191739 : (K28Cubic.c1 : ZMod 1191739) ≠ 0 := by decide
theorem hpExp1191739 : ¬ 1191739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block91904

/-- Raw-root certificates 91904 through 92159; original columns are stored explicitly. -/
def cert91904 : Fin 256 → RootCert := ![
  { original := ⟨91921, by norm_num⟩, p := 1187819, hp := Block91904.hp1187819, r := 998848, t := 335340, hrt := by decide, hc1 := Block91904.hc11187819, hpExp := Block91904.hpExp1187819, ht := by decide },
  { original := ⟨91922, by norm_num⟩, p := 1187863, hp := Block91904.hp1187863, r := 1000260, t := 158094, hrt := by decide, hc1 := Block91904.hc11187863, hpExp := Block91904.hpExp1187863, ht := by decide },
  { original := ⟨91923, by norm_num⟩, p := 1187867, hp := Block91904.hp1187867, r := 427143, t := 1021003, hrt := by decide, hc1 := Block91904.hc11187867, hpExp := Block91904.hpExp1187867, ht := by decide },
  { original := ⟨91924, by norm_num⟩, p := 1187873, hp := Block91904.hp1187873, r := 591538, t := 853144, hrt := by decide, hc1 := Block91904.hc11187873, hpExp := Block91904.hpExp1187873, ht := by decide },
  { original := ⟨91925, by norm_num⟩, p := 1187873, hp := Block91904.hp1187873, r := 761195, t := 1074186, hrt := by decide, hc1 := Block91904.hc11187873, hpExp := Block91904.hpExp1187873, ht := by decide },
  { original := ⟨91926, by norm_num⟩, p := 1187873, hp := Block91904.hp1187873, r := 962627, t := 448416, hrt := by decide, hc1 := Block91904.hc11187873, hpExp := Block91904.hpExp1187873, ht := by decide },
  { original := ⟨91927, by norm_num⟩, p := 1187897, hp := Block91904.hp1187897, r := 1066171, t := 1090711, hrt := by decide, hc1 := Block91904.hc11187897, hpExp := Block91904.hpExp1187897, ht := by decide },
  { original := ⟨91928, by norm_num⟩, p := 1187911, hp := Block91904.hp1187911, r := 218930, t := 54240, hrt := by decide, hc1 := Block91904.hc11187911, hpExp := Block91904.hpExp1187911, ht := by decide },
  { original := ⟨91929, by norm_num⟩, p := 1187941, hp := Block91904.hp1187941, r := 18611, t := 487856, hrt := by decide, hc1 := Block91904.hc11187941, hpExp := Block91904.hpExp1187941, ht := by decide },
  { original := ⟨91930, by norm_num⟩, p := 1187941, hp := Block91904.hp1187941, r := 264552, t := 690993, hrt := by decide, hc1 := Block91904.hc11187941, hpExp := Block91904.hpExp1187941, ht := by decide },
  { original := ⟨91931, by norm_num⟩, p := 1187941, hp := Block91904.hp1187941, r := 934778, t := 9092, hrt := by decide, hc1 := Block91904.hc11187941, hpExp := Block91904.hpExp1187941, ht := by decide },
  { original := ⟨91932, by norm_num⟩, p := 1187981, hp := Block91904.hp1187981, r := 695778, t := 799660, hrt := by decide, hc1 := Block91904.hc11187981, hpExp := Block91904.hpExp1187981, ht := by decide },
  { original := ⟨91933, by norm_num⟩, p := 1187993, hp := Block91904.hp1187993, r := 1055239, t := 1140900, hrt := by decide, hc1 := Block91904.hc11187993, hpExp := Block91904.hpExp1187993, ht := by decide },
  { original := ⟨91934, by norm_num⟩, p := 1187999, hp := Block91904.hp1187999, r := 233875, t := 514615, hrt := by decide, hc1 := Block91904.hc11187999, hpExp := Block91904.hpExp1187999, ht := by decide },
  { original := ⟨91935, by norm_num⟩, p := 1188001, hp := Block91904.hp1188001, r := 340123, t := 66406, hrt := by decide, hc1 := Block91904.hc11188001, hpExp := Block91904.hpExp1188001, ht := by decide },
  { original := ⟨91936, by norm_num⟩, p := 1188029, hp := Block91904.hp1188029, r := 216094, t := 607749, hrt := by decide, hc1 := Block91904.hc11188029, hpExp := Block91904.hpExp1188029, ht := by decide },
  { original := ⟨91937, by norm_num⟩, p := 1188037, hp := Block91904.hp1188037, r := 722075, t := 1044042, hrt := by decide, hc1 := Block91904.hc11188037, hpExp := Block91904.hpExp1188037, ht := by decide },
  { original := ⟨91938, by norm_num⟩, p := 1188041, hp := Block91904.hp1188041, r := 41797, t := 862128, hrt := by decide, hc1 := Block91904.hc11188041, hpExp := Block91904.hpExp1188041, ht := by decide },
  { original := ⟨91939, by norm_num⟩, p := 1188041, hp := Block91904.hp1188041, r := 340176, t := 711390, hrt := by decide, hc1 := Block91904.hc11188041, hpExp := Block91904.hpExp1188041, ht := by decide },
  { original := ⟨91940, by norm_num⟩, p := 1188041, hp := Block91904.hp1188041, r := 680810, t := 802564, hrt := by decide, hc1 := Block91904.hc11188041, hpExp := Block91904.hpExp1188041, ht := by decide },
  { original := ⟨91941, by norm_num⟩, p := 1188059, hp := Block91904.hp1188059, r := 663935, t := 438912, hrt := by decide, hc1 := Block91904.hc11188059, hpExp := Block91904.hpExp1188059, ht := by decide },
  { original := ⟨91942, by norm_num⟩, p := 1188149, hp := Block91904.hp1188149, r := 148925, t := 218367, hrt := by decide, hc1 := Block91904.hc11188149, hpExp := Block91904.hpExp1188149, ht := by decide },
  { original := ⟨91943, by norm_num⟩, p := 1188151, hp := Block91904.hp1188151, r := 73309, t := 27381, hrt := by decide, hc1 := Block91904.hc11188151, hpExp := Block91904.hpExp1188151, ht := by decide },
  { original := ⟨91944, by norm_num⟩, p := 1188169, hp := Block91904.hp1188169, r := 1050799, t := 810445, hrt := by decide, hc1 := Block91904.hc11188169, hpExp := Block91904.hpExp1188169, ht := by decide },
  { original := ⟨91945, by norm_num⟩, p := 1188179, hp := Block91904.hp1188179, r := 860756, t := 209536, hrt := by decide, hc1 := Block91904.hc11188179, hpExp := Block91904.hpExp1188179, ht := by decide },
  { original := ⟨91946, by norm_num⟩, p := 1188223, hp := Block91904.hp1188223, r := 684592, t := 542110, hrt := by decide, hc1 := Block91904.hc11188223, hpExp := Block91904.hpExp1188223, ht := by decide },
  { original := ⟨91947, by norm_num⟩, p := 1188227, hp := Block91904.hp1188227, r := 81257, t := 1174702, hrt := by decide, hc1 := Block91904.hc11188227, hpExp := Block91904.hpExp1188227, ht := by decide },
  { original := ⟨91948, by norm_num⟩, p := 1188247, hp := Block91904.hp1188247, r := 986808, t := 868788, hrt := by decide, hc1 := Block91904.hc11188247, hpExp := Block91904.hpExp1188247, ht := by decide },
  { original := ⟨91949, by norm_num⟩, p := 1188259, hp := Block91904.hp1188259, r := 267571, t := 799360, hrt := by decide, hc1 := Block91904.hc11188259, hpExp := Block91904.hpExp1188259, ht := by decide },
  { original := ⟨91950, by norm_num⟩, p := 1188263, hp := Block91904.hp1188263, r := 576188, t := 854151, hrt := by decide, hc1 := Block91904.hc11188263, hpExp := Block91904.hpExp1188263, ht := by decide },
  { original := ⟨91951, by norm_num⟩, p := 1188263, hp := Block91904.hp1188263, r := 726460, t := 968621, hrt := by decide, hc1 := Block91904.hc11188263, hpExp := Block91904.hpExp1188263, ht := by decide },
  { original := ⟨91952, by norm_num⟩, p := 1188263, hp := Block91904.hp1188263, r := 1109528, t := 553754, hrt := by decide, hc1 := Block91904.hc11188263, hpExp := Block91904.hpExp1188263, ht := by decide },
  { original := ⟨91953, by norm_num⟩, p := 1188269, hp := Block91904.hp1188269, r := 913445, t := 621840, hrt := by decide, hc1 := Block91904.hc11188269, hpExp := Block91904.hpExp1188269, ht := by decide },
  { original := ⟨91954, by norm_num⟩, p := 1188277, hp := Block91904.hp1188277, r := 158096, t := 598167, hrt := by decide, hc1 := Block91904.hc11188277, hpExp := Block91904.hpExp1188277, ht := by decide },
  { original := ⟨91955, by norm_num⟩, p := 1188287, hp := Block91904.hp1188287, r := 1042375, t := 61168, hrt := by decide, hc1 := Block91904.hc11188287, hpExp := Block91904.hpExp1188287, ht := by decide },
  { original := ⟨91956, by norm_num⟩, p := 1188307, hp := Block91904.hp1188307, r := 1033687, t := 875095, hrt := by decide, hc1 := Block91904.hc11188307, hpExp := Block91904.hpExp1188307, ht := by decide },
  { original := ⟨91957, by norm_num⟩, p := 1188359, hp := Block91904.hp1188359, r := 473500, t := 566730, hrt := by decide, hc1 := Block91904.hc11188359, hpExp := Block91904.hpExp1188359, ht := by decide },
  { original := ⟨91958, by norm_num⟩, p := 1188359, hp := Block91904.hp1188359, r := 728114, t := 967311, hrt := by decide, hc1 := Block91904.hc11188359, hpExp := Block91904.hpExp1188359, ht := by decide },
  { original := ⟨91959, by norm_num⟩, p := 1188359, hp := Block91904.hp1188359, r := 953724, t := 842677, hrt := by decide, hc1 := Block91904.hc11188359, hpExp := Block91904.hpExp1188359, ht := by decide },
  { original := ⟨91960, by norm_num⟩, p := 1188361, hp := Block91904.hp1188361, r := 66797, t := 974992, hrt := by decide, hc1 := Block91904.hc11188361, hpExp := Block91904.hpExp1188361, ht := by decide },
  { original := ⟨91961, by norm_num⟩, p := 1188377, hp := Block91904.hp1188377, r := 218414, t := 513347, hrt := by decide, hc1 := Block91904.hc11188377, hpExp := Block91904.hpExp1188377, ht := by decide },
  { original := ⟨91962, by norm_num⟩, p := 1188377, hp := Block91904.hp1188377, r := 375908, t := 504565, hrt := by decide, hc1 := Block91904.hc11188377, hpExp := Block91904.hpExp1188377, ht := by decide },
  { original := ⟨91963, by norm_num⟩, p := 1188377, hp := Block91904.hp1188377, r := 730692, t := 170465, hrt := by decide, hc1 := Block91904.hc11188377, hpExp := Block91904.hpExp1188377, ht := by decide },
  { original := ⟨91964, by norm_num⟩, p := 1188409, hp := Block91904.hp1188409, r := 301670, t := 688636, hrt := by decide, hc1 := Block91904.hc11188409, hpExp := Block91904.hpExp1188409, ht := by decide },
  { original := ⟨91965, by norm_num⟩, p := 1188457, hp := Block91904.hp1188457, r := 416917, t := 566153, hrt := by decide, hc1 := Block91904.hc11188457, hpExp := Block91904.hpExp1188457, ht := by decide },
  { original := ⟨91966, by norm_num⟩, p := 1188457, hp := Block91904.hp1188457, r := 873118, t := 500229, hrt := by decide, hc1 := Block91904.hc11188457, hpExp := Block91904.hpExp1188457, ht := by decide },
  { original := ⟨91967, by norm_num⟩, p := 1188457, hp := Block91904.hp1188457, r := 1067892, t := 122075, hrt := by decide, hc1 := Block91904.hc11188457, hpExp := Block91904.hpExp1188457, ht := by decide },
  { original := ⟨91968, by norm_num⟩, p := 1188491, hp := Block91904.hp1188491, r := 409162, t := 866784, hrt := by decide, hc1 := Block91904.hc11188491, hpExp := Block91904.hpExp1188491, ht := by decide },
  { original := ⟨91969, by norm_num⟩, p := 1188511, hp := Block91904.hp1188511, r := 269463, t := 241985, hrt := by decide, hc1 := Block91904.hc11188511, hpExp := Block91904.hpExp1188511, ht := by decide },
  { original := ⟨91970, by norm_num⟩, p := 1188529, hp := Block91904.hp1188529, r := 1011266, t := 416807, hrt := by decide, hc1 := Block91904.hc11188529, hpExp := Block91904.hpExp1188529, ht := by decide },
  { original := ⟨91971, by norm_num⟩, p := 1188557, hp := Block91904.hp1188557, r := 1046064, t := 923776, hrt := by decide, hc1 := Block91904.hc11188557, hpExp := Block91904.hpExp1188557, ht := by decide },
  { original := ⟨91972, by norm_num⟩, p := 1188613, hp := Block91904.hp1188613, r := 525782, t := 960563, hrt := by decide, hc1 := Block91904.hc11188613, hpExp := Block91904.hpExp1188613, ht := by decide },
  { original := ⟨91973, by norm_num⟩, p := 1188619, hp := Block91904.hp1188619, r := 375736, t := 674428, hrt := by decide, hc1 := Block91904.hc11188619, hpExp := Block91904.hpExp1188619, ht := by decide },
  { original := ⟨91974, by norm_num⟩, p := 1188637, hp := Block91904.hp1188637, r := 1025273, t := 1133772, hrt := by decide, hc1 := Block91904.hc11188637, hpExp := Block91904.hpExp1188637, ht := by decide },
  { original := ⟨91975, by norm_num⟩, p := 1188653, hp := Block91904.hp1188653, r := 489743, t := 805038, hrt := by decide, hc1 := Block91904.hc11188653, hpExp := Block91904.hpExp1188653, ht := by decide },
  { original := ⟨91976, by norm_num⟩, p := 1188661, hp := Block91904.hp1188661, r := 762977, t := 380829, hrt := by decide, hc1 := Block91904.hc11188661, hpExp := Block91904.hpExp1188661, ht := by decide },
  { original := ⟨91977, by norm_num⟩, p := 1188667, hp := Block91904.hp1188667, r := 732058, t := 584186, hrt := by decide, hc1 := Block91904.hc11188667, hpExp := Block91904.hpExp1188667, ht := by decide },
  { original := ⟨91978, by norm_num⟩, p := 1188679, hp := Block91904.hp1188679, r := 259064, t := 56484, hrt := by decide, hc1 := Block91904.hc11188679, hpExp := Block91904.hpExp1188679, ht := by decide },
  { original := ⟨91979, by norm_num⟩, p := 1188679, hp := Block91904.hp1188679, r := 325592, t := 266265, hrt := by decide, hc1 := Block91904.hc11188679, hpExp := Block91904.hpExp1188679, ht := by decide },
  { original := ⟨91980, by norm_num⟩, p := 1188679, hp := Block91904.hp1188679, r := 696955, t := 865930, hrt := by decide, hc1 := Block91904.hc11188679, hpExp := Block91904.hpExp1188679, ht := by decide },
  { original := ⟨91981, by norm_num⟩, p := 1188689, hp := Block91904.hp1188689, r := 31150, t := 602913, hrt := by decide, hc1 := Block91904.hc11188689, hpExp := Block91904.hpExp1188689, ht := by decide },
  { original := ⟨91982, by norm_num⟩, p := 1188689, hp := Block91904.hp1188689, r := 74040, t := 649048, hrt := by decide, hc1 := Block91904.hc11188689, hpExp := Block91904.hpExp1188689, ht := by decide },
  { original := ⟨91983, by norm_num⟩, p := 1188689, hp := Block91904.hp1188689, r := 642638, t := 1125417, hrt := by decide, hc1 := Block91904.hc11188689, hpExp := Block91904.hpExp1188689, ht := by decide },
  { original := ⟨91984, by norm_num⟩, p := 1188727, hp := Block91904.hp1188727, r := 834402, t := 722400, hrt := by decide, hc1 := Block91904.hc11188727, hpExp := Block91904.hpExp1188727, ht := by decide },
  { original := ⟨91985, by norm_num⟩, p := 1188769, hp := Block91904.hp1188769, r := 1186651, t := 1093715, hrt := by decide, hc1 := Block91904.hc11188769, hpExp := Block91904.hpExp1188769, ht := by decide },
  { original := ⟨91986, by norm_num⟩, p := 1188839, hp := Block91904.hp1188839, r := 25577, t := 920596, hrt := by decide, hc1 := Block91904.hc11188839, hpExp := Block91904.hpExp1188839, ht := by decide },
  { original := ⟨91987, by norm_num⟩, p := 1188851, hp := Block91904.hp1188851, r := 638090, t := 467221, hrt := by decide, hc1 := Block91904.hc11188851, hpExp := Block91904.hpExp1188851, ht := by decide },
  { original := ⟨91988, by norm_num⟩, p := 1188917, hp := Block91904.hp1188917, r := 1043156, t := 448238, hrt := by decide, hc1 := Block91904.hc11188917, hpExp := Block91904.hpExp1188917, ht := by decide },
  { original := ⟨91989, by norm_num⟩, p := 1188947, hp := Block91904.hp1188947, r := 994504, t := 505009, hrt := by decide, hc1 := Block91904.hc11188947, hpExp := Block91904.hpExp1188947, ht := by decide },
  { original := ⟨91990, by norm_num⟩, p := 1188977, hp := Block91904.hp1188977, r := 1049048, t := 985120, hrt := by decide, hc1 := Block91904.hc11188977, hpExp := Block91904.hpExp1188977, ht := by decide },
  { original := ⟨91991, by norm_num⟩, p := 1188977, hp := Block91904.hp1188977, r := 1169387, t := 548884, hrt := by decide, hc1 := Block91904.hc11188977, hpExp := Block91904.hpExp1188977, ht := by decide },
  { original := ⟨91992, by norm_num⟩, p := 1188977, hp := Block91904.hp1188977, r := 1186290, t := 843950, hrt := by decide, hc1 := Block91904.hc11188977, hpExp := Block91904.hpExp1188977, ht := by decide },
  { original := ⟨91993, by norm_num⟩, p := 1188991, hp := Block91904.hp1188991, r := 499846, t := 1163493, hrt := by decide, hc1 := Block91904.hc11188991, hpExp := Block91904.hpExp1188991, ht := by decide },
  { original := ⟨91994, by norm_num⟩, p := 1189003, hp := Block91904.hp1189003, r := 385702, t := 901900, hrt := by decide, hc1 := Block91904.hc11189003, hpExp := Block91904.hpExp1189003, ht := by decide },
  { original := ⟨91995, by norm_num⟩, p := 1189007, hp := Block91904.hp1189007, r := 751043, t := 115411, hrt := by decide, hc1 := Block91904.hc11189007, hpExp := Block91904.hpExp1189007, ht := by decide },
  { original := ⟨91996, by norm_num⟩, p := 1189021, hp := Block91904.hp1189021, r := 702915, t := 902905, hrt := by decide, hc1 := Block91904.hc11189021, hpExp := Block91904.hpExp1189021, ht := by decide },
  { original := ⟨91997, by norm_num⟩, p := 1189021, hp := Block91904.hp1189021, r := 831899, t := 408667, hrt := by decide, hc1 := Block91904.hc11189021, hpExp := Block91904.hpExp1189021, ht := by decide },
  { original := ⟨91998, by norm_num⟩, p := 1189021, hp := Block91904.hp1189021, r := 1104434, t := 1066470, hrt := by decide, hc1 := Block91904.hc11189021, hpExp := Block91904.hpExp1189021, ht := by decide },
  { original := ⟨91999, by norm_num⟩, p := 1189033, hp := Block91904.hp1189033, r := 118382, t := 1020045, hrt := by decide, hc1 := Block91904.hc11189033, hpExp := Block91904.hpExp1189033, ht := by decide },
  { original := ⟨92000, by norm_num⟩, p := 1189057, hp := Block91904.hp1189057, r := 608581, t := 501871, hrt := by decide, hc1 := Block91904.hc11189057, hpExp := Block91904.hpExp1189057, ht := by decide },
  { original := ⟨92001, by norm_num⟩, p := 1189057, hp := Block91904.hp1189057, r := 811669, t := 996674, hrt := by decide, hc1 := Block91904.hc11189057, hpExp := Block91904.hpExp1189057, ht := by decide },
  { original := ⟨92002, by norm_num⟩, p := 1189057, hp := Block91904.hp1189057, r := 1067379, t := 879569, hrt := by decide, hc1 := Block91904.hc11189057, hpExp := Block91904.hpExp1189057, ht := by decide },
  { original := ⟨92003, by norm_num⟩, p := 1189061, hp := Block91904.hp1189061, r := 371474, t := 252622, hrt := by decide, hc1 := Block91904.hc11189061, hpExp := Block91904.hpExp1189061, ht := by decide },
  { original := ⟨92004, by norm_num⟩, p := 1189063, hp := Block91904.hp1189063, r := 496523, t := 590779, hrt := by decide, hc1 := Block91904.hc11189063, hpExp := Block91904.hpExp1189063, ht := by decide },
  { original := ⟨92005, by norm_num⟩, p := 1189121, hp := Block91904.hp1189121, r := 1028311, t := 271974, hrt := by decide, hc1 := Block91904.hc11189121, hpExp := Block91904.hpExp1189121, ht := by decide },
  { original := ⟨92006, by norm_num⟩, p := 1189127, hp := Block91904.hp1189127, r := 176799, t := 1099903, hrt := by decide, hc1 := Block91904.hc11189127, hpExp := Block91904.hpExp1189127, ht := by decide },
  { original := ⟨92007, by norm_num⟩, p := 1189151, hp := Block91904.hp1189151, r := 21957, t := 1039679, hrt := by decide, hc1 := Block91904.hc11189151, hpExp := Block91904.hpExp1189151, ht := by decide },
  { original := ⟨92008, by norm_num⟩, p := 1189163, hp := Block91904.hp1189163, r := 188031, t := 270179, hrt := by decide, hc1 := Block91904.hc11189163, hpExp := Block91904.hpExp1189163, ht := by decide },
  { original := ⟨92009, by norm_num⟩, p := 1189163, hp := Block91904.hp1189163, r := 876969, t := 656504, hrt := by decide, hc1 := Block91904.hc11189163, hpExp := Block91904.hpExp1189163, ht := by decide },
  { original := ⟨92010, by norm_num⟩, p := 1189163, hp := Block91904.hp1189163, r := 1039179, t := 262480, hrt := by decide, hc1 := Block91904.hc11189163, hpExp := Block91904.hpExp1189163, ht := by decide },
  { original := ⟨92011, by norm_num⟩, p := 1189189, hp := Block91904.hp1189189, r := 169554, t := 1039858, hrt := by decide, hc1 := Block91904.hc11189189, hpExp := Block91904.hpExp1189189, ht := by decide },
  { original := ⟨92012, by norm_num⟩, p := 1189193, hp := Block91904.hp1189193, r := 60214, t := 430102, hrt := by decide, hc1 := Block91904.hc11189193, hpExp := Block91904.hpExp1189193, ht := by decide },
  { original := ⟨92013, by norm_num⟩, p := 1189193, hp := Block91904.hp1189193, r := 870164, t := 1149577, hrt := by decide, hc1 := Block91904.hc11189193, hpExp := Block91904.hpExp1189193, ht := by decide },
  { original := ⟨92014, by norm_num⟩, p := 1189193, hp := Block91904.hp1189193, r := 983592, t := 798707, hrt := by decide, hc1 := Block91904.hc11189193, hpExp := Block91904.hpExp1189193, ht := by decide },
  { original := ⟨92015, by norm_num⟩, p := 1189219, hp := Block91904.hp1189219, r := 642727, t := 557040, hrt := by decide, hc1 := Block91904.hc11189219, hpExp := Block91904.hpExp1189219, ht := by decide },
  { original := ⟨92016, by norm_num⟩, p := 1189231, hp := Block91904.hp1189231, r := 483198, t := 694926, hrt := by decide, hc1 := Block91904.hc11189231, hpExp := Block91904.hpExp1189231, ht := by decide },
  { original := ⟨92017, by norm_num⟩, p := 1189277, hp := Block91904.hp1189277, r := 590243, t := 429045, hrt := by decide, hc1 := Block91904.hc11189277, hpExp := Block91904.hpExp1189277, ht := by decide },
  { original := ⟨92018, by norm_num⟩, p := 1189301, hp := Block91904.hp1189301, r := 1001050, t := 149983, hrt := by decide, hc1 := Block91904.hc11189301, hpExp := Block91904.hpExp1189301, ht := by decide },
  { original := ⟨92019, by norm_num⟩, p := 1189333, hp := Block91904.hp1189333, r := 1188946, t := 777489, hrt := by decide, hc1 := Block91904.hc11189333, hpExp := Block91904.hpExp1189333, ht := by decide },
  { original := ⟨92020, by norm_num⟩, p := 1189339, hp := Block91904.hp1189339, r := 100871, t := 1005560, hrt := by decide, hc1 := Block91904.hc11189339, hpExp := Block91904.hpExp1189339, ht := by decide },
  { original := ⟨92021, by norm_num⟩, p := 1189339, hp := Block91904.hp1189339, r := 718887, t := 696806, hrt := by decide, hc1 := Block91904.hc11189339, hpExp := Block91904.hpExp1189339, ht := by decide },
  { original := ⟨92022, by norm_num⟩, p := 1189339, hp := Block91904.hp1189339, r := 807551, t := 676312, hrt := by decide, hc1 := Block91904.hc11189339, hpExp := Block91904.hpExp1189339, ht := by decide },
  { original := ⟨92023, by norm_num⟩, p := 1189387, hp := Block91904.hp1189387, r := 804261, t := 213019, hrt := by decide, hc1 := Block91904.hc11189387, hpExp := Block91904.hpExp1189387, ht := by decide },
  { original := ⟨92024, by norm_num⟩, p := 1189387, hp := Block91904.hp1189387, r := 821116, t := 3972, hrt := by decide, hc1 := Block91904.hc11189387, hpExp := Block91904.hpExp1189387, ht := by decide },
  { original := ⟨92025, by norm_num⟩, p := 1189387, hp := Block91904.hp1189387, r := 870378, t := 972396, hrt := by decide, hc1 := Block91904.hc11189387, hpExp := Block91904.hpExp1189387, ht := by decide },
  { original := ⟨92026, by norm_num⟩, p := 1189403, hp := Block91904.hp1189403, r := 1154203, t := 79934, hrt := by decide, hc1 := Block91904.hc11189403, hpExp := Block91904.hpExp1189403, ht := by decide },
  { original := ⟨92027, by norm_num⟩, p := 1189417, hp := Block91904.hp1189417, r := 455463, t := 753597, hrt := by decide, hc1 := Block91904.hc11189417, hpExp := Block91904.hpExp1189417, ht := by decide },
  { original := ⟨92028, by norm_num⟩, p := 1189469, hp := Block91904.hp1189469, r := 827603, t := 1093303, hrt := by decide, hc1 := Block91904.hc11189469, hpExp := Block91904.hpExp1189469, ht := by decide },
  { original := ⟨92029, by norm_num⟩, p := 1189471, hp := Block91904.hp1189471, r := 1134444, t := 49306, hrt := by decide, hc1 := Block91904.hc11189471, hpExp := Block91904.hpExp1189471, ht := by decide },
  { original := ⟨92030, by norm_num⟩, p := 1189553, hp := Block91904.hp1189553, r := 1106090, t := 183830, hrt := by decide, hc1 := Block91904.hc11189553, hpExp := Block91904.hpExp1189553, ht := by decide },
  { original := ⟨92031, by norm_num⟩, p := 1189567, hp := Block91904.hp1189567, r := 148520, t := 1140318, hrt := by decide, hc1 := Block91904.hc11189567, hpExp := Block91904.hpExp1189567, ht := by decide },
  { original := ⟨92032, by norm_num⟩, p := 1189577, hp := Block91904.hp1189577, r := 392726, t := 666250, hrt := by decide, hc1 := Block91904.hc11189577, hpExp := Block91904.hpExp1189577, ht := by decide },
  { original := ⟨92033, by norm_num⟩, p := 1189603, hp := Block91904.hp1189603, r := 1078438, t := 1132982, hrt := by decide, hc1 := Block91904.hc11189603, hpExp := Block91904.hpExp1189603, ht := by decide },
  { original := ⟨92034, by norm_num⟩, p := 1189607, hp := Block91904.hp1189607, r := 716224, t := 1061503, hrt := by decide, hc1 := Block91904.hc11189607, hpExp := Block91904.hpExp1189607, ht := by decide },
  { original := ⟨92035, by norm_num⟩, p := 1189613, hp := Block91904.hp1189613, r := 319473, t := 425705, hrt := by decide, hc1 := Block91904.hc11189613, hpExp := Block91904.hpExp1189613, ht := by decide },
  { original := ⟨92036, by norm_num⟩, p := 1189621, hp := Block91904.hp1189621, r := 107108, t := 97007, hrt := by decide, hc1 := Block91904.hc11189621, hpExp := Block91904.hpExp1189621, ht := by decide },
  { original := ⟨92037, by norm_num⟩, p := 1189633, hp := Block91904.hp1189633, r := 265291, t := 496303, hrt := by decide, hc1 := Block91904.hc11189633, hpExp := Block91904.hpExp1189633, ht := by decide },
  { original := ⟨92038, by norm_num⟩, p := 1189633, hp := Block91904.hp1189633, r := 508288, t := 324001, hrt := by decide, hc1 := Block91904.hc11189633, hpExp := Block91904.hpExp1189633, ht := by decide },
  { original := ⟨92039, by norm_num⟩, p := 1189633, hp := Block91904.hp1189633, r := 1050840, t := 369329, hrt := by decide, hc1 := Block91904.hc11189633, hpExp := Block91904.hpExp1189633, ht := by decide },
  { original := ⟨92040, by norm_num⟩, p := 1189649, hp := Block91904.hp1189649, r := 894124, t := 1056664, hrt := by decide, hc1 := Block91904.hc11189649, hpExp := Block91904.hpExp1189649, ht := by decide },
  { original := ⟨92041, by norm_num⟩, p := 1189651, hp := Block91904.hp1189651, r := 577371, t := 838177, hrt := by decide, hc1 := Block91904.hc11189651, hpExp := Block91904.hpExp1189651, ht := by decide },
  { original := ⟨92042, by norm_num⟩, p := 1189703, hp := Block91904.hp1189703, r := 451559, t := 307968, hrt := by decide, hc1 := Block91904.hc11189703, hpExp := Block91904.hpExp1189703, ht := by decide },
  { original := ⟨92043, by norm_num⟩, p := 1189703, hp := Block91904.hp1189703, r := 775889, t := 993797, hrt := by decide, hc1 := Block91904.hc11189703, hpExp := Block91904.hpExp1189703, ht := by decide },
  { original := ⟨92044, by norm_num⟩, p := 1189703, hp := Block91904.hp1189703, r := 969781, t := 1077641, hrt := by decide, hc1 := Block91904.hc11189703, hpExp := Block91904.hpExp1189703, ht := by decide },
  { original := ⟨92045, by norm_num⟩, p := 1189709, hp := Block91904.hp1189709, r := 830355, t := 706010, hrt := by decide, hc1 := Block91904.hc11189709, hpExp := Block91904.hpExp1189709, ht := by decide },
  { original := ⟨92046, by norm_num⟩, p := 1189751, hp := Block91904.hp1189751, r := 1050902, t := 774467, hrt := by decide, hc1 := Block91904.hc11189751, hpExp := Block91904.hpExp1189751, ht := by decide },
  { original := ⟨92047, by norm_num⟩, p := 1189759, hp := Block91904.hp1189759, r := 371542, t := 697229, hrt := by decide, hc1 := Block91904.hc11189759, hpExp := Block91904.hpExp1189759, ht := by decide },
  { original := ⟨92048, by norm_num⟩, p := 1189763, hp := Block91904.hp1189763, r := 185482, t := 1041069, hrt := by decide, hc1 := Block91904.hc11189763, hpExp := Block91904.hpExp1189763, ht := by decide },
  { original := ⟨92049, by norm_num⟩, p := 1189763, hp := Block91904.hp1189763, r := 1081777, t := 591506, hrt := by decide, hc1 := Block91904.hc11189763, hpExp := Block91904.hpExp1189763, ht := by decide },
  { original := ⟨92050, by norm_num⟩, p := 1189763, hp := Block91904.hp1189763, r := 1115335, t := 746951, hrt := by decide, hc1 := Block91904.hc11189763, hpExp := Block91904.hpExp1189763, ht := by decide },
  { original := ⟨92051, by norm_num⟩, p := 1189801, hp := Block91904.hp1189801, r := 362458, t := 625169, hrt := by decide, hc1 := Block91904.hc11189801, hpExp := Block91904.hpExp1189801, ht := by decide },
  { original := ⟨92052, by norm_num⟩, p := 1189843, hp := Block91904.hp1189843, r := 293890, t := 154169, hrt := by decide, hc1 := Block91904.hc11189843, hpExp := Block91904.hpExp1189843, ht := by decide },
  { original := ⟨92053, by norm_num⟩, p := 1189871, hp := Block91904.hp1189871, r := 509313, t := 47185, hrt := by decide, hc1 := Block91904.hc11189871, hpExp := Block91904.hpExp1189871, ht := by decide },
  { original := ⟨92054, by norm_num⟩, p := 1189879, hp := Block91904.hp1189879, r := 1179886, t := 284223, hrt := by decide, hc1 := Block91904.hc11189879, hpExp := Block91904.hpExp1189879, ht := by decide },
  { original := ⟨92055, by norm_num⟩, p := 1189891, hp := Block91904.hp1189891, r := 490024, t := 65627, hrt := by decide, hc1 := Block91904.hc11189891, hpExp := Block91904.hpExp1189891, ht := by decide },
  { original := ⟨92056, by norm_num⟩, p := 1189907, hp := Block91904.hp1189907, r := 839989, t := 708009, hrt := by decide, hc1 := Block91904.hc11189907, hpExp := Block91904.hpExp1189907, ht := by decide },
  { original := ⟨92057, by norm_num⟩, p := 1189919, hp := Block91904.hp1189919, r := 655632, t := 415426, hrt := by decide, hc1 := Block91904.hc11189919, hpExp := Block91904.hpExp1189919, ht := by decide },
  { original := ⟨92058, by norm_num⟩, p := 1189999, hp := Block91904.hp1189999, r := 1168806, t := 1175435, hrt := by decide, hc1 := Block91904.hc11189999, hpExp := Block91904.hpExp1189999, ht := by decide },
  { original := ⟨92059, by norm_num⟩, p := 1190023, hp := Block91904.hp1190023, r := 293549, t := 540140, hrt := by decide, hc1 := Block91904.hc11190023, hpExp := Block91904.hpExp1190023, ht := by decide },
  { original := ⟨92060, by norm_num⟩, p := 1190023, hp := Block91904.hp1190023, r := 599605, t := 391887, hrt := by decide, hc1 := Block91904.hc11190023, hpExp := Block91904.hpExp1190023, ht := by decide },
  { original := ⟨92061, by norm_num⟩, p := 1190023, hp := Block91904.hp1190023, r := 626686, t := 257996, hrt := by decide, hc1 := Block91904.hc11190023, hpExp := Block91904.hpExp1190023, ht := by decide },
  { original := ⟨92062, by norm_num⟩, p := 1190029, hp := Block91904.hp1190029, r := 412293, t := 458559, hrt := by decide, hc1 := Block91904.hc11190029, hpExp := Block91904.hpExp1190029, ht := by decide },
  { original := ⟨92063, by norm_num⟩, p := 1190041, hp := Block91904.hp1190041, r := 180117, t := 695541, hrt := by decide, hc1 := Block91904.hc11190041, hpExp := Block91904.hpExp1190041, ht := by decide },
  { original := ⟨92064, by norm_num⟩, p := 1190047, hp := Block91904.hp1190047, r := 269663, t := 980886, hrt := by decide, hc1 := Block91904.hc11190047, hpExp := Block91904.hpExp1190047, ht := by decide },
  { original := ⟨92065, by norm_num⟩, p := 1190069, hp := Block91904.hp1190069, r := 1178417, t := 305896, hrt := by decide, hc1 := Block91904.hc11190069, hpExp := Block91904.hpExp1190069, ht := by decide },
  { original := ⟨92066, by norm_num⟩, p := 1190071, hp := Block91904.hp1190071, r := 790977, t := 359043, hrt := by decide, hc1 := Block91904.hc11190071, hpExp := Block91904.hpExp1190071, ht := by decide },
  { original := ⟨92067, by norm_num⟩, p := 1190081, hp := Block91904.hp1190081, r := 70517, t := 408192, hrt := by decide, hc1 := Block91904.hc11190081, hpExp := Block91904.hpExp1190081, ht := by decide },
  { original := ⟨92068, by norm_num⟩, p := 1190143, hp := Block91904.hp1190143, r := 666087, t := 610699, hrt := by decide, hc1 := Block91904.hc11190143, hpExp := Block91904.hpExp1190143, ht := by decide },
  { original := ⟨92069, by norm_num⟩, p := 1190159, hp := Block91904.hp1190159, r := 781074, t := 917113, hrt := by decide, hc1 := Block91904.hc11190159, hpExp := Block91904.hpExp1190159, ht := by decide },
  { original := ⟨92070, by norm_num⟩, p := 1190201, hp := Block91904.hp1190201, r := 23878, t := 645928, hrt := by decide, hc1 := Block91904.hc11190201, hpExp := Block91904.hpExp1190201, ht := by decide },
  { original := ⟨92071, by norm_num⟩, p := 1190201, hp := Block91904.hp1190201, r := 256949, t := 1162319, hrt := by decide, hc1 := Block91904.hc11190201, hpExp := Block91904.hpExp1190201, ht := by decide },
  { original := ⟨92072, by norm_num⟩, p := 1190201, hp := Block91904.hp1190201, r := 562558, t := 572155, hrt := by decide, hc1 := Block91904.hc11190201, hpExp := Block91904.hpExp1190201, ht := by decide },
  { original := ⟨92073, by norm_num⟩, p := 1190237, hp := Block91904.hp1190237, r := 1105324, t := 128604, hrt := by decide, hc1 := Block91904.hc11190237, hpExp := Block91904.hpExp1190237, ht := by decide },
  { original := ⟨92074, by norm_num⟩, p := 1190261, hp := Block91904.hp1190261, r := 311864, t := 450043, hrt := by decide, hc1 := Block91904.hc11190261, hpExp := Block91904.hpExp1190261, ht := by decide },
  { original := ⟨92075, by norm_num⟩, p := 1190263, hp := Block91904.hp1190263, r := 730678, t := 629192, hrt := by decide, hc1 := Block91904.hc11190263, hpExp := Block91904.hpExp1190263, ht := by decide },
  { original := ⟨92076, by norm_num⟩, p := 1190291, hp := Block91904.hp1190291, r := 131841, t := 713093, hrt := by decide, hc1 := Block91904.hc11190291, hpExp := Block91904.hpExp1190291, ht := by decide },
  { original := ⟨92077, by norm_num⟩, p := 1190311, hp := Block91904.hp1190311, r := 508685, t := 1147476, hrt := by decide, hc1 := Block91904.hc11190311, hpExp := Block91904.hpExp1190311, ht := by decide },
  { original := ⟨92078, by norm_num⟩, p := 1190359, hp := Block91904.hp1190359, r := 93836, t := 352675, hrt := by decide, hc1 := Block91904.hc11190359, hpExp := Block91904.hpExp1190359, ht := by decide },
  { original := ⟨92079, by norm_num⟩, p := 1190359, hp := Block91904.hp1190359, r := 330653, t := 393834, hrt := by decide, hc1 := Block91904.hc11190359, hpExp := Block91904.hpExp1190359, ht := by decide },
  { original := ⟨92080, by norm_num⟩, p := 1190359, hp := Block91904.hp1190359, r := 949923, t := 443850, hrt := by decide, hc1 := Block91904.hc11190359, hpExp := Block91904.hpExp1190359, ht := by decide },
  { original := ⟨92081, by norm_num⟩, p := 1190429, hp := Block91904.hp1190429, r := 265873, t := 562262, hrt := by decide, hc1 := Block91904.hc11190429, hpExp := Block91904.hpExp1190429, ht := by decide },
  { original := ⟨92082, by norm_num⟩, p := 1190447, hp := Block91904.hp1190447, r := 1064976, t := 691009, hrt := by decide, hc1 := Block91904.hc11190447, hpExp := Block91904.hpExp1190447, ht := by decide },
  { original := ⟨92083, by norm_num⟩, p := 1190467, hp := Block91904.hp1190467, r := 253541, t := 57033, hrt := by decide, hc1 := Block91904.hc11190467, hpExp := Block91904.hpExp1190467, ht := by decide },
  { original := ⟨92084, by norm_num⟩, p := 1190473, hp := Block91904.hp1190473, r := 636291, t := 239828, hrt := by decide, hc1 := Block91904.hc11190473, hpExp := Block91904.hpExp1190473, ht := by decide },
  { original := ⟨92085, by norm_num⟩, p := 1190489, hp := Block91904.hp1190489, r := 12764, t := 1054304, hrt := by decide, hc1 := Block91904.hc11190489, hpExp := Block91904.hpExp1190489, ht := by decide },
  { original := ⟨92086, by norm_num⟩, p := 1190489, hp := Block91904.hp1190489, r := 142083, t := 641559, hrt := by decide, hc1 := Block91904.hc11190489, hpExp := Block91904.hpExp1190489, ht := by decide },
  { original := ⟨92087, by norm_num⟩, p := 1190489, hp := Block91904.hp1190489, r := 793203, t := 685115, hrt := by decide, hc1 := Block91904.hc11190489, hpExp := Block91904.hpExp1190489, ht := by decide },
  { original := ⟨92088, by norm_num⟩, p := 1190509, hp := Block91904.hp1190509, r := 256602, t := 850338, hrt := by decide, hc1 := Block91904.hc11190509, hpExp := Block91904.hpExp1190509, ht := by decide },
  { original := ⟨92089, by norm_num⟩, p := 1190513, hp := Block91904.hp1190513, r := 591006, t := 774031, hrt := by decide, hc1 := Block91904.hc11190513, hpExp := Block91904.hpExp1190513, ht := by decide },
  { original := ⟨92090, by norm_num⟩, p := 1190573, hp := Block91904.hp1190573, r := 617112, t := 710058, hrt := by decide, hc1 := Block91904.hc11190573, hpExp := Block91904.hpExp1190573, ht := by decide },
  { original := ⟨92091, by norm_num⟩, p := 1190587, hp := Block91904.hp1190587, r := 676839, t := 1009598, hrt := by decide, hc1 := Block91904.hc11190587, hpExp := Block91904.hpExp1190587, ht := by decide },
  { original := ⟨92092, by norm_num⟩, p := 1190591, hp := Block91904.hp1190591, r := 745785, t := 1109790, hrt := by decide, hc1 := Block91904.hc11190591, hpExp := Block91904.hpExp1190591, ht := by decide },
  { original := ⟨92093, by norm_num⟩, p := 1190611, hp := Block91904.hp1190611, r := 804774, t := 412740, hrt := by decide, hc1 := Block91904.hc11190611, hpExp := Block91904.hpExp1190611, ht := by decide },
  { original := ⟨92094, by norm_num⟩, p := 1190633, hp := Block91904.hp1190633, r := 1062900, t := 965347, hrt := by decide, hc1 := Block91904.hc11190633, hpExp := Block91904.hpExp1190633, ht := by decide },
  { original := ⟨92095, by norm_num⟩, p := 1190639, hp := Block91904.hp1190639, r := 1174485, t := 96021, hrt := by decide, hc1 := Block91904.hc11190639, hpExp := Block91904.hpExp1190639, ht := by decide },
  { original := ⟨92096, by norm_num⟩, p := 1190647, hp := Block91904.hp1190647, r := 658525, t := 83779, hrt := by decide, hc1 := Block91904.hc11190647, hpExp := Block91904.hpExp1190647, ht := by decide },
  { original := ⟨92097, by norm_num⟩, p := 1190671, hp := Block91904.hp1190671, r := 105952, t := 386466, hrt := by decide, hc1 := Block91904.hc11190671, hpExp := Block91904.hpExp1190671, ht := by decide },
  { original := ⟨92098, by norm_num⟩, p := 1190671, hp := Block91904.hp1190671, r := 147706, t := 432033, hrt := by decide, hc1 := Block91904.hc11190671, hpExp := Block91904.hpExp1190671, ht := by decide },
  { original := ⟨92099, by norm_num⟩, p := 1190671, hp := Block91904.hp1190671, r := 287027, t := 372172, hrt := by decide, hc1 := Block91904.hc11190671, hpExp := Block91904.hpExp1190671, ht := by decide },
  { original := ⟨92100, by norm_num⟩, p := 1190701, hp := Block91904.hp1190701, r := 718202, t := 512317, hrt := by decide, hc1 := Block91904.hc11190701, hpExp := Block91904.hpExp1190701, ht := by decide },
  { original := ⟨92101, by norm_num⟩, p := 1190723, hp := Block91904.hp1190723, r := 127630, t := 337109, hrt := by decide, hc1 := Block91904.hc11190723, hpExp := Block91904.hpExp1190723, ht := by decide },
  { original := ⟨92102, by norm_num⟩, p := 1190737, hp := Block91904.hp1190737, r := 326153, t := 725875, hrt := by decide, hc1 := Block91904.hc11190737, hpExp := Block91904.hpExp1190737, ht := by decide },
  { original := ⟨92103, by norm_num⟩, p := 1190737, hp := Block91904.hp1190737, r := 726195, t := 1180269, hrt := by decide, hc1 := Block91904.hc11190737, hpExp := Block91904.hpExp1190737, ht := by decide },
  { original := ⟨92104, by norm_num⟩, p := 1190737, hp := Block91904.hp1190737, r := 969732, t := 475330, hrt := by decide, hc1 := Block91904.hc11190737, hpExp := Block91904.hpExp1190737, ht := by decide },
  { original := ⟨92105, by norm_num⟩, p := 1190743, hp := Block91904.hp1190743, r := 933435, t := 708283, hrt := by decide, hc1 := Block91904.hc11190743, hpExp := Block91904.hpExp1190743, ht := by decide },
  { original := ⟨92106, by norm_num⟩, p := 1190753, hp := Block91904.hp1190753, r := 233831, t := 496840, hrt := by decide, hc1 := Block91904.hc11190753, hpExp := Block91904.hpExp1190753, ht := by decide },
  { original := ⟨92107, by norm_num⟩, p := 1190773, hp := Block91904.hp1190773, r := 232824, t := 75677, hrt := by decide, hc1 := Block91904.hc11190773, hpExp := Block91904.hpExp1190773, ht := by decide },
  { original := ⟨92108, by norm_num⟩, p := 1190789, hp := Block91904.hp1190789, r := 6706, t := 539232, hrt := by decide, hc1 := Block91904.hc11190789, hpExp := Block91904.hpExp1190789, ht := by decide },
  { original := ⟨92109, by norm_num⟩, p := 1190807, hp := Block91904.hp1190807, r := 1174044, t := 277661, hrt := by decide, hc1 := Block91904.hc11190807, hpExp := Block91904.hpExp1190807, ht := by decide },
  { original := ⟨92110, by norm_num⟩, p := 1190809, hp := Block91904.hp1190809, r := 658635, t := 745611, hrt := by decide, hc1 := Block91904.hc11190809, hpExp := Block91904.hpExp1190809, ht := by decide },
  { original := ⟨92111, by norm_num⟩, p := 1190809, hp := Block91904.hp1190809, r := 961432, t := 92766, hrt := by decide, hc1 := Block91904.hc11190809, hpExp := Block91904.hpExp1190809, ht := by decide },
  { original := ⟨92112, by norm_num⟩, p := 1190809, hp := Block91904.hp1190809, r := 980941, t := 352432, hrt := by decide, hc1 := Block91904.hc11190809, hpExp := Block91904.hpExp1190809, ht := by decide },
  { original := ⟨92113, by norm_num⟩, p := 1190831, hp := Block91904.hp1190831, r := 251497, t := 539953, hrt := by decide, hc1 := Block91904.hc11190831, hpExp := Block91904.hpExp1190831, ht := by decide },
  { original := ⟨92114, by norm_num⟩, p := 1190831, hp := Block91904.hp1190831, r := 410035, t := 521119, hrt := by decide, hc1 := Block91904.hc11190831, hpExp := Block91904.hpExp1190831, ht := by decide },
  { original := ⟨92115, by norm_num⟩, p := 1190831, hp := Block91904.hp1190831, r := 689921, t := 129759, hrt := by decide, hc1 := Block91904.hc11190831, hpExp := Block91904.hpExp1190831, ht := by decide },
  { original := ⟨92116, by norm_num⟩, p := 1190851, hp := Block91904.hp1190851, r := 862377, t := 633020, hrt := by decide, hc1 := Block91904.hc11190851, hpExp := Block91904.hpExp1190851, ht := by decide },
  { original := ⟨92117, by norm_num⟩, p := 1190873, hp := Block91904.hp1190873, r := 1067043, t := 1022869, hrt := by decide, hc1 := Block91904.hc11190873, hpExp := Block91904.hpExp1190873, ht := by decide },
  { original := ⟨92118, by norm_num⟩, p := 1190897, hp := Block91904.hp1190897, r := 685990, t := 516282, hrt := by decide, hc1 := Block91904.hc11190897, hpExp := Block91904.hpExp1190897, ht := by decide },
  { original := ⟨92119, by norm_num⟩, p := 1190923, hp := Block91904.hp1190923, r := 33276, t := 391573, hrt := by decide, hc1 := Block91904.hc11190923, hpExp := Block91904.hpExp1190923, ht := by decide },
  { original := ⟨92120, by norm_num⟩, p := 1190951, hp := Block91904.hp1190951, r := 1001830, t := 522565, hrt := by decide, hc1 := Block91904.hc11190951, hpExp := Block91904.hpExp1190951, ht := by decide },
  { original := ⟨92121, by norm_num⟩, p := 1190953, hp := Block91904.hp1190953, r := 827340, t := 654545, hrt := by decide, hc1 := Block91904.hc11190953, hpExp := Block91904.hpExp1190953, ht := by decide },
  { original := ⟨92122, by norm_num⟩, p := 1190983, hp := Block91904.hp1190983, r := 900933, t := 761949, hrt := by decide, hc1 := Block91904.hc11190983, hpExp := Block91904.hpExp1190983, ht := by decide },
  { original := ⟨92123, by norm_num⟩, p := 1191013, hp := Block91904.hp1191013, r := 984709, t := 682421, hrt := by decide, hc1 := Block91904.hc11191013, hpExp := Block91904.hpExp1191013, ht := by decide },
  { original := ⟨92124, by norm_num⟩, p := 1191031, hp := Block91904.hp1191031, r := 919306, t := 814188, hrt := by decide, hc1 := Block91904.hc11191031, hpExp := Block91904.hpExp1191031, ht := by decide },
  { original := ⟨92125, by norm_num⟩, p := 1191077, hp := Block91904.hp1191077, r := 935064, t := 718578, hrt := by decide, hc1 := Block91904.hc11191077, hpExp := Block91904.hpExp1191077, ht := by decide },
  { original := ⟨92126, by norm_num⟩, p := 1191079, hp := Block91904.hp1191079, r := 700771, t := 54712, hrt := by decide, hc1 := Block91904.hc11191079, hpExp := Block91904.hpExp1191079, ht := by decide },
  { original := ⟨92127, by norm_num⟩, p := 1191079, hp := Block91904.hp1191079, r := 728240, t := 869658, hrt := by decide, hc1 := Block91904.hc11191079, hpExp := Block91904.hpExp1191079, ht := by decide },
  { original := ⟨92128, by norm_num⟩, p := 1191079, hp := Block91904.hp1191079, r := 912961, t := 266709, hrt := by decide, hc1 := Block91904.hc11191079, hpExp := Block91904.hpExp1191079, ht := by decide },
  { original := ⟨92129, by norm_num⟩, p := 1191089, hp := Block91904.hp1191089, r := 587711, t := 947447, hrt := by decide, hc1 := Block91904.hc11191089, hpExp := Block91904.hpExp1191089, ht := by decide },
  { original := ⟨92130, by norm_num⟩, p := 1191097, hp := Block91904.hp1191097, r := 188395, t := 338548, hrt := by decide, hc1 := Block91904.hc11191097, hpExp := Block91904.hpExp1191097, ht := by decide },
  { original := ⟨92131, by norm_num⟩, p := 1191097, hp := Block91904.hp1191097, r := 1035108, t := 507287, hrt := by decide, hc1 := Block91904.hc11191097, hpExp := Block91904.hpExp1191097, ht := by decide },
  { original := ⟨92132, by norm_num⟩, p := 1191097, hp := Block91904.hp1191097, r := 1122239, t := 345262, hrt := by decide, hc1 := Block91904.hc11191097, hpExp := Block91904.hpExp1191097, ht := by decide },
  { original := ⟨92133, by norm_num⟩, p := 1191103, hp := Block91904.hp1191103, r := 729540, t := 130539, hrt := by decide, hc1 := Block91904.hc11191103, hpExp := Block91904.hpExp1191103, ht := by decide },
  { original := ⟨92134, by norm_num⟩, p := 1191107, hp := Block91904.hp1191107, r := 435385, t := 691196, hrt := by decide, hc1 := Block91904.hc11191107, hpExp := Block91904.hpExp1191107, ht := by decide },
  { original := ⟨92135, by norm_num⟩, p := 1191119, hp := Block91904.hp1191119, r := 185417, t := 944601, hrt := by decide, hc1 := Block91904.hc11191119, hpExp := Block91904.hpExp1191119, ht := by decide },
  { original := ⟨92136, by norm_num⟩, p := 1191119, hp := Block91904.hp1191119, r := 399248, t := 764390, hrt := by decide, hc1 := Block91904.hc11191119, hpExp := Block91904.hpExp1191119, ht := by decide },
  { original := ⟨92137, by norm_num⟩, p := 1191119, hp := Block91904.hp1191119, r := 809069, t := 673247, hrt := by decide, hc1 := Block91904.hc11191119, hpExp := Block91904.hpExp1191119, ht := by decide },
  { original := ⟨92138, by norm_num⟩, p := 1191131, hp := Block91904.hp1191131, r := 449422, t := 773107, hrt := by decide, hc1 := Block91904.hc11191131, hpExp := Block91904.hpExp1191131, ht := by decide },
  { original := ⟨92139, by norm_num⟩, p := 1191149, hp := Block91904.hp1191149, r := 134109, t := 1046574, hrt := by decide, hc1 := Block91904.hc11191149, hpExp := Block91904.hpExp1191149, ht := by decide },
  { original := ⟨92140, by norm_num⟩, p := 1191149, hp := Block91904.hp1191149, r := 693901, t := 909686, hrt := by decide, hc1 := Block91904.hc11191149, hpExp := Block91904.hpExp1191149, ht := by decide },
  { original := ⟨92141, by norm_num⟩, p := 1191149, hp := Block91904.hp1191149, r := 1180140, t := 426038, hrt := by decide, hc1 := Block91904.hc11191149, hpExp := Block91904.hpExp1191149, ht := by decide },
  { original := ⟨92142, by norm_num⟩, p := 1191163, hp := Block91904.hp1191163, r := 516144, t := 123744, hrt := by decide, hc1 := Block91904.hc11191163, hpExp := Block91904.hpExp1191163, ht := by decide },
  { original := ⟨92143, by norm_num⟩, p := 1191221, hp := Block91904.hp1191221, r := 766575, t := 70954, hrt := by decide, hc1 := Block91904.hc11191221, hpExp := Block91904.hpExp1191221, ht := by decide },
  { original := ⟨92144, by norm_num⟩, p := 1191247, hp := Block91904.hp1191247, r := 244264, t := 595126, hrt := by decide, hc1 := Block91904.hc11191247, hpExp := Block91904.hpExp1191247, ht := by decide },
  { original := ⟨92145, by norm_num⟩, p := 1191277, hp := Block91904.hp1191277, r := 985270, t := 235634, hrt := by decide, hc1 := Block91904.hc11191277, hpExp := Block91904.hpExp1191277, ht := by decide },
  { original := ⟨92146, by norm_num⟩, p := 1191283, hp := Block91904.hp1191283, r := 335404, t := 614938, hrt := by decide, hc1 := Block91904.hc11191283, hpExp := Block91904.hpExp1191283, ht := by decide },
  { original := ⟨92147, by norm_num⟩, p := 1191353, hp := Block91904.hp1191353, r := 371130, t := 1068862, hrt := by decide, hc1 := Block91904.hc11191353, hpExp := Block91904.hpExp1191353, ht := by decide },
  { original := ⟨92148, by norm_num⟩, p := 1191353, hp := Block91904.hp1191353, r := 437414, t := 622299, hrt := by decide, hc1 := Block91904.hc11191353, hpExp := Block91904.hpExp1191353, ht := by decide },
  { original := ⟨92149, by norm_num⟩, p := 1191353, hp := Block91904.hp1191353, r := 1174781, t := 691545, hrt := by decide, hc1 := Block91904.hc11191353, hpExp := Block91904.hpExp1191353, ht := by decide },
  { original := ⟨92150, by norm_num⟩, p := 1191373, hp := Block91904.hp1191373, r := 289926, t := 1000463, hrt := by decide, hc1 := Block91904.hc11191373, hpExp := Block91904.hpExp1191373, ht := by decide },
  { original := ⟨92151, by norm_num⟩, p := 1191409, hp := Block91904.hp1191409, r := 337326, t := 1117987, hrt := by decide, hc1 := Block91904.hc11191409, hpExp := Block91904.hpExp1191409, ht := by decide },
  { original := ⟨92152, by norm_num⟩, p := 1191439, hp := Block91904.hp1191439, r := 334813, t := 806690, hrt := by decide, hc1 := Block91904.hc11191439, hpExp := Block91904.hpExp1191439, ht := by decide },
  { original := ⟨92153, by norm_num⟩, p := 1191481, hp := Block91904.hp1191481, r := 556737, t := 780513, hrt := by decide, hc1 := Block91904.hc11191481, hpExp := Block91904.hpExp1191481, ht := by decide },
  { original := ⟨92154, by norm_num⟩, p := 1191529, hp := Block91904.hp1191529, r := 745877, t := 392903, hrt := by decide, hc1 := Block91904.hc11191529, hpExp := Block91904.hpExp1191529, ht := by decide },
  { original := ⟨92155, by norm_num⟩, p := 1191539, hp := Block91904.hp1191539, r := 355173, t := 914794, hrt := by decide, hc1 := Block91904.hc11191539, hpExp := Block91904.hpExp1191539, ht := by decide },
  { original := ⟨92156, by norm_num⟩, p := 1191559, hp := Block91904.hp1191559, r := 348352, t := 759130, hrt := by decide, hc1 := Block91904.hc11191559, hpExp := Block91904.hpExp1191559, ht := by decide },
  { original := ⟨92157, by norm_num⟩, p := 1191559, hp := Block91904.hp1191559, r := 379689, t := 999269, hrt := by decide, hc1 := Block91904.hc11191559, hpExp := Block91904.hpExp1191559, ht := by decide },
  { original := ⟨92158, by norm_num⟩, p := 1191559, hp := Block91904.hp1191559, r := 527623, t := 624719, hrt := by decide, hc1 := Block91904.hc11191559, hpExp := Block91904.hpExp1191559, ht := by decide },
  { original := ⟨92159, by norm_num⟩, p := 1191563, hp := Block91904.hp1191563, r := 857878, t := 1106705, hrt := by decide, hc1 := Block91904.hc11191563, hpExp := Block91904.hpExp1191563, ht := by decide },
  { original := ⟨92160, by norm_num⟩, p := 1191577, hp := Block91904.hp1191577, r := 254460, t := 187441, hrt := by decide, hc1 := Block91904.hc11191577, hpExp := Block91904.hpExp1191577, ht := by decide },
  { original := ⟨92161, by norm_num⟩, p := 1191577, hp := Block91904.hp1191577, r := 584298, t := 312283, hrt := by decide, hc1 := Block91904.hc11191577, hpExp := Block91904.hpExp1191577, ht := by decide },
  { original := ⟨92162, by norm_num⟩, p := 1191577, hp := Block91904.hp1191577, r := 1142280, t := 691853, hrt := by decide, hc1 := Block91904.hc11191577, hpExp := Block91904.hpExp1191577, ht := by decide },
  { original := ⟨92163, by norm_num⟩, p := 1191601, hp := Block91904.hp1191601, r := 856138, t := 1112330, hrt := by decide, hc1 := Block91904.hc11191601, hpExp := Block91904.hpExp1191601, ht := by decide },
  { original := ⟨92164, by norm_num⟩, p := 1191601, hp := Block91904.hp1191601, r := 1006137, t := 722909, hrt := by decide, hc1 := Block91904.hc11191601, hpExp := Block91904.hpExp1191601, ht := by decide },
  { original := ⟨92165, by norm_num⟩, p := 1191601, hp := Block91904.hp1191601, r := 1091776, t := 547963, hrt := by decide, hc1 := Block91904.hc11191601, hpExp := Block91904.hpExp1191601, ht := by decide },
  { original := ⟨92166, by norm_num⟩, p := 1191613, hp := Block91904.hp1191613, r := 1145671, t := 508615, hrt := by decide, hc1 := Block91904.hc11191613, hpExp := Block91904.hpExp1191613, ht := by decide },
  { original := ⟨92167, by norm_num⟩, p := 1191679, hp := Block91904.hp1191679, r := 1026631, t := 774563, hrt := by decide, hc1 := Block91904.hc11191679, hpExp := Block91904.hpExp1191679, ht := by decide },
  { original := ⟨92168, by norm_num⟩, p := 1191691, hp := Block91904.hp1191691, r := 384486, t := 1093432, hrt := by decide, hc1 := Block91904.hc11191691, hpExp := Block91904.hpExp1191691, ht := by decide },
  { original := ⟨92169, by norm_num⟩, p := 1191703, hp := Block91904.hp1191703, r := 118374, t := 615971, hrt := by decide, hc1 := Block91904.hc11191703, hpExp := Block91904.hpExp1191703, ht := by decide },
  { original := ⟨92170, by norm_num⟩, p := 1191719, hp := Block91904.hp1191719, r := 16342, t := 659434, hrt := by decide, hc1 := Block91904.hc11191719, hpExp := Block91904.hpExp1191719, ht := by decide },
  { original := ⟨92171, by norm_num⟩, p := 1191719, hp := Block91904.hp1191719, r := 187562, t := 987110, hrt := by decide, hc1 := Block91904.hc11191719, hpExp := Block91904.hpExp1191719, ht := by decide },
  { original := ⟨92172, by norm_num⟩, p := 1191719, hp := Block91904.hp1191719, r := 803789, t := 736894, hrt := by decide, hc1 := Block91904.hc11191719, hpExp := Block91904.hpExp1191719, ht := by decide },
  { original := ⟨92173, by norm_num⟩, p := 1191727, hp := Block91904.hp1191727, r := 717359, t := 576592, hrt := by decide, hc1 := Block91904.hc11191727, hpExp := Block91904.hpExp1191727, ht := by decide },
  { original := ⟨92174, by norm_num⟩, p := 1191739, hp := Block91904.hp1191739, r := 668313, t := 1141455, hrt := by decide, hc1 := Block91904.hc11191739, hpExp := Block91904.hpExp1191739, ht := by decide },
  { original := ⟨92175, by norm_num⟩, p := 1191739, hp := Block91904.hp1191739, r := 876225, t := 1098760, hrt := by decide, hc1 := Block91904.hc11191739, hpExp := Block91904.hpExp1191739, ht := by decide },
  { original := ⟨92176, by norm_num⟩, p := 1191739, hp := Block91904.hp1191739, r := 1124258, t := 143263, hrt := by decide, hc1 := Block91904.hc11191739, hpExp := Block91904.hpExp1191739, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime91904 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert91904 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert91904_original : CertSeq 91904 cert91904 := by intro i; fin_cases i <;> rfl

theorem cert91904_rawRoot (i : Fin 256) : rawEval (cert91904 i).p (cert91904 i).r = 0 := by
  exact cert_rawRoot (cert91904 i)

@[simp] theorem prime91904_absNorm (i : Fin 256) :
    (prime91904 i).asIdeal.absNorm = (cert91904 i).p := by
  simp [prime91904]

@[simp] theorem prime91904_inertiaDeg (i : Fin 256) :
    (prime91904 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime91904]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert91904_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert91904_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91904_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime91904_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
