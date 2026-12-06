import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block35328
theorem hp420613 : Nat.Prime 420613 := by norm_num
theorem hc1420613 : (K28Cubic.c1 : ZMod 420613) ≠ 0 := by decide
theorem hpExp420613 : ¬ 420613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420671 : Nat.Prime 420671 := by norm_num
theorem hc1420671 : (K28Cubic.c1 : ZMod 420671) ≠ 0 := by decide
theorem hpExp420671 : ¬ 420671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420677 : Nat.Prime 420677 := by norm_num
theorem hc1420677 : (K28Cubic.c1 : ZMod 420677) ≠ 0 := by decide
theorem hpExp420677 : ¬ 420677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420691 : Nat.Prime 420691 := by norm_num
theorem hc1420691 : (K28Cubic.c1 : ZMod 420691) ≠ 0 := by decide
theorem hpExp420691 : ¬ 420691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420737 : Nat.Prime 420737 := by norm_num
theorem hc1420737 : (K28Cubic.c1 : ZMod 420737) ≠ 0 := by decide
theorem hpExp420737 : ¬ 420737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420769 : Nat.Prime 420769 := by norm_num
theorem hc1420769 : (K28Cubic.c1 : ZMod 420769) ≠ 0 := by decide
theorem hpExp420769 : ¬ 420769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420779 : Nat.Prime 420779 := by norm_num
theorem hc1420779 : (K28Cubic.c1 : ZMod 420779) ≠ 0 := by decide
theorem hpExp420779 : ¬ 420779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420781 : Nat.Prime 420781 := by norm_num
theorem hc1420781 : (K28Cubic.c1 : ZMod 420781) ≠ 0 := by decide
theorem hpExp420781 : ¬ 420781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420851 : Nat.Prime 420851 := by norm_num
theorem hc1420851 : (K28Cubic.c1 : ZMod 420851) ≠ 0 := by decide
theorem hpExp420851 : ¬ 420851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420859 : Nat.Prime 420859 := by norm_num
theorem hc1420859 : (K28Cubic.c1 : ZMod 420859) ≠ 0 := by decide
theorem hpExp420859 : ¬ 420859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420929 : Nat.Prime 420929 := by norm_num
theorem hc1420929 : (K28Cubic.c1 : ZMod 420929) ≠ 0 := by decide
theorem hpExp420929 : ¬ 420929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420941 : Nat.Prime 420941 := by norm_num
theorem hc1420941 : (K28Cubic.c1 : ZMod 420941) ≠ 0 := by decide
theorem hpExp420941 : ¬ 420941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420967 : Nat.Prime 420967 := by norm_num
theorem hc1420967 : (K28Cubic.c1 : ZMod 420967) ≠ 0 := by decide
theorem hpExp420967 : ¬ 420967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420977 : Nat.Prime 420977 := by norm_num
theorem hc1420977 : (K28Cubic.c1 : ZMod 420977) ≠ 0 := by decide
theorem hpExp420977 : ¬ 420977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp420997 : Nat.Prime 420997 := by norm_num
theorem hc1420997 : (K28Cubic.c1 : ZMod 420997) ≠ 0 := by decide
theorem hpExp420997 : ¬ 420997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 420997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421009 : Nat.Prime 421009 := by norm_num
theorem hc1421009 : (K28Cubic.c1 : ZMod 421009) ≠ 0 := by decide
theorem hpExp421009 : ¬ 421009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421019 : Nat.Prime 421019 := by norm_num
theorem hc1421019 : (K28Cubic.c1 : ZMod 421019) ≠ 0 := by decide
theorem hpExp421019 : ¬ 421019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421037 : Nat.Prime 421037 := by norm_num
theorem hc1421037 : (K28Cubic.c1 : ZMod 421037) ≠ 0 := by decide
theorem hpExp421037 : ¬ 421037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421049 : Nat.Prime 421049 := by norm_num
theorem hc1421049 : (K28Cubic.c1 : ZMod 421049) ≠ 0 := by decide
theorem hpExp421049 : ¬ 421049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421081 : Nat.Prime 421081 := by norm_num
theorem hc1421081 : (K28Cubic.c1 : ZMod 421081) ≠ 0 := by decide
theorem hpExp421081 : ¬ 421081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421093 : Nat.Prime 421093 := by norm_num
theorem hc1421093 : (K28Cubic.c1 : ZMod 421093) ≠ 0 := by decide
theorem hpExp421093 : ¬ 421093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421121 : Nat.Prime 421121 := by norm_num
theorem hc1421121 : (K28Cubic.c1 : ZMod 421121) ≠ 0 := by decide
theorem hpExp421121 : ¬ 421121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421123 : Nat.Prime 421123 := by norm_num
theorem hc1421123 : (K28Cubic.c1 : ZMod 421123) ≠ 0 := by decide
theorem hpExp421123 : ¬ 421123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421133 : Nat.Prime 421133 := by norm_num
theorem hc1421133 : (K28Cubic.c1 : ZMod 421133) ≠ 0 := by decide
theorem hpExp421133 : ¬ 421133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421159 : Nat.Prime 421159 := by norm_num
theorem hc1421159 : (K28Cubic.c1 : ZMod 421159) ≠ 0 := by decide
theorem hpExp421159 : ¬ 421159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421163 : Nat.Prime 421163 := by norm_num
theorem hc1421163 : (K28Cubic.c1 : ZMod 421163) ≠ 0 := by decide
theorem hpExp421163 : ¬ 421163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421177 : Nat.Prime 421177 := by norm_num
theorem hc1421177 : (K28Cubic.c1 : ZMod 421177) ≠ 0 := by decide
theorem hpExp421177 : ¬ 421177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421181 : Nat.Prime 421181 := by norm_num
theorem hc1421181 : (K28Cubic.c1 : ZMod 421181) ≠ 0 := by decide
theorem hpExp421181 : ¬ 421181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421189 : Nat.Prime 421189 := by norm_num
theorem hc1421189 : (K28Cubic.c1 : ZMod 421189) ≠ 0 := by decide
theorem hpExp421189 : ¬ 421189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421207 : Nat.Prime 421207 := by norm_num
theorem hc1421207 : (K28Cubic.c1 : ZMod 421207) ≠ 0 := by decide
theorem hpExp421207 : ¬ 421207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421273 : Nat.Prime 421273 := by norm_num
theorem hc1421273 : (K28Cubic.c1 : ZMod 421273) ≠ 0 := by decide
theorem hpExp421273 : ¬ 421273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421339 : Nat.Prime 421339 := by norm_num
theorem hc1421339 : (K28Cubic.c1 : ZMod 421339) ≠ 0 := by decide
theorem hpExp421339 : ¬ 421339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421361 : Nat.Prime 421361 := by norm_num
theorem hc1421361 : (K28Cubic.c1 : ZMod 421361) ≠ 0 := by decide
theorem hpExp421361 : ¬ 421361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421397 : Nat.Prime 421397 := by norm_num
theorem hc1421397 : (K28Cubic.c1 : ZMod 421397) ≠ 0 := by decide
theorem hpExp421397 : ¬ 421397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421409 : Nat.Prime 421409 := by norm_num
theorem hc1421409 : (K28Cubic.c1 : ZMod 421409) ≠ 0 := by decide
theorem hpExp421409 : ¬ 421409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421417 : Nat.Prime 421417 := by norm_num
theorem hc1421417 : (K28Cubic.c1 : ZMod 421417) ≠ 0 := by decide
theorem hpExp421417 : ¬ 421417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421423 : Nat.Prime 421423 := by norm_num
theorem hc1421423 : (K28Cubic.c1 : ZMod 421423) ≠ 0 := by decide
theorem hpExp421423 : ¬ 421423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421433 : Nat.Prime 421433 := by norm_num
theorem hc1421433 : (K28Cubic.c1 : ZMod 421433) ≠ 0 := by decide
theorem hpExp421433 : ¬ 421433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421459 : Nat.Prime 421459 := by norm_num
theorem hc1421459 : (K28Cubic.c1 : ZMod 421459) ≠ 0 := by decide
theorem hpExp421459 : ¬ 421459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421469 : Nat.Prime 421469 := by norm_num
theorem hc1421469 : (K28Cubic.c1 : ZMod 421469) ≠ 0 := by decide
theorem hpExp421469 : ¬ 421469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421483 : Nat.Prime 421483 := by norm_num
theorem hc1421483 : (K28Cubic.c1 : ZMod 421483) ≠ 0 := by decide
theorem hpExp421483 : ¬ 421483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421493 : Nat.Prime 421493 := by norm_num
theorem hc1421493 : (K28Cubic.c1 : ZMod 421493) ≠ 0 := by decide
theorem hpExp421493 : ¬ 421493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421607 : Nat.Prime 421607 := by norm_num
theorem hc1421607 : (K28Cubic.c1 : ZMod 421607) ≠ 0 := by decide
theorem hpExp421607 : ¬ 421607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421609 : Nat.Prime 421609 := by norm_num
theorem hc1421609 : (K28Cubic.c1 : ZMod 421609) ≠ 0 := by decide
theorem hpExp421609 : ¬ 421609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421633 : Nat.Prime 421633 := by norm_num
theorem hc1421633 : (K28Cubic.c1 : ZMod 421633) ≠ 0 := by decide
theorem hpExp421633 : ¬ 421633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421643 : Nat.Prime 421643 := by norm_num
theorem hc1421643 : (K28Cubic.c1 : ZMod 421643) ≠ 0 := by decide
theorem hpExp421643 : ¬ 421643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421657 : Nat.Prime 421657 := by norm_num
theorem hc1421657 : (K28Cubic.c1 : ZMod 421657) ≠ 0 := by decide
theorem hpExp421657 : ¬ 421657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421691 : Nat.Prime 421691 := by norm_num
theorem hc1421691 : (K28Cubic.c1 : ZMod 421691) ≠ 0 := by decide
theorem hpExp421691 : ¬ 421691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421697 : Nat.Prime 421697 := by norm_num
theorem hc1421697 : (K28Cubic.c1 : ZMod 421697) ≠ 0 := by decide
theorem hpExp421697 : ¬ 421697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421699 : Nat.Prime 421699 := by norm_num
theorem hc1421699 : (K28Cubic.c1 : ZMod 421699) ≠ 0 := by decide
theorem hpExp421699 : ¬ 421699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421703 : Nat.Prime 421703 := by norm_num
theorem hc1421703 : (K28Cubic.c1 : ZMod 421703) ≠ 0 := by decide
theorem hpExp421703 : ¬ 421703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421709 : Nat.Prime 421709 := by norm_num
theorem hc1421709 : (K28Cubic.c1 : ZMod 421709) ≠ 0 := by decide
theorem hpExp421709 : ¬ 421709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421711 : Nat.Prime 421711 := by norm_num
theorem hc1421711 : (K28Cubic.c1 : ZMod 421711) ≠ 0 := by decide
theorem hpExp421711 : ¬ 421711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421717 : Nat.Prime 421717 := by norm_num
theorem hc1421717 : (K28Cubic.c1 : ZMod 421717) ≠ 0 := by decide
theorem hpExp421717 : ¬ 421717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421727 : Nat.Prime 421727 := by norm_num
theorem hc1421727 : (K28Cubic.c1 : ZMod 421727) ≠ 0 := by decide
theorem hpExp421727 : ¬ 421727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421739 : Nat.Prime 421739 := by norm_num
theorem hc1421739 : (K28Cubic.c1 : ZMod 421739) ≠ 0 := by decide
theorem hpExp421739 : ¬ 421739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421783 : Nat.Prime 421783 := by norm_num
theorem hc1421783 : (K28Cubic.c1 : ZMod 421783) ≠ 0 := by decide
theorem hpExp421783 : ¬ 421783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421801 : Nat.Prime 421801 := by norm_num
theorem hc1421801 : (K28Cubic.c1 : ZMod 421801) ≠ 0 := by decide
theorem hpExp421801 : ¬ 421801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421847 : Nat.Prime 421847 := by norm_num
theorem hc1421847 : (K28Cubic.c1 : ZMod 421847) ≠ 0 := by decide
theorem hpExp421847 : ¬ 421847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421891 : Nat.Prime 421891 := by norm_num
theorem hc1421891 : (K28Cubic.c1 : ZMod 421891) ≠ 0 := by decide
theorem hpExp421891 : ¬ 421891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421907 : Nat.Prime 421907 := by norm_num
theorem hc1421907 : (K28Cubic.c1 : ZMod 421907) ≠ 0 := by decide
theorem hpExp421907 : ¬ 421907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421943 : Nat.Prime 421943 := by norm_num
theorem hc1421943 : (K28Cubic.c1 : ZMod 421943) ≠ 0 := by decide
theorem hpExp421943 : ¬ 421943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421973 : Nat.Prime 421973 := by norm_num
theorem hc1421973 : (K28Cubic.c1 : ZMod 421973) ≠ 0 := by decide
theorem hpExp421973 : ¬ 421973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp421987 : Nat.Prime 421987 := by norm_num
theorem hc1421987 : (K28Cubic.c1 : ZMod 421987) ≠ 0 := by decide
theorem hpExp421987 : ¬ 421987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422029 : Nat.Prime 422029 := by norm_num
theorem hc1422029 : (K28Cubic.c1 : ZMod 422029) ≠ 0 := by decide
theorem hpExp422029 : ¬ 422029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422041 : Nat.Prime 422041 := by norm_num
theorem hc1422041 : (K28Cubic.c1 : ZMod 422041) ≠ 0 := by decide
theorem hpExp422041 : ¬ 422041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422057 : Nat.Prime 422057 := by norm_num
theorem hc1422057 : (K28Cubic.c1 : ZMod 422057) ≠ 0 := by decide
theorem hpExp422057 : ¬ 422057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422063 : Nat.Prime 422063 := by norm_num
theorem hc1422063 : (K28Cubic.c1 : ZMod 422063) ≠ 0 := by decide
theorem hpExp422063 : ¬ 422063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422069 : Nat.Prime 422069 := by norm_num
theorem hc1422069 : (K28Cubic.c1 : ZMod 422069) ≠ 0 := by decide
theorem hpExp422069 : ¬ 422069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422089 : Nat.Prime 422089 := by norm_num
theorem hc1422089 : (K28Cubic.c1 : ZMod 422089) ≠ 0 := by decide
theorem hpExp422089 : ¬ 422089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422099 : Nat.Prime 422099 := by norm_num
theorem hc1422099 : (K28Cubic.c1 : ZMod 422099) ≠ 0 := by decide
theorem hpExp422099 : ¬ 422099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422101 : Nat.Prime 422101 := by norm_num
theorem hc1422101 : (K28Cubic.c1 : ZMod 422101) ≠ 0 := by decide
theorem hpExp422101 : ¬ 422101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422111 : Nat.Prime 422111 := by norm_num
theorem hc1422111 : (K28Cubic.c1 : ZMod 422111) ≠ 0 := by decide
theorem hpExp422111 : ¬ 422111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422129 : Nat.Prime 422129 := by norm_num
theorem hc1422129 : (K28Cubic.c1 : ZMod 422129) ≠ 0 := by decide
theorem hpExp422129 : ¬ 422129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422137 : Nat.Prime 422137 := by norm_num
theorem hc1422137 : (K28Cubic.c1 : ZMod 422137) ≠ 0 := by decide
theorem hpExp422137 : ¬ 422137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422183 : Nat.Prime 422183 := by norm_num
theorem hc1422183 : (K28Cubic.c1 : ZMod 422183) ≠ 0 := by decide
theorem hpExp422183 : ¬ 422183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422209 : Nat.Prime 422209 := by norm_num
theorem hc1422209 : (K28Cubic.c1 : ZMod 422209) ≠ 0 := by decide
theorem hpExp422209 : ¬ 422209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422231 : Nat.Prime 422231 := by norm_num
theorem hc1422231 : (K28Cubic.c1 : ZMod 422231) ≠ 0 := by decide
theorem hpExp422231 : ¬ 422231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422239 : Nat.Prime 422239 := by norm_num
theorem hc1422239 : (K28Cubic.c1 : ZMod 422239) ≠ 0 := by decide
theorem hpExp422239 : ¬ 422239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422243 : Nat.Prime 422243 := by norm_num
theorem hc1422243 : (K28Cubic.c1 : ZMod 422243) ≠ 0 := by decide
theorem hpExp422243 : ¬ 422243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422249 : Nat.Prime 422249 := by norm_num
theorem hc1422249 : (K28Cubic.c1 : ZMod 422249) ≠ 0 := by decide
theorem hpExp422249 : ¬ 422249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422267 : Nat.Prime 422267 := by norm_num
theorem hc1422267 : (K28Cubic.c1 : ZMod 422267) ≠ 0 := by decide
theorem hpExp422267 : ¬ 422267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422287 : Nat.Prime 422287 := by norm_num
theorem hc1422287 : (K28Cubic.c1 : ZMod 422287) ≠ 0 := by decide
theorem hpExp422287 : ¬ 422287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422309 : Nat.Prime 422309 := by norm_num
theorem hc1422309 : (K28Cubic.c1 : ZMod 422309) ≠ 0 := by decide
theorem hpExp422309 : ¬ 422309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422321 : Nat.Prime 422321 := by norm_num
theorem hc1422321 : (K28Cubic.c1 : ZMod 422321) ≠ 0 := by decide
theorem hpExp422321 : ¬ 422321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422339 : Nat.Prime 422339 := by norm_num
theorem hc1422339 : (K28Cubic.c1 : ZMod 422339) ≠ 0 := by decide
theorem hpExp422339 : ¬ 422339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422353 : Nat.Prime 422353 := by norm_num
theorem hc1422353 : (K28Cubic.c1 : ZMod 422353) ≠ 0 := by decide
theorem hpExp422353 : ¬ 422353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422407 : Nat.Prime 422407 := by norm_num
theorem hc1422407 : (K28Cubic.c1 : ZMod 422407) ≠ 0 := by decide
theorem hpExp422407 : ¬ 422407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422431 : Nat.Prime 422431 := by norm_num
theorem hc1422431 : (K28Cubic.c1 : ZMod 422431) ≠ 0 := by decide
theorem hpExp422431 : ¬ 422431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422453 : Nat.Prime 422453 := by norm_num
theorem hc1422453 : (K28Cubic.c1 : ZMod 422453) ≠ 0 := by decide
theorem hpExp422453 : ¬ 422453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422459 : Nat.Prime 422459 := by norm_num
theorem hc1422459 : (K28Cubic.c1 : ZMod 422459) ≠ 0 := by decide
theorem hpExp422459 : ¬ 422459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422537 : Nat.Prime 422537 := by norm_num
theorem hc1422537 : (K28Cubic.c1 : ZMod 422537) ≠ 0 := by decide
theorem hpExp422537 : ¬ 422537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422549 : Nat.Prime 422549 := by norm_num
theorem hc1422549 : (K28Cubic.c1 : ZMod 422549) ≠ 0 := by decide
theorem hpExp422549 : ¬ 422549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422551 : Nat.Prime 422551 := by norm_num
theorem hc1422551 : (K28Cubic.c1 : ZMod 422551) ≠ 0 := by decide
theorem hpExp422551 : ¬ 422551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422557 : Nat.Prime 422557 := by norm_num
theorem hc1422557 : (K28Cubic.c1 : ZMod 422557) ≠ 0 := by decide
theorem hpExp422557 : ¬ 422557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422563 : Nat.Prime 422563 := by norm_num
theorem hc1422563 : (K28Cubic.c1 : ZMod 422563) ≠ 0 := by decide
theorem hpExp422563 : ¬ 422563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422573 : Nat.Prime 422573 := by norm_num
theorem hc1422573 : (K28Cubic.c1 : ZMod 422573) ≠ 0 := by decide
theorem hpExp422573 : ¬ 422573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422581 : Nat.Prime 422581 := by norm_num
theorem hc1422581 : (K28Cubic.c1 : ZMod 422581) ≠ 0 := by decide
theorem hpExp422581 : ¬ 422581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422627 : Nat.Prime 422627 := by norm_num
theorem hc1422627 : (K28Cubic.c1 : ZMod 422627) ≠ 0 := by decide
theorem hpExp422627 : ¬ 422627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422689 : Nat.Prime 422689 := by norm_num
theorem hc1422689 : (K28Cubic.c1 : ZMod 422689) ≠ 0 := by decide
theorem hpExp422689 : ¬ 422689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422701 : Nat.Prime 422701 := by norm_num
theorem hc1422701 : (K28Cubic.c1 : ZMod 422701) ≠ 0 := by decide
theorem hpExp422701 : ¬ 422701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422707 : Nat.Prime 422707 := by norm_num
theorem hc1422707 : (K28Cubic.c1 : ZMod 422707) ≠ 0 := by decide
theorem hpExp422707 : ¬ 422707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422711 : Nat.Prime 422711 := by norm_num
theorem hc1422711 : (K28Cubic.c1 : ZMod 422711) ≠ 0 := by decide
theorem hpExp422711 : ¬ 422711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422749 : Nat.Prime 422749 := by norm_num
theorem hc1422749 : (K28Cubic.c1 : ZMod 422749) ≠ 0 := by decide
theorem hpExp422749 : ¬ 422749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422759 : Nat.Prime 422759 := by norm_num
theorem hc1422759 : (K28Cubic.c1 : ZMod 422759) ≠ 0 := by decide
theorem hpExp422759 : ¬ 422759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422761 : Nat.Prime 422761 := by norm_num
theorem hc1422761 : (K28Cubic.c1 : ZMod 422761) ≠ 0 := by decide
theorem hpExp422761 : ¬ 422761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422789 : Nat.Prime 422789 := by norm_num
theorem hc1422789 : (K28Cubic.c1 : ZMod 422789) ≠ 0 := by decide
theorem hpExp422789 : ¬ 422789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422797 : Nat.Prime 422797 := by norm_num
theorem hc1422797 : (K28Cubic.c1 : ZMod 422797) ≠ 0 := by decide
theorem hpExp422797 : ¬ 422797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422803 : Nat.Prime 422803 := by norm_num
theorem hc1422803 : (K28Cubic.c1 : ZMod 422803) ≠ 0 := by decide
theorem hpExp422803 : ¬ 422803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422827 : Nat.Prime 422827 := by norm_num
theorem hc1422827 : (K28Cubic.c1 : ZMod 422827) ≠ 0 := by decide
theorem hpExp422827 : ¬ 422827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422857 : Nat.Prime 422857 := by norm_num
theorem hc1422857 : (K28Cubic.c1 : ZMod 422857) ≠ 0 := by decide
theorem hpExp422857 : ¬ 422857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422861 : Nat.Prime 422861 := by norm_num
theorem hc1422861 : (K28Cubic.c1 : ZMod 422861) ≠ 0 := by decide
theorem hpExp422861 : ¬ 422861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422867 : Nat.Prime 422867 := by norm_num
theorem hc1422867 : (K28Cubic.c1 : ZMod 422867) ≠ 0 := by decide
theorem hpExp422867 : ¬ 422867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422879 : Nat.Prime 422879 := by norm_num
theorem hc1422879 : (K28Cubic.c1 : ZMod 422879) ≠ 0 := by decide
theorem hpExp422879 : ¬ 422879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422881 : Nat.Prime 422881 := by norm_num
theorem hc1422881 : (K28Cubic.c1 : ZMod 422881) ≠ 0 := by decide
theorem hpExp422881 : ¬ 422881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422897 : Nat.Prime 422897 := by norm_num
theorem hc1422897 : (K28Cubic.c1 : ZMod 422897) ≠ 0 := by decide
theorem hpExp422897 : ¬ 422897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422927 : Nat.Prime 422927 := by norm_num
theorem hc1422927 : (K28Cubic.c1 : ZMod 422927) ≠ 0 := by decide
theorem hpExp422927 : ¬ 422927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422969 : Nat.Prime 422969 := by norm_num
theorem hc1422969 : (K28Cubic.c1 : ZMod 422969) ≠ 0 := by decide
theorem hpExp422969 : ¬ 422969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp422987 : Nat.Prime 422987 := by norm_num
theorem hc1422987 : (K28Cubic.c1 : ZMod 422987) ≠ 0 := by decide
theorem hpExp422987 : ¬ 422987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 422987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423001 : Nat.Prime 423001 := by norm_num
theorem hc1423001 : (K28Cubic.c1 : ZMod 423001) ≠ 0 := by decide
theorem hpExp423001 : ¬ 423001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423013 : Nat.Prime 423013 := by norm_num
theorem hc1423013 : (K28Cubic.c1 : ZMod 423013) ≠ 0 := by decide
theorem hpExp423013 : ¬ 423013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423019 : Nat.Prime 423019 := by norm_num
theorem hc1423019 : (K28Cubic.c1 : ZMod 423019) ≠ 0 := by decide
theorem hpExp423019 : ¬ 423019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423043 : Nat.Prime 423043 := by norm_num
theorem hc1423043 : (K28Cubic.c1 : ZMod 423043) ≠ 0 := by decide
theorem hpExp423043 : ¬ 423043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423053 : Nat.Prime 423053 := by norm_num
theorem hc1423053 : (K28Cubic.c1 : ZMod 423053) ≠ 0 := by decide
theorem hpExp423053 : ¬ 423053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423067 : Nat.Prime 423067 := by norm_num
theorem hc1423067 : (K28Cubic.c1 : ZMod 423067) ≠ 0 := by decide
theorem hpExp423067 : ¬ 423067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423083 : Nat.Prime 423083 := by norm_num
theorem hc1423083 : (K28Cubic.c1 : ZMod 423083) ≠ 0 := by decide
theorem hpExp423083 : ¬ 423083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423091 : Nat.Prime 423091 := by norm_num
theorem hc1423091 : (K28Cubic.c1 : ZMod 423091) ≠ 0 := by decide
theorem hpExp423091 : ¬ 423091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423097 : Nat.Prime 423097 := by norm_num
theorem hc1423097 : (K28Cubic.c1 : ZMod 423097) ≠ 0 := by decide
theorem hpExp423097 : ¬ 423097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423109 : Nat.Prime 423109 := by norm_num
theorem hc1423109 : (K28Cubic.c1 : ZMod 423109) ≠ 0 := by decide
theorem hpExp423109 : ¬ 423109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423127 : Nat.Prime 423127 := by norm_num
theorem hc1423127 : (K28Cubic.c1 : ZMod 423127) ≠ 0 := by decide
theorem hpExp423127 : ¬ 423127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423133 : Nat.Prime 423133 := by norm_num
theorem hc1423133 : (K28Cubic.c1 : ZMod 423133) ≠ 0 := by decide
theorem hpExp423133 : ¬ 423133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423179 : Nat.Prime 423179 := by norm_num
theorem hc1423179 : (K28Cubic.c1 : ZMod 423179) ≠ 0 := by decide
theorem hpExp423179 : ¬ 423179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423191 : Nat.Prime 423191 := by norm_num
theorem hc1423191 : (K28Cubic.c1 : ZMod 423191) ≠ 0 := by decide
theorem hpExp423191 : ¬ 423191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423209 : Nat.Prime 423209 := by norm_num
theorem hc1423209 : (K28Cubic.c1 : ZMod 423209) ≠ 0 := by decide
theorem hpExp423209 : ¬ 423209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423221 : Nat.Prime 423221 := by norm_num
theorem hc1423221 : (K28Cubic.c1 : ZMod 423221) ≠ 0 := by decide
theorem hpExp423221 : ¬ 423221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423257 : Nat.Prime 423257 := by norm_num
theorem hc1423257 : (K28Cubic.c1 : ZMod 423257) ≠ 0 := by decide
theorem hpExp423257 : ¬ 423257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423259 : Nat.Prime 423259 := by norm_num
theorem hc1423259 : (K28Cubic.c1 : ZMod 423259) ≠ 0 := by decide
theorem hpExp423259 : ¬ 423259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423277 : Nat.Prime 423277 := by norm_num
theorem hc1423277 : (K28Cubic.c1 : ZMod 423277) ≠ 0 := by decide
theorem hpExp423277 : ¬ 423277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423287 : Nat.Prime 423287 := by norm_num
theorem hc1423287 : (K28Cubic.c1 : ZMod 423287) ≠ 0 := by decide
theorem hpExp423287 : ¬ 423287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423289 : Nat.Prime 423289 := by norm_num
theorem hc1423289 : (K28Cubic.c1 : ZMod 423289) ≠ 0 := by decide
theorem hpExp423289 : ¬ 423289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423307 : Nat.Prime 423307 := by norm_num
theorem hc1423307 : (K28Cubic.c1 : ZMod 423307) ≠ 0 := by decide
theorem hpExp423307 : ¬ 423307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423323 : Nat.Prime 423323 := by norm_num
theorem hc1423323 : (K28Cubic.c1 : ZMod 423323) ≠ 0 := by decide
theorem hpExp423323 : ¬ 423323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423341 : Nat.Prime 423341 := by norm_num
theorem hc1423341 : (K28Cubic.c1 : ZMod 423341) ≠ 0 := by decide
theorem hpExp423341 : ¬ 423341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423389 : Nat.Prime 423389 := by norm_num
theorem hc1423389 : (K28Cubic.c1 : ZMod 423389) ≠ 0 := by decide
theorem hpExp423389 : ¬ 423389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423403 : Nat.Prime 423403 := by norm_num
theorem hc1423403 : (K28Cubic.c1 : ZMod 423403) ≠ 0 := by decide
theorem hpExp423403 : ¬ 423403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423413 : Nat.Prime 423413 := by norm_num
theorem hc1423413 : (K28Cubic.c1 : ZMod 423413) ≠ 0 := by decide
theorem hpExp423413 : ¬ 423413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423431 : Nat.Prime 423431 := by norm_num
theorem hc1423431 : (K28Cubic.c1 : ZMod 423431) ≠ 0 := by decide
theorem hpExp423431 : ¬ 423431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423461 : Nat.Prime 423461 := by norm_num
theorem hc1423461 : (K28Cubic.c1 : ZMod 423461) ≠ 0 := by decide
theorem hpExp423461 : ¬ 423461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423469 : Nat.Prime 423469 := by norm_num
theorem hc1423469 : (K28Cubic.c1 : ZMod 423469) ≠ 0 := by decide
theorem hpExp423469 : ¬ 423469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423497 : Nat.Prime 423497 := by norm_num
theorem hc1423497 : (K28Cubic.c1 : ZMod 423497) ≠ 0 := by decide
theorem hpExp423497 : ¬ 423497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423503 : Nat.Prime 423503 := by norm_num
theorem hc1423503 : (K28Cubic.c1 : ZMod 423503) ≠ 0 := by decide
theorem hpExp423503 : ¬ 423503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423541 : Nat.Prime 423541 := by norm_num
theorem hc1423541 : (K28Cubic.c1 : ZMod 423541) ≠ 0 := by decide
theorem hpExp423541 : ¬ 423541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423547 : Nat.Prime 423547 := by norm_num
theorem hc1423547 : (K28Cubic.c1 : ZMod 423547) ≠ 0 := by decide
theorem hpExp423547 : ¬ 423547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423559 : Nat.Prime 423559 := by norm_num
theorem hc1423559 : (K28Cubic.c1 : ZMod 423559) ≠ 0 := by decide
theorem hpExp423559 : ¬ 423559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423581 : Nat.Prime 423581 := by norm_num
theorem hc1423581 : (K28Cubic.c1 : ZMod 423581) ≠ 0 := by decide
theorem hpExp423581 : ¬ 423581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423601 : Nat.Prime 423601 := by norm_num
theorem hc1423601 : (K28Cubic.c1 : ZMod 423601) ≠ 0 := by decide
theorem hpExp423601 : ¬ 423601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423617 : Nat.Prime 423617 := by norm_num
theorem hc1423617 : (K28Cubic.c1 : ZMod 423617) ≠ 0 := by decide
theorem hpExp423617 : ¬ 423617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp423727 : Nat.Prime 423727 := by norm_num
theorem hc1423727 : (K28Cubic.c1 : ZMod 423727) ≠ 0 := by decide
theorem hpExp423727 : ¬ 423727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 423727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block35328

/-- Raw-root certificates 35328 through 35583; original columns are stored explicitly. -/
def cert35328 : Fin 256 → RootCert := ![
  { original := ⟨35345, by norm_num⟩, p := 420613, hp := Block35328.hp420613, r := 231927, t := 355568, hrt := by decide, hc1 := Block35328.hc1420613, hpExp := Block35328.hpExp420613, ht := by decide },
  { original := ⟨35346, by norm_num⟩, p := 420671, hp := Block35328.hp420671, r := 142339, t := 35822, hrt := by decide, hc1 := Block35328.hc1420671, hpExp := Block35328.hpExp420671, ht := by decide },
  { original := ⟨35347, by norm_num⟩, p := 420677, hp := Block35328.hp420677, r := 240241, t := 297177, hrt := by decide, hc1 := Block35328.hc1420677, hpExp := Block35328.hpExp420677, ht := by decide },
  { original := ⟨35348, by norm_num⟩, p := 420677, hp := Block35328.hp420677, r := 277429, t := 102259, hrt := by decide, hc1 := Block35328.hc1420677, hpExp := Block35328.hpExp420677, ht := by decide },
  { original := ⟨35349, by norm_num⟩, p := 420677, hp := Block35328.hp420677, r := 330366, t := 21241, hrt := by decide, hc1 := Block35328.hc1420677, hpExp := Block35328.hpExp420677, ht := by decide },
  { original := ⟨35350, by norm_num⟩, p := 420691, hp := Block35328.hp420691, r := 337216, t := 354962, hrt := by decide, hc1 := Block35328.hc1420691, hpExp := Block35328.hpExp420691, ht := by decide },
  { original := ⟨35351, by norm_num⟩, p := 420737, hp := Block35328.hp420737, r := 330520, t := 281629, hrt := by decide, hc1 := Block35328.hc1420737, hpExp := Block35328.hpExp420737, ht := by decide },
  { original := ⟨35352, by norm_num⟩, p := 420769, hp := Block35328.hp420769, r := 19361, t := 209345, hrt := by decide, hc1 := Block35328.hc1420769, hpExp := Block35328.hpExp420769, ht := by decide },
  { original := ⟨35353, by norm_num⟩, p := 420779, hp := Block35328.hp420779, r := 83841, t := 411784, hrt := by decide, hc1 := Block35328.hc1420779, hpExp := Block35328.hpExp420779, ht := by decide },
  { original := ⟨35354, by norm_num⟩, p := 420779, hp := Block35328.hp420779, r := 294327, t := 383914, hrt := by decide, hc1 := Block35328.hc1420779, hpExp := Block35328.hpExp420779, ht := by decide },
  { original := ⟨35355, by norm_num⟩, p := 420779, hp := Block35328.hp420779, r := 387006, t := 45860, hrt := by decide, hc1 := Block35328.hc1420779, hpExp := Block35328.hpExp420779, ht := by decide },
  { original := ⟨35356, by norm_num⟩, p := 420781, hp := Block35328.hp420781, r := 182361, t := 113991, hrt := by decide, hc1 := Block35328.hc1420781, hpExp := Block35328.hpExp420781, ht := by decide },
  { original := ⟨35357, by norm_num⟩, p := 420851, hp := Block35328.hp420851, r := 94330, t := 81356, hrt := by decide, hc1 := Block35328.hc1420851, hpExp := Block35328.hpExp420851, ht := by decide },
  { original := ⟨35358, by norm_num⟩, p := 420859, hp := Block35328.hp420859, r := 50203, t := 67918, hrt := by decide, hc1 := Block35328.hc1420859, hpExp := Block35328.hpExp420859, ht := by decide },
  { original := ⟨35359, by norm_num⟩, p := 420929, hp := Block35328.hp420929, r := 341308, t := 315042, hrt := by decide, hc1 := Block35328.hc1420929, hpExp := Block35328.hpExp420929, ht := by decide },
  { original := ⟨35360, by norm_num⟩, p := 420941, hp := Block35328.hp420941, r := 102275, t := 35744, hrt := by decide, hc1 := Block35328.hc1420941, hpExp := Block35328.hpExp420941, ht := by decide },
  { original := ⟨35361, by norm_num⟩, p := 420967, hp := Block35328.hp420967, r := 88878, t := 3795, hrt := by decide, hc1 := Block35328.hc1420967, hpExp := Block35328.hpExp420967, ht := by decide },
  { original := ⟨35362, by norm_num⟩, p := 420967, hp := Block35328.hp420967, r := 111631, t := 315816, hrt := by decide, hc1 := Block35328.hc1420967, hpExp := Block35328.hpExp420967, ht := by decide },
  { original := ⟨35363, by norm_num⟩, p := 420967, hp := Block35328.hp420967, r := 203561, t := 101356, hrt := by decide, hc1 := Block35328.hc1420967, hpExp := Block35328.hpExp420967, ht := by decide },
  { original := ⟨35364, by norm_num⟩, p := 420977, hp := Block35328.hp420977, r := 13830, t := 417738, hrt := by decide, hc1 := Block35328.hc1420977, hpExp := Block35328.hpExp420977, ht := by decide },
  { original := ⟨35365, by norm_num⟩, p := 420977, hp := Block35328.hp420977, r := 185784, t := 223935, hrt := by decide, hc1 := Block35328.hc1420977, hpExp := Block35328.hpExp420977, ht := by decide },
  { original := ⟨35366, by norm_num⟩, p := 420977, hp := Block35328.hp420977, r := 307133, t := 200281, hrt := by decide, hc1 := Block35328.hc1420977, hpExp := Block35328.hpExp420977, ht := by decide },
  { original := ⟨35367, by norm_num⟩, p := 420997, hp := Block35328.hp420997, r := 169487, t := 158972, hrt := by decide, hc1 := Block35328.hc1420997, hpExp := Block35328.hpExp420997, ht := by decide },
  { original := ⟨35368, by norm_num⟩, p := 420997, hp := Block35328.hp420997, r := 316386, t := 246232, hrt := by decide, hc1 := Block35328.hc1420997, hpExp := Block35328.hpExp420997, ht := by decide },
  { original := ⟨35369, by norm_num⟩, p := 420997, hp := Block35328.hp420997, r := 409625, t := 15793, hrt := by decide, hc1 := Block35328.hc1420997, hpExp := Block35328.hpExp420997, ht := by decide },
  { original := ⟨35370, by norm_num⟩, p := 421009, hp := Block35328.hp421009, r := 216883, t := 190336, hrt := by decide, hc1 := Block35328.hc1421009, hpExp := Block35328.hpExp421009, ht := by decide },
  { original := ⟨35371, by norm_num⟩, p := 421019, hp := Block35328.hp421019, r := 354737, t := 416780, hrt := by decide, hc1 := Block35328.hc1421019, hpExp := Block35328.hpExp421019, ht := by decide },
  { original := ⟨35372, by norm_num⟩, p := 421037, hp := Block35328.hp421037, r := 198201, t := 198634, hrt := by decide, hc1 := Block35328.hc1421037, hpExp := Block35328.hpExp421037, ht := by decide },
  { original := ⟨35373, by norm_num⟩, p := 421049, hp := Block35328.hp421049, r := 139015, t := 139705, hrt := by decide, hc1 := Block35328.hc1421049, hpExp := Block35328.hpExp421049, ht := by decide },
  { original := ⟨35374, by norm_num⟩, p := 421049, hp := Block35328.hp421049, r := 287579, t := 322845, hrt := by decide, hc1 := Block35328.hc1421049, hpExp := Block35328.hpExp421049, ht := by decide },
  { original := ⟨35375, by norm_num⟩, p := 421049, hp := Block35328.hp421049, r := 331949, t := 379548, hrt := by decide, hc1 := Block35328.hc1421049, hpExp := Block35328.hpExp421049, ht := by decide },
  { original := ⟨35376, by norm_num⟩, p := 421081, hp := Block35328.hp421081, r := 94832, t := 184804, hrt := by decide, hc1 := Block35328.hc1421081, hpExp := Block35328.hpExp421081, ht := by decide },
  { original := ⟨35377, by norm_num⟩, p := 421081, hp := Block35328.hp421081, r := 149503, t := 154234, hrt := by decide, hc1 := Block35328.hc1421081, hpExp := Block35328.hpExp421081, ht := by decide },
  { original := ⟨35378, by norm_num⟩, p := 421081, hp := Block35328.hp421081, r := 419506, t := 82043, hrt := by decide, hc1 := Block35328.hc1421081, hpExp := Block35328.hpExp421081, ht := by decide },
  { original := ⟨35379, by norm_num⟩, p := 421093, hp := Block35328.hp421093, r := 14125, t := 198871, hrt := by decide, hc1 := Block35328.hc1421093, hpExp := Block35328.hpExp421093, ht := by decide },
  { original := ⟨35380, by norm_num⟩, p := 421121, hp := Block35328.hp421121, r := 75547, t := 364884, hrt := by decide, hc1 := Block35328.hc1421121, hpExp := Block35328.hpExp421121, ht := by decide },
  { original := ⟨35381, by norm_num⟩, p := 421121, hp := Block35328.hp421121, r := 111894, t := 369360, hrt := by decide, hc1 := Block35328.hc1421121, hpExp := Block35328.hpExp421121, ht := by decide },
  { original := ⟨35382, by norm_num⟩, p := 421121, hp := Block35328.hp421121, r := 310959, t := 107998, hrt := by decide, hc1 := Block35328.hc1421121, hpExp := Block35328.hpExp421121, ht := by decide },
  { original := ⟨35383, by norm_num⟩, p := 421123, hp := Block35328.hp421123, r := 41631, t := 68784, hrt := by decide, hc1 := Block35328.hc1421123, hpExp := Block35328.hpExp421123, ht := by decide },
  { original := ⟨35384, by norm_num⟩, p := 421123, hp := Block35328.hp421123, r := 246036, t := 243221, hrt := by decide, hc1 := Block35328.hc1421123, hpExp := Block35328.hpExp421123, ht := by decide },
  { original := ⟨35385, by norm_num⟩, p := 421123, hp := Block35328.hp421123, r := 343400, t := 109118, hrt := by decide, hc1 := Block35328.hc1421123, hpExp := Block35328.hpExp421123, ht := by decide },
  { original := ⟨35386, by norm_num⟩, p := 421133, hp := Block35328.hp421133, r := 397685, t := 156853, hrt := by decide, hc1 := Block35328.hc1421133, hpExp := Block35328.hpExp421133, ht := by decide },
  { original := ⟨35387, by norm_num⟩, p := 421159, hp := Block35328.hp421159, r := 334078, t := 220451, hrt := by decide, hc1 := Block35328.hc1421159, hpExp := Block35328.hpExp421159, ht := by decide },
  { original := ⟨35388, by norm_num⟩, p := 421163, hp := Block35328.hp421163, r := 4486, t := 102687, hrt := by decide, hc1 := Block35328.hc1421163, hpExp := Block35328.hpExp421163, ht := by decide },
  { original := ⟨35389, by norm_num⟩, p := 421163, hp := Block35328.hp421163, r := 227696, t := 378364, hrt := by decide, hc1 := Block35328.hc1421163, hpExp := Block35328.hpExp421163, ht := by decide },
  { original := ⟨35390, by norm_num⟩, p := 421163, hp := Block35328.hp421163, r := 371041, t := 361275, hrt := by decide, hc1 := Block35328.hc1421163, hpExp := Block35328.hpExp421163, ht := by decide },
  { original := ⟨35391, by norm_num⟩, p := 421177, hp := Block35328.hp421177, r := 183842, t := 373661, hrt := by decide, hc1 := Block35328.hc1421177, hpExp := Block35328.hpExp421177, ht := by decide },
  { original := ⟨35392, by norm_num⟩, p := 421181, hp := Block35328.hp421181, r := 94094, t := 2978, hrt := by decide, hc1 := Block35328.hc1421181, hpExp := Block35328.hpExp421181, ht := by decide },
  { original := ⟨35393, by norm_num⟩, p := 421189, hp := Block35328.hp421189, r := 205217, t := 208925, hrt := by decide, hc1 := Block35328.hc1421189, hpExp := Block35328.hpExp421189, ht := by decide },
  { original := ⟨35394, by norm_num⟩, p := 421207, hp := Block35328.hp421207, r := 386641, t := 125424, hrt := by decide, hc1 := Block35328.hc1421207, hpExp := Block35328.hpExp421207, ht := by decide },
  { original := ⟨35395, by norm_num⟩, p := 421273, hp := Block35328.hp421273, r := 267929, t := 108208, hrt := by decide, hc1 := Block35328.hc1421273, hpExp := Block35328.hpExp421273, ht := by decide },
  { original := ⟨35396, by norm_num⟩, p := 421339, hp := Block35328.hp421339, r := 163919, t := 337687, hrt := by decide, hc1 := Block35328.hc1421339, hpExp := Block35328.hpExp421339, ht := by decide },
  { original := ⟨35397, by norm_num⟩, p := 421339, hp := Block35328.hp421339, r := 275049, t := 135018, hrt := by decide, hc1 := Block35328.hc1421339, hpExp := Block35328.hpExp421339, ht := by decide },
  { original := ⟨35398, by norm_num⟩, p := 421339, hp := Block35328.hp421339, r := 344666, t := 369973, hrt := by decide, hc1 := Block35328.hc1421339, hpExp := Block35328.hpExp421339, ht := by decide },
  { original := ⟨35399, by norm_num⟩, p := 421361, hp := Block35328.hp421361, r := 370257, t := 127074, hrt := by decide, hc1 := Block35328.hc1421361, hpExp := Block35328.hpExp421361, ht := by decide },
  { original := ⟨35400, by norm_num⟩, p := 421397, hp := Block35328.hp421397, r := 80800, t := 337831, hrt := by decide, hc1 := Block35328.hc1421397, hpExp := Block35328.hpExp421397, ht := by decide },
  { original := ⟨35401, by norm_num⟩, p := 421397, hp := Block35328.hp421397, r := 183660, t := 137105, hrt := by decide, hc1 := Block35328.hc1421397, hpExp := Block35328.hpExp421397, ht := by decide },
  { original := ⟨35402, by norm_num⟩, p := 421397, hp := Block35328.hp421397, r := 383009, t := 367858, hrt := by decide, hc1 := Block35328.hc1421397, hpExp := Block35328.hpExp421397, ht := by decide },
  { original := ⟨35403, by norm_num⟩, p := 421409, hp := Block35328.hp421409, r := 37671, t := 272923, hrt := by decide, hc1 := Block35328.hc1421409, hpExp := Block35328.hpExp421409, ht := by decide },
  { original := ⟨35404, by norm_num⟩, p := 421417, hp := Block35328.hp421417, r := 243082, t := 179329, hrt := by decide, hc1 := Block35328.hc1421417, hpExp := Block35328.hpExp421417, ht := by decide },
  { original := ⟨35405, by norm_num⟩, p := 421423, hp := Block35328.hp421423, r := 323657, t := 1862, hrt := by decide, hc1 := Block35328.hc1421423, hpExp := Block35328.hpExp421423, ht := by decide },
  { original := ⟨35406, by norm_num⟩, p := 421433, hp := Block35328.hp421433, r := 68775, t := 117504, hrt := by decide, hc1 := Block35328.hc1421433, hpExp := Block35328.hpExp421433, ht := by decide },
  { original := ⟨35407, by norm_num⟩, p := 421459, hp := Block35328.hp421459, r := 233282, t := 189840, hrt := by decide, hc1 := Block35328.hc1421459, hpExp := Block35328.hpExp421459, ht := by decide },
  { original := ⟨35408, by norm_num⟩, p := 421459, hp := Block35328.hp421459, r := 277204, t := 416926, hrt := by decide, hc1 := Block35328.hc1421459, hpExp := Block35328.hpExp421459, ht := by decide },
  { original := ⟨35409, by norm_num⟩, p := 421459, hp := Block35328.hp421459, r := 410221, t := 236152, hrt := by decide, hc1 := Block35328.hc1421459, hpExp := Block35328.hpExp421459, ht := by decide },
  { original := ⟨35410, by norm_num⟩, p := 421469, hp := Block35328.hp421469, r := 15628, t := 42632, hrt := by decide, hc1 := Block35328.hc1421469, hpExp := Block35328.hpExp421469, ht := by decide },
  { original := ⟨35411, by norm_num⟩, p := 421469, hp := Block35328.hp421469, r := 84504, t := 392675, hrt := by decide, hc1 := Block35328.hc1421469, hpExp := Block35328.hpExp421469, ht := by decide },
  { original := ⟨35412, by norm_num⟩, p := 421469, hp := Block35328.hp421469, r := 413106, t := 407631, hrt := by decide, hc1 := Block35328.hc1421469, hpExp := Block35328.hpExp421469, ht := by decide },
  { original := ⟨35413, by norm_num⟩, p := 421483, hp := Block35328.hp421483, r := 1880, t := 46834, hrt := by decide, hc1 := Block35328.hc1421483, hpExp := Block35328.hpExp421483, ht := by decide },
  { original := ⟨35414, by norm_num⟩, p := 421493, hp := Block35328.hp421493, r := 19584, t := 34542, hrt := by decide, hc1 := Block35328.hc1421493, hpExp := Block35328.hpExp421493, ht := by decide },
  { original := ⟨35415, by norm_num⟩, p := 421493, hp := Block35328.hp421493, r := 98017, t := 256657, hrt := by decide, hc1 := Block35328.hc1421493, hpExp := Block35328.hpExp421493, ht := by decide },
  { original := ⟨35416, by norm_num⟩, p := 421493, hp := Block35328.hp421493, r := 343379, t := 130294, hrt := by decide, hc1 := Block35328.hc1421493, hpExp := Block35328.hpExp421493, ht := by decide },
  { original := ⟨35417, by norm_num⟩, p := 421607, hp := Block35328.hp421607, r := 14510, t := 43365, hrt := by decide, hc1 := Block35328.hc1421607, hpExp := Block35328.hpExp421607, ht := by decide },
  { original := ⟨35418, by norm_num⟩, p := 421609, hp := Block35328.hp421609, r := 263732, t := 251684, hrt := by decide, hc1 := Block35328.hc1421609, hpExp := Block35328.hpExp421609, ht := by decide },
  { original := ⟨35419, by norm_num⟩, p := 421609, hp := Block35328.hp421609, r := 280357, t := 147492, hrt := by decide, hc1 := Block35328.hc1421609, hpExp := Block35328.hpExp421609, ht := by decide },
  { original := ⟨35420, by norm_num⟩, p := 421609, hp := Block35328.hp421609, r := 352256, t := 22433, hrt := by decide, hc1 := Block35328.hc1421609, hpExp := Block35328.hpExp421609, ht := by decide },
  { original := ⟨35421, by norm_num⟩, p := 421633, hp := Block35328.hp421633, r := 162050, t := 286222, hrt := by decide, hc1 := Block35328.hc1421633, hpExp := Block35328.hpExp421633, ht := by decide },
  { original := ⟨35422, by norm_num⟩, p := 421643, hp := Block35328.hp421643, r := 243387, t := 210094, hrt := by decide, hc1 := Block35328.hc1421643, hpExp := Block35328.hpExp421643, ht := by decide },
  { original := ⟨35423, by norm_num⟩, p := 421657, hp := Block35328.hp421657, r := 303461, t := 127378, hrt := by decide, hc1 := Block35328.hc1421657, hpExp := Block35328.hpExp421657, ht := by decide },
  { original := ⟨35424, by norm_num⟩, p := 421691, hp := Block35328.hp421691, r := 23643, t := 299269, hrt := by decide, hc1 := Block35328.hc1421691, hpExp := Block35328.hpExp421691, ht := by decide },
  { original := ⟨35425, by norm_num⟩, p := 421697, hp := Block35328.hp421697, r := 248420, t := 28514, hrt := by decide, hc1 := Block35328.hc1421697, hpExp := Block35328.hpExp421697, ht := by decide },
  { original := ⟨35426, by norm_num⟩, p := 421699, hp := Block35328.hp421699, r := 365151, t := 264511, hrt := by decide, hc1 := Block35328.hc1421699, hpExp := Block35328.hpExp421699, ht := by decide },
  { original := ⟨35427, by norm_num⟩, p := 421699, hp := Block35328.hp421699, r := 390554, t := 236509, hrt := by decide, hc1 := Block35328.hc1421699, hpExp := Block35328.hpExp421699, ht := by decide },
  { original := ⟨35428, by norm_num⟩, p := 421699, hp := Block35328.hp421699, r := 420033, t := 342378, hrt := by decide, hc1 := Block35328.hc1421699, hpExp := Block35328.hpExp421699, ht := by decide },
  { original := ⟨35429, by norm_num⟩, p := 421703, hp := Block35328.hp421703, r := 343458, t := 230471, hrt := by decide, hc1 := Block35328.hc1421703, hpExp := Block35328.hpExp421703, ht := by decide },
  { original := ⟨35430, by norm_num⟩, p := 421703, hp := Block35328.hp421703, r := 359180, t := 386788, hrt := by decide, hc1 := Block35328.hc1421703, hpExp := Block35328.hpExp421703, ht := by decide },
  { original := ⟨35431, by norm_num⟩, p := 421703, hp := Block35328.hp421703, r := 382340, t := 226147, hrt := by decide, hc1 := Block35328.hc1421703, hpExp := Block35328.hpExp421703, ht := by decide },
  { original := ⟨35432, by norm_num⟩, p := 421709, hp := Block35328.hp421709, r := 294410, t := 182254, hrt := by decide, hc1 := Block35328.hc1421709, hpExp := Block35328.hpExp421709, ht := by decide },
  { original := ⟨35433, by norm_num⟩, p := 421711, hp := Block35328.hp421711, r := 8225, t := 258906, hrt := by decide, hc1 := Block35328.hc1421711, hpExp := Block35328.hpExp421711, ht := by decide },
  { original := ⟨35434, by norm_num⟩, p := 421711, hp := Block35328.hp421711, r := 19247, t := 34035, hrt := by decide, hc1 := Block35328.hc1421711, hpExp := Block35328.hpExp421711, ht := by decide },
  { original := ⟨35435, by norm_num⟩, p := 421711, hp := Block35328.hp421711, r := 276777, t := 128770, hrt := by decide, hc1 := Block35328.hc1421711, hpExp := Block35328.hpExp421711, ht := by decide },
  { original := ⟨35436, by norm_num⟩, p := 421717, hp := Block35328.hp421717, r := 101695, t := 417755, hrt := by decide, hc1 := Block35328.hc1421717, hpExp := Block35328.hpExp421717, ht := by decide },
  { original := ⟨35437, by norm_num⟩, p := 421717, hp := Block35328.hp421717, r := 334391, t := 383147, hrt := by decide, hc1 := Block35328.hc1421717, hpExp := Block35328.hpExp421717, ht := by decide },
  { original := ⟨35438, by norm_num⟩, p := 421717, hp := Block35328.hp421717, r := 411420, t := 42532, hrt := by decide, hc1 := Block35328.hc1421717, hpExp := Block35328.hpExp421717, ht := by decide },
  { original := ⟨35439, by norm_num⟩, p := 421727, hp := Block35328.hp421727, r := 413214, t := 171298, hrt := by decide, hc1 := Block35328.hc1421727, hpExp := Block35328.hpExp421727, ht := by decide },
  { original := ⟨35440, by norm_num⟩, p := 421739, hp := Block35328.hp421739, r := 328368, t := 371878, hrt := by decide, hc1 := Block35328.hc1421739, hpExp := Block35328.hpExp421739, ht := by decide },
  { original := ⟨35441, by norm_num⟩, p := 421783, hp := Block35328.hp421783, r := 411071, t := 327424, hrt := by decide, hc1 := Block35328.hc1421783, hpExp := Block35328.hpExp421783, ht := by decide },
  { original := ⟨35442, by norm_num⟩, p := 421801, hp := Block35328.hp421801, r := 5855, t := 138132, hrt := by decide, hc1 := Block35328.hc1421801, hpExp := Block35328.hpExp421801, ht := by decide },
  { original := ⟨35443, by norm_num⟩, p := 421847, hp := Block35328.hp421847, r := 179091, t := 357015, hrt := by decide, hc1 := Block35328.hc1421847, hpExp := Block35328.hpExp421847, ht := by decide },
  { original := ⟨35444, by norm_num⟩, p := 421891, hp := Block35328.hp421891, r := 413517, t := 216125, hrt := by decide, hc1 := Block35328.hc1421891, hpExp := Block35328.hpExp421891, ht := by decide },
  { original := ⟨35445, by norm_num⟩, p := 421907, hp := Block35328.hp421907, r := 106106, t := 48646, hrt := by decide, hc1 := Block35328.hc1421907, hpExp := Block35328.hpExp421907, ht := by decide },
  { original := ⟨35446, by norm_num⟩, p := 421943, hp := Block35328.hp421943, r := 260691, t := 137730, hrt := by decide, hc1 := Block35328.hc1421943, hpExp := Block35328.hpExp421943, ht := by decide },
  { original := ⟨35447, by norm_num⟩, p := 421973, hp := Block35328.hp421973, r := 197461, t := 223642, hrt := by decide, hc1 := Block35328.hc1421973, hpExp := Block35328.hpExp421973, ht := by decide },
  { original := ⟨35448, by norm_num⟩, p := 421987, hp := Block35328.hp421987, r := 59436, t := 37316, hrt := by decide, hc1 := Block35328.hc1421987, hpExp := Block35328.hpExp421987, ht := by decide },
  { original := ⟨35449, by norm_num⟩, p := 421987, hp := Block35328.hp421987, r := 130367, t := 362375, hrt := by decide, hc1 := Block35328.hc1421987, hpExp := Block35328.hpExp421987, ht := by decide },
  { original := ⟨35450, by norm_num⟩, p := 421987, hp := Block35328.hp421987, r := 187679, t := 22296, hrt := by decide, hc1 := Block35328.hc1421987, hpExp := Block35328.hpExp421987, ht := by decide },
  { original := ⟨35451, by norm_num⟩, p := 422029, hp := Block35328.hp422029, r := 380651, t := 9599, hrt := by decide, hc1 := Block35328.hc1422029, hpExp := Block35328.hpExp422029, ht := by decide },
  { original := ⟨35452, by norm_num⟩, p := 422041, hp := Block35328.hp422041, r := 262890, t := 335540, hrt := by decide, hc1 := Block35328.hc1422041, hpExp := Block35328.hpExp422041, ht := by decide },
  { original := ⟨35453, by norm_num⟩, p := 422057, hp := Block35328.hp422057, r := 79022, t := 366256, hrt := by decide, hc1 := Block35328.hc1422057, hpExp := Block35328.hpExp422057, ht := by decide },
  { original := ⟨35454, by norm_num⟩, p := 422063, hp := Block35328.hp422063, r := 182101, t := 218142, hrt := by decide, hc1 := Block35328.hc1422063, hpExp := Block35328.hpExp422063, ht := by decide },
  { original := ⟨35455, by norm_num⟩, p := 422069, hp := Block35328.hp422069, r := 5036, t := 55575, hrt := by decide, hc1 := Block35328.hc1422069, hpExp := Block35328.hpExp422069, ht := by decide },
  { original := ⟨35456, by norm_num⟩, p := 422069, hp := Block35328.hp422069, r := 59278, t := 276270, hrt := by decide, hc1 := Block35328.hc1422069, hpExp := Block35328.hpExp422069, ht := by decide },
  { original := ⟨35457, by norm_num⟩, p := 422069, hp := Block35328.hp422069, r := 368949, t := 90224, hrt := by decide, hc1 := Block35328.hc1422069, hpExp := Block35328.hpExp422069, ht := by decide },
  { original := ⟨35458, by norm_num⟩, p := 422089, hp := Block35328.hp422089, r := 136298, t := 189847, hrt := by decide, hc1 := Block35328.hc1422089, hpExp := Block35328.hpExp422089, ht := by decide },
  { original := ⟨35459, by norm_num⟩, p := 422099, hp := Block35328.hp422099, r := 416705, t := 172254, hrt := by decide, hc1 := Block35328.hc1422099, hpExp := Block35328.hpExp422099, ht := by decide },
  { original := ⟨35460, by norm_num⟩, p := 422101, hp := Block35328.hp422101, r := 280688, t := 414408, hrt := by decide, hc1 := Block35328.hc1422101, hpExp := Block35328.hpExp422101, ht := by decide },
  { original := ⟨35461, by norm_num⟩, p := 422111, hp := Block35328.hp422111, r := 229047, t := 151669, hrt := by decide, hc1 := Block35328.hc1422111, hpExp := Block35328.hpExp422111, ht := by decide },
  { original := ⟨35462, by norm_num⟩, p := 422129, hp := Block35328.hp422129, r := 55052, t := 153822, hrt := by decide, hc1 := Block35328.hc1422129, hpExp := Block35328.hpExp422129, ht := by decide },
  { original := ⟨35463, by norm_num⟩, p := 422137, hp := Block35328.hp422137, r := 229268, t := 406065, hrt := by decide, hc1 := Block35328.hc1422137, hpExp := Block35328.hpExp422137, ht := by decide },
  { original := ⟨35464, by norm_num⟩, p := 422137, hp := Block35328.hp422137, r := 360846, t := 151097, hrt := by decide, hc1 := Block35328.hc1422137, hpExp := Block35328.hpExp422137, ht := by decide },
  { original := ⟨35465, by norm_num⟩, p := 422137, hp := Block35328.hp422137, r := 395553, t := 287112, hrt := by decide, hc1 := Block35328.hc1422137, hpExp := Block35328.hpExp422137, ht := by decide },
  { original := ⟨35466, by norm_num⟩, p := 422183, hp := Block35328.hp422183, r := 227319, t := 355984, hrt := by decide, hc1 := Block35328.hc1422183, hpExp := Block35328.hpExp422183, ht := by decide },
  { original := ⟨35467, by norm_num⟩, p := 422209, hp := Block35328.hp422209, r := 11437, t := 157297, hrt := by decide, hc1 := Block35328.hc1422209, hpExp := Block35328.hpExp422209, ht := by decide },
  { original := ⟨35468, by norm_num⟩, p := 422209, hp := Block35328.hp422209, r := 33981, t := 107762, hrt := by decide, hc1 := Block35328.hc1422209, hpExp := Block35328.hpExp422209, ht := by decide },
  { original := ⟨35469, by norm_num⟩, p := 422209, hp := Block35328.hp422209, r := 412302, t := 157150, hrt := by decide, hc1 := Block35328.hc1422209, hpExp := Block35328.hpExp422209, ht := by decide },
  { original := ⟨35470, by norm_num⟩, p := 422231, hp := Block35328.hp422231, r := 182828, t := 93744, hrt := by decide, hc1 := Block35328.hc1422231, hpExp := Block35328.hpExp422231, ht := by decide },
  { original := ⟨35471, by norm_num⟩, p := 422239, hp := Block35328.hp422239, r := 41815, t := 243658, hrt := by decide, hc1 := Block35328.hc1422239, hpExp := Block35328.hpExp422239, ht := by decide },
  { original := ⟨35472, by norm_num⟩, p := 422239, hp := Block35328.hp422239, r := 233771, t := 168412, hrt := by decide, hc1 := Block35328.hc1422239, hpExp := Block35328.hpExp422239, ht := by decide },
  { original := ⟨35473, by norm_num⟩, p := 422239, hp := Block35328.hp422239, r := 332979, t := 10169, hrt := by decide, hc1 := Block35328.hc1422239, hpExp := Block35328.hpExp422239, ht := by decide },
  { original := ⟨35474, by norm_num⟩, p := 422243, hp := Block35328.hp422243, r := 152633, t := 308457, hrt := by decide, hc1 := Block35328.hc1422243, hpExp := Block35328.hpExp422243, ht := by decide },
  { original := ⟨35475, by norm_num⟩, p := 422243, hp := Block35328.hp422243, r := 182781, t := 370490, hrt := by decide, hc1 := Block35328.hc1422243, hpExp := Block35328.hpExp422243, ht := by decide },
  { original := ⟨35476, by norm_num⟩, p := 422243, hp := Block35328.hp422243, r := 284573, t := 165539, hrt := by decide, hc1 := Block35328.hc1422243, hpExp := Block35328.hpExp422243, ht := by decide },
  { original := ⟨35477, by norm_num⟩, p := 422249, hp := Block35328.hp422249, r := 117152, t := 185256, hrt := by decide, hc1 := Block35328.hc1422249, hpExp := Block35328.hpExp422249, ht := by decide },
  { original := ⟨35478, by norm_num⟩, p := 422249, hp := Block35328.hp422249, r := 376856, t := 37213, hrt := by decide, hc1 := Block35328.hc1422249, hpExp := Block35328.hpExp422249, ht := by decide },
  { original := ⟨35479, by norm_num⟩, p := 422249, hp := Block35328.hp422249, r := 384880, t := 199780, hrt := by decide, hc1 := Block35328.hc1422249, hpExp := Block35328.hpExp422249, ht := by decide },
  { original := ⟨35480, by norm_num⟩, p := 422267, hp := Block35328.hp422267, r := 311069, t := 5508, hrt := by decide, hc1 := Block35328.hc1422267, hpExp := Block35328.hpExp422267, ht := by decide },
  { original := ⟨35481, by norm_num⟩, p := 422287, hp := Block35328.hp422287, r := 21293, t := 220368, hrt := by decide, hc1 := Block35328.hc1422287, hpExp := Block35328.hpExp422287, ht := by decide },
  { original := ⟨35482, by norm_num⟩, p := 422287, hp := Block35328.hp422287, r := 159320, t := 406426, hrt := by decide, hc1 := Block35328.hc1422287, hpExp := Block35328.hpExp422287, ht := by decide },
  { original := ⟨35483, by norm_num⟩, p := 422287, hp := Block35328.hp422287, r := 239947, t := 217780, hrt := by decide, hc1 := Block35328.hc1422287, hpExp := Block35328.hpExp422287, ht := by decide },
  { original := ⟨35484, by norm_num⟩, p := 422309, hp := Block35328.hp422309, r := 328633, t := 49591, hrt := by decide, hc1 := Block35328.hc1422309, hpExp := Block35328.hpExp422309, ht := by decide },
  { original := ⟨35485, by norm_num⟩, p := 422321, hp := Block35328.hp422321, r := 5885, t := 358361, hrt := by decide, hc1 := Block35328.hc1422321, hpExp := Block35328.hpExp422321, ht := by decide },
  { original := ⟨35486, by norm_num⟩, p := 422321, hp := Block35328.hp422321, r := 249066, t := 188034, hrt := by decide, hc1 := Block35328.hc1422321, hpExp := Block35328.hpExp422321, ht := by decide },
  { original := ⟨35487, by norm_num⟩, p := 422321, hp := Block35328.hp422321, r := 315231, t := 298247, hrt := by decide, hc1 := Block35328.hc1422321, hpExp := Block35328.hpExp422321, ht := by decide },
  { original := ⟨35488, by norm_num⟩, p := 422339, hp := Block35328.hp422339, r := 90548, t := 88771, hrt := by decide, hc1 := Block35328.hc1422339, hpExp := Block35328.hpExp422339, ht := by decide },
  { original := ⟨35489, by norm_num⟩, p := 422353, hp := Block35328.hp422353, r := 74432, t := 33693, hrt := by decide, hc1 := Block35328.hc1422353, hpExp := Block35328.hpExp422353, ht := by decide },
  { original := ⟨35490, by norm_num⟩, p := 422353, hp := Block35328.hp422353, r := 135426, t := 420726, hrt := by decide, hc1 := Block35328.hc1422353, hpExp := Block35328.hpExp422353, ht := by decide },
  { original := ⟨35491, by norm_num⟩, p := 422353, hp := Block35328.hp422353, r := 342224, t := 390287, hrt := by decide, hc1 := Block35328.hc1422353, hpExp := Block35328.hpExp422353, ht := by decide },
  { original := ⟨35492, by norm_num⟩, p := 422407, hp := Block35328.hp422407, r := 117220, t := 169043, hrt := by decide, hc1 := Block35328.hc1422407, hpExp := Block35328.hpExp422407, ht := by decide },
  { original := ⟨35493, by norm_num⟩, p := 422431, hp := Block35328.hp422431, r := 255269, t := 302399, hrt := by decide, hc1 := Block35328.hc1422431, hpExp := Block35328.hpExp422431, ht := by decide },
  { original := ⟨35494, by norm_num⟩, p := 422453, hp := Block35328.hp422453, r := 33077, t := 408392, hrt := by decide, hc1 := Block35328.hc1422453, hpExp := Block35328.hpExp422453, ht := by decide },
  { original := ⟨35495, by norm_num⟩, p := 422453, hp := Block35328.hp422453, r := 144757, t := 21230, hrt := by decide, hc1 := Block35328.hc1422453, hpExp := Block35328.hpExp422453, ht := by decide },
  { original := ⟨35496, by norm_num⟩, p := 422453, hp := Block35328.hp422453, r := 378152, t := 415284, hrt := by decide, hc1 := Block35328.hc1422453, hpExp := Block35328.hpExp422453, ht := by decide },
  { original := ⟨35497, by norm_num⟩, p := 422459, hp := Block35328.hp422459, r := 323553, t := 327165, hrt := by decide, hc1 := Block35328.hc1422459, hpExp := Block35328.hpExp422459, ht := by decide },
  { original := ⟨35498, by norm_num⟩, p := 422537, hp := Block35328.hp422537, r := 420005, t := 236074, hrt := by decide, hc1 := Block35328.hc1422537, hpExp := Block35328.hpExp422537, ht := by decide },
  { original := ⟨35499, by norm_num⟩, p := 422549, hp := Block35328.hp422549, r := 60941, t := 118826, hrt := by decide, hc1 := Block35328.hc1422549, hpExp := Block35328.hpExp422549, ht := by decide },
  { original := ⟨35500, by norm_num⟩, p := 422549, hp := Block35328.hp422549, r := 203237, t := 156691, hrt := by decide, hc1 := Block35328.hc1422549, hpExp := Block35328.hpExp422549, ht := by decide },
  { original := ⟨35501, by norm_num⟩, p := 422549, hp := Block35328.hp422549, r := 281389, t := 147032, hrt := by decide, hc1 := Block35328.hc1422549, hpExp := Block35328.hpExp422549, ht := by decide },
  { original := ⟨35502, by norm_num⟩, p := 422551, hp := Block35328.hp422551, r := 209983, t := 412053, hrt := by decide, hc1 := Block35328.hc1422551, hpExp := Block35328.hpExp422551, ht := by decide },
  { original := ⟨35503, by norm_num⟩, p := 422551, hp := Block35328.hp422551, r := 392620, t := 274761, hrt := by decide, hc1 := Block35328.hc1422551, hpExp := Block35328.hpExp422551, ht := by decide },
  { original := ⟨35504, by norm_num⟩, p := 422551, hp := Block35328.hp422551, r := 414409, t := 158288, hrt := by decide, hc1 := Block35328.hc1422551, hpExp := Block35328.hpExp422551, ht := by decide },
  { original := ⟨35505, by norm_num⟩, p := 422557, hp := Block35328.hp422557, r := 165643, t := 234454, hrt := by decide, hc1 := Block35328.hc1422557, hpExp := Block35328.hpExp422557, ht := by decide },
  { original := ⟨35506, by norm_num⟩, p := 422563, hp := Block35328.hp422563, r := 24528, t := 313982, hrt := by decide, hc1 := Block35328.hc1422563, hpExp := Block35328.hpExp422563, ht := by decide },
  { original := ⟨35507, by norm_num⟩, p := 422573, hp := Block35328.hp422573, r := 406292, t := 326500, hrt := by decide, hc1 := Block35328.hc1422573, hpExp := Block35328.hpExp422573, ht := by decide },
  { original := ⟨35508, by norm_num⟩, p := 422581, hp := Block35328.hp422581, r := 10412, t := 258276, hrt := by decide, hc1 := Block35328.hc1422581, hpExp := Block35328.hpExp422581, ht := by decide },
  { original := ⟨35509, by norm_num⟩, p := 422627, hp := Block35328.hp422627, r := 236713, t := 369676, hrt := by decide, hc1 := Block35328.hc1422627, hpExp := Block35328.hpExp422627, ht := by decide },
  { original := ⟨35510, by norm_num⟩, p := 422689, hp := Block35328.hp422689, r := 150683, t := 41539, hrt := by decide, hc1 := Block35328.hc1422689, hpExp := Block35328.hpExp422689, ht := by decide },
  { original := ⟨35511, by norm_num⟩, p := 422701, hp := Block35328.hp422701, r := 356421, t := 366174, hrt := by decide, hc1 := Block35328.hc1422701, hpExp := Block35328.hpExp422701, ht := by decide },
  { original := ⟨35512, by norm_num⟩, p := 422707, hp := Block35328.hp422707, r := 315597, t := 68746, hrt := by decide, hc1 := Block35328.hc1422707, hpExp := Block35328.hpExp422707, ht := by decide },
  { original := ⟨35513, by norm_num⟩, p := 422711, hp := Block35328.hp422711, r := 267444, t := 138733, hrt := by decide, hc1 := Block35328.hc1422711, hpExp := Block35328.hpExp422711, ht := by decide },
  { original := ⟨35514, by norm_num⟩, p := 422711, hp := Block35328.hp422711, r := 312542, t := 40455, hrt := by decide, hc1 := Block35328.hc1422711, hpExp := Block35328.hpExp422711, ht := by decide },
  { original := ⟨35515, by norm_num⟩, p := 422711, hp := Block35328.hp422711, r := 328470, t := 243523, hrt := by decide, hc1 := Block35328.hc1422711, hpExp := Block35328.hpExp422711, ht := by decide },
  { original := ⟨35516, by norm_num⟩, p := 422749, hp := Block35328.hp422749, r := 19282, t := 271733, hrt := by decide, hc1 := Block35328.hc1422749, hpExp := Block35328.hpExp422749, ht := by decide },
  { original := ⟨35517, by norm_num⟩, p := 422749, hp := Block35328.hp422749, r := 82703, t := 114480, hrt := by decide, hc1 := Block35328.hc1422749, hpExp := Block35328.hpExp422749, ht := by decide },
  { original := ⟨35518, by norm_num⟩, p := 422749, hp := Block35328.hp422749, r := 226422, t := 36536, hrt := by decide, hc1 := Block35328.hc1422749, hpExp := Block35328.hpExp422749, ht := by decide },
  { original := ⟨35519, by norm_num⟩, p := 422759, hp := Block35328.hp422759, r := 68650, t := 14399, hrt := by decide, hc1 := Block35328.hc1422759, hpExp := Block35328.hpExp422759, ht := by decide },
  { original := ⟨35520, by norm_num⟩, p := 422759, hp := Block35328.hp422759, r := 84121, t := 417026, hrt := by decide, hc1 := Block35328.hc1422759, hpExp := Block35328.hpExp422759, ht := by decide },
  { original := ⟨35521, by norm_num⟩, p := 422759, hp := Block35328.hp422759, r := 214702, t := 414093, hrt := by decide, hc1 := Block35328.hc1422759, hpExp := Block35328.hpExp422759, ht := by decide },
  { original := ⟨35522, by norm_num⟩, p := 422761, hp := Block35328.hp422761, r := 223592, t := 292575, hrt := by decide, hc1 := Block35328.hc1422761, hpExp := Block35328.hpExp422761, ht := by decide },
  { original := ⟨35523, by norm_num⟩, p := 422789, hp := Block35328.hp422789, r := 86895, t := 194733, hrt := by decide, hc1 := Block35328.hc1422789, hpExp := Block35328.hpExp422789, ht := by decide },
  { original := ⟨35524, by norm_num⟩, p := 422797, hp := Block35328.hp422797, r := 197102, t := 180645, hrt := by decide, hc1 := Block35328.hc1422797, hpExp := Block35328.hpExp422797, ht := by decide },
  { original := ⟨35525, by norm_num⟩, p := 422803, hp := Block35328.hp422803, r := 86174, t := 107907, hrt := by decide, hc1 := Block35328.hc1422803, hpExp := Block35328.hpExp422803, ht := by decide },
  { original := ⟨35526, by norm_num⟩, p := 422827, hp := Block35328.hp422827, r := 68453, t := 55847, hrt := by decide, hc1 := Block35328.hc1422827, hpExp := Block35328.hpExp422827, ht := by decide },
  { original := ⟨35527, by norm_num⟩, p := 422857, hp := Block35328.hp422857, r := 419015, t := 408975, hrt := by decide, hc1 := Block35328.hc1422857, hpExp := Block35328.hpExp422857, ht := by decide },
  { original := ⟨35528, by norm_num⟩, p := 422861, hp := Block35328.hp422861, r := 200290, t := 295079, hrt := by decide, hc1 := Block35328.hc1422861, hpExp := Block35328.hpExp422861, ht := by decide },
  { original := ⟨35529, by norm_num⟩, p := 422867, hp := Block35328.hp422867, r := 158803, t := 269265, hrt := by decide, hc1 := Block35328.hc1422867, hpExp := Block35328.hpExp422867, ht := by decide },
  { original := ⟨35530, by norm_num⟩, p := 422879, hp := Block35328.hp422879, r := 78940, t := 398946, hrt := by decide, hc1 := Block35328.hc1422879, hpExp := Block35328.hpExp422879, ht := by decide },
  { original := ⟨35531, by norm_num⟩, p := 422879, hp := Block35328.hp422879, r := 255182, t := 238279, hrt := by decide, hc1 := Block35328.hc1422879, hpExp := Block35328.hpExp422879, ht := by decide },
  { original := ⟨35532, by norm_num⟩, p := 422879, hp := Block35328.hp422879, r := 323257, t := 208533, hrt := by decide, hc1 := Block35328.hc1422879, hpExp := Block35328.hpExp422879, ht := by decide },
  { original := ⟨35533, by norm_num⟩, p := 422881, hp := Block35328.hp422881, r := 223679, t := 388483, hrt := by decide, hc1 := Block35328.hc1422881, hpExp := Block35328.hpExp422881, ht := by decide },
  { original := ⟨35534, by norm_num⟩, p := 422897, hp := Block35328.hp422897, r := 72020, t := 3983, hrt := by decide, hc1 := Block35328.hc1422897, hpExp := Block35328.hpExp422897, ht := by decide },
  { original := ⟨35535, by norm_num⟩, p := 422927, hp := Block35328.hp422927, r := 37963, t := 320977, hrt := by decide, hc1 := Block35328.hc1422927, hpExp := Block35328.hpExp422927, ht := by decide },
  { original := ⟨35536, by norm_num⟩, p := 422927, hp := Block35328.hp422927, r := 302673, t := 79666, hrt := by decide, hc1 := Block35328.hc1422927, hpExp := Block35328.hpExp422927, ht := by decide },
  { original := ⟨35537, by norm_num⟩, p := 422927, hp := Block35328.hp422927, r := 309232, t := 22284, hrt := by decide, hc1 := Block35328.hc1422927, hpExp := Block35328.hpExp422927, ht := by decide },
  { original := ⟨35538, by norm_num⟩, p := 422969, hp := Block35328.hp422969, r := 378796, t := 65557, hrt := by decide, hc1 := Block35328.hc1422969, hpExp := Block35328.hpExp422969, ht := by decide },
  { original := ⟨35539, by norm_num⟩, p := 422987, hp := Block35328.hp422987, r := 77609, t := 289116, hrt := by decide, hc1 := Block35328.hc1422987, hpExp := Block35328.hpExp422987, ht := by decide },
  { original := ⟨35540, by norm_num⟩, p := 423001, hp := Block35328.hp423001, r := 119053, t := 188223, hrt := by decide, hc1 := Block35328.hc1423001, hpExp := Block35328.hpExp423001, ht := by decide },
  { original := ⟨35541, by norm_num⟩, p := 423013, hp := Block35328.hp423013, r := 418009, t := 2810, hrt := by decide, hc1 := Block35328.hc1423013, hpExp := Block35328.hpExp423013, ht := by decide },
  { original := ⟨35542, by norm_num⟩, p := 423019, hp := Block35328.hp423019, r := 15110, t := 217862, hrt := by decide, hc1 := Block35328.hc1423019, hpExp := Block35328.hpExp423019, ht := by decide },
  { original := ⟨35543, by norm_num⟩, p := 423043, hp := Block35328.hp423043, r := 13114, t := 95466, hrt := by decide, hc1 := Block35328.hc1423043, hpExp := Block35328.hpExp423043, ht := by decide },
  { original := ⟨35544, by norm_num⟩, p := 423053, hp := Block35328.hp423053, r := 250879, t := 234799, hrt := by decide, hc1 := Block35328.hc1423053, hpExp := Block35328.hpExp423053, ht := by decide },
  { original := ⟨35545, by norm_num⟩, p := 423067, hp := Block35328.hp423067, r := 89015, t := 368180, hrt := by decide, hc1 := Block35328.hc1423067, hpExp := Block35328.hpExp423067, ht := by decide },
  { original := ⟨35546, by norm_num⟩, p := 423083, hp := Block35328.hp423083, r := 154668, t := 117219, hrt := by decide, hc1 := Block35328.hc1423083, hpExp := Block35328.hpExp423083, ht := by decide },
  { original := ⟨35547, by norm_num⟩, p := 423091, hp := Block35328.hp423091, r := 251127, t := 63156, hrt := by decide, hc1 := Block35328.hc1423091, hpExp := Block35328.hpExp423091, ht := by decide },
  { original := ⟨35548, by norm_num⟩, p := 423097, hp := Block35328.hp423097, r := 114388, t := 291235, hrt := by decide, hc1 := Block35328.hc1423097, hpExp := Block35328.hpExp423097, ht := by decide },
  { original := ⟨35549, by norm_num⟩, p := 423109, hp := Block35328.hp423109, r := 84756, t := 287731, hrt := by decide, hc1 := Block35328.hc1423109, hpExp := Block35328.hpExp423109, ht := by decide },
  { original := ⟨35550, by norm_num⟩, p := 423109, hp := Block35328.hp423109, r := 153104, t := 191773, hrt := by decide, hc1 := Block35328.hc1423109, hpExp := Block35328.hpExp423109, ht := by decide },
  { original := ⟨35551, by norm_num⟩, p := 423109, hp := Block35328.hp423109, r := 321436, t := 366714, hrt := by decide, hc1 := Block35328.hc1423109, hpExp := Block35328.hpExp423109, ht := by decide },
  { original := ⟨35552, by norm_num⟩, p := 423127, hp := Block35328.hp423127, r := 4964, t := 358338, hrt := by decide, hc1 := Block35328.hc1423127, hpExp := Block35328.hpExp423127, ht := by decide },
  { original := ⟨35553, by norm_num⟩, p := 423127, hp := Block35328.hp423127, r := 186355, t := 339591, hrt := by decide, hc1 := Block35328.hc1423127, hpExp := Block35328.hpExp423127, ht := by decide },
  { original := ⟨35554, by norm_num⟩, p := 423127, hp := Block35328.hp423127, r := 355681, t := 148325, hrt := by decide, hc1 := Block35328.hc1423127, hpExp := Block35328.hpExp423127, ht := by decide },
  { original := ⟨35555, by norm_num⟩, p := 423133, hp := Block35328.hp423133, r := 245002, t := 368144, hrt := by decide, hc1 := Block35328.hc1423133, hpExp := Block35328.hpExp423133, ht := by decide },
  { original := ⟨35556, by norm_num⟩, p := 423179, hp := Block35328.hp423179, r := 17695, t := 341231, hrt := by decide, hc1 := Block35328.hc1423179, hpExp := Block35328.hpExp423179, ht := by decide },
  { original := ⟨35557, by norm_num⟩, p := 423179, hp := Block35328.hp423179, r := 124044, t := 263215, hrt := by decide, hc1 := Block35328.hc1423179, hpExp := Block35328.hpExp423179, ht := by decide },
  { original := ⟨35558, by norm_num⟩, p := 423179, hp := Block35328.hp423179, r := 315372, t := 241912, hrt := by decide, hc1 := Block35328.hc1423179, hpExp := Block35328.hpExp423179, ht := by decide },
  { original := ⟨35559, by norm_num⟩, p := 423191, hp := Block35328.hp423191, r := 304574, t := 319625, hrt := by decide, hc1 := Block35328.hc1423191, hpExp := Block35328.hpExp423191, ht := by decide },
  { original := ⟨35560, by norm_num⟩, p := 423191, hp := Block35328.hp423191, r := 377218, t := 177665, hrt := by decide, hc1 := Block35328.hc1423191, hpExp := Block35328.hpExp423191, ht := by decide },
  { original := ⟨35561, by norm_num⟩, p := 423191, hp := Block35328.hp423191, r := 422653, t := 349092, hrt := by decide, hc1 := Block35328.hc1423191, hpExp := Block35328.hpExp423191, ht := by decide },
  { original := ⟨35562, by norm_num⟩, p := 423209, hp := Block35328.hp423209, r := 78094, t := 318154, hrt := by decide, hc1 := Block35328.hc1423209, hpExp := Block35328.hpExp423209, ht := by decide },
  { original := ⟨35563, by norm_num⟩, p := 423209, hp := Block35328.hp423209, r := 268643, t := 3193, hrt := by decide, hc1 := Block35328.hc1423209, hpExp := Block35328.hpExp423209, ht := by decide },
  { original := ⟨35564, by norm_num⟩, p := 423209, hp := Block35328.hp423209, r := 338424, t := 101862, hrt := by decide, hc1 := Block35328.hc1423209, hpExp := Block35328.hpExp423209, ht := by decide },
  { original := ⟨35565, by norm_num⟩, p := 423221, hp := Block35328.hp423221, r := 156757, t := 113193, hrt := by decide, hc1 := Block35328.hc1423221, hpExp := Block35328.hpExp423221, ht := by decide },
  { original := ⟨35566, by norm_num⟩, p := 423221, hp := Block35328.hp423221, r := 191664, t := 103573, hrt := by decide, hc1 := Block35328.hc1423221, hpExp := Block35328.hpExp423221, ht := by decide },
  { original := ⟨35567, by norm_num⟩, p := 423221, hp := Block35328.hp423221, r := 354809, t := 206455, hrt := by decide, hc1 := Block35328.hc1423221, hpExp := Block35328.hpExp423221, ht := by decide },
  { original := ⟨35568, by norm_num⟩, p := 423257, hp := Block35328.hp423257, r := 320497, t := 256401, hrt := by decide, hc1 := Block35328.hc1423257, hpExp := Block35328.hpExp423257, ht := by decide },
  { original := ⟨35569, by norm_num⟩, p := 423259, hp := Block35328.hp423259, r := 24514, t := 120580, hrt := by decide, hc1 := Block35328.hc1423259, hpExp := Block35328.hpExp423259, ht := by decide },
  { original := ⟨35570, by norm_num⟩, p := 423277, hp := Block35328.hp423277, r := 319182, t := 96809, hrt := by decide, hc1 := Block35328.hc1423277, hpExp := Block35328.hpExp423277, ht := by decide },
  { original := ⟨35571, by norm_num⟩, p := 423287, hp := Block35328.hp423287, r := 201273, t := 29720, hrt := by decide, hc1 := Block35328.hc1423287, hpExp := Block35328.hpExp423287, ht := by decide },
  { original := ⟨35572, by norm_num⟩, p := 423289, hp := Block35328.hp423289, r := 89068, t := 345308, hrt := by decide, hc1 := Block35328.hc1423289, hpExp := Block35328.hpExp423289, ht := by decide },
  { original := ⟨35573, by norm_num⟩, p := 423307, hp := Block35328.hp423307, r := 99741, t := 156688, hrt := by decide, hc1 := Block35328.hc1423307, hpExp := Block35328.hpExp423307, ht := by decide },
  { original := ⟨35574, by norm_num⟩, p := 423323, hp := Block35328.hp423323, r := 413452, t := 210092, hrt := by decide, hc1 := Block35328.hc1423323, hpExp := Block35328.hpExp423323, ht := by decide },
  { original := ⟨35575, by norm_num⟩, p := 423341, hp := Block35328.hp423341, r := 65762, t := 82238, hrt := by decide, hc1 := Block35328.hc1423341, hpExp := Block35328.hpExp423341, ht := by decide },
  { original := ⟨35576, by norm_num⟩, p := 423341, hp := Block35328.hp423341, r := 258190, t := 12680, hrt := by decide, hc1 := Block35328.hc1423341, hpExp := Block35328.hpExp423341, ht := by decide },
  { original := ⟨35577, by norm_num⟩, p := 423341, hp := Block35328.hp423341, r := 389190, t := 328423, hrt := by decide, hc1 := Block35328.hc1423341, hpExp := Block35328.hpExp423341, ht := by decide },
  { original := ⟨35578, by norm_num⟩, p := 423389, hp := Block35328.hp423389, r := 250004, t := 42852, hrt := by decide, hc1 := Block35328.hc1423389, hpExp := Block35328.hpExp423389, ht := by decide },
  { original := ⟨35579, by norm_num⟩, p := 423403, hp := Block35328.hp423403, r := 257888, t := 334875, hrt := by decide, hc1 := Block35328.hc1423403, hpExp := Block35328.hpExp423403, ht := by decide },
  { original := ⟨35580, by norm_num⟩, p := 423413, hp := Block35328.hp423413, r := 205762, t := 156229, hrt := by decide, hc1 := Block35328.hc1423413, hpExp := Block35328.hpExp423413, ht := by decide },
  { original := ⟨35581, by norm_num⟩, p := 423431, hp := Block35328.hp423431, r := 304193, t := 230734, hrt := by decide, hc1 := Block35328.hc1423431, hpExp := Block35328.hpExp423431, ht := by decide },
  { original := ⟨35582, by norm_num⟩, p := 423461, hp := Block35328.hp423461, r := 48802, t := 327495, hrt := by decide, hc1 := Block35328.hc1423461, hpExp := Block35328.hpExp423461, ht := by decide },
  { original := ⟨35583, by norm_num⟩, p := 423461, hp := Block35328.hp423461, r := 93590, t := 23946, hrt := by decide, hc1 := Block35328.hc1423461, hpExp := Block35328.hpExp423461, ht := by decide },
  { original := ⟨35584, by norm_num⟩, p := 423461, hp := Block35328.hp423461, r := 214014, t := 72020, hrt := by decide, hc1 := Block35328.hc1423461, hpExp := Block35328.hpExp423461, ht := by decide },
  { original := ⟨35585, by norm_num⟩, p := 423469, hp := Block35328.hp423469, r := 293895, t := 356741, hrt := by decide, hc1 := Block35328.hc1423469, hpExp := Block35328.hpExp423469, ht := by decide },
  { original := ⟨35586, by norm_num⟩, p := 423497, hp := Block35328.hp423497, r := 255263, t := 243000, hrt := by decide, hc1 := Block35328.hc1423497, hpExp := Block35328.hpExp423497, ht := by decide },
  { original := ⟨35587, by norm_num⟩, p := 423503, hp := Block35328.hp423503, r := 137566, t := 55035, hrt := by decide, hc1 := Block35328.hc1423503, hpExp := Block35328.hpExp423503, ht := by decide },
  { original := ⟨35588, by norm_num⟩, p := 423541, hp := Block35328.hp423541, r := 30675, t := 411092, hrt := by decide, hc1 := Block35328.hc1423541, hpExp := Block35328.hpExp423541, ht := by decide },
  { original := ⟨35589, by norm_num⟩, p := 423547, hp := Block35328.hp423547, r := 164876, t := 115126, hrt := by decide, hc1 := Block35328.hc1423547, hpExp := Block35328.hpExp423547, ht := by decide },
  { original := ⟨35590, by norm_num⟩, p := 423547, hp := Block35328.hp423547, r := 188904, t := 155913, hrt := by decide, hc1 := Block35328.hc1423547, hpExp := Block35328.hpExp423547, ht := by decide },
  { original := ⟨35591, by norm_num⟩, p := 423547, hp := Block35328.hp423547, r := 272486, t := 152508, hrt := by decide, hc1 := Block35328.hc1423547, hpExp := Block35328.hpExp423547, ht := by decide },
  { original := ⟨35592, by norm_num⟩, p := 423559, hp := Block35328.hp423559, r := 1765, t := 318996, hrt := by decide, hc1 := Block35328.hc1423559, hpExp := Block35328.hpExp423559, ht := by decide },
  { original := ⟨35593, by norm_num⟩, p := 423559, hp := Block35328.hp423559, r := 261611, t := 330265, hrt := by decide, hc1 := Block35328.hc1423559, hpExp := Block35328.hpExp423559, ht := by decide },
  { original := ⟨35594, by norm_num⟩, p := 423559, hp := Block35328.hp423559, r := 421729, t := 197857, hrt := by decide, hc1 := Block35328.hc1423559, hpExp := Block35328.hpExp423559, ht := by decide },
  { original := ⟨35595, by norm_num⟩, p := 423581, hp := Block35328.hp423581, r := 69098, t := 212961, hrt := by decide, hc1 := Block35328.hc1423581, hpExp := Block35328.hpExp423581, ht := by decide },
  { original := ⟨35596, by norm_num⟩, p := 423601, hp := Block35328.hp423601, r := 46006, t := 213953, hrt := by decide, hc1 := Block35328.hc1423601, hpExp := Block35328.hpExp423601, ht := by decide },
  { original := ⟨35597, by norm_num⟩, p := 423601, hp := Block35328.hp423601, r := 338422, t := 380401, hrt := by decide, hc1 := Block35328.hc1423601, hpExp := Block35328.hpExp423601, ht := by decide },
  { original := ⟨35598, by norm_num⟩, p := 423601, hp := Block35328.hp423601, r := 346110, t := 252848, hrt := by decide, hc1 := Block35328.hc1423601, hpExp := Block35328.hpExp423601, ht := by decide },
  { original := ⟨35599, by norm_num⟩, p := 423617, hp := Block35328.hp423617, r := 132945, t := 420390, hrt := by decide, hc1 := Block35328.hc1423617, hpExp := Block35328.hpExp423617, ht := by decide },
  { original := ⟨35600, by norm_num⟩, p := 423727, hp := Block35328.hp423727, r := 316864, t := 209033, hrt := by decide, hc1 := Block35328.hc1423727, hpExp := Block35328.hpExp423727, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime35328 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert35328 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert35328_original : CertSeq 35328 cert35328 := by intro i; fin_cases i <;> rfl

theorem cert35328_rawRoot (i : Fin 256) : rawEval (cert35328 i).p (cert35328 i).r = 0 := by
  exact cert_rawRoot (cert35328 i)

@[simp] theorem prime35328_absNorm (i : Fin 256) :
    (prime35328 i).asIdeal.absNorm = (cert35328 i).p := by
  simp [prime35328]

@[simp] theorem prime35328_inertiaDeg (i : Fin 256) :
    (prime35328 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime35328]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert35328_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert35328_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35328_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime35328_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
