import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block34304
theorem hp407651 : Nat.Prime 407651 := by norm_num
theorem hc1407651 : (K28Cubic.c1 : ZMod 407651) ≠ 0 := by decide
theorem hpExp407651 : ¬ 407651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407657 : Nat.Prime 407657 := by norm_num
theorem hc1407657 : (K28Cubic.c1 : ZMod 407657) ≠ 0 := by decide
theorem hpExp407657 : ¬ 407657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407669 : Nat.Prime 407669 := by norm_num
theorem hc1407669 : (K28Cubic.c1 : ZMod 407669) ≠ 0 := by decide
theorem hpExp407669 : ¬ 407669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407699 : Nat.Prime 407699 := by norm_num
theorem hc1407699 : (K28Cubic.c1 : ZMod 407699) ≠ 0 := by decide
theorem hpExp407699 : ¬ 407699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407707 : Nat.Prime 407707 := by norm_num
theorem hc1407707 : (K28Cubic.c1 : ZMod 407707) ≠ 0 := by decide
theorem hpExp407707 : ¬ 407707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407717 : Nat.Prime 407717 := by norm_num
theorem hc1407717 : (K28Cubic.c1 : ZMod 407717) ≠ 0 := by decide
theorem hpExp407717 : ¬ 407717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407723 : Nat.Prime 407723 := by norm_num
theorem hc1407723 : (K28Cubic.c1 : ZMod 407723) ≠ 0 := by decide
theorem hpExp407723 : ¬ 407723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407747 : Nat.Prime 407747 := by norm_num
theorem hc1407747 : (K28Cubic.c1 : ZMod 407747) ≠ 0 := by decide
theorem hpExp407747 : ¬ 407747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407789 : Nat.Prime 407789 := by norm_num
theorem hc1407789 : (K28Cubic.c1 : ZMod 407789) ≠ 0 := by decide
theorem hpExp407789 : ¬ 407789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407791 : Nat.Prime 407791 := by norm_num
theorem hc1407791 : (K28Cubic.c1 : ZMod 407791) ≠ 0 := by decide
theorem hpExp407791 : ¬ 407791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407801 : Nat.Prime 407801 := by norm_num
theorem hc1407801 : (K28Cubic.c1 : ZMod 407801) ≠ 0 := by decide
theorem hpExp407801 : ¬ 407801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407821 : Nat.Prime 407821 := by norm_num
theorem hc1407821 : (K28Cubic.c1 : ZMod 407821) ≠ 0 := by decide
theorem hpExp407821 : ¬ 407821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407833 : Nat.Prime 407833 := by norm_num
theorem hc1407833 : (K28Cubic.c1 : ZMod 407833) ≠ 0 := by decide
theorem hpExp407833 : ¬ 407833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407843 : Nat.Prime 407843 := by norm_num
theorem hc1407843 : (K28Cubic.c1 : ZMod 407843) ≠ 0 := by decide
theorem hpExp407843 : ¬ 407843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407857 : Nat.Prime 407857 := by norm_num
theorem hc1407857 : (K28Cubic.c1 : ZMod 407857) ≠ 0 := by decide
theorem hpExp407857 : ¬ 407857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407861 : Nat.Prime 407861 := by norm_num
theorem hc1407861 : (K28Cubic.c1 : ZMod 407861) ≠ 0 := by decide
theorem hpExp407861 : ¬ 407861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407879 : Nat.Prime 407879 := by norm_num
theorem hc1407879 : (K28Cubic.c1 : ZMod 407879) ≠ 0 := by decide
theorem hpExp407879 : ¬ 407879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407893 : Nat.Prime 407893 := by norm_num
theorem hc1407893 : (K28Cubic.c1 : ZMod 407893) ≠ 0 := by decide
theorem hpExp407893 : ¬ 407893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407899 : Nat.Prime 407899 := by norm_num
theorem hc1407899 : (K28Cubic.c1 : ZMod 407899) ≠ 0 := by decide
theorem hpExp407899 : ¬ 407899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407917 : Nat.Prime 407917 := by norm_num
theorem hc1407917 : (K28Cubic.c1 : ZMod 407917) ≠ 0 := by decide
theorem hpExp407917 : ¬ 407917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407959 : Nat.Prime 407959 := by norm_num
theorem hc1407959 : (K28Cubic.c1 : ZMod 407959) ≠ 0 := by decide
theorem hpExp407959 : ¬ 407959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407969 : Nat.Prime 407969 := by norm_num
theorem hc1407969 : (K28Cubic.c1 : ZMod 407969) ≠ 0 := by decide
theorem hpExp407969 : ¬ 407969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407971 : Nat.Prime 407971 := by norm_num
theorem hc1407971 : (K28Cubic.c1 : ZMod 407971) ≠ 0 := by decide
theorem hpExp407971 : ¬ 407971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407977 : Nat.Prime 407977 := by norm_num
theorem hc1407977 : (K28Cubic.c1 : ZMod 407977) ≠ 0 := by decide
theorem hpExp407977 : ¬ 407977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp407993 : Nat.Prime 407993 := by norm_num
theorem hc1407993 : (K28Cubic.c1 : ZMod 407993) ≠ 0 := by decide
theorem hpExp407993 : ¬ 407993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 407993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408041 : Nat.Prime 408041 := by norm_num
theorem hc1408041 : (K28Cubic.c1 : ZMod 408041) ≠ 0 := by decide
theorem hpExp408041 : ¬ 408041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408071 : Nat.Prime 408071 := by norm_num
theorem hc1408071 : (K28Cubic.c1 : ZMod 408071) ≠ 0 := by decide
theorem hpExp408071 : ¬ 408071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408091 : Nat.Prime 408091 := by norm_num
theorem hc1408091 : (K28Cubic.c1 : ZMod 408091) ≠ 0 := by decide
theorem hpExp408091 : ¬ 408091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408131 : Nat.Prime 408131 := by norm_num
theorem hc1408131 : (K28Cubic.c1 : ZMod 408131) ≠ 0 := by decide
theorem hpExp408131 : ¬ 408131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408169 : Nat.Prime 408169 := by norm_num
theorem hc1408169 : (K28Cubic.c1 : ZMod 408169) ≠ 0 := by decide
theorem hpExp408169 : ¬ 408169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408197 : Nat.Prime 408197 := by norm_num
theorem hc1408197 : (K28Cubic.c1 : ZMod 408197) ≠ 0 := by decide
theorem hpExp408197 : ¬ 408197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408203 : Nat.Prime 408203 := by norm_num
theorem hc1408203 : (K28Cubic.c1 : ZMod 408203) ≠ 0 := by decide
theorem hpExp408203 : ¬ 408203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408211 : Nat.Prime 408211 := by norm_num
theorem hc1408211 : (K28Cubic.c1 : ZMod 408211) ≠ 0 := by decide
theorem hpExp408211 : ¬ 408211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408217 : Nat.Prime 408217 := by norm_num
theorem hc1408217 : (K28Cubic.c1 : ZMod 408217) ≠ 0 := by decide
theorem hpExp408217 : ¬ 408217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408223 : Nat.Prime 408223 := by norm_num
theorem hc1408223 : (K28Cubic.c1 : ZMod 408223) ≠ 0 := by decide
theorem hpExp408223 : ¬ 408223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408251 : Nat.Prime 408251 := by norm_num
theorem hc1408251 : (K28Cubic.c1 : ZMod 408251) ≠ 0 := by decide
theorem hpExp408251 : ¬ 408251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408263 : Nat.Prime 408263 := by norm_num
theorem hc1408263 : (K28Cubic.c1 : ZMod 408263) ≠ 0 := by decide
theorem hpExp408263 : ¬ 408263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408283 : Nat.Prime 408283 := by norm_num
theorem hc1408283 : (K28Cubic.c1 : ZMod 408283) ≠ 0 := by decide
theorem hpExp408283 : ¬ 408283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408337 : Nat.Prime 408337 := by norm_num
theorem hc1408337 : (K28Cubic.c1 : ZMod 408337) ≠ 0 := by decide
theorem hpExp408337 : ¬ 408337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408341 : Nat.Prime 408341 := by norm_num
theorem hc1408341 : (K28Cubic.c1 : ZMod 408341) ≠ 0 := by decide
theorem hpExp408341 : ¬ 408341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408361 : Nat.Prime 408361 := by norm_num
theorem hc1408361 : (K28Cubic.c1 : ZMod 408361) ≠ 0 := by decide
theorem hpExp408361 : ¬ 408361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408379 : Nat.Prime 408379 := by norm_num
theorem hc1408379 : (K28Cubic.c1 : ZMod 408379) ≠ 0 := by decide
theorem hpExp408379 : ¬ 408379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408389 : Nat.Prime 408389 := by norm_num
theorem hc1408389 : (K28Cubic.c1 : ZMod 408389) ≠ 0 := by decide
theorem hpExp408389 : ¬ 408389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408403 : Nat.Prime 408403 := by norm_num
theorem hc1408403 : (K28Cubic.c1 : ZMod 408403) ≠ 0 := by decide
theorem hpExp408403 : ¬ 408403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408413 : Nat.Prime 408413 := by norm_num
theorem hc1408413 : (K28Cubic.c1 : ZMod 408413) ≠ 0 := by decide
theorem hpExp408413 : ¬ 408413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408431 : Nat.Prime 408431 := by norm_num
theorem hc1408431 : (K28Cubic.c1 : ZMod 408431) ≠ 0 := by decide
theorem hpExp408431 : ¬ 408431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408433 : Nat.Prime 408433 := by norm_num
theorem hc1408433 : (K28Cubic.c1 : ZMod 408433) ≠ 0 := by decide
theorem hpExp408433 : ¬ 408433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408437 : Nat.Prime 408437 := by norm_num
theorem hc1408437 : (K28Cubic.c1 : ZMod 408437) ≠ 0 := by decide
theorem hpExp408437 : ¬ 408437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408469 : Nat.Prime 408469 := by norm_num
theorem hc1408469 : (K28Cubic.c1 : ZMod 408469) ≠ 0 := by decide
theorem hpExp408469 : ¬ 408469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408497 : Nat.Prime 408497 := by norm_num
theorem hc1408497 : (K28Cubic.c1 : ZMod 408497) ≠ 0 := by decide
theorem hpExp408497 : ¬ 408497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408533 : Nat.Prime 408533 := by norm_num
theorem hc1408533 : (K28Cubic.c1 : ZMod 408533) ≠ 0 := by decide
theorem hpExp408533 : ¬ 408533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408539 : Nat.Prime 408539 := by norm_num
theorem hc1408539 : (K28Cubic.c1 : ZMod 408539) ≠ 0 := by decide
theorem hpExp408539 : ¬ 408539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408563 : Nat.Prime 408563 := by norm_num
theorem hc1408563 : (K28Cubic.c1 : ZMod 408563) ≠ 0 := by decide
theorem hpExp408563 : ¬ 408563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408607 : Nat.Prime 408607 := by norm_num
theorem hc1408607 : (K28Cubic.c1 : ZMod 408607) ≠ 0 := by decide
theorem hpExp408607 : ¬ 408607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408637 : Nat.Prime 408637 := by norm_num
theorem hc1408637 : (K28Cubic.c1 : ZMod 408637) ≠ 0 := by decide
theorem hpExp408637 : ¬ 408637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408643 : Nat.Prime 408643 := by norm_num
theorem hc1408643 : (K28Cubic.c1 : ZMod 408643) ≠ 0 := by decide
theorem hpExp408643 : ¬ 408643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408659 : Nat.Prime 408659 := by norm_num
theorem hc1408659 : (K28Cubic.c1 : ZMod 408659) ≠ 0 := by decide
theorem hpExp408659 : ¬ 408659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408677 : Nat.Prime 408677 := by norm_num
theorem hc1408677 : (K28Cubic.c1 : ZMod 408677) ≠ 0 := by decide
theorem hpExp408677 : ¬ 408677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408691 : Nat.Prime 408691 := by norm_num
theorem hc1408691 : (K28Cubic.c1 : ZMod 408691) ≠ 0 := by decide
theorem hpExp408691 : ¬ 408691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408713 : Nat.Prime 408713 := by norm_num
theorem hc1408713 : (K28Cubic.c1 : ZMod 408713) ≠ 0 := by decide
theorem hpExp408713 : ¬ 408713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408719 : Nat.Prime 408719 := by norm_num
theorem hc1408719 : (K28Cubic.c1 : ZMod 408719) ≠ 0 := by decide
theorem hpExp408719 : ¬ 408719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408743 : Nat.Prime 408743 := by norm_num
theorem hc1408743 : (K28Cubic.c1 : ZMod 408743) ≠ 0 := by decide
theorem hpExp408743 : ¬ 408743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408763 : Nat.Prime 408763 := by norm_num
theorem hc1408763 : (K28Cubic.c1 : ZMod 408763) ≠ 0 := by decide
theorem hpExp408763 : ¬ 408763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408769 : Nat.Prime 408769 := by norm_num
theorem hc1408769 : (K28Cubic.c1 : ZMod 408769) ≠ 0 := by decide
theorem hpExp408769 : ¬ 408769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408773 : Nat.Prime 408773 := by norm_num
theorem hc1408773 : (K28Cubic.c1 : ZMod 408773) ≠ 0 := by decide
theorem hpExp408773 : ¬ 408773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408787 : Nat.Prime 408787 := by norm_num
theorem hc1408787 : (K28Cubic.c1 : ZMod 408787) ≠ 0 := by decide
theorem hpExp408787 : ¬ 408787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408841 : Nat.Prime 408841 := by norm_num
theorem hc1408841 : (K28Cubic.c1 : ZMod 408841) ≠ 0 := by decide
theorem hpExp408841 : ¬ 408841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408857 : Nat.Prime 408857 := by norm_num
theorem hc1408857 : (K28Cubic.c1 : ZMod 408857) ≠ 0 := by decide
theorem hpExp408857 : ¬ 408857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408869 : Nat.Prime 408869 := by norm_num
theorem hc1408869 : (K28Cubic.c1 : ZMod 408869) ≠ 0 := by decide
theorem hpExp408869 : ¬ 408869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408911 : Nat.Prime 408911 := by norm_num
theorem hc1408911 : (K28Cubic.c1 : ZMod 408911) ≠ 0 := by decide
theorem hpExp408911 : ¬ 408911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408913 : Nat.Prime 408913 := by norm_num
theorem hc1408913 : (K28Cubic.c1 : ZMod 408913) ≠ 0 := by decide
theorem hpExp408913 : ¬ 408913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408923 : Nat.Prime 408923 := by norm_num
theorem hc1408923 : (K28Cubic.c1 : ZMod 408923) ≠ 0 := by decide
theorem hpExp408923 : ¬ 408923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408943 : Nat.Prime 408943 := by norm_num
theorem hc1408943 : (K28Cubic.c1 : ZMod 408943) ≠ 0 := by decide
theorem hpExp408943 : ¬ 408943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408959 : Nat.Prime 408959 := by norm_num
theorem hc1408959 : (K28Cubic.c1 : ZMod 408959) ≠ 0 := by decide
theorem hpExp408959 : ¬ 408959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp408997 : Nat.Prime 408997 := by norm_num
theorem hc1408997 : (K28Cubic.c1 : ZMod 408997) ≠ 0 := by decide
theorem hpExp408997 : ¬ 408997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 408997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409007 : Nat.Prime 409007 := by norm_num
theorem hc1409007 : (K28Cubic.c1 : ZMod 409007) ≠ 0 := by decide
theorem hpExp409007 : ¬ 409007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409027 : Nat.Prime 409027 := by norm_num
theorem hc1409027 : (K28Cubic.c1 : ZMod 409027) ≠ 0 := by decide
theorem hpExp409027 : ¬ 409027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409063 : Nat.Prime 409063 := by norm_num
theorem hc1409063 : (K28Cubic.c1 : ZMod 409063) ≠ 0 := by decide
theorem hpExp409063 : ¬ 409063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409069 : Nat.Prime 409069 := by norm_num
theorem hc1409069 : (K28Cubic.c1 : ZMod 409069) ≠ 0 := by decide
theorem hpExp409069 : ¬ 409069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409081 : Nat.Prime 409081 := by norm_num
theorem hc1409081 : (K28Cubic.c1 : ZMod 409081) ≠ 0 := by decide
theorem hpExp409081 : ¬ 409081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409163 : Nat.Prime 409163 := by norm_num
theorem hc1409163 : (K28Cubic.c1 : ZMod 409163) ≠ 0 := by decide
theorem hpExp409163 : ¬ 409163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409177 : Nat.Prime 409177 := by norm_num
theorem hc1409177 : (K28Cubic.c1 : ZMod 409177) ≠ 0 := by decide
theorem hpExp409177 : ¬ 409177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409187 : Nat.Prime 409187 := by norm_num
theorem hc1409187 : (K28Cubic.c1 : ZMod 409187) ≠ 0 := by decide
theorem hpExp409187 : ¬ 409187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409217 : Nat.Prime 409217 := by norm_num
theorem hc1409217 : (K28Cubic.c1 : ZMod 409217) ≠ 0 := by decide
theorem hpExp409217 : ¬ 409217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409237 : Nat.Prime 409237 := by norm_num
theorem hc1409237 : (K28Cubic.c1 : ZMod 409237) ≠ 0 := by decide
theorem hpExp409237 : ¬ 409237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409259 : Nat.Prime 409259 := by norm_num
theorem hc1409259 : (K28Cubic.c1 : ZMod 409259) ≠ 0 := by decide
theorem hpExp409259 : ¬ 409259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409261 : Nat.Prime 409261 := by norm_num
theorem hc1409261 : (K28Cubic.c1 : ZMod 409261) ≠ 0 := by decide
theorem hpExp409261 : ¬ 409261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409271 : Nat.Prime 409271 := by norm_num
theorem hc1409271 : (K28Cubic.c1 : ZMod 409271) ≠ 0 := by decide
theorem hpExp409271 : ¬ 409271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409289 : Nat.Prime 409289 := by norm_num
theorem hc1409289 : (K28Cubic.c1 : ZMod 409289) ≠ 0 := by decide
theorem hpExp409289 : ¬ 409289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409291 : Nat.Prime 409291 := by norm_num
theorem hc1409291 : (K28Cubic.c1 : ZMod 409291) ≠ 0 := by decide
theorem hpExp409291 : ¬ 409291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409333 : Nat.Prime 409333 := by norm_num
theorem hc1409333 : (K28Cubic.c1 : ZMod 409333) ≠ 0 := by decide
theorem hpExp409333 : ¬ 409333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409337 : Nat.Prime 409337 := by norm_num
theorem hc1409337 : (K28Cubic.c1 : ZMod 409337) ≠ 0 := by decide
theorem hpExp409337 : ¬ 409337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409349 : Nat.Prime 409349 := by norm_num
theorem hc1409349 : (K28Cubic.c1 : ZMod 409349) ≠ 0 := by decide
theorem hpExp409349 : ¬ 409349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409351 : Nat.Prime 409351 := by norm_num
theorem hc1409351 : (K28Cubic.c1 : ZMod 409351) ≠ 0 := by decide
theorem hpExp409351 : ¬ 409351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409369 : Nat.Prime 409369 := by norm_num
theorem hc1409369 : (K28Cubic.c1 : ZMod 409369) ≠ 0 := by decide
theorem hpExp409369 : ¬ 409369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409397 : Nat.Prime 409397 := by norm_num
theorem hc1409397 : (K28Cubic.c1 : ZMod 409397) ≠ 0 := by decide
theorem hpExp409397 : ¬ 409397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409429 : Nat.Prime 409429 := by norm_num
theorem hc1409429 : (K28Cubic.c1 : ZMod 409429) ≠ 0 := by decide
theorem hpExp409429 : ¬ 409429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409433 : Nat.Prime 409433 := by norm_num
theorem hc1409433 : (K28Cubic.c1 : ZMod 409433) ≠ 0 := by decide
theorem hpExp409433 : ¬ 409433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409441 : Nat.Prime 409441 := by norm_num
theorem hc1409441 : (K28Cubic.c1 : ZMod 409441) ≠ 0 := by decide
theorem hpExp409441 : ¬ 409441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409463 : Nat.Prime 409463 := by norm_num
theorem hc1409463 : (K28Cubic.c1 : ZMod 409463) ≠ 0 := by decide
theorem hpExp409463 : ¬ 409463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409471 : Nat.Prime 409471 := by norm_num
theorem hc1409471 : (K28Cubic.c1 : ZMod 409471) ≠ 0 := by decide
theorem hpExp409471 : ¬ 409471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409477 : Nat.Prime 409477 := by norm_num
theorem hc1409477 : (K28Cubic.c1 : ZMod 409477) ≠ 0 := by decide
theorem hpExp409477 : ¬ 409477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409483 : Nat.Prime 409483 := by norm_num
theorem hc1409483 : (K28Cubic.c1 : ZMod 409483) ≠ 0 := by decide
theorem hpExp409483 : ¬ 409483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409499 : Nat.Prime 409499 := by norm_num
theorem hc1409499 : (K28Cubic.c1 : ZMod 409499) ≠ 0 := by decide
theorem hpExp409499 : ¬ 409499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409517 : Nat.Prime 409517 := by norm_num
theorem hc1409517 : (K28Cubic.c1 : ZMod 409517) ≠ 0 := by decide
theorem hpExp409517 : ¬ 409517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409523 : Nat.Prime 409523 := by norm_num
theorem hc1409523 : (K28Cubic.c1 : ZMod 409523) ≠ 0 := by decide
theorem hpExp409523 : ¬ 409523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409543 : Nat.Prime 409543 := by norm_num
theorem hc1409543 : (K28Cubic.c1 : ZMod 409543) ≠ 0 := by decide
theorem hpExp409543 : ¬ 409543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409573 : Nat.Prime 409573 := by norm_num
theorem hc1409573 : (K28Cubic.c1 : ZMod 409573) ≠ 0 := by decide
theorem hpExp409573 : ¬ 409573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409579 : Nat.Prime 409579 := by norm_num
theorem hc1409579 : (K28Cubic.c1 : ZMod 409579) ≠ 0 := by decide
theorem hpExp409579 : ¬ 409579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409589 : Nat.Prime 409589 := by norm_num
theorem hc1409589 : (K28Cubic.c1 : ZMod 409589) ≠ 0 := by decide
theorem hpExp409589 : ¬ 409589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409609 : Nat.Prime 409609 := by norm_num
theorem hc1409609 : (K28Cubic.c1 : ZMod 409609) ≠ 0 := by decide
theorem hpExp409609 : ¬ 409609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409639 : Nat.Prime 409639 := by norm_num
theorem hc1409639 : (K28Cubic.c1 : ZMod 409639) ≠ 0 := by decide
theorem hpExp409639 : ¬ 409639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409657 : Nat.Prime 409657 := by norm_num
theorem hc1409657 : (K28Cubic.c1 : ZMod 409657) ≠ 0 := by decide
theorem hpExp409657 : ¬ 409657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409691 : Nat.Prime 409691 := by norm_num
theorem hc1409691 : (K28Cubic.c1 : ZMod 409691) ≠ 0 := by decide
theorem hpExp409691 : ¬ 409691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409693 : Nat.Prime 409693 := by norm_num
theorem hc1409693 : (K28Cubic.c1 : ZMod 409693) ≠ 0 := by decide
theorem hpExp409693 : ¬ 409693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409729 : Nat.Prime 409729 := by norm_num
theorem hc1409729 : (K28Cubic.c1 : ZMod 409729) ≠ 0 := by decide
theorem hpExp409729 : ¬ 409729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409753 : Nat.Prime 409753 := by norm_num
theorem hc1409753 : (K28Cubic.c1 : ZMod 409753) ≠ 0 := by decide
theorem hpExp409753 : ¬ 409753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409823 : Nat.Prime 409823 := by norm_num
theorem hc1409823 : (K28Cubic.c1 : ZMod 409823) ≠ 0 := by decide
theorem hpExp409823 : ¬ 409823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409831 : Nat.Prime 409831 := by norm_num
theorem hc1409831 : (K28Cubic.c1 : ZMod 409831) ≠ 0 := by decide
theorem hpExp409831 : ¬ 409831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409841 : Nat.Prime 409841 := by norm_num
theorem hc1409841 : (K28Cubic.c1 : ZMod 409841) ≠ 0 := by decide
theorem hpExp409841 : ¬ 409841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409861 : Nat.Prime 409861 := by norm_num
theorem hc1409861 : (K28Cubic.c1 : ZMod 409861) ≠ 0 := by decide
theorem hpExp409861 : ¬ 409861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409867 : Nat.Prime 409867 := by norm_num
theorem hc1409867 : (K28Cubic.c1 : ZMod 409867) ≠ 0 := by decide
theorem hpExp409867 : ¬ 409867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409879 : Nat.Prime 409879 := by norm_num
theorem hc1409879 : (K28Cubic.c1 : ZMod 409879) ≠ 0 := by decide
theorem hpExp409879 : ¬ 409879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409889 : Nat.Prime 409889 := by norm_num
theorem hc1409889 : (K28Cubic.c1 : ZMod 409889) ≠ 0 := by decide
theorem hpExp409889 : ¬ 409889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409891 : Nat.Prime 409891 := by norm_num
theorem hc1409891 : (K28Cubic.c1 : ZMod 409891) ≠ 0 := by decide
theorem hpExp409891 : ¬ 409891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409897 : Nat.Prime 409897 := by norm_num
theorem hc1409897 : (K28Cubic.c1 : ZMod 409897) ≠ 0 := by decide
theorem hpExp409897 : ¬ 409897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409901 : Nat.Prime 409901 := by norm_num
theorem hc1409901 : (K28Cubic.c1 : ZMod 409901) ≠ 0 := by decide
theorem hpExp409901 : ¬ 409901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409909 : Nat.Prime 409909 := by norm_num
theorem hc1409909 : (K28Cubic.c1 : ZMod 409909) ≠ 0 := by decide
theorem hpExp409909 : ¬ 409909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409933 : Nat.Prime 409933 := by norm_num
theorem hc1409933 : (K28Cubic.c1 : ZMod 409933) ≠ 0 := by decide
theorem hpExp409933 : ¬ 409933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409943 : Nat.Prime 409943 := by norm_num
theorem hc1409943 : (K28Cubic.c1 : ZMod 409943) ≠ 0 := by decide
theorem hpExp409943 : ¬ 409943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409951 : Nat.Prime 409951 := by norm_num
theorem hc1409951 : (K28Cubic.c1 : ZMod 409951) ≠ 0 := by decide
theorem hpExp409951 : ¬ 409951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409961 : Nat.Prime 409961 := by norm_num
theorem hc1409961 : (K28Cubic.c1 : ZMod 409961) ≠ 0 := by decide
theorem hpExp409961 : ¬ 409961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409967 : Nat.Prime 409967 := by norm_num
theorem hc1409967 : (K28Cubic.c1 : ZMod 409967) ≠ 0 := by decide
theorem hpExp409967 : ¬ 409967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409993 : Nat.Prime 409993 := by norm_num
theorem hc1409993 : (K28Cubic.c1 : ZMod 409993) ≠ 0 := by decide
theorem hpExp409993 : ¬ 409993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp409999 : Nat.Prime 409999 := by norm_num
theorem hc1409999 : (K28Cubic.c1 : ZMod 409999) ≠ 0 := by decide
theorem hpExp409999 : ¬ 409999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410063 : Nat.Prime 410063 := by norm_num
theorem hc1410063 : (K28Cubic.c1 : ZMod 410063) ≠ 0 := by decide
theorem hpExp410063 : ¬ 410063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410087 : Nat.Prime 410087 := by norm_num
theorem hc1410087 : (K28Cubic.c1 : ZMod 410087) ≠ 0 := by decide
theorem hpExp410087 : ¬ 410087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410093 : Nat.Prime 410093 := by norm_num
theorem hc1410093 : (K28Cubic.c1 : ZMod 410093) ≠ 0 := by decide
theorem hpExp410093 : ¬ 410093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410117 : Nat.Prime 410117 := by norm_num
theorem hc1410117 : (K28Cubic.c1 : ZMod 410117) ≠ 0 := by decide
theorem hpExp410117 : ¬ 410117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410119 : Nat.Prime 410119 := by norm_num
theorem hc1410119 : (K28Cubic.c1 : ZMod 410119) ≠ 0 := by decide
theorem hpExp410119 : ¬ 410119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410141 : Nat.Prime 410141 := by norm_num
theorem hc1410141 : (K28Cubic.c1 : ZMod 410141) ≠ 0 := by decide
theorem hpExp410141 : ¬ 410141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410143 : Nat.Prime 410143 := by norm_num
theorem hc1410143 : (K28Cubic.c1 : ZMod 410143) ≠ 0 := by decide
theorem hpExp410143 : ¬ 410143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410149 : Nat.Prime 410149 := by norm_num
theorem hc1410149 : (K28Cubic.c1 : ZMod 410149) ≠ 0 := by decide
theorem hpExp410149 : ¬ 410149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410233 : Nat.Prime 410233 := by norm_num
theorem hc1410233 : (K28Cubic.c1 : ZMod 410233) ≠ 0 := by decide
theorem hpExp410233 : ¬ 410233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410239 : Nat.Prime 410239 := by norm_num
theorem hc1410239 : (K28Cubic.c1 : ZMod 410239) ≠ 0 := by decide
theorem hpExp410239 : ¬ 410239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410243 : Nat.Prime 410243 := by norm_num
theorem hc1410243 : (K28Cubic.c1 : ZMod 410243) ≠ 0 := by decide
theorem hpExp410243 : ¬ 410243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410257 : Nat.Prime 410257 := by norm_num
theorem hc1410257 : (K28Cubic.c1 : ZMod 410257) ≠ 0 := by decide
theorem hpExp410257 : ¬ 410257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410281 : Nat.Prime 410281 := by norm_num
theorem hc1410281 : (K28Cubic.c1 : ZMod 410281) ≠ 0 := by decide
theorem hpExp410281 : ¬ 410281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410317 : Nat.Prime 410317 := by norm_num
theorem hc1410317 : (K28Cubic.c1 : ZMod 410317) ≠ 0 := by decide
theorem hpExp410317 : ¬ 410317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410323 : Nat.Prime 410323 := by norm_num
theorem hc1410323 : (K28Cubic.c1 : ZMod 410323) ≠ 0 := by decide
theorem hpExp410323 : ¬ 410323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410339 : Nat.Prime 410339 := by norm_num
theorem hc1410339 : (K28Cubic.c1 : ZMod 410339) ≠ 0 := by decide
theorem hpExp410339 : ¬ 410339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410353 : Nat.Prime 410353 := by norm_num
theorem hc1410353 : (K28Cubic.c1 : ZMod 410353) ≠ 0 := by decide
theorem hpExp410353 : ¬ 410353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410401 : Nat.Prime 410401 := by norm_num
theorem hc1410401 : (K28Cubic.c1 : ZMod 410401) ≠ 0 := by decide
theorem hpExp410401 : ¬ 410401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410411 : Nat.Prime 410411 := by norm_num
theorem hc1410411 : (K28Cubic.c1 : ZMod 410411) ≠ 0 := by decide
theorem hpExp410411 : ¬ 410411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410413 : Nat.Prime 410413 := by norm_num
theorem hc1410413 : (K28Cubic.c1 : ZMod 410413) ≠ 0 := by decide
theorem hpExp410413 : ¬ 410413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410453 : Nat.Prime 410453 := by norm_num
theorem hc1410453 : (K28Cubic.c1 : ZMod 410453) ≠ 0 := by decide
theorem hpExp410453 : ¬ 410453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410461 : Nat.Prime 410461 := by norm_num
theorem hc1410461 : (K28Cubic.c1 : ZMod 410461) ≠ 0 := by decide
theorem hpExp410461 : ¬ 410461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410477 : Nat.Prime 410477 := by norm_num
theorem hc1410477 : (K28Cubic.c1 : ZMod 410477) ≠ 0 := by decide
theorem hpExp410477 : ¬ 410477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410489 : Nat.Prime 410489 := by norm_num
theorem hc1410489 : (K28Cubic.c1 : ZMod 410489) ≠ 0 := by decide
theorem hpExp410489 : ¬ 410489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410491 : Nat.Prime 410491 := by norm_num
theorem hc1410491 : (K28Cubic.c1 : ZMod 410491) ≠ 0 := by decide
theorem hpExp410491 : ¬ 410491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410513 : Nat.Prime 410513 := by norm_num
theorem hc1410513 : (K28Cubic.c1 : ZMod 410513) ≠ 0 := by decide
theorem hpExp410513 : ¬ 410513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp410519 : Nat.Prime 410519 := by norm_num
theorem hc1410519 : (K28Cubic.c1 : ZMod 410519) ≠ 0 := by decide
theorem hpExp410519 : ¬ 410519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 410519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block34304

/-- Raw-root certificates 34304 through 34559; original columns are stored explicitly. -/
def cert34304 : Fin 256 → RootCert := ![
  { original := ⟨34321, by norm_num⟩, p := 407651, hp := Block34304.hp407651, r := 157655, t := 360169, hrt := by decide, hc1 := Block34304.hc1407651, hpExp := Block34304.hpExp407651, ht := by decide },
  { original := ⟨34322, by norm_num⟩, p := 407651, hp := Block34304.hp407651, r := 187451, t := 188092, hrt := by decide, hc1 := Block34304.hc1407651, hpExp := Block34304.hpExp407651, ht := by decide },
  { original := ⟨34323, by norm_num⟩, p := 407651, hp := Block34304.hp407651, r := 327491, t := 267041, hrt := by decide, hc1 := Block34304.hc1407651, hpExp := Block34304.hpExp407651, ht := by decide },
  { original := ⟨34324, by norm_num⟩, p := 407657, hp := Block34304.hp407657, r := 144542, t := 151903, hrt := by decide, hc1 := Block34304.hc1407657, hpExp := Block34304.hpExp407657, ht := by decide },
  { original := ⟨34325, by norm_num⟩, p := 407669, hp := Block34304.hp407669, r := 4791, t := 157442, hrt := by decide, hc1 := Block34304.hc1407669, hpExp := Block34304.hpExp407669, ht := by decide },
  { original := ⟨34326, by norm_num⟩, p := 407699, hp := Block34304.hp407699, r := 100635, t := 151977, hrt := by decide, hc1 := Block34304.hc1407699, hpExp := Block34304.hpExp407699, ht := by decide },
  { original := ⟨34327, by norm_num⟩, p := 407699, hp := Block34304.hp407699, r := 304806, t := 327425, hrt := by decide, hc1 := Block34304.hc1407699, hpExp := Block34304.hpExp407699, ht := by decide },
  { original := ⟨34328, by norm_num⟩, p := 407699, hp := Block34304.hp407699, r := 356006, t := 335996, hrt := by decide, hc1 := Block34304.hc1407699, hpExp := Block34304.hpExp407699, ht := by decide },
  { original := ⟨34329, by norm_num⟩, p := 407707, hp := Block34304.hp407707, r := 78657, t := 72762, hrt := by decide, hc1 := Block34304.hc1407707, hpExp := Block34304.hpExp407707, ht := by decide },
  { original := ⟨34330, by norm_num⟩, p := 407707, hp := Block34304.hp407707, r := 131984, t := 42942, hrt := by decide, hc1 := Block34304.hc1407707, hpExp := Block34304.hpExp407707, ht := by decide },
  { original := ⟨34331, by norm_num⟩, p := 407707, hp := Block34304.hp407707, r := 198219, t := 292003, hrt := by decide, hc1 := Block34304.hc1407707, hpExp := Block34304.hpExp407707, ht := by decide },
  { original := ⟨34332, by norm_num⟩, p := 407717, hp := Block34304.hp407717, r := 219638, t := 310840, hrt := by decide, hc1 := Block34304.hc1407717, hpExp := Block34304.hpExp407717, ht := by decide },
  { original := ⟨34333, by norm_num⟩, p := 407723, hp := Block34304.hp407723, r := 350157, t := 34079, hrt := by decide, hc1 := Block34304.hc1407723, hpExp := Block34304.hpExp407723, ht := by decide },
  { original := ⟨34334, by norm_num⟩, p := 407747, hp := Block34304.hp407747, r := 131748, t := 272178, hrt := by decide, hc1 := Block34304.hc1407747, hpExp := Block34304.hpExp407747, ht := by decide },
  { original := ⟨34335, by norm_num⟩, p := 407789, hp := Block34304.hp407789, r := 209681, t := 128499, hrt := by decide, hc1 := Block34304.hc1407789, hpExp := Block34304.hpExp407789, ht := by decide },
  { original := ⟨34336, by norm_num⟩, p := 407791, hp := Block34304.hp407791, r := 79796, t := 80999, hrt := by decide, hc1 := Block34304.hc1407791, hpExp := Block34304.hpExp407791, ht := by decide },
  { original := ⟨34337, by norm_num⟩, p := 407801, hp := Block34304.hp407801, r := 400352, t := 313363, hrt := by decide, hc1 := Block34304.hc1407801, hpExp := Block34304.hpExp407801, ht := by decide },
  { original := ⟨34338, by norm_num⟩, p := 407821, hp := Block34304.hp407821, r := 270940, t := 401666, hrt := by decide, hc1 := Block34304.hc1407821, hpExp := Block34304.hpExp407821, ht := by decide },
  { original := ⟨34339, by norm_num⟩, p := 407833, hp := Block34304.hp407833, r := 186207, t := 157103, hrt := by decide, hc1 := Block34304.hc1407833, hpExp := Block34304.hpExp407833, ht := by decide },
  { original := ⟨34340, by norm_num⟩, p := 407843, hp := Block34304.hp407843, r := 290990, t := 254798, hrt := by decide, hc1 := Block34304.hc1407843, hpExp := Block34304.hpExp407843, ht := by decide },
  { original := ⟨34341, by norm_num⟩, p := 407857, hp := Block34304.hp407857, r := 42153, t := 53174, hrt := by decide, hc1 := Block34304.hc1407857, hpExp := Block34304.hpExp407857, ht := by decide },
  { original := ⟨34342, by norm_num⟩, p := 407861, hp := Block34304.hp407861, r := 334403, t := 4227, hrt := by decide, hc1 := Block34304.hc1407861, hpExp := Block34304.hpExp407861, ht := by decide },
  { original := ⟨34343, by norm_num⟩, p := 407879, hp := Block34304.hp407879, r := 43987, t := 1558, hrt := by decide, hc1 := Block34304.hc1407879, hpExp := Block34304.hpExp407879, ht := by decide },
  { original := ⟨34344, by norm_num⟩, p := 407893, hp := Block34304.hp407893, r := 402545, t := 319609, hrt := by decide, hc1 := Block34304.hc1407893, hpExp := Block34304.hpExp407893, ht := by decide },
  { original := ⟨34345, by norm_num⟩, p := 407899, hp := Block34304.hp407899, r := 88259, t := 392262, hrt := by decide, hc1 := Block34304.hc1407899, hpExp := Block34304.hpExp407899, ht := by decide },
  { original := ⟨34346, by norm_num⟩, p := 407917, hp := Block34304.hp407917, r := 245694, t := 166386, hrt := by decide, hc1 := Block34304.hc1407917, hpExp := Block34304.hpExp407917, ht := by decide },
  { original := ⟨34347, by norm_num⟩, p := 407959, hp := Block34304.hp407959, r := 219835, t := 245451, hrt := by decide, hc1 := Block34304.hc1407959, hpExp := Block34304.hpExp407959, ht := by decide },
  { original := ⟨34348, by norm_num⟩, p := 407969, hp := Block34304.hp407969, r := 161510, t := 274724, hrt := by decide, hc1 := Block34304.hc1407969, hpExp := Block34304.hpExp407969, ht := by decide },
  { original := ⟨34349, by norm_num⟩, p := 407971, hp := Block34304.hp407971, r := 236065, t := 150661, hrt := by decide, hc1 := Block34304.hc1407971, hpExp := Block34304.hpExp407971, ht := by decide },
  { original := ⟨34350, by norm_num⟩, p := 407977, hp := Block34304.hp407977, r := 18798, t := 317205, hrt := by decide, hc1 := Block34304.hc1407977, hpExp := Block34304.hpExp407977, ht := by decide },
  { original := ⟨34351, by norm_num⟩, p := 407993, hp := Block34304.hp407993, r := 310924, t := 75208, hrt := by decide, hc1 := Block34304.hc1407993, hpExp := Block34304.hpExp407993, ht := by decide },
  { original := ⟨34352, by norm_num⟩, p := 408041, hp := Block34304.hp408041, r := 238445, t := 24159, hrt := by decide, hc1 := Block34304.hc1408041, hpExp := Block34304.hpExp408041, ht := by decide },
  { original := ⟨34353, by norm_num⟩, p := 408071, hp := Block34304.hp408071, r := 129622, t := 44503, hrt := by decide, hc1 := Block34304.hc1408071, hpExp := Block34304.hpExp408071, ht := by decide },
  { original := ⟨34354, by norm_num⟩, p := 408071, hp := Block34304.hp408071, r := 280903, t := 190392, hrt := by decide, hc1 := Block34304.hc1408071, hpExp := Block34304.hpExp408071, ht := by decide },
  { original := ⟨34355, by norm_num⟩, p := 408071, hp := Block34304.hp408071, r := 365023, t := 173176, hrt := by decide, hc1 := Block34304.hc1408071, hpExp := Block34304.hpExp408071, ht := by decide },
  { original := ⟨34356, by norm_num⟩, p := 408091, hp := Block34304.hp408091, r := 19817, t := 128128, hrt := by decide, hc1 := Block34304.hc1408091, hpExp := Block34304.hpExp408091, ht := by decide },
  { original := ⟨34357, by norm_num⟩, p := 408131, hp := Block34304.hp408131, r := 14686, t := 387397, hrt := by decide, hc1 := Block34304.hc1408131, hpExp := Block34304.hpExp408131, ht := by decide },
  { original := ⟨34358, by norm_num⟩, p := 408169, hp := Block34304.hp408169, r := 157092, t := 262839, hrt := by decide, hc1 := Block34304.hc1408169, hpExp := Block34304.hpExp408169, ht := by decide },
  { original := ⟨34359, by norm_num⟩, p := 408169, hp := Block34304.hp408169, r := 203582, t := 172401, hrt := by decide, hc1 := Block34304.hc1408169, hpExp := Block34304.hpExp408169, ht := by decide },
  { original := ⟨34360, by norm_num⟩, p := 408169, hp := Block34304.hp408169, r := 285902, t := 381098, hrt := by decide, hc1 := Block34304.hc1408169, hpExp := Block34304.hpExp408169, ht := by decide },
  { original := ⟨34361, by norm_num⟩, p := 408197, hp := Block34304.hp408197, r := 380923, t := 375762, hrt := by decide, hc1 := Block34304.hc1408197, hpExp := Block34304.hpExp408197, ht := by decide },
  { original := ⟨34362, by norm_num⟩, p := 408203, hp := Block34304.hp408203, r := 190936, t := 62709, hrt := by decide, hc1 := Block34304.hc1408203, hpExp := Block34304.hpExp408203, ht := by decide },
  { original := ⟨34363, by norm_num⟩, p := 408203, hp := Block34304.hp408203, r := 205471, t := 216942, hrt := by decide, hc1 := Block34304.hc1408203, hpExp := Block34304.hpExp408203, ht := by decide },
  { original := ⟨34364, by norm_num⟩, p := 408203, hp := Block34304.hp408203, r := 292421, t := 128552, hrt := by decide, hc1 := Block34304.hc1408203, hpExp := Block34304.hpExp408203, ht := by decide },
  { original := ⟨34365, by norm_num⟩, p := 408211, hp := Block34304.hp408211, r := 350683, t := 124844, hrt := by decide, hc1 := Block34304.hc1408211, hpExp := Block34304.hpExp408211, ht := by decide },
  { original := ⟨34366, by norm_num⟩, p := 408217, hp := Block34304.hp408217, r := 90838, t := 9529, hrt := by decide, hc1 := Block34304.hc1408217, hpExp := Block34304.hpExp408217, ht := by decide },
  { original := ⟨34367, by norm_num⟩, p := 408217, hp := Block34304.hp408217, r := 263909, t := 179866, hrt := by decide, hc1 := Block34304.hc1408217, hpExp := Block34304.hpExp408217, ht := by decide },
  { original := ⟨34368, by norm_num⟩, p := 408217, hp := Block34304.hp408217, r := 338990, t := 218822, hrt := by decide, hc1 := Block34304.hc1408217, hpExp := Block34304.hpExp408217, ht := by decide },
  { original := ⟨34369, by norm_num⟩, p := 408223, hp := Block34304.hp408223, r := 122195, t := 363997, hrt := by decide, hc1 := Block34304.hc1408223, hpExp := Block34304.hpExp408223, ht := by decide },
  { original := ⟨34370, by norm_num⟩, p := 408251, hp := Block34304.hp408251, r := 10448, t := 308459, hrt := by decide, hc1 := Block34304.hc1408251, hpExp := Block34304.hpExp408251, ht := by decide },
  { original := ⟨34371, by norm_num⟩, p := 408251, hp := Block34304.hp408251, r := 306052, t := 341050, hrt := by decide, hc1 := Block34304.hc1408251, hpExp := Block34304.hpExp408251, ht := by decide },
  { original := ⟨34372, by norm_num⟩, p := 408251, hp := Block34304.hp408251, r := 382975, t := 166993, hrt := by decide, hc1 := Block34304.hc1408251, hpExp := Block34304.hpExp408251, ht := by decide },
  { original := ⟨34373, by norm_num⟩, p := 408263, hp := Block34304.hp408263, r := 131157, t := 151399, hrt := by decide, hc1 := Block34304.hc1408263, hpExp := Block34304.hpExp408263, ht := by decide },
  { original := ⟨34374, by norm_num⟩, p := 408283, hp := Block34304.hp408283, r := 205086, t := 15681, hrt := by decide, hc1 := Block34304.hc1408283, hpExp := Block34304.hpExp408283, ht := by decide },
  { original := ⟨34375, by norm_num⟩, p := 408337, hp := Block34304.hp408337, r := 89651, t := 386985, hrt := by decide, hc1 := Block34304.hc1408337, hpExp := Block34304.hpExp408337, ht := by decide },
  { original := ⟨34376, by norm_num⟩, p := 408337, hp := Block34304.hp408337, r := 114896, t := 2273, hrt := by decide, hc1 := Block34304.hc1408337, hpExp := Block34304.hpExp408337, ht := by decide },
  { original := ⟨34377, by norm_num⟩, p := 408337, hp := Block34304.hp408337, r := 235522, t := 19079, hrt := by decide, hc1 := Block34304.hc1408337, hpExp := Block34304.hpExp408337, ht := by decide },
  { original := ⟨34378, by norm_num⟩, p := 408341, hp := Block34304.hp408341, r := 119843, t := 236509, hrt := by decide, hc1 := Block34304.hc1408341, hpExp := Block34304.hpExp408341, ht := by decide },
  { original := ⟨34379, by norm_num⟩, p := 408361, hp := Block34304.hp408361, r := 243822, t := 362012, hrt := by decide, hc1 := Block34304.hc1408361, hpExp := Block34304.hpExp408361, ht := by decide },
  { original := ⟨34380, by norm_num⟩, p := 408379, hp := Block34304.hp408379, r := 100094, t := 376728, hrt := by decide, hc1 := Block34304.hc1408379, hpExp := Block34304.hpExp408379, ht := by decide },
  { original := ⟨34381, by norm_num⟩, p := 408379, hp := Block34304.hp408379, r := 159391, t := 333448, hrt := by decide, hc1 := Block34304.hc1408379, hpExp := Block34304.hpExp408379, ht := by decide },
  { original := ⟨34382, by norm_num⟩, p := 408379, hp := Block34304.hp408379, r := 161874, t := 106582, hrt := by decide, hc1 := Block34304.hc1408379, hpExp := Block34304.hpExp408379, ht := by decide },
  { original := ⟨34383, by norm_num⟩, p := 408389, hp := Block34304.hp408389, r := 37549, t := 378318, hrt := by decide, hc1 := Block34304.hc1408389, hpExp := Block34304.hpExp408389, ht := by decide },
  { original := ⟨34384, by norm_num⟩, p := 408389, hp := Block34304.hp408389, r := 77383, t := 354047, hrt := by decide, hc1 := Block34304.hc1408389, hpExp := Block34304.hpExp408389, ht := by decide },
  { original := ⟨34385, by norm_num⟩, p := 408389, hp := Block34304.hp408389, r := 172921, t := 84413, hrt := by decide, hc1 := Block34304.hc1408389, hpExp := Block34304.hpExp408389, ht := by decide },
  { original := ⟨34386, by norm_num⟩, p := 408403, hp := Block34304.hp408403, r := 98860, t := 275297, hrt := by decide, hc1 := Block34304.hc1408403, hpExp := Block34304.hpExp408403, ht := by decide },
  { original := ⟨34387, by norm_num⟩, p := 408413, hp := Block34304.hp408413, r := 44792, t := 37969, hrt := by decide, hc1 := Block34304.hc1408413, hpExp := Block34304.hpExp408413, ht := by decide },
  { original := ⟨34388, by norm_num⟩, p := 408431, hp := Block34304.hp408431, r := 402457, t := 317905, hrt := by decide, hc1 := Block34304.hc1408431, hpExp := Block34304.hpExp408431, ht := by decide },
  { original := ⟨34389, by norm_num⟩, p := 408433, hp := Block34304.hp408433, r := 343539, t := 404511, hrt := by decide, hc1 := Block34304.hc1408433, hpExp := Block34304.hpExp408433, ht := by decide },
  { original := ⟨34390, by norm_num⟩, p := 408437, hp := Block34304.hp408437, r := 85047, t := 10052, hrt := by decide, hc1 := Block34304.hc1408437, hpExp := Block34304.hpExp408437, ht := by decide },
  { original := ⟨34391, by norm_num⟩, p := 408437, hp := Block34304.hp408437, r := 247717, t := 95914, hrt := by decide, hc1 := Block34304.hc1408437, hpExp := Block34304.hpExp408437, ht := by decide },
  { original := ⟨34392, by norm_num⟩, p := 408437, hp := Block34304.hp408437, r := 271684, t := 302471, hrt := by decide, hc1 := Block34304.hc1408437, hpExp := Block34304.hpExp408437, ht := by decide },
  { original := ⟨34393, by norm_num⟩, p := 408469, hp := Block34304.hp408469, r := 212395, t := 351026, hrt := by decide, hc1 := Block34304.hc1408469, hpExp := Block34304.hpExp408469, ht := by decide },
  { original := ⟨34394, by norm_num⟩, p := 408497, hp := Block34304.hp408497, r := 48060, t := 102746, hrt := by decide, hc1 := Block34304.hc1408497, hpExp := Block34304.hpExp408497, ht := by decide },
  { original := ⟨34395, by norm_num⟩, p := 408533, hp := Block34304.hp408533, r := 204059, t := 2065, hrt := by decide, hc1 := Block34304.hc1408533, hpExp := Block34304.hpExp408533, ht := by decide },
  { original := ⟨34396, by norm_num⟩, p := 408533, hp := Block34304.hp408533, r := 240433, t := 140548, hrt := by decide, hc1 := Block34304.hc1408533, hpExp := Block34304.hpExp408533, ht := by decide },
  { original := ⟨34397, by norm_num⟩, p := 408533, hp := Block34304.hp408533, r := 403216, t := 265920, hrt := by decide, hc1 := Block34304.hc1408533, hpExp := Block34304.hpExp408533, ht := by decide },
  { original := ⟨34398, by norm_num⟩, p := 408539, hp := Block34304.hp408539, r := 61698, t := 312973, hrt := by decide, hc1 := Block34304.hc1408539, hpExp := Block34304.hpExp408539, ht := by decide },
  { original := ⟨34399, by norm_num⟩, p := 408539, hp := Block34304.hp408539, r := 269417, t := 198025, hrt := by decide, hc1 := Block34304.hc1408539, hpExp := Block34304.hpExp408539, ht := by decide },
  { original := ⟨34400, by norm_num⟩, p := 408539, hp := Block34304.hp408539, r := 357286, t := 306080, hrt := by decide, hc1 := Block34304.hc1408539, hpExp := Block34304.hpExp408539, ht := by decide },
  { original := ⟨34401, by norm_num⟩, p := 408563, hp := Block34304.hp408563, r := 262336, t := 171730, hrt := by decide, hc1 := Block34304.hc1408563, hpExp := Block34304.hpExp408563, ht := by decide },
  { original := ⟨34402, by norm_num⟩, p := 408607, hp := Block34304.hp408607, r := 292522, t := 121911, hrt := by decide, hc1 := Block34304.hc1408607, hpExp := Block34304.hpExp408607, ht := by decide },
  { original := ⟨34403, by norm_num⟩, p := 408637, hp := Block34304.hp408637, r := 302849, t := 12989, hrt := by decide, hc1 := Block34304.hc1408637, hpExp := Block34304.hpExp408637, ht := by decide },
  { original := ⟨34404, by norm_num⟩, p := 408643, hp := Block34304.hp408643, r := 206543, t := 35332, hrt := by decide, hc1 := Block34304.hc1408643, hpExp := Block34304.hpExp408643, ht := by decide },
  { original := ⟨34405, by norm_num⟩, p := 408659, hp := Block34304.hp408659, r := 11944, t := 178764, hrt := by decide, hc1 := Block34304.hc1408659, hpExp := Block34304.hpExp408659, ht := by decide },
  { original := ⟨34406, by norm_num⟩, p := 408659, hp := Block34304.hp408659, r := 33283, t := 291384, hrt := by decide, hc1 := Block34304.hc1408659, hpExp := Block34304.hpExp408659, ht := by decide },
  { original := ⟨34407, by norm_num⟩, p := 408659, hp := Block34304.hp408659, r := 112413, t := 347170, hrt := by decide, hc1 := Block34304.hc1408659, hpExp := Block34304.hpExp408659, ht := by decide },
  { original := ⟨34408, by norm_num⟩, p := 408677, hp := Block34304.hp408677, r := 114725, t := 54918, hrt := by decide, hc1 := Block34304.hc1408677, hpExp := Block34304.hpExp408677, ht := by decide },
  { original := ⟨34409, by norm_num⟩, p := 408691, hp := Block34304.hp408691, r := 72407, t := 128826, hrt := by decide, hc1 := Block34304.hc1408691, hpExp := Block34304.hpExp408691, ht := by decide },
  { original := ⟨34410, by norm_num⟩, p := 408713, hp := Block34304.hp408713, r := 46035, t := 152735, hrt := by decide, hc1 := Block34304.hc1408713, hpExp := Block34304.hpExp408713, ht := by decide },
  { original := ⟨34411, by norm_num⟩, p := 408719, hp := Block34304.hp408719, r := 98535, t := 159162, hrt := by decide, hc1 := Block34304.hc1408719, hpExp := Block34304.hpExp408719, ht := by decide },
  { original := ⟨34412, by norm_num⟩, p := 408719, hp := Block34304.hp408719, r := 153740, t := 402876, hrt := by decide, hc1 := Block34304.hc1408719, hpExp := Block34304.hpExp408719, ht := by decide },
  { original := ⟨34413, by norm_num⟩, p := 408719, hp := Block34304.hp408719, r := 165306, t := 255400, hrt := by decide, hc1 := Block34304.hc1408719, hpExp := Block34304.hpExp408719, ht := by decide },
  { original := ⟨34414, by norm_num⟩, p := 408743, hp := Block34304.hp408743, r := 302000, t := 32639, hrt := by decide, hc1 := Block34304.hc1408743, hpExp := Block34304.hpExp408743, ht := by decide },
  { original := ⟨34415, by norm_num⟩, p := 408763, hp := Block34304.hp408763, r := 48749, t := 54181, hrt := by decide, hc1 := Block34304.hc1408763, hpExp := Block34304.hpExp408763, ht := by decide },
  { original := ⟨34416, by norm_num⟩, p := 408763, hp := Block34304.hp408763, r := 364821, t := 327788, hrt := by decide, hc1 := Block34304.hc1408763, hpExp := Block34304.hpExp408763, ht := by decide },
  { original := ⟨34417, by norm_num⟩, p := 408763, hp := Block34304.hp408763, r := 374247, t := 26794, hrt := by decide, hc1 := Block34304.hc1408763, hpExp := Block34304.hpExp408763, ht := by decide },
  { original := ⟨34418, by norm_num⟩, p := 408769, hp := Block34304.hp408769, r := 18417, t := 204504, hrt := by decide, hc1 := Block34304.hc1408769, hpExp := Block34304.hpExp408769, ht := by decide },
  { original := ⟨34419, by norm_num⟩, p := 408773, hp := Block34304.hp408773, r := 356735, t := 160288, hrt := by decide, hc1 := Block34304.hc1408773, hpExp := Block34304.hpExp408773, ht := by decide },
  { original := ⟨34420, by norm_num⟩, p := 408787, hp := Block34304.hp408787, r := 151312, t := 68030, hrt := by decide, hc1 := Block34304.hc1408787, hpExp := Block34304.hpExp408787, ht := by decide },
  { original := ⟨34421, by norm_num⟩, p := 408787, hp := Block34304.hp408787, r := 190192, t := 267836, hrt := by decide, hc1 := Block34304.hc1408787, hpExp := Block34304.hpExp408787, ht := by decide },
  { original := ⟨34422, by norm_num⟩, p := 408787, hp := Block34304.hp408787, r := 403028, t := 72921, hrt := by decide, hc1 := Block34304.hc1408787, hpExp := Block34304.hpExp408787, ht := by decide },
  { original := ⟨34423, by norm_num⟩, p := 408841, hp := Block34304.hp408841, r := 288335, t := 238346, hrt := by decide, hc1 := Block34304.hc1408841, hpExp := Block34304.hpExp408841, ht := by decide },
  { original := ⟨34424, by norm_num⟩, p := 408857, hp := Block34304.hp408857, r := 284860, t := 3861, hrt := by decide, hc1 := Block34304.hc1408857, hpExp := Block34304.hpExp408857, ht := by decide },
  { original := ⟨34425, by norm_num⟩, p := 408869, hp := Block34304.hp408869, r := 62454, t := 62117, hrt := by decide, hc1 := Block34304.hc1408869, hpExp := Block34304.hpExp408869, ht := by decide },
  { original := ⟨34426, by norm_num⟩, p := 408911, hp := Block34304.hp408911, r := 154111, t := 238162, hrt := by decide, hc1 := Block34304.hc1408911, hpExp := Block34304.hpExp408911, ht := by decide },
  { original := ⟨34427, by norm_num⟩, p := 408913, hp := Block34304.hp408913, r := 281752, t := 286434, hrt := by decide, hc1 := Block34304.hc1408913, hpExp := Block34304.hpExp408913, ht := by decide },
  { original := ⟨34428, by norm_num⟩, p := 408923, hp := Block34304.hp408923, r := 117916, t := 116504, hrt := by decide, hc1 := Block34304.hc1408923, hpExp := Block34304.hpExp408923, ht := by decide },
  { original := ⟨34429, by norm_num⟩, p := 408923, hp := Block34304.hp408923, r := 184614, t := 385650, hrt := by decide, hc1 := Block34304.hc1408923, hpExp := Block34304.hpExp408923, ht := by decide },
  { original := ⟨34430, by norm_num⟩, p := 408923, hp := Block34304.hp408923, r := 220910, t := 315692, hrt := by decide, hc1 := Block34304.hc1408923, hpExp := Block34304.hpExp408923, ht := by decide },
  { original := ⟨34431, by norm_num⟩, p := 408943, hp := Block34304.hp408943, r := 153232, t := 217326, hrt := by decide, hc1 := Block34304.hc1408943, hpExp := Block34304.hpExp408943, ht := by decide },
  { original := ⟨34432, by norm_num⟩, p := 408959, hp := Block34304.hp408959, r := 355856, t := 305582, hrt := by decide, hc1 := Block34304.hc1408959, hpExp := Block34304.hpExp408959, ht := by decide },
  { original := ⟨34433, by norm_num⟩, p := 408997, hp := Block34304.hp408997, r := 236155, t := 387439, hrt := by decide, hc1 := Block34304.hc1408997, hpExp := Block34304.hpExp408997, ht := by decide },
  { original := ⟨34434, by norm_num⟩, p := 409007, hp := Block34304.hp409007, r := 86875, t := 110150, hrt := by decide, hc1 := Block34304.hc1409007, hpExp := Block34304.hpExp409007, ht := by decide },
  { original := ⟨34435, by norm_num⟩, p := 409027, hp := Block34304.hp409027, r := 350259, t := 118213, hrt := by decide, hc1 := Block34304.hc1409027, hpExp := Block34304.hpExp409027, ht := by decide },
  { original := ⟨34436, by norm_num⟩, p := 409063, hp := Block34304.hp409063, r := 12750, t := 162564, hrt := by decide, hc1 := Block34304.hc1409063, hpExp := Block34304.hpExp409063, ht := by decide },
  { original := ⟨34437, by norm_num⟩, p := 409069, hp := Block34304.hp409069, r := 115253, t := 237489, hrt := by decide, hc1 := Block34304.hc1409069, hpExp := Block34304.hpExp409069, ht := by decide },
  { original := ⟨34438, by norm_num⟩, p := 409081, hp := Block34304.hp409081, r := 175695, t := 223637, hrt := by decide, hc1 := Block34304.hc1409081, hpExp := Block34304.hpExp409081, ht := by decide },
  { original := ⟨34439, by norm_num⟩, p := 409163, hp := Block34304.hp409163, r := 34759, t := 179554, hrt := by decide, hc1 := Block34304.hc1409163, hpExp := Block34304.hpExp409163, ht := by decide },
  { original := ⟨34440, by norm_num⟩, p := 409177, hp := Block34304.hp409177, r := 241331, t := 195776, hrt := by decide, hc1 := Block34304.hc1409177, hpExp := Block34304.hpExp409177, ht := by decide },
  { original := ⟨34441, by norm_num⟩, p := 409187, hp := Block34304.hp409187, r := 22613, t := 95921, hrt := by decide, hc1 := Block34304.hc1409187, hpExp := Block34304.hpExp409187, ht := by decide },
  { original := ⟨34442, by norm_num⟩, p := 409187, hp := Block34304.hp409187, r := 262677, t := 11935, hrt := by decide, hc1 := Block34304.hc1409187, hpExp := Block34304.hpExp409187, ht := by decide },
  { original := ⟨34443, by norm_num⟩, p := 409187, hp := Block34304.hp409187, r := 329793, t := 301331, hrt := by decide, hc1 := Block34304.hc1409187, hpExp := Block34304.hpExp409187, ht := by decide },
  { original := ⟨34444, by norm_num⟩, p := 409217, hp := Block34304.hp409217, r := 10828, t := 68683, hrt := by decide, hc1 := Block34304.hc1409217, hpExp := Block34304.hpExp409217, ht := by decide },
  { original := ⟨34445, by norm_num⟩, p := 409217, hp := Block34304.hp409217, r := 244685, t := 240071, hrt := by decide, hc1 := Block34304.hc1409217, hpExp := Block34304.hpExp409217, ht := by decide },
  { original := ⟨34446, by norm_num⟩, p := 409217, hp := Block34304.hp409217, r := 306367, t := 100463, hrt := by decide, hc1 := Block34304.hc1409217, hpExp := Block34304.hpExp409217, ht := by decide },
  { original := ⟨34447, by norm_num⟩, p := 409237, hp := Block34304.hp409237, r := 68909, t := 51276, hrt := by decide, hc1 := Block34304.hc1409237, hpExp := Block34304.hpExp409237, ht := by decide },
  { original := ⟨34448, by norm_num⟩, p := 409259, hp := Block34304.hp409259, r := 93952, t := 241581, hrt := by decide, hc1 := Block34304.hc1409259, hpExp := Block34304.hpExp409259, ht := by decide },
  { original := ⟨34449, by norm_num⟩, p := 409261, hp := Block34304.hp409261, r := 264327, t := 102887, hrt := by decide, hc1 := Block34304.hc1409261, hpExp := Block34304.hpExp409261, ht := by decide },
  { original := ⟨34450, by norm_num⟩, p := 409261, hp := Block34304.hp409261, r := 269102, t := 4668, hrt := by decide, hc1 := Block34304.hc1409261, hpExp := Block34304.hpExp409261, ht := by decide },
  { original := ⟨34451, by norm_num⟩, p := 409261, hp := Block34304.hp409261, r := 342477, t := 301706, hrt := by decide, hc1 := Block34304.hc1409261, hpExp := Block34304.hpExp409261, ht := by decide },
  { original := ⟨34452, by norm_num⟩, p := 409271, hp := Block34304.hp409271, r := 402507, t := 358822, hrt := by decide, hc1 := Block34304.hc1409271, hpExp := Block34304.hpExp409271, ht := by decide },
  { original := ⟨34453, by norm_num⟩, p := 409289, hp := Block34304.hp409289, r := 248081, t := 182671, hrt := by decide, hc1 := Block34304.hc1409289, hpExp := Block34304.hpExp409289, ht := by decide },
  { original := ⟨34454, by norm_num⟩, p := 409291, hp := Block34304.hp409291, r := 180107, t := 55769, hrt := by decide, hc1 := Block34304.hc1409291, hpExp := Block34304.hpExp409291, ht := by decide },
  { original := ⟨34455, by norm_num⟩, p := 409291, hp := Block34304.hp409291, r := 212197, t := 229988, hrt := by decide, hc1 := Block34304.hc1409291, hpExp := Block34304.hpExp409291, ht := by decide },
  { original := ⟨34456, by norm_num⟩, p := 409291, hp := Block34304.hp409291, r := 389107, t := 123534, hrt := by decide, hc1 := Block34304.hc1409291, hpExp := Block34304.hpExp409291, ht := by decide },
  { original := ⟨34457, by norm_num⟩, p := 409333, hp := Block34304.hp409333, r := 148065, t := 115334, hrt := by decide, hc1 := Block34304.hc1409333, hpExp := Block34304.hpExp409333, ht := by decide },
  { original := ⟨34458, by norm_num⟩, p := 409333, hp := Block34304.hp409333, r := 267194, t := 101019, hrt := by decide, hc1 := Block34304.hc1409333, hpExp := Block34304.hpExp409333, ht := by decide },
  { original := ⟨34459, by norm_num⟩, p := 409333, hp := Block34304.hp409333, r := 402001, t := 192980, hrt := by decide, hc1 := Block34304.hc1409333, hpExp := Block34304.hpExp409333, ht := by decide },
  { original := ⟨34460, by norm_num⟩, p := 409337, hp := Block34304.hp409337, r := 171954, t := 169753, hrt := by decide, hc1 := Block34304.hc1409337, hpExp := Block34304.hpExp409337, ht := by decide },
  { original := ⟨34461, by norm_num⟩, p := 409349, hp := Block34304.hp409349, r := 89417, t := 132714, hrt := by decide, hc1 := Block34304.hc1409349, hpExp := Block34304.hpExp409349, ht := by decide },
  { original := ⟨34462, by norm_num⟩, p := 409349, hp := Block34304.hp409349, r := 119338, t := 25803, hrt := by decide, hc1 := Block34304.hc1409349, hpExp := Block34304.hpExp409349, ht := by decide },
  { original := ⟨34463, by norm_num⟩, p := 409349, hp := Block34304.hp409349, r := 386401, t := 250832, hrt := by decide, hc1 := Block34304.hc1409349, hpExp := Block34304.hpExp409349, ht := by decide },
  { original := ⟨34464, by norm_num⟩, p := 409351, hp := Block34304.hp409351, r := 150667, t := 357541, hrt := by decide, hc1 := Block34304.hc1409351, hpExp := Block34304.hpExp409351, ht := by decide },
  { original := ⟨34465, by norm_num⟩, p := 409369, hp := Block34304.hp409369, r := 309613, t := 153621, hrt := by decide, hc1 := Block34304.hc1409369, hpExp := Block34304.hpExp409369, ht := by decide },
  { original := ⟨34466, by norm_num⟩, p := 409397, hp := Block34304.hp409397, r := 118283, t := 231683, hrt := by decide, hc1 := Block34304.hc1409397, hpExp := Block34304.hpExp409397, ht := by decide },
  { original := ⟨34467, by norm_num⟩, p := 409429, hp := Block34304.hp409429, r := 99889, t := 316231, hrt := by decide, hc1 := Block34304.hc1409429, hpExp := Block34304.hpExp409429, ht := by decide },
  { original := ⟨34468, by norm_num⟩, p := 409433, hp := Block34304.hp409433, r := 10588, t := 163526, hrt := by decide, hc1 := Block34304.hc1409433, hpExp := Block34304.hpExp409433, ht := by decide },
  { original := ⟨34469, by norm_num⟩, p := 409433, hp := Block34304.hp409433, r := 179781, t := 384637, hrt := by decide, hc1 := Block34304.hc1409433, hpExp := Block34304.hpExp409433, ht := by decide },
  { original := ⟨34470, by norm_num⟩, p := 409433, hp := Block34304.hp409433, r := 230733, t := 270703, hrt := by decide, hc1 := Block34304.hc1409433, hpExp := Block34304.hpExp409433, ht := by decide },
  { original := ⟨34471, by norm_num⟩, p := 409441, hp := Block34304.hp409441, r := 14824, t := 321327, hrt := by decide, hc1 := Block34304.hc1409441, hpExp := Block34304.hpExp409441, ht := by decide },
  { original := ⟨34472, by norm_num⟩, p := 409463, hp := Block34304.hp409463, r := 310988, t := 409296, hrt := by decide, hc1 := Block34304.hc1409463, hpExp := Block34304.hpExp409463, ht := by decide },
  { original := ⟨34473, by norm_num⟩, p := 409463, hp := Block34304.hp409463, r := 345948, t := 150428, hrt := by decide, hc1 := Block34304.hc1409463, hpExp := Block34304.hpExp409463, ht := by decide },
  { original := ⟨34474, by norm_num⟩, p := 409463, hp := Block34304.hp409463, r := 381817, t := 259202, hrt := by decide, hc1 := Block34304.hc1409463, hpExp := Block34304.hpExp409463, ht := by decide },
  { original := ⟨34475, by norm_num⟩, p := 409471, hp := Block34304.hp409471, r := 344448, t := 380382, hrt := by decide, hc1 := Block34304.hc1409471, hpExp := Block34304.hpExp409471, ht := by decide },
  { original := ⟨34476, by norm_num⟩, p := 409477, hp := Block34304.hp409477, r := 339324, t := 56766, hrt := by decide, hc1 := Block34304.hc1409477, hpExp := Block34304.hpExp409477, ht := by decide },
  { original := ⟨34477, by norm_num⟩, p := 409483, hp := Block34304.hp409483, r := 404934, t := 306190, hrt := by decide, hc1 := Block34304.hc1409483, hpExp := Block34304.hpExp409483, ht := by decide },
  { original := ⟨34478, by norm_num⟩, p := 409499, hp := Block34304.hp409499, r := 319563, t := 75445, hrt := by decide, hc1 := Block34304.hc1409499, hpExp := Block34304.hpExp409499, ht := by decide },
  { original := ⟨34479, by norm_num⟩, p := 409517, hp := Block34304.hp409517, r := 320184, t := 312865, hrt := by decide, hc1 := Block34304.hc1409517, hpExp := Block34304.hpExp409517, ht := by decide },
  { original := ⟨34480, by norm_num⟩, p := 409523, hp := Block34304.hp409523, r := 385125, t := 261624, hrt := by decide, hc1 := Block34304.hc1409523, hpExp := Block34304.hpExp409523, ht := by decide },
  { original := ⟨34481, by norm_num⟩, p := 409543, hp := Block34304.hp409543, r := 382126, t := 332762, hrt := by decide, hc1 := Block34304.hc1409543, hpExp := Block34304.hpExp409543, ht := by decide },
  { original := ⟨34482, by norm_num⟩, p := 409573, hp := Block34304.hp409573, r := 88590, t := 336425, hrt := by decide, hc1 := Block34304.hc1409573, hpExp := Block34304.hpExp409573, ht := by decide },
  { original := ⟨34483, by norm_num⟩, p := 409573, hp := Block34304.hp409573, r := 94696, t := 117189, hrt := by decide, hc1 := Block34304.hc1409573, hpExp := Block34304.hpExp409573, ht := by decide },
  { original := ⟨34484, by norm_num⟩, p := 409573, hp := Block34304.hp409573, r := 245794, t := 365532, hrt := by decide, hc1 := Block34304.hc1409573, hpExp := Block34304.hpExp409573, ht := by decide },
  { original := ⟨34485, by norm_num⟩, p := 409579, hp := Block34304.hp409579, r := 101753, t := 247649, hrt := by decide, hc1 := Block34304.hc1409579, hpExp := Block34304.hpExp409579, ht := by decide },
  { original := ⟨34486, by norm_num⟩, p := 409579, hp := Block34304.hp409579, r := 283539, t := 278635, hrt := by decide, hc1 := Block34304.hc1409579, hpExp := Block34304.hpExp409579, ht := by decide },
  { original := ⟨34487, by norm_num⟩, p := 409579, hp := Block34304.hp409579, r := 336171, t := 292874, hrt := by decide, hc1 := Block34304.hc1409579, hpExp := Block34304.hpExp409579, ht := by decide },
  { original := ⟨34488, by norm_num⟩, p := 409589, hp := Block34304.hp409589, r := 42656, t := 188402, hrt := by decide, hc1 := Block34304.hc1409589, hpExp := Block34304.hpExp409589, ht := by decide },
  { original := ⟨34489, by norm_num⟩, p := 409589, hp := Block34304.hp409589, r := 395905, t := 328348, hrt := by decide, hc1 := Block34304.hc1409589, hpExp := Block34304.hpExp409589, ht := by decide },
  { original := ⟨34490, by norm_num⟩, p := 409589, hp := Block34304.hp409589, r := 405140, t := 302428, hrt := by decide, hc1 := Block34304.hc1409589, hpExp := Block34304.hpExp409589, ht := by decide },
  { original := ⟨34491, by norm_num⟩, p := 409609, hp := Block34304.hp409609, r := 14318, t := 179248, hrt := by decide, hc1 := Block34304.hc1409609, hpExp := Block34304.hpExp409609, ht := by decide },
  { original := ⟨34492, by norm_num⟩, p := 409609, hp := Block34304.hp409609, r := 67552, t := 231739, hrt := by decide, hc1 := Block34304.hc1409609, hpExp := Block34304.hpExp409609, ht := by decide },
  { original := ⟨34493, by norm_num⟩, p := 409609, hp := Block34304.hp409609, r := 364007, t := 408231, hrt := by decide, hc1 := Block34304.hc1409609, hpExp := Block34304.hpExp409609, ht := by decide },
  { original := ⟨34494, by norm_num⟩, p := 409639, hp := Block34304.hp409639, r := 272222, t := 255217, hrt := by decide, hc1 := Block34304.hc1409639, hpExp := Block34304.hpExp409639, ht := by decide },
  { original := ⟨34495, by norm_num⟩, p := 409657, hp := Block34304.hp409657, r := 367939, t := 218977, hrt := by decide, hc1 := Block34304.hc1409657, hpExp := Block34304.hpExp409657, ht := by decide },
  { original := ⟨34496, by norm_num⟩, p := 409691, hp := Block34304.hp409691, r := 274722, t := 57183, hrt := by decide, hc1 := Block34304.hc1409691, hpExp := Block34304.hpExp409691, ht := by decide },
  { original := ⟨34497, by norm_num⟩, p := 409691, hp := Block34304.hp409691, r := 372931, t := 300467, hrt := by decide, hc1 := Block34304.hc1409691, hpExp := Block34304.hpExp409691, ht := by decide },
  { original := ⟨34498, by norm_num⟩, p := 409691, hp := Block34304.hp409691, r := 385525, t := 52041, hrt := by decide, hc1 := Block34304.hc1409691, hpExp := Block34304.hpExp409691, ht := by decide },
  { original := ⟨34499, by norm_num⟩, p := 409693, hp := Block34304.hp409693, r := 30931, t := 109336, hrt := by decide, hc1 := Block34304.hc1409693, hpExp := Block34304.hpExp409693, ht := by decide },
  { original := ⟨34500, by norm_num⟩, p := 409729, hp := Block34304.hp409729, r := 249019, t := 94971, hrt := by decide, hc1 := Block34304.hc1409729, hpExp := Block34304.hpExp409729, ht := by decide },
  { original := ⟨34501, by norm_num⟩, p := 409753, hp := Block34304.hp409753, r := 148548, t := 135196, hrt := by decide, hc1 := Block34304.hc1409753, hpExp := Block34304.hpExp409753, ht := by decide },
  { original := ⟨34502, by norm_num⟩, p := 409823, hp := Block34304.hp409823, r := 125897, t := 126553, hrt := by decide, hc1 := Block34304.hc1409823, hpExp := Block34304.hpExp409823, ht := by decide },
  { original := ⟨34503, by norm_num⟩, p := 409831, hp := Block34304.hp409831, r := 65885, t := 102448, hrt := by decide, hc1 := Block34304.hc1409831, hpExp := Block34304.hpExp409831, ht := by decide },
  { original := ⟨34504, by norm_num⟩, p := 409831, hp := Block34304.hp409831, r := 208651, t := 229797, hrt := by decide, hc1 := Block34304.hc1409831, hpExp := Block34304.hpExp409831, ht := by decide },
  { original := ⟨34505, by norm_num⟩, p := 409831, hp := Block34304.hp409831, r := 290836, t := 77586, hrt := by decide, hc1 := Block34304.hc1409831, hpExp := Block34304.hpExp409831, ht := by decide },
  { original := ⟨34506, by norm_num⟩, p := 409841, hp := Block34304.hp409841, r := 167114, t := 61643, hrt := by decide, hc1 := Block34304.hc1409841, hpExp := Block34304.hpExp409841, ht := by decide },
  { original := ⟨34507, by norm_num⟩, p := 409841, hp := Block34304.hp409841, r := 231299, t := 65486, hrt := by decide, hc1 := Block34304.hc1409841, hpExp := Block34304.hpExp409841, ht := by decide },
  { original := ⟨34508, by norm_num⟩, p := 409841, hp := Block34304.hp409841, r := 301649, t := 282712, hrt := by decide, hc1 := Block34304.hc1409841, hpExp := Block34304.hpExp409841, ht := by decide },
  { original := ⟨34509, by norm_num⟩, p := 409861, hp := Block34304.hp409861, r := 4661, t := 385031, hrt := by decide, hc1 := Block34304.hc1409861, hpExp := Block34304.hpExp409861, ht := by decide },
  { original := ⟨34510, by norm_num⟩, p := 409867, hp := Block34304.hp409867, r := 96365, t := 59899, hrt := by decide, hc1 := Block34304.hc1409867, hpExp := Block34304.hpExp409867, ht := by decide },
  { original := ⟨34511, by norm_num⟩, p := 409867, hp := Block34304.hp409867, r := 137052, t := 108900, hrt := by decide, hc1 := Block34304.hc1409867, hpExp := Block34304.hpExp409867, ht := by decide },
  { original := ⟨34512, by norm_num⟩, p := 409867, hp := Block34304.hp409867, r := 295058, t := 241068, hrt := by decide, hc1 := Block34304.hc1409867, hpExp := Block34304.hpExp409867, ht := by decide },
  { original := ⟨34513, by norm_num⟩, p := 409879, hp := Block34304.hp409879, r := 79173, t := 231926, hrt := by decide, hc1 := Block34304.hc1409879, hpExp := Block34304.hpExp409879, ht := by decide },
  { original := ⟨34514, by norm_num⟩, p := 409889, hp := Block34304.hp409889, r := 117323, t := 30790, hrt := by decide, hc1 := Block34304.hc1409889, hpExp := Block34304.hpExp409889, ht := by decide },
  { original := ⟨34515, by norm_num⟩, p := 409889, hp := Block34304.hp409889, r := 280386, t := 65469, hrt := by decide, hc1 := Block34304.hc1409889, hpExp := Block34304.hpExp409889, ht := by decide },
  { original := ⟨34516, by norm_num⟩, p := 409889, hp := Block34304.hp409889, r := 391052, t := 313630, hrt := by decide, hc1 := Block34304.hc1409889, hpExp := Block34304.hpExp409889, ht := by decide },
  { original := ⟨34517, by norm_num⟩, p := 409891, hp := Block34304.hp409891, r := 51677, t := 350484, hrt := by decide, hc1 := Block34304.hc1409891, hpExp := Block34304.hpExp409891, ht := by decide },
  { original := ⟨34518, by norm_num⟩, p := 409891, hp := Block34304.hp409891, r := 78694, t := 205869, hrt := by decide, hc1 := Block34304.hc1409891, hpExp := Block34304.hpExp409891, ht := by decide },
  { original := ⟨34519, by norm_num⟩, p := 409891, hp := Block34304.hp409891, r := 395125, t := 263429, hrt := by decide, hc1 := Block34304.hc1409891, hpExp := Block34304.hpExp409891, ht := by decide },
  { original := ⟨34520, by norm_num⟩, p := 409897, hp := Block34304.hp409897, r := 108226, t := 55819, hrt := by decide, hc1 := Block34304.hc1409897, hpExp := Block34304.hpExp409897, ht := by decide },
  { original := ⟨34521, by norm_num⟩, p := 409901, hp := Block34304.hp409901, r := 10922, t := 225529, hrt := by decide, hc1 := Block34304.hc1409901, hpExp := Block34304.hpExp409901, ht := by decide },
  { original := ⟨34522, by norm_num⟩, p := 409901, hp := Block34304.hp409901, r := 256451, t := 181291, hrt := by decide, hc1 := Block34304.hc1409901, hpExp := Block34304.hpExp409901, ht := by decide },
  { original := ⟨34523, by norm_num⟩, p := 409901, hp := Block34304.hp409901, r := 340409, t := 3081, hrt := by decide, hc1 := Block34304.hc1409901, hpExp := Block34304.hpExp409901, ht := by decide },
  { original := ⟨34524, by norm_num⟩, p := 409909, hp := Block34304.hp409909, r := 13190, t := 306245, hrt := by decide, hc1 := Block34304.hc1409909, hpExp := Block34304.hpExp409909, ht := by decide },
  { original := ⟨34525, by norm_num⟩, p := 409933, hp := Block34304.hp409933, r := 7294, t := 266611, hrt := by decide, hc1 := Block34304.hc1409933, hpExp := Block34304.hpExp409933, ht := by decide },
  { original := ⟨34526, by norm_num⟩, p := 409943, hp := Block34304.hp409943, r := 5142, t := 313589, hrt := by decide, hc1 := Block34304.hc1409943, hpExp := Block34304.hpExp409943, ht := by decide },
  { original := ⟨34527, by norm_num⟩, p := 409951, hp := Block34304.hp409951, r := 89155, t := 67886, hrt := by decide, hc1 := Block34304.hc1409951, hpExp := Block34304.hpExp409951, ht := by decide },
  { original := ⟨34528, by norm_num⟩, p := 409951, hp := Block34304.hp409951, r := 286362, t := 49537, hrt := by decide, hc1 := Block34304.hc1409951, hpExp := Block34304.hpExp409951, ht := by decide },
  { original := ⟨34529, by norm_num⟩, p := 409951, hp := Block34304.hp409951, r := 337662, t := 292528, hrt := by decide, hc1 := Block34304.hc1409951, hpExp := Block34304.hpExp409951, ht := by decide },
  { original := ⟨34530, by norm_num⟩, p := 409961, hp := Block34304.hp409961, r := 278736, t := 298522, hrt := by decide, hc1 := Block34304.hc1409961, hpExp := Block34304.hpExp409961, ht := by decide },
  { original := ⟨34531, by norm_num⟩, p := 409967, hp := Block34304.hp409967, r := 369469, t := 248883, hrt := by decide, hc1 := Block34304.hc1409967, hpExp := Block34304.hpExp409967, ht := by decide },
  { original := ⟨34532, by norm_num⟩, p := 409993, hp := Block34304.hp409993, r := 277415, t := 203980, hrt := by decide, hc1 := Block34304.hc1409993, hpExp := Block34304.hpExp409993, ht := by decide },
  { original := ⟨34533, by norm_num⟩, p := 409999, hp := Block34304.hp409999, r := 34888, t := 135819, hrt := by decide, hc1 := Block34304.hc1409999, hpExp := Block34304.hpExp409999, ht := by decide },
  { original := ⟨34534, by norm_num⟩, p := 410063, hp := Block34304.hp410063, r := 258596, t := 203299, hrt := by decide, hc1 := Block34304.hc1410063, hpExp := Block34304.hpExp410063, ht := by decide },
  { original := ⟨34535, by norm_num⟩, p := 410087, hp := Block34304.hp410087, r := 75276, t := 240961, hrt := by decide, hc1 := Block34304.hc1410087, hpExp := Block34304.hpExp410087, ht := by decide },
  { original := ⟨34536, by norm_num⟩, p := 410087, hp := Block34304.hp410087, r := 240985, t := 354464, hrt := by decide, hc1 := Block34304.hc1410087, hpExp := Block34304.hpExp410087, ht := by decide },
  { original := ⟨34537, by norm_num⟩, p := 410087, hp := Block34304.hp410087, r := 374563, t := 224749, hrt := by decide, hc1 := Block34304.hc1410087, hpExp := Block34304.hpExp410087, ht := by decide },
  { original := ⟨34538, by norm_num⟩, p := 410093, hp := Block34304.hp410093, r := 287630, t := 121087, hrt := by decide, hc1 := Block34304.hc1410093, hpExp := Block34304.hpExp410093, ht := by decide },
  { original := ⟨34539, by norm_num⟩, p := 410117, hp := Block34304.hp410117, r := 97453, t := 212875, hrt := by decide, hc1 := Block34304.hc1410117, hpExp := Block34304.hpExp410117, ht := by decide },
  { original := ⟨34540, by norm_num⟩, p := 410117, hp := Block34304.hp410117, r := 114930, t := 184611, hrt := by decide, hc1 := Block34304.hc1410117, hpExp := Block34304.hpExp410117, ht := by decide },
  { original := ⟨34541, by norm_num⟩, p := 410117, hp := Block34304.hp410117, r := 128234, t := 12631, hrt := by decide, hc1 := Block34304.hc1410117, hpExp := Block34304.hpExp410117, ht := by decide },
  { original := ⟨34542, by norm_num⟩, p := 410119, hp := Block34304.hp410119, r := 217522, t := 360525, hrt := by decide, hc1 := Block34304.hc1410119, hpExp := Block34304.hpExp410119, ht := by decide },
  { original := ⟨34543, by norm_num⟩, p := 410141, hp := Block34304.hp410141, r := 245785, t := 188085, hrt := by decide, hc1 := Block34304.hc1410141, hpExp := Block34304.hpExp410141, ht := by decide },
  { original := ⟨34544, by norm_num⟩, p := 410143, hp := Block34304.hp410143, r := 130747, t := 85526, hrt := by decide, hc1 := Block34304.hc1410143, hpExp := Block34304.hpExp410143, ht := by decide },
  { original := ⟨34545, by norm_num⟩, p := 410149, hp := Block34304.hp410149, r := 23190, t := 125176, hrt := by decide, hc1 := Block34304.hc1410149, hpExp := Block34304.hpExp410149, ht := by decide },
  { original := ⟨34546, by norm_num⟩, p := 410149, hp := Block34304.hp410149, r := 301262, t := 298427, hrt := by decide, hc1 := Block34304.hc1410149, hpExp := Block34304.hpExp410149, ht := by decide },
  { original := ⟨34547, by norm_num⟩, p := 410149, hp := Block34304.hp410149, r := 374602, t := 396695, hrt := by decide, hc1 := Block34304.hc1410149, hpExp := Block34304.hpExp410149, ht := by decide },
  { original := ⟨34548, by norm_num⟩, p := 410233, hp := Block34304.hp410233, r := 154818, t := 387280, hrt := by decide, hc1 := Block34304.hc1410233, hpExp := Block34304.hpExp410233, ht := by decide },
  { original := ⟨34549, by norm_num⟩, p := 410233, hp := Block34304.hp410233, r := 259930, t := 406061, hrt := by decide, hc1 := Block34304.hc1410233, hpExp := Block34304.hpExp410233, ht := by decide },
  { original := ⟨34550, by norm_num⟩, p := 410233, hp := Block34304.hp410233, r := 337234, t := 27125, hrt := by decide, hc1 := Block34304.hc1410233, hpExp := Block34304.hpExp410233, ht := by decide },
  { original := ⟨34551, by norm_num⟩, p := 410239, hp := Block34304.hp410239, r := 197300, t := 1338, hrt := by decide, hc1 := Block34304.hc1410239, hpExp := Block34304.hpExp410239, ht := by decide },
  { original := ⟨34552, by norm_num⟩, p := 410243, hp := Block34304.hp410243, r := 251994, t := 347416, hrt := by decide, hc1 := Block34304.hc1410243, hpExp := Block34304.hpExp410243, ht := by decide },
  { original := ⟨34553, by norm_num⟩, p := 410257, hp := Block34304.hp410257, r := 257970, t := 166371, hrt := by decide, hc1 := Block34304.hc1410257, hpExp := Block34304.hpExp410257, ht := by decide },
  { original := ⟨34554, by norm_num⟩, p := 410281, hp := Block34304.hp410281, r := 360572, t := 115655, hrt := by decide, hc1 := Block34304.hc1410281, hpExp := Block34304.hpExp410281, ht := by decide },
  { original := ⟨34555, by norm_num⟩, p := 410317, hp := Block34304.hp410317, r := 319469, t := 351153, hrt := by decide, hc1 := Block34304.hc1410317, hpExp := Block34304.hpExp410317, ht := by decide },
  { original := ⟨34556, by norm_num⟩, p := 410323, hp := Block34304.hp410323, r := 372693, t := 95205, hrt := by decide, hc1 := Block34304.hc1410323, hpExp := Block34304.hpExp410323, ht := by decide },
  { original := ⟨34557, by norm_num⟩, p := 410339, hp := Block34304.hp410339, r := 96126, t := 133170, hrt := by decide, hc1 := Block34304.hc1410339, hpExp := Block34304.hpExp410339, ht := by decide },
  { original := ⟨34558, by norm_num⟩, p := 410353, hp := Block34304.hp410353, r := 49736, t := 24295, hrt := by decide, hc1 := Block34304.hc1410353, hpExp := Block34304.hpExp410353, ht := by decide },
  { original := ⟨34559, by norm_num⟩, p := 410401, hp := Block34304.hp410401, r := 394642, t := 377223, hrt := by decide, hc1 := Block34304.hc1410401, hpExp := Block34304.hpExp410401, ht := by decide },
  { original := ⟨34560, by norm_num⟩, p := 410411, hp := Block34304.hp410411, r := 47154, t := 149018, hrt := by decide, hc1 := Block34304.hc1410411, hpExp := Block34304.hpExp410411, ht := by decide },
  { original := ⟨34561, by norm_num⟩, p := 410411, hp := Block34304.hp410411, r := 226988, t := 157292, hrt := by decide, hc1 := Block34304.hc1410411, hpExp := Block34304.hpExp410411, ht := by decide },
  { original := ⟨34562, by norm_num⟩, p := 410411, hp := Block34304.hp410411, r := 378809, t := 104101, hrt := by decide, hc1 := Block34304.hc1410411, hpExp := Block34304.hpExp410411, ht := by decide },
  { original := ⟨34563, by norm_num⟩, p := 410413, hp := Block34304.hp410413, r := 38103, t := 328284, hrt := by decide, hc1 := Block34304.hc1410413, hpExp := Block34304.hpExp410413, ht := by decide },
  { original := ⟨34564, by norm_num⟩, p := 410453, hp := Block34304.hp410453, r := 211573, t := 15817, hrt := by decide, hc1 := Block34304.hc1410453, hpExp := Block34304.hpExp410453, ht := by decide },
  { original := ⟨34565, by norm_num⟩, p := 410453, hp := Block34304.hp410453, r := 240677, t := 156091, hrt := by decide, hc1 := Block34304.hc1410453, hpExp := Block34304.hpExp410453, ht := by decide },
  { original := ⟨34566, by norm_num⟩, p := 410453, hp := Block34304.hp410453, r := 271660, t := 238545, hrt := by decide, hc1 := Block34304.hc1410453, hpExp := Block34304.hpExp410453, ht := by decide },
  { original := ⟨34567, by norm_num⟩, p := 410461, hp := Block34304.hp410461, r := 410399, t := 297255, hrt := by decide, hc1 := Block34304.hc1410461, hpExp := Block34304.hpExp410461, ht := by decide },
  { original := ⟨34568, by norm_num⟩, p := 410477, hp := Block34304.hp410477, r := 389707, t := 51398, hrt := by decide, hc1 := Block34304.hc1410477, hpExp := Block34304.hpExp410477, ht := by decide },
  { original := ⟨34569, by norm_num⟩, p := 410489, hp := Block34304.hp410489, r := 168783, t := 252701, hrt := by decide, hc1 := Block34304.hc1410489, hpExp := Block34304.hpExp410489, ht := by decide },
  { original := ⟨34570, by norm_num⟩, p := 410491, hp := Block34304.hp410491, r := 234589, t := 37743, hrt := by decide, hc1 := Block34304.hc1410491, hpExp := Block34304.hpExp410491, ht := by decide },
  { original := ⟨34571, by norm_num⟩, p := 410491, hp := Block34304.hp410491, r := 294455, t := 350669, hrt := by decide, hc1 := Block34304.hc1410491, hpExp := Block34304.hpExp410491, ht := by decide },
  { original := ⟨34572, by norm_num⟩, p := 410491, hp := Block34304.hp410491, r := 346738, t := 22079, hrt := by decide, hc1 := Block34304.hc1410491, hpExp := Block34304.hpExp410491, ht := by decide },
  { original := ⟨34573, by norm_num⟩, p := 410513, hp := Block34304.hp410513, r := 51737, t := 256899, hrt := by decide, hc1 := Block34304.hc1410513, hpExp := Block34304.hpExp410513, ht := by decide },
  { original := ⟨34574, by norm_num⟩, p := 410513, hp := Block34304.hp410513, r := 111762, t := 227237, hrt := by decide, hc1 := Block34304.hc1410513, hpExp := Block34304.hpExp410513, ht := by decide },
  { original := ⟨34575, by norm_num⟩, p := 410513, hp := Block34304.hp410513, r := 402473, t := 336890, hrt := by decide, hc1 := Block34304.hc1410513, hpExp := Block34304.hpExp410513, ht := by decide },
  { original := ⟨34576, by norm_num⟩, p := 410519, hp := Block34304.hp410519, r := 26915, t := 26419, hrt := by decide, hc1 := Block34304.hc1410519, hpExp := Block34304.hpExp410519, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime34304 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert34304 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert34304_original : CertSeq 34304 cert34304 := by intro i; fin_cases i <;> rfl

theorem cert34304_rawRoot (i : Fin 256) : rawEval (cert34304 i).p (cert34304 i).r = 0 := by
  exact cert_rawRoot (cert34304 i)

@[simp] theorem prime34304_absNorm (i : Fin 256) :
    (prime34304 i).asIdeal.absNorm = (cert34304 i).p := by
  simp [prime34304]

@[simp] theorem prime34304_inertiaDeg (i : Fin 256) :
    (prime34304 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime34304]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert34304_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert34304_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34304_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34304_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
