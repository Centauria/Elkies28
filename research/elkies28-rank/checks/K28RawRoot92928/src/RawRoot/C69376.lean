import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block69376
theorem hp876307 : Nat.Prime 876307 := by norm_num
theorem hc1876307 : (K28Cubic.c1 : ZMod 876307) ≠ 0 := by decide
theorem hpExp876307 : ¬ 876307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876311 : Nat.Prime 876311 := by norm_num
theorem hc1876311 : (K28Cubic.c1 : ZMod 876311) ≠ 0 := by decide
theorem hpExp876311 : ¬ 876311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876331 : Nat.Prime 876331 := by norm_num
theorem hc1876331 : (K28Cubic.c1 : ZMod 876331) ≠ 0 := by decide
theorem hpExp876331 : ¬ 876331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876341 : Nat.Prime 876341 := by norm_num
theorem hc1876341 : (K28Cubic.c1 : ZMod 876341) ≠ 0 := by decide
theorem hpExp876341 : ¬ 876341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876433 : Nat.Prime 876433 := by norm_num
theorem hc1876433 : (K28Cubic.c1 : ZMod 876433) ≠ 0 := by decide
theorem hpExp876433 : ¬ 876433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876443 : Nat.Prime 876443 := by norm_num
theorem hc1876443 : (K28Cubic.c1 : ZMod 876443) ≠ 0 := by decide
theorem hpExp876443 : ¬ 876443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876479 : Nat.Prime 876479 := by norm_num
theorem hc1876479 : (K28Cubic.c1 : ZMod 876479) ≠ 0 := by decide
theorem hpExp876479 : ¬ 876479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876497 : Nat.Prime 876497 := by norm_num
theorem hc1876497 : (K28Cubic.c1 : ZMod 876497) ≠ 0 := by decide
theorem hpExp876497 : ¬ 876497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876523 : Nat.Prime 876523 := by norm_num
theorem hc1876523 : (K28Cubic.c1 : ZMod 876523) ≠ 0 := by decide
theorem hpExp876523 : ¬ 876523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876529 : Nat.Prime 876529 := by norm_num
theorem hc1876529 : (K28Cubic.c1 : ZMod 876529) ≠ 0 := by decide
theorem hpExp876529 : ¬ 876529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876569 : Nat.Prime 876569 := by norm_num
theorem hc1876569 : (K28Cubic.c1 : ZMod 876569) ≠ 0 := by decide
theorem hpExp876569 : ¬ 876569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876581 : Nat.Prime 876581 := by norm_num
theorem hc1876581 : (K28Cubic.c1 : ZMod 876581) ≠ 0 := by decide
theorem hpExp876581 : ¬ 876581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876593 : Nat.Prime 876593 := by norm_num
theorem hc1876593 : (K28Cubic.c1 : ZMod 876593) ≠ 0 := by decide
theorem hpExp876593 : ¬ 876593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876607 : Nat.Prime 876607 := by norm_num
theorem hc1876607 : (K28Cubic.c1 : ZMod 876607) ≠ 0 := by decide
theorem hpExp876607 : ¬ 876607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876611 : Nat.Prime 876611 := by norm_num
theorem hc1876611 : (K28Cubic.c1 : ZMod 876611) ≠ 0 := by decide
theorem hpExp876611 : ¬ 876611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876643 : Nat.Prime 876643 := by norm_num
theorem hc1876643 : (K28Cubic.c1 : ZMod 876643) ≠ 0 := by decide
theorem hpExp876643 : ¬ 876643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876647 : Nat.Prime 876647 := by norm_num
theorem hc1876647 : (K28Cubic.c1 : ZMod 876647) ≠ 0 := by decide
theorem hpExp876647 : ¬ 876647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876661 : Nat.Prime 876661 := by norm_num
theorem hc1876661 : (K28Cubic.c1 : ZMod 876661) ≠ 0 := by decide
theorem hpExp876661 : ¬ 876661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876719 : Nat.Prime 876719 := by norm_num
theorem hc1876719 : (K28Cubic.c1 : ZMod 876719) ≠ 0 := by decide
theorem hpExp876719 : ¬ 876719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876721 : Nat.Prime 876721 := by norm_num
theorem hc1876721 : (K28Cubic.c1 : ZMod 876721) ≠ 0 := by decide
theorem hpExp876721 : ¬ 876721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876731 : Nat.Prime 876731 := by norm_num
theorem hc1876731 : (K28Cubic.c1 : ZMod 876731) ≠ 0 := by decide
theorem hpExp876731 : ¬ 876731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876749 : Nat.Prime 876749 := by norm_num
theorem hc1876749 : (K28Cubic.c1 : ZMod 876749) ≠ 0 := by decide
theorem hpExp876749 : ¬ 876749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876751 : Nat.Prime 876751 := by norm_num
theorem hc1876751 : (K28Cubic.c1 : ZMod 876751) ≠ 0 := by decide
theorem hpExp876751 : ¬ 876751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876761 : Nat.Prime 876761 := by norm_num
theorem hc1876761 : (K28Cubic.c1 : ZMod 876761) ≠ 0 := by decide
theorem hpExp876761 : ¬ 876761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876769 : Nat.Prime 876769 := by norm_num
theorem hc1876769 : (K28Cubic.c1 : ZMod 876769) ≠ 0 := by decide
theorem hpExp876769 : ¬ 876769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876787 : Nat.Prime 876787 := by norm_num
theorem hc1876787 : (K28Cubic.c1 : ZMod 876787) ≠ 0 := by decide
theorem hpExp876787 : ¬ 876787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876791 : Nat.Prime 876791 := by norm_num
theorem hc1876791 : (K28Cubic.c1 : ZMod 876791) ≠ 0 := by decide
theorem hpExp876791 : ¬ 876791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876797 : Nat.Prime 876797 := by norm_num
theorem hc1876797 : (K28Cubic.c1 : ZMod 876797) ≠ 0 := by decide
theorem hpExp876797 : ¬ 876797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876823 : Nat.Prime 876823 := by norm_num
theorem hc1876823 : (K28Cubic.c1 : ZMod 876823) ≠ 0 := by decide
theorem hpExp876823 : ¬ 876823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876871 : Nat.Prime 876871 := by norm_num
theorem hc1876871 : (K28Cubic.c1 : ZMod 876871) ≠ 0 := by decide
theorem hpExp876871 : ¬ 876871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876913 : Nat.Prime 876913 := by norm_num
theorem hc1876913 : (K28Cubic.c1 : ZMod 876913) ≠ 0 := by decide
theorem hpExp876913 : ¬ 876913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876929 : Nat.Prime 876929 := by norm_num
theorem hc1876929 : (K28Cubic.c1 : ZMod 876929) ≠ 0 := by decide
theorem hpExp876929 : ¬ 876929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp876947 : Nat.Prime 876947 := by norm_num
theorem hc1876947 : (K28Cubic.c1 : ZMod 876947) ≠ 0 := by decide
theorem hpExp876947 : ¬ 876947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 876947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877003 : Nat.Prime 877003 := by norm_num
theorem hc1877003 : (K28Cubic.c1 : ZMod 877003) ≠ 0 := by decide
theorem hpExp877003 : ¬ 877003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877043 : Nat.Prime 877043 := by norm_num
theorem hc1877043 : (K28Cubic.c1 : ZMod 877043) ≠ 0 := by decide
theorem hpExp877043 : ¬ 877043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877057 : Nat.Prime 877057 := by norm_num
theorem hc1877057 : (K28Cubic.c1 : ZMod 877057) ≠ 0 := by decide
theorem hpExp877057 : ¬ 877057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877091 : Nat.Prime 877091 := by norm_num
theorem hc1877091 : (K28Cubic.c1 : ZMod 877091) ≠ 0 := by decide
theorem hpExp877091 : ¬ 877091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877109 : Nat.Prime 877109 := by norm_num
theorem hc1877109 : (K28Cubic.c1 : ZMod 877109) ≠ 0 := by decide
theorem hpExp877109 : ¬ 877109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877111 : Nat.Prime 877111 := by norm_num
theorem hc1877111 : (K28Cubic.c1 : ZMod 877111) ≠ 0 := by decide
theorem hpExp877111 : ¬ 877111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877117 : Nat.Prime 877117 := by norm_num
theorem hc1877117 : (K28Cubic.c1 : ZMod 877117) ≠ 0 := by decide
theorem hpExp877117 : ¬ 877117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877133 : Nat.Prime 877133 := by norm_num
theorem hc1877133 : (K28Cubic.c1 : ZMod 877133) ≠ 0 := by decide
theorem hpExp877133 : ¬ 877133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877169 : Nat.Prime 877169 := by norm_num
theorem hc1877169 : (K28Cubic.c1 : ZMod 877169) ≠ 0 := by decide
theorem hpExp877169 : ¬ 877169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877181 : Nat.Prime 877181 := by norm_num
theorem hc1877181 : (K28Cubic.c1 : ZMod 877181) ≠ 0 := by decide
theorem hpExp877181 : ¬ 877181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877187 : Nat.Prime 877187 := by norm_num
theorem hc1877187 : (K28Cubic.c1 : ZMod 877187) ≠ 0 := by decide
theorem hpExp877187 : ¬ 877187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877199 : Nat.Prime 877199 := by norm_num
theorem hc1877199 : (K28Cubic.c1 : ZMod 877199) ≠ 0 := by decide
theorem hpExp877199 : ¬ 877199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877237 : Nat.Prime 877237 := by norm_num
theorem hc1877237 : (K28Cubic.c1 : ZMod 877237) ≠ 0 := by decide
theorem hpExp877237 : ¬ 877237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877267 : Nat.Prime 877267 := by norm_num
theorem hc1877267 : (K28Cubic.c1 : ZMod 877267) ≠ 0 := by decide
theorem hpExp877267 : ¬ 877267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877297 : Nat.Prime 877297 := by norm_num
theorem hc1877297 : (K28Cubic.c1 : ZMod 877297) ≠ 0 := by decide
theorem hpExp877297 : ¬ 877297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877301 : Nat.Prime 877301 := by norm_num
theorem hc1877301 : (K28Cubic.c1 : ZMod 877301) ≠ 0 := by decide
theorem hpExp877301 : ¬ 877301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877313 : Nat.Prime 877313 := by norm_num
theorem hc1877313 : (K28Cubic.c1 : ZMod 877313) ≠ 0 := by decide
theorem hpExp877313 : ¬ 877313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877343 : Nat.Prime 877343 := by norm_num
theorem hc1877343 : (K28Cubic.c1 : ZMod 877343) ≠ 0 := by decide
theorem hpExp877343 : ¬ 877343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877361 : Nat.Prime 877361 := by norm_num
theorem hc1877361 : (K28Cubic.c1 : ZMod 877361) ≠ 0 := by decide
theorem hpExp877361 : ¬ 877361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877367 : Nat.Prime 877367 := by norm_num
theorem hc1877367 : (K28Cubic.c1 : ZMod 877367) ≠ 0 := by decide
theorem hpExp877367 : ¬ 877367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877379 : Nat.Prime 877379 := by norm_num
theorem hc1877379 : (K28Cubic.c1 : ZMod 877379) ≠ 0 := by decide
theorem hpExp877379 : ¬ 877379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877397 : Nat.Prime 877397 := by norm_num
theorem hc1877397 : (K28Cubic.c1 : ZMod 877397) ≠ 0 := by decide
theorem hpExp877397 : ¬ 877397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877399 : Nat.Prime 877399 := by norm_num
theorem hc1877399 : (K28Cubic.c1 : ZMod 877399) ≠ 0 := by decide
theorem hpExp877399 : ¬ 877399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877411 : Nat.Prime 877411 := by norm_num
theorem hc1877411 : (K28Cubic.c1 : ZMod 877411) ≠ 0 := by decide
theorem hpExp877411 : ¬ 877411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877531 : Nat.Prime 877531 := by norm_num
theorem hc1877531 : (K28Cubic.c1 : ZMod 877531) ≠ 0 := by decide
theorem hpExp877531 : ¬ 877531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877543 : Nat.Prime 877543 := by norm_num
theorem hc1877543 : (K28Cubic.c1 : ZMod 877543) ≠ 0 := by decide
theorem hpExp877543 : ¬ 877543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877573 : Nat.Prime 877573 := by norm_num
theorem hc1877573 : (K28Cubic.c1 : ZMod 877573) ≠ 0 := by decide
theorem hpExp877573 : ¬ 877573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877577 : Nat.Prime 877577 := by norm_num
theorem hc1877577 : (K28Cubic.c1 : ZMod 877577) ≠ 0 := by decide
theorem hpExp877577 : ¬ 877577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877601 : Nat.Prime 877601 := by norm_num
theorem hc1877601 : (K28Cubic.c1 : ZMod 877601) ≠ 0 := by decide
theorem hpExp877601 : ¬ 877601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877609 : Nat.Prime 877609 := by norm_num
theorem hc1877609 : (K28Cubic.c1 : ZMod 877609) ≠ 0 := by decide
theorem hpExp877609 : ¬ 877609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877661 : Nat.Prime 877661 := by norm_num
theorem hc1877661 : (K28Cubic.c1 : ZMod 877661) ≠ 0 := by decide
theorem hpExp877661 : ¬ 877661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877739 : Nat.Prime 877739 := by norm_num
theorem hc1877739 : (K28Cubic.c1 : ZMod 877739) ≠ 0 := by decide
theorem hpExp877739 : ¬ 877739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877783 : Nat.Prime 877783 := by norm_num
theorem hc1877783 : (K28Cubic.c1 : ZMod 877783) ≠ 0 := by decide
theorem hpExp877783 : ¬ 877783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877817 : Nat.Prime 877817 := by norm_num
theorem hc1877817 : (K28Cubic.c1 : ZMod 877817) ≠ 0 := by decide
theorem hpExp877817 : ¬ 877817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877837 : Nat.Prime 877837 := by norm_num
theorem hc1877837 : (K28Cubic.c1 : ZMod 877837) ≠ 0 := by decide
theorem hpExp877837 : ¬ 877837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877867 : Nat.Prime 877867 := by norm_num
theorem hc1877867 : (K28Cubic.c1 : ZMod 877867) ≠ 0 := by decide
theorem hpExp877867 : ¬ 877867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877871 : Nat.Prime 877871 := by norm_num
theorem hc1877871 : (K28Cubic.c1 : ZMod 877871) ≠ 0 := by decide
theorem hpExp877871 : ¬ 877871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877873 : Nat.Prime 877873 := by norm_num
theorem hc1877873 : (K28Cubic.c1 : ZMod 877873) ≠ 0 := by decide
theorem hpExp877873 : ¬ 877873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877883 : Nat.Prime 877883 := by norm_num
theorem hc1877883 : (K28Cubic.c1 : ZMod 877883) ≠ 0 := by decide
theorem hpExp877883 : ¬ 877883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877907 : Nat.Prime 877907 := by norm_num
theorem hc1877907 : (K28Cubic.c1 : ZMod 877907) ≠ 0 := by decide
theorem hpExp877907 : ¬ 877907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877909 : Nat.Prime 877909 := by norm_num
theorem hc1877909 : (K28Cubic.c1 : ZMod 877909) ≠ 0 := by decide
theorem hpExp877909 : ¬ 877909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877937 : Nat.Prime 877937 := by norm_num
theorem hc1877937 : (K28Cubic.c1 : ZMod 877937) ≠ 0 := by decide
theorem hpExp877937 : ¬ 877937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877939 : Nat.Prime 877939 := by norm_num
theorem hc1877939 : (K28Cubic.c1 : ZMod 877939) ≠ 0 := by decide
theorem hpExp877939 : ¬ 877939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877949 : Nat.Prime 877949 := by norm_num
theorem hc1877949 : (K28Cubic.c1 : ZMod 877949) ≠ 0 := by decide
theorem hpExp877949 : ¬ 877949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp877997 : Nat.Prime 877997 := by norm_num
theorem hc1877997 : (K28Cubic.c1 : ZMod 877997) ≠ 0 := by decide
theorem hpExp877997 : ¬ 877997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878021 : Nat.Prime 878021 := by norm_num
theorem hc1878021 : (K28Cubic.c1 : ZMod 878021) ≠ 0 := by decide
theorem hpExp878021 : ¬ 878021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878039 : Nat.Prime 878039 := by norm_num
theorem hc1878039 : (K28Cubic.c1 : ZMod 878039) ≠ 0 := by decide
theorem hpExp878039 : ¬ 878039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878077 : Nat.Prime 878077 := by norm_num
theorem hc1878077 : (K28Cubic.c1 : ZMod 878077) ≠ 0 := by decide
theorem hpExp878077 : ¬ 878077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878083 : Nat.Prime 878083 := by norm_num
theorem hc1878083 : (K28Cubic.c1 : ZMod 878083) ≠ 0 := by decide
theorem hpExp878083 : ¬ 878083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878099 : Nat.Prime 878099 := by norm_num
theorem hc1878099 : (K28Cubic.c1 : ZMod 878099) ≠ 0 := by decide
theorem hpExp878099 : ¬ 878099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878113 : Nat.Prime 878113 := by norm_num
theorem hc1878113 : (K28Cubic.c1 : ZMod 878113) ≠ 0 := by decide
theorem hpExp878113 : ¬ 878113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878131 : Nat.Prime 878131 := by norm_num
theorem hc1878131 : (K28Cubic.c1 : ZMod 878131) ≠ 0 := by decide
theorem hpExp878131 : ¬ 878131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878147 : Nat.Prime 878147 := by norm_num
theorem hc1878147 : (K28Cubic.c1 : ZMod 878147) ≠ 0 := by decide
theorem hpExp878147 : ¬ 878147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878159 : Nat.Prime 878159 := by norm_num
theorem hc1878159 : (K28Cubic.c1 : ZMod 878159) ≠ 0 := by decide
theorem hpExp878159 : ¬ 878159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878167 : Nat.Prime 878167 := by norm_num
theorem hc1878167 : (K28Cubic.c1 : ZMod 878167) ≠ 0 := by decide
theorem hpExp878167 : ¬ 878167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878183 : Nat.Prime 878183 := by norm_num
theorem hc1878183 : (K28Cubic.c1 : ZMod 878183) ≠ 0 := by decide
theorem hpExp878183 : ¬ 878183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878191 : Nat.Prime 878191 := by norm_num
theorem hc1878191 : (K28Cubic.c1 : ZMod 878191) ≠ 0 := by decide
theorem hpExp878191 : ¬ 878191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878239 : Nat.Prime 878239 := by norm_num
theorem hc1878239 : (K28Cubic.c1 : ZMod 878239) ≠ 0 := by decide
theorem hpExp878239 : ¬ 878239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878287 : Nat.Prime 878287 := by norm_num
theorem hc1878287 : (K28Cubic.c1 : ZMod 878287) ≠ 0 := by decide
theorem hpExp878287 : ¬ 878287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878291 : Nat.Prime 878291 := by norm_num
theorem hc1878291 : (K28Cubic.c1 : ZMod 878291) ≠ 0 := by decide
theorem hpExp878291 : ¬ 878291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878299 : Nat.Prime 878299 := by norm_num
theorem hc1878299 : (K28Cubic.c1 : ZMod 878299) ≠ 0 := by decide
theorem hpExp878299 : ¬ 878299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878359 : Nat.Prime 878359 := by norm_num
theorem hc1878359 : (K28Cubic.c1 : ZMod 878359) ≠ 0 := by decide
theorem hpExp878359 : ¬ 878359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878387 : Nat.Prime 878387 := by norm_num
theorem hc1878387 : (K28Cubic.c1 : ZMod 878387) ≠ 0 := by decide
theorem hpExp878387 : ¬ 878387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878411 : Nat.Prime 878411 := by norm_num
theorem hc1878411 : (K28Cubic.c1 : ZMod 878411) ≠ 0 := by decide
theorem hpExp878411 : ¬ 878411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878413 : Nat.Prime 878413 := by norm_num
theorem hc1878413 : (K28Cubic.c1 : ZMod 878413) ≠ 0 := by decide
theorem hpExp878413 : ¬ 878413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878419 : Nat.Prime 878419 := by norm_num
theorem hc1878419 : (K28Cubic.c1 : ZMod 878419) ≠ 0 := by decide
theorem hpExp878419 : ¬ 878419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878467 : Nat.Prime 878467 := by norm_num
theorem hc1878467 : (K28Cubic.c1 : ZMod 878467) ≠ 0 := by decide
theorem hpExp878467 : ¬ 878467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878489 : Nat.Prime 878489 := by norm_num
theorem hc1878489 : (K28Cubic.c1 : ZMod 878489) ≠ 0 := by decide
theorem hpExp878489 : ¬ 878489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878539 : Nat.Prime 878539 := by norm_num
theorem hc1878539 : (K28Cubic.c1 : ZMod 878539) ≠ 0 := by decide
theorem hpExp878539 : ¬ 878539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878551 : Nat.Prime 878551 := by norm_num
theorem hc1878551 : (K28Cubic.c1 : ZMod 878551) ≠ 0 := by decide
theorem hpExp878551 : ¬ 878551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878567 : Nat.Prime 878567 := by norm_num
theorem hc1878567 : (K28Cubic.c1 : ZMod 878567) ≠ 0 := by decide
theorem hpExp878567 : ¬ 878567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878573 : Nat.Prime 878573 := by norm_num
theorem hc1878573 : (K28Cubic.c1 : ZMod 878573) ≠ 0 := by decide
theorem hpExp878573 : ¬ 878573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878641 : Nat.Prime 878641 := by norm_num
theorem hc1878641 : (K28Cubic.c1 : ZMod 878641) ≠ 0 := by decide
theorem hpExp878641 : ¬ 878641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878651 : Nat.Prime 878651 := by norm_num
theorem hc1878651 : (K28Cubic.c1 : ZMod 878651) ≠ 0 := by decide
theorem hpExp878651 : ¬ 878651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878659 : Nat.Prime 878659 := by norm_num
theorem hc1878659 : (K28Cubic.c1 : ZMod 878659) ≠ 0 := by decide
theorem hpExp878659 : ¬ 878659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878663 : Nat.Prime 878663 := by norm_num
theorem hc1878663 : (K28Cubic.c1 : ZMod 878663) ≠ 0 := by decide
theorem hpExp878663 : ¬ 878663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878677 : Nat.Prime 878677 := by norm_num
theorem hc1878677 : (K28Cubic.c1 : ZMod 878677) ≠ 0 := by decide
theorem hpExp878677 : ¬ 878677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878681 : Nat.Prime 878681 := by norm_num
theorem hc1878681 : (K28Cubic.c1 : ZMod 878681) ≠ 0 := by decide
theorem hpExp878681 : ¬ 878681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878719 : Nat.Prime 878719 := by norm_num
theorem hc1878719 : (K28Cubic.c1 : ZMod 878719) ≠ 0 := by decide
theorem hpExp878719 : ¬ 878719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878737 : Nat.Prime 878737 := by norm_num
theorem hc1878737 : (K28Cubic.c1 : ZMod 878737) ≠ 0 := by decide
theorem hpExp878737 : ¬ 878737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878743 : Nat.Prime 878743 := by norm_num
theorem hc1878743 : (K28Cubic.c1 : ZMod 878743) ≠ 0 := by decide
theorem hpExp878743 : ¬ 878743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878749 : Nat.Prime 878749 := by norm_num
theorem hc1878749 : (K28Cubic.c1 : ZMod 878749) ≠ 0 := by decide
theorem hpExp878749 : ¬ 878749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878777 : Nat.Prime 878777 := by norm_num
theorem hc1878777 : (K28Cubic.c1 : ZMod 878777) ≠ 0 := by decide
theorem hpExp878777 : ¬ 878777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878783 : Nat.Prime 878783 := by norm_num
theorem hc1878783 : (K28Cubic.c1 : ZMod 878783) ≠ 0 := by decide
theorem hpExp878783 : ¬ 878783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878821 : Nat.Prime 878821 := by norm_num
theorem hc1878821 : (K28Cubic.c1 : ZMod 878821) ≠ 0 := by decide
theorem hpExp878821 : ¬ 878821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878831 : Nat.Prime 878831 := by norm_num
theorem hc1878831 : (K28Cubic.c1 : ZMod 878831) ≠ 0 := by decide
theorem hpExp878831 : ¬ 878831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878837 : Nat.Prime 878837 := by norm_num
theorem hc1878837 : (K28Cubic.c1 : ZMod 878837) ≠ 0 := by decide
theorem hpExp878837 : ¬ 878837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878851 : Nat.Prime 878851 := by norm_num
theorem hc1878851 : (K28Cubic.c1 : ZMod 878851) ≠ 0 := by decide
theorem hpExp878851 : ¬ 878851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878863 : Nat.Prime 878863 := by norm_num
theorem hc1878863 : (K28Cubic.c1 : ZMod 878863) ≠ 0 := by decide
theorem hpExp878863 : ¬ 878863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878869 : Nat.Prime 878869 := by norm_num
theorem hc1878869 : (K28Cubic.c1 : ZMod 878869) ≠ 0 := by decide
theorem hpExp878869 : ¬ 878869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878873 : Nat.Prime 878873 := by norm_num
theorem hc1878873 : (K28Cubic.c1 : ZMod 878873) ≠ 0 := by decide
theorem hpExp878873 : ¬ 878873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878893 : Nat.Prime 878893 := by norm_num
theorem hc1878893 : (K28Cubic.c1 : ZMod 878893) ≠ 0 := by decide
theorem hpExp878893 : ¬ 878893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878929 : Nat.Prime 878929 := by norm_num
theorem hc1878929 : (K28Cubic.c1 : ZMod 878929) ≠ 0 := by decide
theorem hpExp878929 : ¬ 878929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878939 : Nat.Prime 878939 := by norm_num
theorem hc1878939 : (K28Cubic.c1 : ZMod 878939) ≠ 0 := by decide
theorem hpExp878939 : ¬ 878939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878957 : Nat.Prime 878957 := by norm_num
theorem hc1878957 : (K28Cubic.c1 : ZMod 878957) ≠ 0 := by decide
theorem hpExp878957 : ¬ 878957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp878987 : Nat.Prime 878987 := by norm_num
theorem hc1878987 : (K28Cubic.c1 : ZMod 878987) ≠ 0 := by decide
theorem hpExp878987 : ¬ 878987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 878987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879007 : Nat.Prime 879007 := by norm_num
theorem hc1879007 : (K28Cubic.c1 : ZMod 879007) ≠ 0 := by decide
theorem hpExp879007 : ¬ 879007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879031 : Nat.Prime 879031 := by norm_num
theorem hc1879031 : (K28Cubic.c1 : ZMod 879031) ≠ 0 := by decide
theorem hpExp879031 : ¬ 879031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879061 : Nat.Prime 879061 := by norm_num
theorem hc1879061 : (K28Cubic.c1 : ZMod 879061) ≠ 0 := by decide
theorem hpExp879061 : ¬ 879061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879089 : Nat.Prime 879089 := by norm_num
theorem hc1879089 : (K28Cubic.c1 : ZMod 879089) ≠ 0 := by decide
theorem hpExp879089 : ¬ 879089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879097 : Nat.Prime 879097 := by norm_num
theorem hc1879097 : (K28Cubic.c1 : ZMod 879097) ≠ 0 := by decide
theorem hpExp879097 : ¬ 879097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879103 : Nat.Prime 879103 := by norm_num
theorem hc1879103 : (K28Cubic.c1 : ZMod 879103) ≠ 0 := by decide
theorem hpExp879103 : ¬ 879103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879113 : Nat.Prime 879113 := by norm_num
theorem hc1879113 : (K28Cubic.c1 : ZMod 879113) ≠ 0 := by decide
theorem hpExp879113 : ¬ 879113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879119 : Nat.Prime 879119 := by norm_num
theorem hc1879119 : (K28Cubic.c1 : ZMod 879119) ≠ 0 := by decide
theorem hpExp879119 : ¬ 879119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879143 : Nat.Prime 879143 := by norm_num
theorem hc1879143 : (K28Cubic.c1 : ZMod 879143) ≠ 0 := by decide
theorem hpExp879143 : ¬ 879143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879169 : Nat.Prime 879169 := by norm_num
theorem hc1879169 : (K28Cubic.c1 : ZMod 879169) ≠ 0 := by decide
theorem hpExp879169 : ¬ 879169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879181 : Nat.Prime 879181 := by norm_num
theorem hc1879181 : (K28Cubic.c1 : ZMod 879181) ≠ 0 := by decide
theorem hpExp879181 : ¬ 879181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879199 : Nat.Prime 879199 := by norm_num
theorem hc1879199 : (K28Cubic.c1 : ZMod 879199) ≠ 0 := by decide
theorem hpExp879199 : ¬ 879199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879239 : Nat.Prime 879239 := by norm_num
theorem hc1879239 : (K28Cubic.c1 : ZMod 879239) ≠ 0 := by decide
theorem hpExp879239 : ¬ 879239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879247 : Nat.Prime 879247 := by norm_num
theorem hc1879247 : (K28Cubic.c1 : ZMod 879247) ≠ 0 := by decide
theorem hpExp879247 : ¬ 879247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879259 : Nat.Prime 879259 := by norm_num
theorem hc1879259 : (K28Cubic.c1 : ZMod 879259) ≠ 0 := by decide
theorem hpExp879259 : ¬ 879259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879283 : Nat.Prime 879283 := by norm_num
theorem hc1879283 : (K28Cubic.c1 : ZMod 879283) ≠ 0 := by decide
theorem hpExp879283 : ¬ 879283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879331 : Nat.Prime 879331 := by norm_num
theorem hc1879331 : (K28Cubic.c1 : ZMod 879331) ≠ 0 := by decide
theorem hpExp879331 : ¬ 879331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879341 : Nat.Prime 879341 := by norm_num
theorem hc1879341 : (K28Cubic.c1 : ZMod 879341) ≠ 0 := by decide
theorem hpExp879341 : ¬ 879341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879401 : Nat.Prime 879401 := by norm_num
theorem hc1879401 : (K28Cubic.c1 : ZMod 879401) ≠ 0 := by decide
theorem hpExp879401 : ¬ 879401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879449 : Nat.Prime 879449 := by norm_num
theorem hc1879449 : (K28Cubic.c1 : ZMod 879449) ≠ 0 := by decide
theorem hpExp879449 : ¬ 879449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879523 : Nat.Prime 879523 := by norm_num
theorem hc1879523 : (K28Cubic.c1 : ZMod 879523) ≠ 0 := by decide
theorem hpExp879523 : ¬ 879523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879533 : Nat.Prime 879533 := by norm_num
theorem hc1879533 : (K28Cubic.c1 : ZMod 879533) ≠ 0 := by decide
theorem hpExp879533 : ¬ 879533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879539 : Nat.Prime 879539 := by norm_num
theorem hc1879539 : (K28Cubic.c1 : ZMod 879539) ≠ 0 := by decide
theorem hpExp879539 : ¬ 879539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879581 : Nat.Prime 879581 := by norm_num
theorem hc1879581 : (K28Cubic.c1 : ZMod 879581) ≠ 0 := by decide
theorem hpExp879581 : ¬ 879581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879617 : Nat.Prime 879617 := by norm_num
theorem hc1879617 : (K28Cubic.c1 : ZMod 879617) ≠ 0 := by decide
theorem hpExp879617 : ¬ 879617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879623 : Nat.Prime 879623 := by norm_num
theorem hc1879623 : (K28Cubic.c1 : ZMod 879623) ≠ 0 := by decide
theorem hpExp879623 : ¬ 879623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879629 : Nat.Prime 879629 := by norm_num
theorem hc1879629 : (K28Cubic.c1 : ZMod 879629) ≠ 0 := by decide
theorem hpExp879629 : ¬ 879629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879667 : Nat.Prime 879667 := by norm_num
theorem hc1879667 : (K28Cubic.c1 : ZMod 879667) ≠ 0 := by decide
theorem hpExp879667 : ¬ 879667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879673 : Nat.Prime 879673 := by norm_num
theorem hc1879673 : (K28Cubic.c1 : ZMod 879673) ≠ 0 := by decide
theorem hpExp879673 : ¬ 879673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879679 : Nat.Prime 879679 := by norm_num
theorem hc1879679 : (K28Cubic.c1 : ZMod 879679) ≠ 0 := by decide
theorem hpExp879679 : ¬ 879679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879689 : Nat.Prime 879689 := by norm_num
theorem hc1879689 : (K28Cubic.c1 : ZMod 879689) ≠ 0 := by decide
theorem hpExp879689 : ¬ 879689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879691 : Nat.Prime 879691 := by norm_num
theorem hc1879691 : (K28Cubic.c1 : ZMod 879691) ≠ 0 := by decide
theorem hpExp879691 : ¬ 879691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879709 : Nat.Prime 879709 := by norm_num
theorem hc1879709 : (K28Cubic.c1 : ZMod 879709) ≠ 0 := by decide
theorem hpExp879709 : ¬ 879709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879713 : Nat.Prime 879713 := by norm_num
theorem hc1879713 : (K28Cubic.c1 : ZMod 879713) ≠ 0 := by decide
theorem hpExp879713 : ¬ 879713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879743 : Nat.Prime 879743 := by norm_num
theorem hc1879743 : (K28Cubic.c1 : ZMod 879743) ≠ 0 := by decide
theorem hpExp879743 : ¬ 879743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879799 : Nat.Prime 879799 := by norm_num
theorem hc1879799 : (K28Cubic.c1 : ZMod 879799) ≠ 0 := by decide
theorem hpExp879799 : ¬ 879799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879817 : Nat.Prime 879817 := by norm_num
theorem hc1879817 : (K28Cubic.c1 : ZMod 879817) ≠ 0 := by decide
theorem hpExp879817 : ¬ 879817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp879821 : Nat.Prime 879821 := by norm_num
theorem hc1879821 : (K28Cubic.c1 : ZMod 879821) ≠ 0 := by decide
theorem hpExp879821 : ¬ 879821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 879821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block69376

/-- Raw-root certificates 69376 through 69631; original columns are stored explicitly. -/
def cert69376 : Fin 256 → RootCert := ![
  { original := ⟨69393, by norm_num⟩, p := 876307, hp := Block69376.hp876307, r := 266825, t := 478215, hrt := by decide, hc1 := Block69376.hc1876307, hpExp := Block69376.hpExp876307, ht := by decide },
  { original := ⟨69394, by norm_num⟩, p := 876311, hp := Block69376.hp876311, r := 262499, t := 286997, hrt := by decide, hc1 := Block69376.hc1876311, hpExp := Block69376.hpExp876311, ht := by decide },
  { original := ⟨69395, by norm_num⟩, p := 876311, hp := Block69376.hp876311, r := 300400, t := 139561, hrt := by decide, hc1 := Block69376.hc1876311, hpExp := Block69376.hpExp876311, ht := by decide },
  { original := ⟨69396, by norm_num⟩, p := 876311, hp := Block69376.hp876311, r := 362761, t := 449753, hrt := by decide, hc1 := Block69376.hc1876311, hpExp := Block69376.hpExp876311, ht := by decide },
  { original := ⟨69397, by norm_num⟩, p := 876331, hp := Block69376.hp876331, r := 495878, t := 403337, hrt := by decide, hc1 := Block69376.hc1876331, hpExp := Block69376.hpExp876331, ht := by decide },
  { original := ⟨69398, by norm_num⟩, p := 876341, hp := Block69376.hp876341, r := 157320, t := 594705, hrt := by decide, hc1 := Block69376.hc1876341, hpExp := Block69376.hpExp876341, ht := by decide },
  { original := ⟨69399, by norm_num⟩, p := 876341, hp := Block69376.hp876341, r := 633639, t := 199089, hrt := by decide, hc1 := Block69376.hc1876341, hpExp := Block69376.hpExp876341, ht := by decide },
  { original := ⟨69400, by norm_num⟩, p := 876341, hp := Block69376.hp876341, r := 699965, t := 82547, hrt := by decide, hc1 := Block69376.hc1876341, hpExp := Block69376.hpExp876341, ht := by decide },
  { original := ⟨69401, by norm_num⟩, p := 876433, hp := Block69376.hp876433, r := 157369, t := 284070, hrt := by decide, hc1 := Block69376.hc1876433, hpExp := Block69376.hpExp876433, ht := by decide },
  { original := ⟨69402, by norm_num⟩, p := 876433, hp := Block69376.hp876433, r := 367242, t := 87775, hrt := by decide, hc1 := Block69376.hc1876433, hpExp := Block69376.hpExp876433, ht := by decide },
  { original := ⟨69403, by norm_num⟩, p := 876433, hp := Block69376.hp876433, r := 670460, t := 504588, hrt := by decide, hc1 := Block69376.hc1876433, hpExp := Block69376.hpExp876433, ht := by decide },
  { original := ⟨69404, by norm_num⟩, p := 876443, hp := Block69376.hp876443, r := 222694, t := 500982, hrt := by decide, hc1 := Block69376.hc1876443, hpExp := Block69376.hpExp876443, ht := by decide },
  { original := ⟨69405, by norm_num⟩, p := 876479, hp := Block69376.hp876479, r := 469191, t := 804329, hrt := by decide, hc1 := Block69376.hc1876479, hpExp := Block69376.hpExp876479, ht := by decide },
  { original := ⟨69406, by norm_num⟩, p := 876497, hp := Block69376.hp876497, r := 622948, t := 320872, hrt := by decide, hc1 := Block69376.hc1876497, hpExp := Block69376.hpExp876497, ht := by decide },
  { original := ⟨69407, by norm_num⟩, p := 876523, hp := Block69376.hp876523, r := 288138, t := 49822, hrt := by decide, hc1 := Block69376.hc1876523, hpExp := Block69376.hpExp876523, ht := by decide },
  { original := ⟨69408, by norm_num⟩, p := 876529, hp := Block69376.hp876529, r := 777009, t := 773855, hrt := by decide, hc1 := Block69376.hc1876529, hpExp := Block69376.hpExp876529, ht := by decide },
  { original := ⟨69409, by norm_num⟩, p := 876569, hp := Block69376.hp876569, r := 88124, t := 680446, hrt := by decide, hc1 := Block69376.hc1876569, hpExp := Block69376.hpExp876569, ht := by decide },
  { original := ⟨69410, by norm_num⟩, p := 876581, hp := Block69376.hp876581, r := 446882, t := 206380, hrt := by decide, hc1 := Block69376.hc1876581, hpExp := Block69376.hpExp876581, ht := by decide },
  { original := ⟨69411, by norm_num⟩, p := 876593, hp := Block69376.hp876593, r := 44467, t := 658943, hrt := by decide, hc1 := Block69376.hc1876593, hpExp := Block69376.hpExp876593, ht := by decide },
  { original := ⟨69412, by norm_num⟩, p := 876593, hp := Block69376.hp876593, r := 193740, t := 611613, hrt := by decide, hc1 := Block69376.hc1876593, hpExp := Block69376.hpExp876593, ht := by decide },
  { original := ⟨69413, by norm_num⟩, p := 876593, hp := Block69376.hp876593, r := 842734, t := 482630, hrt := by decide, hc1 := Block69376.hc1876593, hpExp := Block69376.hpExp876593, ht := by decide },
  { original := ⟨69414, by norm_num⟩, p := 876607, hp := Block69376.hp876607, r := 823244, t := 749221, hrt := by decide, hc1 := Block69376.hc1876607, hpExp := Block69376.hpExp876607, ht := by decide },
  { original := ⟨69415, by norm_num⟩, p := 876611, hp := Block69376.hp876611, r := 673807, t := 349991, hrt := by decide, hc1 := Block69376.hc1876611, hpExp := Block69376.hpExp876611, ht := by decide },
  { original := ⟨69416, by norm_num⟩, p := 876643, hp := Block69376.hp876643, r := 20935, t := 152020, hrt := by decide, hc1 := Block69376.hc1876643, hpExp := Block69376.hpExp876643, ht := by decide },
  { original := ⟨69417, by norm_num⟩, p := 876647, hp := Block69376.hp876647, r := 142058, t := 43932, hrt := by decide, hc1 := Block69376.hc1876647, hpExp := Block69376.hpExp876647, ht := by decide },
  { original := ⟨69418, by norm_num⟩, p := 876661, hp := Block69376.hp876661, r := 324969, t := 552026, hrt := by decide, hc1 := Block69376.hc1876661, hpExp := Block69376.hpExp876661, ht := by decide },
  { original := ⟨69419, by norm_num⟩, p := 876719, hp := Block69376.hp876719, r := 868200, t := 543047, hrt := by decide, hc1 := Block69376.hc1876719, hpExp := Block69376.hpExp876719, ht := by decide },
  { original := ⟨69420, by norm_num⟩, p := 876721, hp := Block69376.hp876721, r := 800865, t := 717589, hrt := by decide, hc1 := Block69376.hc1876721, hpExp := Block69376.hpExp876721, ht := by decide },
  { original := ⟨69421, by norm_num⟩, p := 876731, hp := Block69376.hp876731, r := 392670, t := 341167, hrt := by decide, hc1 := Block69376.hc1876731, hpExp := Block69376.hpExp876731, ht := by decide },
  { original := ⟨69422, by norm_num⟩, p := 876731, hp := Block69376.hp876731, r := 441186, t := 546349, hrt := by decide, hc1 := Block69376.hc1876731, hpExp := Block69376.hpExp876731, ht := by decide },
  { original := ⟨69423, by norm_num⟩, p := 876731, hp := Block69376.hp876731, r := 451790, t := 865946, hrt := by decide, hc1 := Block69376.hc1876731, hpExp := Block69376.hpExp876731, ht := by decide },
  { original := ⟨69424, by norm_num⟩, p := 876749, hp := Block69376.hp876749, r := 352926, t := 602556, hrt := by decide, hc1 := Block69376.hc1876749, hpExp := Block69376.hpExp876749, ht := by decide },
  { original := ⟨69425, by norm_num⟩, p := 876751, hp := Block69376.hp876751, r := 679175, t := 108210, hrt := by decide, hc1 := Block69376.hc1876751, hpExp := Block69376.hpExp876751, ht := by decide },
  { original := ⟨69426, by norm_num⟩, p := 876761, hp := Block69376.hp876761, r := 127311, t := 500792, hrt := by decide, hc1 := Block69376.hc1876761, hpExp := Block69376.hpExp876761, ht := by decide },
  { original := ⟨69427, by norm_num⟩, p := 876769, hp := Block69376.hp876769, r := 198402, t := 362104, hrt := by decide, hc1 := Block69376.hc1876769, hpExp := Block69376.hpExp876769, ht := by decide },
  { original := ⟨69428, by norm_num⟩, p := 876787, hp := Block69376.hp876787, r := 63367, t := 116501, hrt := by decide, hc1 := Block69376.hc1876787, hpExp := Block69376.hpExp876787, ht := by decide },
  { original := ⟨69429, by norm_num⟩, p := 876787, hp := Block69376.hp876787, r := 413643, t := 209328, hrt := by decide, hc1 := Block69376.hc1876787, hpExp := Block69376.hpExp876787, ht := by decide },
  { original := ⟨69430, by norm_num⟩, p := 876787, hp := Block69376.hp876787, r := 547985, t := 550958, hrt := by decide, hc1 := Block69376.hc1876787, hpExp := Block69376.hpExp876787, ht := by decide },
  { original := ⟨69431, by norm_num⟩, p := 876791, hp := Block69376.hp876791, r := 568840, t := 671637, hrt := by decide, hc1 := Block69376.hc1876791, hpExp := Block69376.hpExp876791, ht := by decide },
  { original := ⟨69432, by norm_num⟩, p := 876797, hp := Block69376.hp876797, r := 71323, t := 808982, hrt := by decide, hc1 := Block69376.hc1876797, hpExp := Block69376.hpExp876797, ht := by decide },
  { original := ⟨69433, by norm_num⟩, p := 876823, hp := Block69376.hp876823, r := 278047, t := 515344, hrt := by decide, hc1 := Block69376.hc1876823, hpExp := Block69376.hpExp876823, ht := by decide },
  { original := ⟨69434, by norm_num⟩, p := 876871, hp := Block69376.hp876871, r := 189268, t := 842936, hrt := by decide, hc1 := Block69376.hc1876871, hpExp := Block69376.hpExp876871, ht := by decide },
  { original := ⟨69435, by norm_num⟩, p := 876913, hp := Block69376.hp876913, r := 472006, t := 343411, hrt := by decide, hc1 := Block69376.hc1876913, hpExp := Block69376.hpExp876913, ht := by decide },
  { original := ⟨69436, by norm_num⟩, p := 876913, hp := Block69376.hp876913, r := 540552, t := 320791, hrt := by decide, hc1 := Block69376.hc1876913, hpExp := Block69376.hpExp876913, ht := by decide },
  { original := ⟨69437, by norm_num⟩, p := 876913, hp := Block69376.hp876913, r := 701371, t := 212711, hrt := by decide, hc1 := Block69376.hc1876913, hpExp := Block69376.hpExp876913, ht := by decide },
  { original := ⟨69438, by norm_num⟩, p := 876929, hp := Block69376.hp876929, r := 142721, t := 752675, hrt := by decide, hc1 := Block69376.hc1876929, hpExp := Block69376.hpExp876929, ht := by decide },
  { original := ⟨69439, by norm_num⟩, p := 876947, hp := Block69376.hp876947, r := 355938, t := 338896, hrt := by decide, hc1 := Block69376.hc1876947, hpExp := Block69376.hpExp876947, ht := by decide },
  { original := ⟨69440, by norm_num⟩, p := 877003, hp := Block69376.hp877003, r := 769700, t := 229732, hrt := by decide, hc1 := Block69376.hc1877003, hpExp := Block69376.hpExp877003, ht := by decide },
  { original := ⟨69441, by norm_num⟩, p := 877043, hp := Block69376.hp877043, r := 637981, t := 871505, hrt := by decide, hc1 := Block69376.hc1877043, hpExp := Block69376.hpExp877043, ht := by decide },
  { original := ⟨69442, by norm_num⟩, p := 877057, hp := Block69376.hp877057, r := 354490, t := 400836, hrt := by decide, hc1 := Block69376.hc1877057, hpExp := Block69376.hpExp877057, ht := by decide },
  { original := ⟨69443, by norm_num⟩, p := 877091, hp := Block69376.hp877091, r := 20367, t := 764105, hrt := by decide, hc1 := Block69376.hc1877091, hpExp := Block69376.hpExp877091, ht := by decide },
  { original := ⟨69444, by norm_num⟩, p := 877109, hp := Block69376.hp877109, r := 700785, t := 562816, hrt := by decide, hc1 := Block69376.hc1877109, hpExp := Block69376.hpExp877109, ht := by decide },
  { original := ⟨69445, by norm_num⟩, p := 877109, hp := Block69376.hp877109, r := 780761, t := 480513, hrt := by decide, hc1 := Block69376.hc1877109, hpExp := Block69376.hpExp877109, ht := by decide },
  { original := ⟨69446, by norm_num⟩, p := 877109, hp := Block69376.hp877109, r := 807798, t := 710889, hrt := by decide, hc1 := Block69376.hc1877109, hpExp := Block69376.hpExp877109, ht := by decide },
  { original := ⟨69447, by norm_num⟩, p := 877111, hp := Block69376.hp877111, r := 102722, t := 631714, hrt := by decide, hc1 := Block69376.hc1877111, hpExp := Block69376.hpExp877111, ht := by decide },
  { original := ⟨69448, by norm_num⟩, p := 877111, hp := Block69376.hp877111, r := 292730, t := 247125, hrt := by decide, hc1 := Block69376.hc1877111, hpExp := Block69376.hpExp877111, ht := by decide },
  { original := ⟨69449, by norm_num⟩, p := 877111, hp := Block69376.hp877111, r := 322223, t := 875383, hrt := by decide, hc1 := Block69376.hc1877111, hpExp := Block69376.hpExp877111, ht := by decide },
  { original := ⟨69450, by norm_num⟩, p := 877117, hp := Block69376.hp877117, r := 764054, t := 841934, hrt := by decide, hc1 := Block69376.hc1877117, hpExp := Block69376.hpExp877117, ht := by decide },
  { original := ⟨69451, by norm_num⟩, p := 877133, hp := Block69376.hp877133, r := 671601, t := 322794, hrt := by decide, hc1 := Block69376.hc1877133, hpExp := Block69376.hpExp877133, ht := by decide },
  { original := ⟨69452, by norm_num⟩, p := 877169, hp := Block69376.hp877169, r := 59944, t := 449138, hrt := by decide, hc1 := Block69376.hc1877169, hpExp := Block69376.hpExp877169, ht := by decide },
  { original := ⟨69453, by norm_num⟩, p := 877169, hp := Block69376.hp877169, r := 163968, t := 383844, hrt := by decide, hc1 := Block69376.hc1877169, hpExp := Block69376.hpExp877169, ht := by decide },
  { original := ⟨69454, by norm_num⟩, p := 877169, hp := Block69376.hp877169, r := 533140, t := 44187, hrt := by decide, hc1 := Block69376.hc1877169, hpExp := Block69376.hpExp877169, ht := by decide },
  { original := ⟨69455, by norm_num⟩, p := 877181, hp := Block69376.hp877181, r := 362179, t := 842227, hrt := by decide, hc1 := Block69376.hc1877181, hpExp := Block69376.hpExp877181, ht := by decide },
  { original := ⟨69456, by norm_num⟩, p := 877181, hp := Block69376.hp877181, r := 747449, t := 68551, hrt := by decide, hc1 := Block69376.hc1877181, hpExp := Block69376.hpExp877181, ht := by decide },
  { original := ⟨69457, by norm_num⟩, p := 877181, hp := Block69376.hp877181, r := 875123, t := 843584, hrt := by decide, hc1 := Block69376.hc1877181, hpExp := Block69376.hpExp877181, ht := by decide },
  { original := ⟨69458, by norm_num⟩, p := 877187, hp := Block69376.hp877187, r := 561475, t := 873556, hrt := by decide, hc1 := Block69376.hc1877187, hpExp := Block69376.hpExp877187, ht := by decide },
  { original := ⟨69459, by norm_num⟩, p := 877199, hp := Block69376.hp877199, r := 758840, t := 612401, hrt := by decide, hc1 := Block69376.hc1877199, hpExp := Block69376.hpExp877199, ht := by decide },
  { original := ⟨69460, by norm_num⟩, p := 877237, hp := Block69376.hp877237, r := 47255, t := 38696, hrt := by decide, hc1 := Block69376.hc1877237, hpExp := Block69376.hpExp877237, ht := by decide },
  { original := ⟨69461, by norm_num⟩, p := 877267, hp := Block69376.hp877267, r := 839539, t := 404809, hrt := by decide, hc1 := Block69376.hc1877267, hpExp := Block69376.hpExp877267, ht := by decide },
  { original := ⟨69462, by norm_num⟩, p := 877297, hp := Block69376.hp877297, r := 16563, t := 501650, hrt := by decide, hc1 := Block69376.hc1877297, hpExp := Block69376.hpExp877297, ht := by decide },
  { original := ⟨69463, by norm_num⟩, p := 877297, hp := Block69376.hp877297, r := 385270, t := 181871, hrt := by decide, hc1 := Block69376.hc1877297, hpExp := Block69376.hpExp877297, ht := by decide },
  { original := ⟨69464, by norm_num⟩, p := 877297, hp := Block69376.hp877297, r := 693830, t := 193776, hrt := by decide, hc1 := Block69376.hc1877297, hpExp := Block69376.hpExp877297, ht := by decide },
  { original := ⟨69465, by norm_num⟩, p := 877301, hp := Block69376.hp877301, r := 93021, t := 284397, hrt := by decide, hc1 := Block69376.hc1877301, hpExp := Block69376.hpExp877301, ht := by decide },
  { original := ⟨69466, by norm_num⟩, p := 877313, hp := Block69376.hp877313, r := 42286, t := 25912, hrt := by decide, hc1 := Block69376.hc1877313, hpExp := Block69376.hpExp877313, ht := by decide },
  { original := ⟨69467, by norm_num⟩, p := 877343, hp := Block69376.hp877343, r := 412390, t := 735816, hrt := by decide, hc1 := Block69376.hc1877343, hpExp := Block69376.hpExp877343, ht := by decide },
  { original := ⟨69468, by norm_num⟩, p := 877361, hp := Block69376.hp877361, r := 42048, t := 590212, hrt := by decide, hc1 := Block69376.hc1877361, hpExp := Block69376.hpExp877361, ht := by decide },
  { original := ⟨69469, by norm_num⟩, p := 877361, hp := Block69376.hp877361, r := 455318, t := 845875, hrt := by decide, hc1 := Block69376.hc1877361, hpExp := Block69376.hpExp877361, ht := by decide },
  { original := ⟨69470, by norm_num⟩, p := 877361, hp := Block69376.hp877361, r := 695394, t := 318635, hrt := by decide, hc1 := Block69376.hc1877361, hpExp := Block69376.hpExp877361, ht := by decide },
  { original := ⟨69471, by norm_num⟩, p := 877367, hp := Block69376.hp877367, r := 396545, t := 91239, hrt := by decide, hc1 := Block69376.hc1877367, hpExp := Block69376.hpExp877367, ht := by decide },
  { original := ⟨69472, by norm_num⟩, p := 877379, hp := Block69376.hp877379, r := 343628, t := 572656, hrt := by decide, hc1 := Block69376.hc1877379, hpExp := Block69376.hpExp877379, ht := by decide },
  { original := ⟨69473, by norm_num⟩, p := 877397, hp := Block69376.hp877397, r := 617512, t := 797495, hrt := by decide, hc1 := Block69376.hc1877397, hpExp := Block69376.hpExp877397, ht := by decide },
  { original := ⟨69474, by norm_num⟩, p := 877397, hp := Block69376.hp877397, r := 662787, t := 181214, hrt := by decide, hc1 := Block69376.hc1877397, hpExp := Block69376.hpExp877397, ht := by decide },
  { original := ⟨69475, by norm_num⟩, p := 877397, hp := Block69376.hp877397, r := 840538, t := 776085, hrt := by decide, hc1 := Block69376.hc1877397, hpExp := Block69376.hpExp877397, ht := by decide },
  { original := ⟨69476, by norm_num⟩, p := 877399, hp := Block69376.hp877399, r := 514637, t := 594234, hrt := by decide, hc1 := Block69376.hc1877399, hpExp := Block69376.hpExp877399, ht := by decide },
  { original := ⟨69477, by norm_num⟩, p := 877411, hp := Block69376.hp877411, r := 178899, t := 206601, hrt := by decide, hc1 := Block69376.hc1877411, hpExp := Block69376.hpExp877411, ht := by decide },
  { original := ⟨69478, by norm_num⟩, p := 877531, hp := Block69376.hp877531, r := 185777, t := 592326, hrt := by decide, hc1 := Block69376.hc1877531, hpExp := Block69376.hpExp877531, ht := by decide },
  { original := ⟨69479, by norm_num⟩, p := 877531, hp := Block69376.hp877531, r := 387977, t := 341039, hrt := by decide, hc1 := Block69376.hc1877531, hpExp := Block69376.hpExp877531, ht := by decide },
  { original := ⟨69480, by norm_num⟩, p := 877531, hp := Block69376.hp877531, r := 593885, t := 821697, hrt := by decide, hc1 := Block69376.hc1877531, hpExp := Block69376.hpExp877531, ht := by decide },
  { original := ⟨69481, by norm_num⟩, p := 877543, hp := Block69376.hp877543, r := 76111, t := 817851, hrt := by decide, hc1 := Block69376.hc1877543, hpExp := Block69376.hpExp877543, ht := by decide },
  { original := ⟨69482, by norm_num⟩, p := 877573, hp := Block69376.hp877573, r := 734886, t := 782673, hrt := by decide, hc1 := Block69376.hc1877573, hpExp := Block69376.hpExp877573, ht := by decide },
  { original := ⟨69483, by norm_num⟩, p := 877577, hp := Block69376.hp877577, r := 107376, t := 599291, hrt := by decide, hc1 := Block69376.hc1877577, hpExp := Block69376.hpExp877577, ht := by decide },
  { original := ⟨69484, by norm_num⟩, p := 877601, hp := Block69376.hp877601, r := 413957, t := 401539, hrt := by decide, hc1 := Block69376.hc1877601, hpExp := Block69376.hpExp877601, ht := by decide },
  { original := ⟨69485, by norm_num⟩, p := 877609, hp := Block69376.hp877609, r := 227659, t := 572932, hrt := by decide, hc1 := Block69376.hc1877609, hpExp := Block69376.hpExp877609, ht := by decide },
  { original := ⟨69486, by norm_num⟩, p := 877609, hp := Block69376.hp877609, r := 637012, t := 278493, hrt := by decide, hc1 := Block69376.hc1877609, hpExp := Block69376.hpExp877609, ht := by decide },
  { original := ⟨69487, by norm_num⟩, p := 877609, hp := Block69376.hp877609, r := 769075, t := 26184, hrt := by decide, hc1 := Block69376.hc1877609, hpExp := Block69376.hpExp877609, ht := by decide },
  { original := ⟨69488, by norm_num⟩, p := 877661, hp := Block69376.hp877661, r := 656462, t := 139433, hrt := by decide, hc1 := Block69376.hc1877661, hpExp := Block69376.hpExp877661, ht := by decide },
  { original := ⟨69489, by norm_num⟩, p := 877739, hp := Block69376.hp877739, r := 351799, t := 638218, hrt := by decide, hc1 := Block69376.hc1877739, hpExp := Block69376.hpExp877739, ht := by decide },
  { original := ⟨69490, by norm_num⟩, p := 877783, hp := Block69376.hp877783, r := 421736, t := 152268, hrt := by decide, hc1 := Block69376.hc1877783, hpExp := Block69376.hpExp877783, ht := by decide },
  { original := ⟨69491, by norm_num⟩, p := 877817, hp := Block69376.hp877817, r := 270760, t := 366217, hrt := by decide, hc1 := Block69376.hc1877817, hpExp := Block69376.hpExp877817, ht := by decide },
  { original := ⟨69492, by norm_num⟩, p := 877817, hp := Block69376.hp877817, r := 785311, t := 786694, hrt := by decide, hc1 := Block69376.hc1877817, hpExp := Block69376.hpExp877817, ht := by decide },
  { original := ⟨69493, by norm_num⟩, p := 877817, hp := Block69376.hp877817, r := 872347, t := 602723, hrt := by decide, hc1 := Block69376.hc1877817, hpExp := Block69376.hpExp877817, ht := by decide },
  { original := ⟨69494, by norm_num⟩, p := 877837, hp := Block69376.hp877837, r := 776372, t := 213372, hrt := by decide, hc1 := Block69376.hc1877837, hpExp := Block69376.hpExp877837, ht := by decide },
  { original := ⟨69495, by norm_num⟩, p := 877867, hp := Block69376.hp877867, r := 800024, t := 118263, hrt := by decide, hc1 := Block69376.hc1877867, hpExp := Block69376.hpExp877867, ht := by decide },
  { original := ⟨69496, by norm_num⟩, p := 877871, hp := Block69376.hp877871, r := 465680, t := 525101, hrt := by decide, hc1 := Block69376.hc1877871, hpExp := Block69376.hpExp877871, ht := by decide },
  { original := ⟨69497, by norm_num⟩, p := 877873, hp := Block69376.hp877873, r := 545401, t := 830220, hrt := by decide, hc1 := Block69376.hc1877873, hpExp := Block69376.hpExp877873, ht := by decide },
  { original := ⟨69498, by norm_num⟩, p := 877883, hp := Block69376.hp877883, r := 160714, t := 144598, hrt := by decide, hc1 := Block69376.hc1877883, hpExp := Block69376.hpExp877883, ht := by decide },
  { original := ⟨69499, by norm_num⟩, p := 877883, hp := Block69376.hp877883, r := 794784, t := 190461, hrt := by decide, hc1 := Block69376.hc1877883, hpExp := Block69376.hpExp877883, ht := by decide },
  { original := ⟨69500, by norm_num⟩, p := 877883, hp := Block69376.hp877883, r := 876227, t := 542824, hrt := by decide, hc1 := Block69376.hc1877883, hpExp := Block69376.hpExp877883, ht := by decide },
  { original := ⟨69501, by norm_num⟩, p := 877907, hp := Block69376.hp877907, r := 592679, t := 317532, hrt := by decide, hc1 := Block69376.hc1877907, hpExp := Block69376.hpExp877907, ht := by decide },
  { original := ⟨69502, by norm_num⟩, p := 877909, hp := Block69376.hp877909, r := 376, t := 333481, hrt := by decide, hc1 := Block69376.hc1877909, hpExp := Block69376.hpExp877909, ht := by decide },
  { original := ⟨69503, by norm_num⟩, p := 877909, hp := Block69376.hp877909, r := 276562, t := 357659, hrt := by decide, hc1 := Block69376.hc1877909, hpExp := Block69376.hpExp877909, ht := by decide },
  { original := ⟨69504, by norm_num⟩, p := 877909, hp := Block69376.hp877909, r := 641437, t := 186769, hrt := by decide, hc1 := Block69376.hc1877909, hpExp := Block69376.hpExp877909, ht := by decide },
  { original := ⟨69505, by norm_num⟩, p := 877937, hp := Block69376.hp877937, r := 135271, t := 1530, hrt := by decide, hc1 := Block69376.hc1877937, hpExp := Block69376.hpExp877937, ht := by decide },
  { original := ⟨69506, by norm_num⟩, p := 877939, hp := Block69376.hp877939, r := 375322, t := 448889, hrt := by decide, hc1 := Block69376.hc1877939, hpExp := Block69376.hpExp877939, ht := by decide },
  { original := ⟨69507, by norm_num⟩, p := 877949, hp := Block69376.hp877949, r := 368249, t := 494244, hrt := by decide, hc1 := Block69376.hc1877949, hpExp := Block69376.hpExp877949, ht := by decide },
  { original := ⟨69508, by norm_num⟩, p := 877997, hp := Block69376.hp877997, r := 398575, t := 28623, hrt := by decide, hc1 := Block69376.hc1877997, hpExp := Block69376.hpExp877997, ht := by decide },
  { original := ⟨69509, by norm_num⟩, p := 878021, hp := Block69376.hp878021, r := 802308, t := 26918, hrt := by decide, hc1 := Block69376.hc1878021, hpExp := Block69376.hpExp878021, ht := by decide },
  { original := ⟨69510, by norm_num⟩, p := 878039, hp := Block69376.hp878039, r := 779409, t := 610961, hrt := by decide, hc1 := Block69376.hc1878039, hpExp := Block69376.hpExp878039, ht := by decide },
  { original := ⟨69511, by norm_num⟩, p := 878077, hp := Block69376.hp878077, r := 25548, t := 107504, hrt := by decide, hc1 := Block69376.hc1878077, hpExp := Block69376.hpExp878077, ht := by decide },
  { original := ⟨69512, by norm_num⟩, p := 878083, hp := Block69376.hp878083, r := 165175, t := 414389, hrt := by decide, hc1 := Block69376.hc1878083, hpExp := Block69376.hpExp878083, ht := by decide },
  { original := ⟨69513, by norm_num⟩, p := 878099, hp := Block69376.hp878099, r := 123780, t := 322468, hrt := by decide, hc1 := Block69376.hc1878099, hpExp := Block69376.hpExp878099, ht := by decide },
  { original := ⟨69514, by norm_num⟩, p := 878099, hp := Block69376.hp878099, r := 309870, t := 376709, hrt := by decide, hc1 := Block69376.hc1878099, hpExp := Block69376.hpExp878099, ht := by decide },
  { original := ⟨69515, by norm_num⟩, p := 878099, hp := Block69376.hp878099, r := 547769, t := 178922, hrt := by decide, hc1 := Block69376.hc1878099, hpExp := Block69376.hpExp878099, ht := by decide },
  { original := ⟨69516, by norm_num⟩, p := 878113, hp := Block69376.hp878113, r := 7774, t := 585345, hrt := by decide, hc1 := Block69376.hc1878113, hpExp := Block69376.hpExp878113, ht := by decide },
  { original := ⟨69517, by norm_num⟩, p := 878131, hp := Block69376.hp878131, r := 873978, t := 701089, hrt := by decide, hc1 := Block69376.hc1878131, hpExp := Block69376.hpExp878131, ht := by decide },
  { original := ⟨69518, by norm_num⟩, p := 878147, hp := Block69376.hp878147, r := 293255, t := 456873, hrt := by decide, hc1 := Block69376.hc1878147, hpExp := Block69376.hpExp878147, ht := by decide },
  { original := ⟨69519, by norm_num⟩, p := 878159, hp := Block69376.hp878159, r := 45838, t := 641244, hrt := by decide, hc1 := Block69376.hc1878159, hpExp := Block69376.hpExp878159, ht := by decide },
  { original := ⟨69520, by norm_num⟩, p := 878167, hp := Block69376.hp878167, r := 39675, t := 364877, hrt := by decide, hc1 := Block69376.hc1878167, hpExp := Block69376.hpExp878167, ht := by decide },
  { original := ⟨69521, by norm_num⟩, p := 878183, hp := Block69376.hp878183, r := 683615, t := 791914, hrt := by decide, hc1 := Block69376.hc1878183, hpExp := Block69376.hpExp878183, ht := by decide },
  { original := ⟨69522, by norm_num⟩, p := 878191, hp := Block69376.hp878191, r := 727571, t := 546072, hrt := by decide, hc1 := Block69376.hc1878191, hpExp := Block69376.hpExp878191, ht := by decide },
  { original := ⟨69523, by norm_num⟩, p := 878239, hp := Block69376.hp878239, r := 701187, t := 16474, hrt := by decide, hc1 := Block69376.hc1878239, hpExp := Block69376.hpExp878239, ht := by decide },
  { original := ⟨69524, by norm_num⟩, p := 878287, hp := Block69376.hp878287, r := 518173, t := 589696, hrt := by decide, hc1 := Block69376.hc1878287, hpExp := Block69376.hpExp878287, ht := by decide },
  { original := ⟨69525, by norm_num⟩, p := 878291, hp := Block69376.hp878291, r := 113073, t := 792406, hrt := by decide, hc1 := Block69376.hc1878291, hpExp := Block69376.hpExp878291, ht := by decide },
  { original := ⟨69526, by norm_num⟩, p := 878299, hp := Block69376.hp878299, r := 526718, t := 548926, hrt := by decide, hc1 := Block69376.hc1878299, hpExp := Block69376.hpExp878299, ht := by decide },
  { original := ⟨69527, by norm_num⟩, p := 878359, hp := Block69376.hp878359, r := 663335, t := 751759, hrt := by decide, hc1 := Block69376.hc1878359, hpExp := Block69376.hpExp878359, ht := by decide },
  { original := ⟨69528, by norm_num⟩, p := 878387, hp := Block69376.hp878387, r := 813330, t := 302350, hrt := by decide, hc1 := Block69376.hc1878387, hpExp := Block69376.hpExp878387, ht := by decide },
  { original := ⟨69529, by norm_num⟩, p := 878411, hp := Block69376.hp878411, r := 85068, t := 869088, hrt := by decide, hc1 := Block69376.hc1878411, hpExp := Block69376.hpExp878411, ht := by decide },
  { original := ⟨69530, by norm_num⟩, p := 878413, hp := Block69376.hp878413, r := 781444, t := 77430, hrt := by decide, hc1 := Block69376.hc1878413, hpExp := Block69376.hpExp878413, ht := by decide },
  { original := ⟨69531, by norm_num⟩, p := 878419, hp := Block69376.hp878419, r := 635203, t := 84445, hrt := by decide, hc1 := Block69376.hc1878419, hpExp := Block69376.hpExp878419, ht := by decide },
  { original := ⟨69532, by norm_num⟩, p := 878467, hp := Block69376.hp878467, r := 117801, t := 228037, hrt := by decide, hc1 := Block69376.hc1878467, hpExp := Block69376.hpExp878467, ht := by decide },
  { original := ⟨69533, by norm_num⟩, p := 878489, hp := Block69376.hp878489, r := 783902, t := 733298, hrt := by decide, hc1 := Block69376.hc1878489, hpExp := Block69376.hpExp878489, ht := by decide },
  { original := ⟨69534, by norm_num⟩, p := 878539, hp := Block69376.hp878539, r := 457388, t := 231510, hrt := by decide, hc1 := Block69376.hc1878539, hpExp := Block69376.hpExp878539, ht := by decide },
  { original := ⟨69535, by norm_num⟩, p := 878551, hp := Block69376.hp878551, r := 407012, t := 223657, hrt := by decide, hc1 := Block69376.hc1878551, hpExp := Block69376.hpExp878551, ht := by decide },
  { original := ⟨69536, by norm_num⟩, p := 878567, hp := Block69376.hp878567, r := 375978, t := 669250, hrt := by decide, hc1 := Block69376.hc1878567, hpExp := Block69376.hpExp878567, ht := by decide },
  { original := ⟨69537, by norm_num⟩, p := 878573, hp := Block69376.hp878573, r := 8903, t := 736501, hrt := by decide, hc1 := Block69376.hc1878573, hpExp := Block69376.hpExp878573, ht := by decide },
  { original := ⟨69538, by norm_num⟩, p := 878573, hp := Block69376.hp878573, r := 18964, t := 83448, hrt := by decide, hc1 := Block69376.hc1878573, hpExp := Block69376.hpExp878573, ht := by decide },
  { original := ⟨69539, by norm_num⟩, p := 878573, hp := Block69376.hp878573, r := 402166, t := 58624, hrt := by decide, hc1 := Block69376.hc1878573, hpExp := Block69376.hpExp878573, ht := by decide },
  { original := ⟨69540, by norm_num⟩, p := 878641, hp := Block69376.hp878641, r := 415348, t := 765095, hrt := by decide, hc1 := Block69376.hc1878641, hpExp := Block69376.hpExp878641, ht := by decide },
  { original := ⟨69541, by norm_num⟩, p := 878651, hp := Block69376.hp878651, r := 366762, t := 579953, hrt := by decide, hc1 := Block69376.hc1878651, hpExp := Block69376.hpExp878651, ht := by decide },
  { original := ⟨69542, by norm_num⟩, p := 878659, hp := Block69376.hp878659, r := 29655, t := 843077, hrt := by decide, hc1 := Block69376.hc1878659, hpExp := Block69376.hpExp878659, ht := by decide },
  { original := ⟨69543, by norm_num⟩, p := 878659, hp := Block69376.hp878659, r := 187252, t := 446159, hrt := by decide, hc1 := Block69376.hc1878659, hpExp := Block69376.hpExp878659, ht := by decide },
  { original := ⟨69544, by norm_num⟩, p := 878659, hp := Block69376.hp878659, r := 751381, t := 468082, hrt := by decide, hc1 := Block69376.hc1878659, hpExp := Block69376.hpExp878659, ht := by decide },
  { original := ⟨69545, by norm_num⟩, p := 878663, hp := Block69376.hp878663, r := 11359, t := 589175, hrt := by decide, hc1 := Block69376.hc1878663, hpExp := Block69376.hpExp878663, ht := by decide },
  { original := ⟨69546, by norm_num⟩, p := 878663, hp := Block69376.hp878663, r := 423300, t := 795547, hrt := by decide, hc1 := Block69376.hc1878663, hpExp := Block69376.hpExp878663, ht := by decide },
  { original := ⟨69547, by norm_num⟩, p := 878663, hp := Block69376.hp878663, r := 658263, t := 372604, hrt := by decide, hc1 := Block69376.hc1878663, hpExp := Block69376.hpExp878663, ht := by decide },
  { original := ⟨69548, by norm_num⟩, p := 878677, hp := Block69376.hp878677, r := 793987, t := 517981, hrt := by decide, hc1 := Block69376.hc1878677, hpExp := Block69376.hpExp878677, ht := by decide },
  { original := ⟨69549, by norm_num⟩, p := 878681, hp := Block69376.hp878681, r := 444818, t := 480472, hrt := by decide, hc1 := Block69376.hc1878681, hpExp := Block69376.hpExp878681, ht := by decide },
  { original := ⟨69550, by norm_num⟩, p := 878719, hp := Block69376.hp878719, r := 293820, t := 656107, hrt := by decide, hc1 := Block69376.hc1878719, hpExp := Block69376.hpExp878719, ht := by decide },
  { original := ⟨69551, by norm_num⟩, p := 878737, hp := Block69376.hp878737, r := 57687, t := 157441, hrt := by decide, hc1 := Block69376.hc1878737, hpExp := Block69376.hpExp878737, ht := by decide },
  { original := ⟨69552, by norm_num⟩, p := 878737, hp := Block69376.hp878737, r := 457427, t := 673910, hrt := by decide, hc1 := Block69376.hc1878737, hpExp := Block69376.hpExp878737, ht := by decide },
  { original := ⟨69553, by norm_num⟩, p := 878737, hp := Block69376.hp878737, r := 550542, t := 47386, hrt := by decide, hc1 := Block69376.hc1878737, hpExp := Block69376.hpExp878737, ht := by decide },
  { original := ⟨69554, by norm_num⟩, p := 878743, hp := Block69376.hp878743, r := 55121, t := 380589, hrt := by decide, hc1 := Block69376.hc1878743, hpExp := Block69376.hpExp878743, ht := by decide },
  { original := ⟨69555, by norm_num⟩, p := 878749, hp := Block69376.hp878749, r := 344045, t := 754583, hrt := by decide, hc1 := Block69376.hc1878749, hpExp := Block69376.hpExp878749, ht := by decide },
  { original := ⟨69556, by norm_num⟩, p := 878777, hp := Block69376.hp878777, r := 597199, t := 442505, hrt := by decide, hc1 := Block69376.hc1878777, hpExp := Block69376.hpExp878777, ht := by decide },
  { original := ⟨69557, by norm_num⟩, p := 878783, hp := Block69376.hp878783, r := 14773, t := 362031, hrt := by decide, hc1 := Block69376.hc1878783, hpExp := Block69376.hpExp878783, ht := by decide },
  { original := ⟨69558, by norm_num⟩, p := 878821, hp := Block69376.hp878821, r := 29853, t := 169003, hrt := by decide, hc1 := Block69376.hc1878821, hpExp := Block69376.hpExp878821, ht := by decide },
  { original := ⟨69559, by norm_num⟩, p := 878821, hp := Block69376.hp878821, r := 542314, t := 675791, hrt := by decide, hc1 := Block69376.hc1878821, hpExp := Block69376.hpExp878821, ht := by decide },
  { original := ⟨69560, by norm_num⟩, p := 878821, hp := Block69376.hp878821, r := 824654, t := 34027, hrt := by decide, hc1 := Block69376.hc1878821, hpExp := Block69376.hpExp878821, ht := by decide },
  { original := ⟨69561, by norm_num⟩, p := 878831, hp := Block69376.hp878831, r := 375538, t := 878049, hrt := by decide, hc1 := Block69376.hc1878831, hpExp := Block69376.hpExp878831, ht := by decide },
  { original := ⟨69562, by norm_num⟩, p := 878837, hp := Block69376.hp878837, r := 145175, t := 90980, hrt := by decide, hc1 := Block69376.hc1878837, hpExp := Block69376.hpExp878837, ht := by decide },
  { original := ⟨69563, by norm_num⟩, p := 878837, hp := Block69376.hp878837, r := 441852, t := 543169, hrt := by decide, hc1 := Block69376.hc1878837, hpExp := Block69376.hpExp878837, ht := by decide },
  { original := ⟨69564, by norm_num⟩, p := 878837, hp := Block69376.hp878837, r := 502725, t := 244688, hrt := by decide, hc1 := Block69376.hc1878837, hpExp := Block69376.hpExp878837, ht := by decide },
  { original := ⟨69565, by norm_num⟩, p := 878851, hp := Block69376.hp878851, r := 41088, t := 364771, hrt := by decide, hc1 := Block69376.hc1878851, hpExp := Block69376.hpExp878851, ht := by decide },
  { original := ⟨69566, by norm_num⟩, p := 878863, hp := Block69376.hp878863, r := 56248, t := 77191, hrt := by decide, hc1 := Block69376.hc1878863, hpExp := Block69376.hpExp878863, ht := by decide },
  { original := ⟨69567, by norm_num⟩, p := 878869, hp := Block69376.hp878869, r := 58916, t := 214381, hrt := by decide, hc1 := Block69376.hc1878869, hpExp := Block69376.hpExp878869, ht := by decide },
  { original := ⟨69568, by norm_num⟩, p := 878869, hp := Block69376.hp878869, r := 453251, t := 804580, hrt := by decide, hc1 := Block69376.hc1878869, hpExp := Block69376.hpExp878869, ht := by decide },
  { original := ⟨69569, by norm_num⟩, p := 878869, hp := Block69376.hp878869, r := 585749, t := 738777, hrt := by decide, hc1 := Block69376.hc1878869, hpExp := Block69376.hpExp878869, ht := by decide },
  { original := ⟨69570, by norm_num⟩, p := 878873, hp := Block69376.hp878873, r := 257978, t := 86071, hrt := by decide, hc1 := Block69376.hc1878873, hpExp := Block69376.hpExp878873, ht := by decide },
  { original := ⟨69571, by norm_num⟩, p := 878873, hp := Block69376.hp878873, r := 529353, t := 65614, hrt := by decide, hc1 := Block69376.hc1878873, hpExp := Block69376.hpExp878873, ht := by decide },
  { original := ⟨69572, by norm_num⟩, p := 878873, hp := Block69376.hp878873, r := 693113, t := 727188, hrt := by decide, hc1 := Block69376.hc1878873, hpExp := Block69376.hpExp878873, ht := by decide },
  { original := ⟨69573, by norm_num⟩, p := 878893, hp := Block69376.hp878893, r := 186436, t := 233747, hrt := by decide, hc1 := Block69376.hc1878893, hpExp := Block69376.hpExp878893, ht := by decide },
  { original := ⟨69574, by norm_num⟩, p := 878929, hp := Block69376.hp878929, r := 291983, t := 170247, hrt := by decide, hc1 := Block69376.hc1878929, hpExp := Block69376.hpExp878929, ht := by decide },
  { original := ⟨69575, by norm_num⟩, p := 878929, hp := Block69376.hp878929, r := 668067, t := 104463, hrt := by decide, hc1 := Block69376.hc1878929, hpExp := Block69376.hpExp878929, ht := by decide },
  { original := ⟨69576, by norm_num⟩, p := 878929, hp := Block69376.hp878929, r := 806805, t := 604219, hrt := by decide, hc1 := Block69376.hc1878929, hpExp := Block69376.hpExp878929, ht := by decide },
  { original := ⟨69577, by norm_num⟩, p := 878939, hp := Block69376.hp878939, r := 555190, t := 754809, hrt := by decide, hc1 := Block69376.hc1878939, hpExp := Block69376.hpExp878939, ht := by decide },
  { original := ⟨69578, by norm_num⟩, p := 878957, hp := Block69376.hp878957, r := 365999, t := 724907, hrt := by decide, hc1 := Block69376.hc1878957, hpExp := Block69376.hpExp878957, ht := by decide },
  { original := ⟨69579, by norm_num⟩, p := 878987, hp := Block69376.hp878987, r := 421708, t := 313096, hrt := by decide, hc1 := Block69376.hc1878987, hpExp := Block69376.hpExp878987, ht := by decide },
  { original := ⟨69580, by norm_num⟩, p := 878987, hp := Block69376.hp878987, r := 429500, t := 647590, hrt := by decide, hc1 := Block69376.hc1878987, hpExp := Block69376.hpExp878987, ht := by decide },
  { original := ⟨69581, by norm_num⟩, p := 878987, hp := Block69376.hp878987, r := 569523, t := 797288, hrt := by decide, hc1 := Block69376.hc1878987, hpExp := Block69376.hpExp878987, ht := by decide },
  { original := ⟨69582, by norm_num⟩, p := 879007, hp := Block69376.hp879007, r := 13174, t := 225998, hrt := by decide, hc1 := Block69376.hc1879007, hpExp := Block69376.hpExp879007, ht := by decide },
  { original := ⟨69583, by norm_num⟩, p := 879031, hp := Block69376.hp879031, r := 51233, t := 269812, hrt := by decide, hc1 := Block69376.hc1879031, hpExp := Block69376.hpExp879031, ht := by decide },
  { original := ⟨69584, by norm_num⟩, p := 879031, hp := Block69376.hp879031, r := 76234, t := 870408, hrt := by decide, hc1 := Block69376.hc1879031, hpExp := Block69376.hpExp879031, ht := by decide },
  { original := ⟨69585, by norm_num⟩, p := 879031, hp := Block69376.hp879031, r := 104497, t := 617842, hrt := by decide, hc1 := Block69376.hc1879031, hpExp := Block69376.hpExp879031, ht := by decide },
  { original := ⟨69586, by norm_num⟩, p := 879061, hp := Block69376.hp879061, r := 150093, t := 487132, hrt := by decide, hc1 := Block69376.hc1879061, hpExp := Block69376.hpExp879061, ht := by decide },
  { original := ⟨69587, by norm_num⟩, p := 879089, hp := Block69376.hp879089, r := 362772, t := 161549, hrt := by decide, hc1 := Block69376.hc1879089, hpExp := Block69376.hpExp879089, ht := by decide },
  { original := ⟨69588, by norm_num⟩, p := 879097, hp := Block69376.hp879097, r := 145271, t := 110363, hrt := by decide, hc1 := Block69376.hc1879097, hpExp := Block69376.hpExp879097, ht := by decide },
  { original := ⟨69589, by norm_num⟩, p := 879103, hp := Block69376.hp879103, r := 490881, t := 15170, hrt := by decide, hc1 := Block69376.hc1879103, hpExp := Block69376.hpExp879103, ht := by decide },
  { original := ⟨69590, by norm_num⟩, p := 879113, hp := Block69376.hp879113, r := 109050, t := 637957, hrt := by decide, hc1 := Block69376.hc1879113, hpExp := Block69376.hpExp879113, ht := by decide },
  { original := ⟨69591, by norm_num⟩, p := 879119, hp := Block69376.hp879119, r := 492617, t := 377618, hrt := by decide, hc1 := Block69376.hc1879119, hpExp := Block69376.hpExp879119, ht := by decide },
  { original := ⟨69592, by norm_num⟩, p := 879143, hp := Block69376.hp879143, r := 120564, t := 646291, hrt := by decide, hc1 := Block69376.hc1879143, hpExp := Block69376.hpExp879143, ht := by decide },
  { original := ⟨69593, by norm_num⟩, p := 879143, hp := Block69376.hp879143, r := 168142, t := 140526, hrt := by decide, hc1 := Block69376.hc1879143, hpExp := Block69376.hpExp879143, ht := by decide },
  { original := ⟨69594, by norm_num⟩, p := 879143, hp := Block69376.hp879143, r := 858231, t := 92326, hrt := by decide, hc1 := Block69376.hc1879143, hpExp := Block69376.hpExp879143, ht := by decide },
  { original := ⟨69595, by norm_num⟩, p := 879169, hp := Block69376.hp879169, r := 141110, t := 88384, hrt := by decide, hc1 := Block69376.hc1879169, hpExp := Block69376.hpExp879169, ht := by decide },
  { original := ⟨69596, by norm_num⟩, p := 879169, hp := Block69376.hp879169, r := 331590, t := 580651, hrt := by decide, hc1 := Block69376.hc1879169, hpExp := Block69376.hpExp879169, ht := by decide },
  { original := ⟨69597, by norm_num⟩, p := 879169, hp := Block69376.hp879169, r := 631251, t := 210134, hrt := by decide, hc1 := Block69376.hc1879169, hpExp := Block69376.hpExp879169, ht := by decide },
  { original := ⟨69598, by norm_num⟩, p := 879181, hp := Block69376.hp879181, r := 642120, t := 251015, hrt := by decide, hc1 := Block69376.hc1879181, hpExp := Block69376.hpExp879181, ht := by decide },
  { original := ⟨69599, by norm_num⟩, p := 879199, hp := Block69376.hp879199, r := 323856, t := 89882, hrt := by decide, hc1 := Block69376.hc1879199, hpExp := Block69376.hpExp879199, ht := by decide },
  { original := ⟨69600, by norm_num⟩, p := 879199, hp := Block69376.hp879199, r := 399808, t := 809150, hrt := by decide, hc1 := Block69376.hc1879199, hpExp := Block69376.hpExp879199, ht := by decide },
  { original := ⟨69601, by norm_num⟩, p := 879199, hp := Block69376.hp879199, r := 631857, t := 859366, hrt := by decide, hc1 := Block69376.hc1879199, hpExp := Block69376.hpExp879199, ht := by decide },
  { original := ⟨69602, by norm_num⟩, p := 879239, hp := Block69376.hp879239, r := 116454, t := 569254, hrt := by decide, hc1 := Block69376.hc1879239, hpExp := Block69376.hpExp879239, ht := by decide },
  { original := ⟨69603, by norm_num⟩, p := 879239, hp := Block69376.hp879239, r := 480781, t := 690733, hrt := by decide, hc1 := Block69376.hc1879239, hpExp := Block69376.hpExp879239, ht := by decide },
  { original := ⟨69604, by norm_num⟩, p := 879239, hp := Block69376.hp879239, r := 747366, t := 498491, hrt := by decide, hc1 := Block69376.hc1879239, hpExp := Block69376.hpExp879239, ht := by decide },
  { original := ⟨69605, by norm_num⟩, p := 879247, hp := Block69376.hp879247, r := 308972, t := 444515, hrt := by decide, hc1 := Block69376.hc1879247, hpExp := Block69376.hpExp879247, ht := by decide },
  { original := ⟨69606, by norm_num⟩, p := 879247, hp := Block69376.hp879247, r := 505788, t := 838302, hrt := by decide, hc1 := Block69376.hc1879247, hpExp := Block69376.hpExp879247, ht := by decide },
  { original := ⟨69607, by norm_num⟩, p := 879247, hp := Block69376.hp879247, r := 675190, t := 475677, hrt := by decide, hc1 := Block69376.hc1879247, hpExp := Block69376.hpExp879247, ht := by decide },
  { original := ⟨69608, by norm_num⟩, p := 879259, hp := Block69376.hp879259, r := 568224, t := 647466, hrt := by decide, hc1 := Block69376.hc1879259, hpExp := Block69376.hpExp879259, ht := by decide },
  { original := ⟨69609, by norm_num⟩, p := 879283, hp := Block69376.hp879283, r := 877078, t := 32113, hrt := by decide, hc1 := Block69376.hc1879283, hpExp := Block69376.hpExp879283, ht := by decide },
  { original := ⟨69610, by norm_num⟩, p := 879331, hp := Block69376.hp879331, r := 268084, t := 685777, hrt := by decide, hc1 := Block69376.hc1879331, hpExp := Block69376.hpExp879331, ht := by decide },
  { original := ⟨69611, by norm_num⟩, p := 879331, hp := Block69376.hp879331, r := 794729, t := 815940, hrt := by decide, hc1 := Block69376.hc1879331, hpExp := Block69376.hpExp879331, ht := by decide },
  { original := ⟨69612, by norm_num⟩, p := 879331, hp := Block69376.hp879331, r := 827333, t := 256945, hrt := by decide, hc1 := Block69376.hc1879331, hpExp := Block69376.hpExp879331, ht := by decide },
  { original := ⟨69613, by norm_num⟩, p := 879341, hp := Block69376.hp879341, r := 217136, t := 26638, hrt := by decide, hc1 := Block69376.hc1879341, hpExp := Block69376.hpExp879341, ht := by decide },
  { original := ⟨69614, by norm_num⟩, p := 879401, hp := Block69376.hp879401, r := 552444, t := 466009, hrt := by decide, hc1 := Block69376.hc1879401, hpExp := Block69376.hpExp879401, ht := by decide },
  { original := ⟨69615, by norm_num⟩, p := 879449, hp := Block69376.hp879449, r := 95370, t := 131329, hrt := by decide, hc1 := Block69376.hc1879449, hpExp := Block69376.hpExp879449, ht := by decide },
  { original := ⟨69616, by norm_num⟩, p := 879523, hp := Block69376.hp879523, r := 481263, t := 604646, hrt := by decide, hc1 := Block69376.hc1879523, hpExp := Block69376.hpExp879523, ht := by decide },
  { original := ⟨69617, by norm_num⟩, p := 879523, hp := Block69376.hp879523, r := 603531, t := 308678, hrt := by decide, hc1 := Block69376.hc1879523, hpExp := Block69376.hpExp879523, ht := by decide },
  { original := ⟨69618, by norm_num⟩, p := 879523, hp := Block69376.hp879523, r := 766659, t := 845722, hrt := by decide, hc1 := Block69376.hc1879523, hpExp := Block69376.hpExp879523, ht := by decide },
  { original := ⟨69619, by norm_num⟩, p := 879533, hp := Block69376.hp879533, r := 819433, t := 816528, hrt := by decide, hc1 := Block69376.hc1879533, hpExp := Block69376.hpExp879533, ht := by decide },
  { original := ⟨69620, by norm_num⟩, p := 879539, hp := Block69376.hp879539, r := 317615, t := 323347, hrt := by decide, hc1 := Block69376.hc1879539, hpExp := Block69376.hpExp879539, ht := by decide },
  { original := ⟨69621, by norm_num⟩, p := 879581, hp := Block69376.hp879581, r := 104220, t := 201983, hrt := by decide, hc1 := Block69376.hc1879581, hpExp := Block69376.hpExp879581, ht := by decide },
  { original := ⟨69622, by norm_num⟩, p := 879581, hp := Block69376.hp879581, r := 699383, t := 625619, hrt := by decide, hc1 := Block69376.hc1879581, hpExp := Block69376.hpExp879581, ht := by decide },
  { original := ⟨69623, by norm_num⟩, p := 879581, hp := Block69376.hp879581, r := 810916, t := 51979, hrt := by decide, hc1 := Block69376.hc1879581, hpExp := Block69376.hpExp879581, ht := by decide },
  { original := ⟨69624, by norm_num⟩, p := 879617, hp := Block69376.hp879617, r := 373749, t := 204080, hrt := by decide, hc1 := Block69376.hc1879617, hpExp := Block69376.hpExp879617, ht := by decide },
  { original := ⟨69625, by norm_num⟩, p := 879623, hp := Block69376.hp879623, r := 41904, t := 448748, hrt := by decide, hc1 := Block69376.hc1879623, hpExp := Block69376.hpExp879623, ht := by decide },
  { original := ⟨69626, by norm_num⟩, p := 879623, hp := Block69376.hp879623, r := 133557, t := 801805, hrt := by decide, hc1 := Block69376.hc1879623, hpExp := Block69376.hpExp879623, ht := by decide },
  { original := ⟨69627, by norm_num⟩, p := 879623, hp := Block69376.hp879623, r := 594684, t := 508693, hrt := by decide, hc1 := Block69376.hc1879623, hpExp := Block69376.hpExp879623, ht := by decide },
  { original := ⟨69628, by norm_num⟩, p := 879629, hp := Block69376.hp879629, r := 297636, t := 427620, hrt := by decide, hc1 := Block69376.hc1879629, hpExp := Block69376.hpExp879629, ht := by decide },
  { original := ⟨69629, by norm_num⟩, p := 879667, hp := Block69376.hp879667, r := 136433, t := 225652, hrt := by decide, hc1 := Block69376.hc1879667, hpExp := Block69376.hpExp879667, ht := by decide },
  { original := ⟨69630, by norm_num⟩, p := 879667, hp := Block69376.hp879667, r := 224488, t := 542804, hrt := by decide, hc1 := Block69376.hc1879667, hpExp := Block69376.hpExp879667, ht := by decide },
  { original := ⟨69631, by norm_num⟩, p := 879667, hp := Block69376.hp879667, r := 301846, t := 111211, hrt := by decide, hc1 := Block69376.hc1879667, hpExp := Block69376.hpExp879667, ht := by decide },
  { original := ⟨69632, by norm_num⟩, p := 879673, hp := Block69376.hp879673, r := 266410, t := 848965, hrt := by decide, hc1 := Block69376.hc1879673, hpExp := Block69376.hpExp879673, ht := by decide },
  { original := ⟨69633, by norm_num⟩, p := 879679, hp := Block69376.hp879679, r := 20954, t := 791464, hrt := by decide, hc1 := Block69376.hc1879679, hpExp := Block69376.hpExp879679, ht := by decide },
  { original := ⟨69634, by norm_num⟩, p := 879679, hp := Block69376.hp879679, r := 29659, t := 681808, hrt := by decide, hc1 := Block69376.hc1879679, hpExp := Block69376.hpExp879679, ht := by decide },
  { original := ⟨69635, by norm_num⟩, p := 879679, hp := Block69376.hp879679, r := 727892, t := 286086, hrt := by decide, hc1 := Block69376.hc1879679, hpExp := Block69376.hpExp879679, ht := by decide },
  { original := ⟨69636, by norm_num⟩, p := 879689, hp := Block69376.hp879689, r := 258387, t := 629833, hrt := by decide, hc1 := Block69376.hc1879689, hpExp := Block69376.hpExp879689, ht := by decide },
  { original := ⟨69637, by norm_num⟩, p := 879691, hp := Block69376.hp879691, r := 503342, t := 660149, hrt := by decide, hc1 := Block69376.hc1879691, hpExp := Block69376.hpExp879691, ht := by decide },
  { original := ⟨69638, by norm_num⟩, p := 879709, hp := Block69376.hp879709, r := 499197, t := 175156, hrt := by decide, hc1 := Block69376.hc1879709, hpExp := Block69376.hpExp879709, ht := by decide },
  { original := ⟨69639, by norm_num⟩, p := 879713, hp := Block69376.hp879713, r := 169226, t := 131302, hrt := by decide, hc1 := Block69376.hc1879713, hpExp := Block69376.hpExp879713, ht := by decide },
  { original := ⟨69640, by norm_num⟩, p := 879743, hp := Block69376.hp879743, r := 738833, t := 468158, hrt := by decide, hc1 := Block69376.hc1879743, hpExp := Block69376.hpExp879743, ht := by decide },
  { original := ⟨69641, by norm_num⟩, p := 879799, hp := Block69376.hp879799, r := 87604, t := 746991, hrt := by decide, hc1 := Block69376.hc1879799, hpExp := Block69376.hpExp879799, ht := by decide },
  { original := ⟨69642, by norm_num⟩, p := 879799, hp := Block69376.hp879799, r := 93715, t := 152153, hrt := by decide, hc1 := Block69376.hc1879799, hpExp := Block69376.hpExp879799, ht := by decide },
  { original := ⟨69643, by norm_num⟩, p := 879799, hp := Block69376.hp879799, r := 327458, t := 860454, hrt := by decide, hc1 := Block69376.hc1879799, hpExp := Block69376.hpExp879799, ht := by decide },
  { original := ⟨69644, by norm_num⟩, p := 879817, hp := Block69376.hp879817, r := 621083, t := 200779, hrt := by decide, hc1 := Block69376.hc1879817, hpExp := Block69376.hpExp879817, ht := by decide },
  { original := ⟨69645, by norm_num⟩, p := 879817, hp := Block69376.hp879817, r := 729948, t := 99190, hrt := by decide, hc1 := Block69376.hc1879817, hpExp := Block69376.hpExp879817, ht := by decide },
  { original := ⟨69646, by norm_num⟩, p := 879817, hp := Block69376.hp879817, r := 764593, t := 579848, hrt := by decide, hc1 := Block69376.hc1879817, hpExp := Block69376.hpExp879817, ht := by decide },
  { original := ⟨69647, by norm_num⟩, p := 879821, hp := Block69376.hp879821, r := 3464, t := 440956, hrt := by decide, hc1 := Block69376.hc1879821, hpExp := Block69376.hpExp879821, ht := by decide },
  { original := ⟨69648, by norm_num⟩, p := 879821, hp := Block69376.hp879821, r := 144877, t := 818640, hrt := by decide, hc1 := Block69376.hc1879821, hpExp := Block69376.hpExp879821, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime69376 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert69376 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert69376_original : CertSeq 69376 cert69376 := by intro i; fin_cases i <;> rfl

theorem cert69376_rawRoot (i : Fin 256) : rawEval (cert69376 i).p (cert69376 i).r = 0 := by
  exact cert_rawRoot (cert69376 i)

@[simp] theorem prime69376_absNorm (i : Fin 256) :
    (prime69376 i).asIdeal.absNorm = (cert69376 i).p := by
  simp [prime69376]

@[simp] theorem prime69376_inertiaDeg (i : Fin 256) :
    (prime69376 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime69376]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert69376_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert69376_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69376_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime69376_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
