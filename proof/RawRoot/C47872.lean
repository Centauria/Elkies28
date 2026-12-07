import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block47872
theorem hp584531 : Nat.Prime 584531 := by norm_num
theorem hc1584531 : (K28Cubic.c1 : ZMod 584531) ≠ 0 := by decide
theorem hpExp584531 : ¬ 584531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584557 : Nat.Prime 584557 := by norm_num
theorem hc1584557 : (K28Cubic.c1 : ZMod 584557) ≠ 0 := by decide
theorem hpExp584557 : ¬ 584557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584561 : Nat.Prime 584561 := by norm_num
theorem hc1584561 : (K28Cubic.c1 : ZMod 584561) ≠ 0 := by decide
theorem hpExp584561 : ¬ 584561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584587 : Nat.Prime 584587 := by norm_num
theorem hc1584587 : (K28Cubic.c1 : ZMod 584587) ≠ 0 := by decide
theorem hpExp584587 : ¬ 584587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584603 : Nat.Prime 584603 := by norm_num
theorem hc1584603 : (K28Cubic.c1 : ZMod 584603) ≠ 0 := by decide
theorem hpExp584603 : ¬ 584603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584659 : Nat.Prime 584659 := by norm_num
theorem hc1584659 : (K28Cubic.c1 : ZMod 584659) ≠ 0 := by decide
theorem hpExp584659 : ¬ 584659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584677 : Nat.Prime 584677 := by norm_num
theorem hc1584677 : (K28Cubic.c1 : ZMod 584677) ≠ 0 := by decide
theorem hpExp584677 : ¬ 584677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584693 : Nat.Prime 584693 := by norm_num
theorem hc1584693 : (K28Cubic.c1 : ZMod 584693) ≠ 0 := by decide
theorem hpExp584693 : ¬ 584693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584699 : Nat.Prime 584699 := by norm_num
theorem hc1584699 : (K28Cubic.c1 : ZMod 584699) ≠ 0 := by decide
theorem hpExp584699 : ¬ 584699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584707 : Nat.Prime 584707 := by norm_num
theorem hc1584707 : (K28Cubic.c1 : ZMod 584707) ≠ 0 := by decide
theorem hpExp584707 : ¬ 584707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584713 : Nat.Prime 584713 := by norm_num
theorem hc1584713 : (K28Cubic.c1 : ZMod 584713) ≠ 0 := by decide
theorem hpExp584713 : ¬ 584713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584719 : Nat.Prime 584719 := by norm_num
theorem hc1584719 : (K28Cubic.c1 : ZMod 584719) ≠ 0 := by decide
theorem hpExp584719 : ¬ 584719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584723 : Nat.Prime 584723 := by norm_num
theorem hc1584723 : (K28Cubic.c1 : ZMod 584723) ≠ 0 := by decide
theorem hpExp584723 : ¬ 584723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584767 : Nat.Prime 584767 := by norm_num
theorem hc1584767 : (K28Cubic.c1 : ZMod 584767) ≠ 0 := by decide
theorem hpExp584767 : ¬ 584767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584777 : Nat.Prime 584777 := by norm_num
theorem hc1584777 : (K28Cubic.c1 : ZMod 584777) ≠ 0 := by decide
theorem hpExp584777 : ¬ 584777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584789 : Nat.Prime 584789 := by norm_num
theorem hc1584789 : (K28Cubic.c1 : ZMod 584789) ≠ 0 := by decide
theorem hpExp584789 : ¬ 584789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584791 : Nat.Prime 584791 := by norm_num
theorem hc1584791 : (K28Cubic.c1 : ZMod 584791) ≠ 0 := by decide
theorem hpExp584791 : ¬ 584791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584809 : Nat.Prime 584809 := by norm_num
theorem hc1584809 : (K28Cubic.c1 : ZMod 584809) ≠ 0 := by decide
theorem hpExp584809 : ¬ 584809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584849 : Nat.Prime 584849 := by norm_num
theorem hc1584849 : (K28Cubic.c1 : ZMod 584849) ≠ 0 := by decide
theorem hpExp584849 : ¬ 584849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584863 : Nat.Prime 584863 := by norm_num
theorem hc1584863 : (K28Cubic.c1 : ZMod 584863) ≠ 0 := by decide
theorem hpExp584863 : ¬ 584863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584869 : Nat.Prime 584869 := by norm_num
theorem hc1584869 : (K28Cubic.c1 : ZMod 584869) ≠ 0 := by decide
theorem hpExp584869 : ¬ 584869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584873 : Nat.Prime 584873 := by norm_num
theorem hc1584873 : (K28Cubic.c1 : ZMod 584873) ≠ 0 := by decide
theorem hpExp584873 : ¬ 584873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584879 : Nat.Prime 584879 := by norm_num
theorem hc1584879 : (K28Cubic.c1 : ZMod 584879) ≠ 0 := by decide
theorem hpExp584879 : ¬ 584879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584917 : Nat.Prime 584917 := by norm_num
theorem hc1584917 : (K28Cubic.c1 : ZMod 584917) ≠ 0 := by decide
theorem hpExp584917 : ¬ 584917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584923 : Nat.Prime 584923 := by norm_num
theorem hc1584923 : (K28Cubic.c1 : ZMod 584923) ≠ 0 := by decide
theorem hpExp584923 : ¬ 584923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584951 : Nat.Prime 584951 := by norm_num
theorem hc1584951 : (K28Cubic.c1 : ZMod 584951) ≠ 0 := by decide
theorem hpExp584951 : ¬ 584951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584971 : Nat.Prime 584971 := by norm_num
theorem hc1584971 : (K28Cubic.c1 : ZMod 584971) ≠ 0 := by decide
theorem hpExp584971 : ¬ 584971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp584999 : Nat.Prime 584999 := by norm_num
theorem hc1584999 : (K28Cubic.c1 : ZMod 584999) ≠ 0 := by decide
theorem hpExp584999 : ¬ 584999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 584999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585023 : Nat.Prime 585023 := by norm_num
theorem hc1585023 : (K28Cubic.c1 : ZMod 585023) ≠ 0 := by decide
theorem hpExp585023 : ¬ 585023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585031 : Nat.Prime 585031 := by norm_num
theorem hc1585031 : (K28Cubic.c1 : ZMod 585031) ≠ 0 := by decide
theorem hpExp585031 : ¬ 585031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585037 : Nat.Prime 585037 := by norm_num
theorem hc1585037 : (K28Cubic.c1 : ZMod 585037) ≠ 0 := by decide
theorem hpExp585037 : ¬ 585037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585043 : Nat.Prime 585043 := by norm_num
theorem hc1585043 : (K28Cubic.c1 : ZMod 585043) ≠ 0 := by decide
theorem hpExp585043 : ¬ 585043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585049 : Nat.Prime 585049 := by norm_num
theorem hc1585049 : (K28Cubic.c1 : ZMod 585049) ≠ 0 := by decide
theorem hpExp585049 : ¬ 585049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585061 : Nat.Prime 585061 := by norm_num
theorem hc1585061 : (K28Cubic.c1 : ZMod 585061) ≠ 0 := by decide
theorem hpExp585061 : ¬ 585061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585071 : Nat.Prime 585071 := by norm_num
theorem hc1585071 : (K28Cubic.c1 : ZMod 585071) ≠ 0 := by decide
theorem hpExp585071 : ¬ 585071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585077 : Nat.Prime 585077 := by norm_num
theorem hc1585077 : (K28Cubic.c1 : ZMod 585077) ≠ 0 := by decide
theorem hpExp585077 : ¬ 585077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585107 : Nat.Prime 585107 := by norm_num
theorem hc1585107 : (K28Cubic.c1 : ZMod 585107) ≠ 0 := by decide
theorem hpExp585107 : ¬ 585107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585113 : Nat.Prime 585113 := by norm_num
theorem hc1585113 : (K28Cubic.c1 : ZMod 585113) ≠ 0 := by decide
theorem hpExp585113 : ¬ 585113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585131 : Nat.Prime 585131 := by norm_num
theorem hc1585131 : (K28Cubic.c1 : ZMod 585131) ≠ 0 := by decide
theorem hpExp585131 : ¬ 585131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585163 : Nat.Prime 585163 := by norm_num
theorem hc1585163 : (K28Cubic.c1 : ZMod 585163) ≠ 0 := by decide
theorem hpExp585163 : ¬ 585163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585217 : Nat.Prime 585217 := by norm_num
theorem hc1585217 : (K28Cubic.c1 : ZMod 585217) ≠ 0 := by decide
theorem hpExp585217 : ¬ 585217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585269 : Nat.Prime 585269 := by norm_num
theorem hc1585269 : (K28Cubic.c1 : ZMod 585269) ≠ 0 := by decide
theorem hpExp585269 : ¬ 585269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585283 : Nat.Prime 585283 := by norm_num
theorem hc1585283 : (K28Cubic.c1 : ZMod 585283) ≠ 0 := by decide
theorem hpExp585283 : ¬ 585283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585289 : Nat.Prime 585289 := by norm_num
theorem hc1585289 : (K28Cubic.c1 : ZMod 585289) ≠ 0 := by decide
theorem hpExp585289 : ¬ 585289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585313 : Nat.Prime 585313 := by norm_num
theorem hc1585313 : (K28Cubic.c1 : ZMod 585313) ≠ 0 := by decide
theorem hpExp585313 : ¬ 585313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585317 : Nat.Prime 585317 := by norm_num
theorem hc1585317 : (K28Cubic.c1 : ZMod 585317) ≠ 0 := by decide
theorem hpExp585317 : ¬ 585317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585337 : Nat.Prime 585337 := by norm_num
theorem hc1585337 : (K28Cubic.c1 : ZMod 585337) ≠ 0 := by decide
theorem hpExp585337 : ¬ 585337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585341 : Nat.Prime 585341 := by norm_num
theorem hc1585341 : (K28Cubic.c1 : ZMod 585341) ≠ 0 := by decide
theorem hpExp585341 : ¬ 585341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585383 : Nat.Prime 585383 := by norm_num
theorem hc1585383 : (K28Cubic.c1 : ZMod 585383) ≠ 0 := by decide
theorem hpExp585383 : ¬ 585383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585391 : Nat.Prime 585391 := by norm_num
theorem hc1585391 : (K28Cubic.c1 : ZMod 585391) ≠ 0 := by decide
theorem hpExp585391 : ¬ 585391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585437 : Nat.Prime 585437 := by norm_num
theorem hc1585437 : (K28Cubic.c1 : ZMod 585437) ≠ 0 := by decide
theorem hpExp585437 : ¬ 585437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585443 : Nat.Prime 585443 := by norm_num
theorem hc1585443 : (K28Cubic.c1 : ZMod 585443) ≠ 0 := by decide
theorem hpExp585443 : ¬ 585443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585493 : Nat.Prime 585493 := by norm_num
theorem hc1585493 : (K28Cubic.c1 : ZMod 585493) ≠ 0 := by decide
theorem hpExp585493 : ¬ 585493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585547 : Nat.Prime 585547 := by norm_num
theorem hc1585547 : (K28Cubic.c1 : ZMod 585547) ≠ 0 := by decide
theorem hpExp585547 : ¬ 585547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585551 : Nat.Prime 585551 := by norm_num
theorem hc1585551 : (K28Cubic.c1 : ZMod 585551) ≠ 0 := by decide
theorem hpExp585551 : ¬ 585551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585577 : Nat.Prime 585577 := by norm_num
theorem hc1585577 : (K28Cubic.c1 : ZMod 585577) ≠ 0 := by decide
theorem hpExp585577 : ¬ 585577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585581 : Nat.Prime 585581 := by norm_num
theorem hc1585581 : (K28Cubic.c1 : ZMod 585581) ≠ 0 := by decide
theorem hpExp585581 : ¬ 585581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585593 : Nat.Prime 585593 := by norm_num
theorem hc1585593 : (K28Cubic.c1 : ZMod 585593) ≠ 0 := by decide
theorem hpExp585593 : ¬ 585593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585601 : Nat.Prime 585601 := by norm_num
theorem hc1585601 : (K28Cubic.c1 : ZMod 585601) ≠ 0 := by decide
theorem hpExp585601 : ¬ 585601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585619 : Nat.Prime 585619 := by norm_num
theorem hc1585619 : (K28Cubic.c1 : ZMod 585619) ≠ 0 := by decide
theorem hpExp585619 : ¬ 585619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585677 : Nat.Prime 585677 := by norm_num
theorem hc1585677 : (K28Cubic.c1 : ZMod 585677) ≠ 0 := by decide
theorem hpExp585677 : ¬ 585677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585691 : Nat.Prime 585691 := by norm_num
theorem hc1585691 : (K28Cubic.c1 : ZMod 585691) ≠ 0 := by decide
theorem hpExp585691 : ¬ 585691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585727 : Nat.Prime 585727 := by norm_num
theorem hc1585727 : (K28Cubic.c1 : ZMod 585727) ≠ 0 := by decide
theorem hpExp585727 : ¬ 585727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585733 : Nat.Prime 585733 := by norm_num
theorem hc1585733 : (K28Cubic.c1 : ZMod 585733) ≠ 0 := by decide
theorem hpExp585733 : ¬ 585733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585737 : Nat.Prime 585737 := by norm_num
theorem hc1585737 : (K28Cubic.c1 : ZMod 585737) ≠ 0 := by decide
theorem hpExp585737 : ¬ 585737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585757 : Nat.Prime 585757 := by norm_num
theorem hc1585757 : (K28Cubic.c1 : ZMod 585757) ≠ 0 := by decide
theorem hpExp585757 : ¬ 585757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585791 : Nat.Prime 585791 := by norm_num
theorem hc1585791 : (K28Cubic.c1 : ZMod 585791) ≠ 0 := by decide
theorem hpExp585791 : ¬ 585791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585799 : Nat.Prime 585799 := by norm_num
theorem hc1585799 : (K28Cubic.c1 : ZMod 585799) ≠ 0 := by decide
theorem hpExp585799 : ¬ 585799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585839 : Nat.Prime 585839 := by norm_num
theorem hc1585839 : (K28Cubic.c1 : ZMod 585839) ≠ 0 := by decide
theorem hpExp585839 : ¬ 585839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585841 : Nat.Prime 585841 := by norm_num
theorem hc1585841 : (K28Cubic.c1 : ZMod 585841) ≠ 0 := by decide
theorem hpExp585841 : ¬ 585841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585863 : Nat.Prime 585863 := by norm_num
theorem hc1585863 : (K28Cubic.c1 : ZMod 585863) ≠ 0 := by decide
theorem hpExp585863 : ¬ 585863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585877 : Nat.Prime 585877 := by norm_num
theorem hc1585877 : (K28Cubic.c1 : ZMod 585877) ≠ 0 := by decide
theorem hpExp585877 : ¬ 585877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585881 : Nat.Prime 585881 := by norm_num
theorem hc1585881 : (K28Cubic.c1 : ZMod 585881) ≠ 0 := by decide
theorem hpExp585881 : ¬ 585881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585883 : Nat.Prime 585883 := by norm_num
theorem hc1585883 : (K28Cubic.c1 : ZMod 585883) ≠ 0 := by decide
theorem hpExp585883 : ¬ 585883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585899 : Nat.Prime 585899 := by norm_num
theorem hc1585899 : (K28Cubic.c1 : ZMod 585899) ≠ 0 := by decide
theorem hpExp585899 : ¬ 585899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585911 : Nat.Prime 585911 := by norm_num
theorem hc1585911 : (K28Cubic.c1 : ZMod 585911) ≠ 0 := by decide
theorem hpExp585911 : ¬ 585911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585913 : Nat.Prime 585913 := by norm_num
theorem hc1585913 : (K28Cubic.c1 : ZMod 585913) ≠ 0 := by decide
theorem hpExp585913 : ¬ 585913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585917 : Nat.Prime 585917 := by norm_num
theorem hc1585917 : (K28Cubic.c1 : ZMod 585917) ≠ 0 := by decide
theorem hpExp585917 : ¬ 585917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585919 : Nat.Prime 585919 := by norm_num
theorem hc1585919 : (K28Cubic.c1 : ZMod 585919) ≠ 0 := by decide
theorem hpExp585919 : ¬ 585919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585953 : Nat.Prime 585953 := by norm_num
theorem hc1585953 : (K28Cubic.c1 : ZMod 585953) ≠ 0 := by decide
theorem hpExp585953 : ¬ 585953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585989 : Nat.Prime 585989 := by norm_num
theorem hc1585989 : (K28Cubic.c1 : ZMod 585989) ≠ 0 := by decide
theorem hpExp585989 : ¬ 585989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp585997 : Nat.Prime 585997 := by norm_num
theorem hc1585997 : (K28Cubic.c1 : ZMod 585997) ≠ 0 := by decide
theorem hpExp585997 : ¬ 585997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 585997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586037 : Nat.Prime 586037 := by norm_num
theorem hc1586037 : (K28Cubic.c1 : ZMod 586037) ≠ 0 := by decide
theorem hpExp586037 : ¬ 586037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586057 : Nat.Prime 586057 := by norm_num
theorem hc1586057 : (K28Cubic.c1 : ZMod 586057) ≠ 0 := by decide
theorem hpExp586057 : ¬ 586057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586067 : Nat.Prime 586067 := by norm_num
theorem hc1586067 : (K28Cubic.c1 : ZMod 586067) ≠ 0 := by decide
theorem hpExp586067 : ¬ 586067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586073 : Nat.Prime 586073 := by norm_num
theorem hc1586073 : (K28Cubic.c1 : ZMod 586073) ≠ 0 := by decide
theorem hpExp586073 : ¬ 586073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586087 : Nat.Prime 586087 := by norm_num
theorem hc1586087 : (K28Cubic.c1 : ZMod 586087) ≠ 0 := by decide
theorem hpExp586087 : ¬ 586087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586111 : Nat.Prime 586111 := by norm_num
theorem hc1586111 : (K28Cubic.c1 : ZMod 586111) ≠ 0 := by decide
theorem hpExp586111 : ¬ 586111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586121 : Nat.Prime 586121 := by norm_num
theorem hc1586121 : (K28Cubic.c1 : ZMod 586121) ≠ 0 := by decide
theorem hpExp586121 : ¬ 586121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586123 : Nat.Prime 586123 := by norm_num
theorem hc1586123 : (K28Cubic.c1 : ZMod 586123) ≠ 0 := by decide
theorem hpExp586123 : ¬ 586123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586129 : Nat.Prime 586129 := by norm_num
theorem hc1586129 : (K28Cubic.c1 : ZMod 586129) ≠ 0 := by decide
theorem hpExp586129 : ¬ 586129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586139 : Nat.Prime 586139 := by norm_num
theorem hc1586139 : (K28Cubic.c1 : ZMod 586139) ≠ 0 := by decide
theorem hpExp586139 : ¬ 586139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586153 : Nat.Prime 586153 := by norm_num
theorem hc1586153 : (K28Cubic.c1 : ZMod 586153) ≠ 0 := by decide
theorem hpExp586153 : ¬ 586153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586213 : Nat.Prime 586213 := by norm_num
theorem hc1586213 : (K28Cubic.c1 : ZMod 586213) ≠ 0 := by decide
theorem hpExp586213 : ¬ 586213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586237 : Nat.Prime 586237 := by norm_num
theorem hc1586237 : (K28Cubic.c1 : ZMod 586237) ≠ 0 := by decide
theorem hpExp586237 : ¬ 586237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586273 : Nat.Prime 586273 := by norm_num
theorem hc1586273 : (K28Cubic.c1 : ZMod 586273) ≠ 0 := by decide
theorem hpExp586273 : ¬ 586273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586277 : Nat.Prime 586277 := by norm_num
theorem hc1586277 : (K28Cubic.c1 : ZMod 586277) ≠ 0 := by decide
theorem hpExp586277 : ¬ 586277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586301 : Nat.Prime 586301 := by norm_num
theorem hc1586301 : (K28Cubic.c1 : ZMod 586301) ≠ 0 := by decide
theorem hpExp586301 : ¬ 586301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586319 : Nat.Prime 586319 := by norm_num
theorem hc1586319 : (K28Cubic.c1 : ZMod 586319) ≠ 0 := by decide
theorem hpExp586319 : ¬ 586319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586349 : Nat.Prime 586349 := by norm_num
theorem hc1586349 : (K28Cubic.c1 : ZMod 586349) ≠ 0 := by decide
theorem hpExp586349 : ¬ 586349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586361 : Nat.Prime 586361 := by norm_num
theorem hc1586361 : (K28Cubic.c1 : ZMod 586361) ≠ 0 := by decide
theorem hpExp586361 : ¬ 586361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586367 : Nat.Prime 586367 := by norm_num
theorem hc1586367 : (K28Cubic.c1 : ZMod 586367) ≠ 0 := by decide
theorem hpExp586367 : ¬ 586367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586387 : Nat.Prime 586387 := by norm_num
theorem hc1586387 : (K28Cubic.c1 : ZMod 586387) ≠ 0 := by decide
theorem hpExp586387 : ¬ 586387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586403 : Nat.Prime 586403 := by norm_num
theorem hc1586403 : (K28Cubic.c1 : ZMod 586403) ≠ 0 := by decide
theorem hpExp586403 : ¬ 586403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586429 : Nat.Prime 586429 := by norm_num
theorem hc1586429 : (K28Cubic.c1 : ZMod 586429) ≠ 0 := by decide
theorem hpExp586429 : ¬ 586429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586433 : Nat.Prime 586433 := by norm_num
theorem hc1586433 : (K28Cubic.c1 : ZMod 586433) ≠ 0 := by decide
theorem hpExp586433 : ¬ 586433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586459 : Nat.Prime 586459 := by norm_num
theorem hc1586459 : (K28Cubic.c1 : ZMod 586459) ≠ 0 := by decide
theorem hpExp586459 : ¬ 586459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586463 : Nat.Prime 586463 := by norm_num
theorem hc1586463 : (K28Cubic.c1 : ZMod 586463) ≠ 0 := by decide
theorem hpExp586463 : ¬ 586463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586471 : Nat.Prime 586471 := by norm_num
theorem hc1586471 : (K28Cubic.c1 : ZMod 586471) ≠ 0 := by decide
theorem hpExp586471 : ¬ 586471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586493 : Nat.Prime 586493 := by norm_num
theorem hc1586493 : (K28Cubic.c1 : ZMod 586493) ≠ 0 := by decide
theorem hpExp586493 : ¬ 586493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586541 : Nat.Prime 586541 := by norm_num
theorem hc1586541 : (K28Cubic.c1 : ZMod 586541) ≠ 0 := by decide
theorem hpExp586541 : ¬ 586541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586567 : Nat.Prime 586567 := by norm_num
theorem hc1586567 : (K28Cubic.c1 : ZMod 586567) ≠ 0 := by decide
theorem hpExp586567 : ¬ 586567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586577 : Nat.Prime 586577 := by norm_num
theorem hc1586577 : (K28Cubic.c1 : ZMod 586577) ≠ 0 := by decide
theorem hpExp586577 : ¬ 586577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586589 : Nat.Prime 586589 := by norm_num
theorem hc1586589 : (K28Cubic.c1 : ZMod 586589) ≠ 0 := by decide
theorem hpExp586589 : ¬ 586589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586603 : Nat.Prime 586603 := by norm_num
theorem hc1586603 : (K28Cubic.c1 : ZMod 586603) ≠ 0 := by decide
theorem hpExp586603 : ¬ 586603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586609 : Nat.Prime 586609 := by norm_num
theorem hc1586609 : (K28Cubic.c1 : ZMod 586609) ≠ 0 := by decide
theorem hpExp586609 : ¬ 586609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586627 : Nat.Prime 586627 := by norm_num
theorem hc1586627 : (K28Cubic.c1 : ZMod 586627) ≠ 0 := by decide
theorem hpExp586627 : ¬ 586627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586633 : Nat.Prime 586633 := by norm_num
theorem hc1586633 : (K28Cubic.c1 : ZMod 586633) ≠ 0 := by decide
theorem hpExp586633 : ¬ 586633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586667 : Nat.Prime 586667 := by norm_num
theorem hc1586667 : (K28Cubic.c1 : ZMod 586667) ≠ 0 := by decide
theorem hpExp586667 : ¬ 586667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586679 : Nat.Prime 586679 := by norm_num
theorem hc1586679 : (K28Cubic.c1 : ZMod 586679) ≠ 0 := by decide
theorem hpExp586679 : ¬ 586679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586723 : Nat.Prime 586723 := by norm_num
theorem hc1586723 : (K28Cubic.c1 : ZMod 586723) ≠ 0 := by decide
theorem hpExp586723 : ¬ 586723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586741 : Nat.Prime 586741 := by norm_num
theorem hc1586741 : (K28Cubic.c1 : ZMod 586741) ≠ 0 := by decide
theorem hpExp586741 : ¬ 586741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586769 : Nat.Prime 586769 := by norm_num
theorem hc1586769 : (K28Cubic.c1 : ZMod 586769) ≠ 0 := by decide
theorem hpExp586769 : ¬ 586769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586787 : Nat.Prime 586787 := by norm_num
theorem hc1586787 : (K28Cubic.c1 : ZMod 586787) ≠ 0 := by decide
theorem hpExp586787 : ¬ 586787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586813 : Nat.Prime 586813 := by norm_num
theorem hc1586813 : (K28Cubic.c1 : ZMod 586813) ≠ 0 := by decide
theorem hpExp586813 : ¬ 586813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586819 : Nat.Prime 586819 := by norm_num
theorem hc1586819 : (K28Cubic.c1 : ZMod 586819) ≠ 0 := by decide
theorem hpExp586819 : ¬ 586819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586871 : Nat.Prime 586871 := by norm_num
theorem hc1586871 : (K28Cubic.c1 : ZMod 586871) ≠ 0 := by decide
theorem hpExp586871 : ¬ 586871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586903 : Nat.Prime 586903 := by norm_num
theorem hc1586903 : (K28Cubic.c1 : ZMod 586903) ≠ 0 := by decide
theorem hpExp586903 : ¬ 586903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586909 : Nat.Prime 586909 := by norm_num
theorem hc1586909 : (K28Cubic.c1 : ZMod 586909) ≠ 0 := by decide
theorem hpExp586909 : ¬ 586909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586921 : Nat.Prime 586921 := by norm_num
theorem hc1586921 : (K28Cubic.c1 : ZMod 586921) ≠ 0 := by decide
theorem hpExp586921 : ¬ 586921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586933 : Nat.Prime 586933 := by norm_num
theorem hc1586933 : (K28Cubic.c1 : ZMod 586933) ≠ 0 := by decide
theorem hpExp586933 : ¬ 586933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586951 : Nat.Prime 586951 := by norm_num
theorem hc1586951 : (K28Cubic.c1 : ZMod 586951) ≠ 0 := by decide
theorem hpExp586951 : ¬ 586951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586973 : Nat.Prime 586973 := by norm_num
theorem hc1586973 : (K28Cubic.c1 : ZMod 586973) ≠ 0 := by decide
theorem hpExp586973 : ¬ 586973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586979 : Nat.Prime 586979 := by norm_num
theorem hc1586979 : (K28Cubic.c1 : ZMod 586979) ≠ 0 := by decide
theorem hpExp586979 : ¬ 586979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp586981 : Nat.Prime 586981 := by norm_num
theorem hc1586981 : (K28Cubic.c1 : ZMod 586981) ≠ 0 := by decide
theorem hpExp586981 : ¬ 586981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 586981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587017 : Nat.Prime 587017 := by norm_num
theorem hc1587017 : (K28Cubic.c1 : ZMod 587017) ≠ 0 := by decide
theorem hpExp587017 : ¬ 587017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587021 : Nat.Prime 587021 := by norm_num
theorem hc1587021 : (K28Cubic.c1 : ZMod 587021) ≠ 0 := by decide
theorem hpExp587021 : ¬ 587021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587051 : Nat.Prime 587051 := by norm_num
theorem hc1587051 : (K28Cubic.c1 : ZMod 587051) ≠ 0 := by decide
theorem hpExp587051 : ¬ 587051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587053 : Nat.Prime 587053 := by norm_num
theorem hc1587053 : (K28Cubic.c1 : ZMod 587053) ≠ 0 := by decide
theorem hpExp587053 : ¬ 587053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587057 : Nat.Prime 587057 := by norm_num
theorem hc1587057 : (K28Cubic.c1 : ZMod 587057) ≠ 0 := by decide
theorem hpExp587057 : ¬ 587057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587063 : Nat.Prime 587063 := by norm_num
theorem hc1587063 : (K28Cubic.c1 : ZMod 587063) ≠ 0 := by decide
theorem hpExp587063 : ¬ 587063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587087 : Nat.Prime 587087 := by norm_num
theorem hc1587087 : (K28Cubic.c1 : ZMod 587087) ≠ 0 := by decide
theorem hpExp587087 : ¬ 587087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587101 : Nat.Prime 587101 := by norm_num
theorem hc1587101 : (K28Cubic.c1 : ZMod 587101) ≠ 0 := by decide
theorem hpExp587101 : ¬ 587101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587107 : Nat.Prime 587107 := by norm_num
theorem hc1587107 : (K28Cubic.c1 : ZMod 587107) ≠ 0 := by decide
theorem hpExp587107 : ¬ 587107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587131 : Nat.Prime 587131 := by norm_num
theorem hc1587131 : (K28Cubic.c1 : ZMod 587131) ≠ 0 := by decide
theorem hpExp587131 : ¬ 587131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587137 : Nat.Prime 587137 := by norm_num
theorem hc1587137 : (K28Cubic.c1 : ZMod 587137) ≠ 0 := by decide
theorem hpExp587137 : ¬ 587137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587143 : Nat.Prime 587143 := by norm_num
theorem hc1587143 : (K28Cubic.c1 : ZMod 587143) ≠ 0 := by decide
theorem hpExp587143 : ¬ 587143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587173 : Nat.Prime 587173 := by norm_num
theorem hc1587173 : (K28Cubic.c1 : ZMod 587173) ≠ 0 := by decide
theorem hpExp587173 : ¬ 587173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587179 : Nat.Prime 587179 := by norm_num
theorem hc1587179 : (K28Cubic.c1 : ZMod 587179) ≠ 0 := by decide
theorem hpExp587179 : ¬ 587179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587201 : Nat.Prime 587201 := by norm_num
theorem hc1587201 : (K28Cubic.c1 : ZMod 587201) ≠ 0 := by decide
theorem hpExp587201 : ¬ 587201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587263 : Nat.Prime 587263 := by norm_num
theorem hc1587263 : (K28Cubic.c1 : ZMod 587263) ≠ 0 := by decide
theorem hpExp587263 : ¬ 587263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587269 : Nat.Prime 587269 := by norm_num
theorem hc1587269 : (K28Cubic.c1 : ZMod 587269) ≠ 0 := by decide
theorem hpExp587269 : ¬ 587269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587287 : Nat.Prime 587287 := by norm_num
theorem hc1587287 : (K28Cubic.c1 : ZMod 587287) ≠ 0 := by decide
theorem hpExp587287 : ¬ 587287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587303 : Nat.Prime 587303 := by norm_num
theorem hc1587303 : (K28Cubic.c1 : ZMod 587303) ≠ 0 := by decide
theorem hpExp587303 : ¬ 587303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587371 : Nat.Prime 587371 := by norm_num
theorem hc1587371 : (K28Cubic.c1 : ZMod 587371) ≠ 0 := by decide
theorem hpExp587371 : ¬ 587371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587381 : Nat.Prime 587381 := by norm_num
theorem hc1587381 : (K28Cubic.c1 : ZMod 587381) ≠ 0 := by decide
theorem hpExp587381 : ¬ 587381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587387 : Nat.Prime 587387 := by norm_num
theorem hc1587387 : (K28Cubic.c1 : ZMod 587387) ≠ 0 := by decide
theorem hpExp587387 : ¬ 587387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587417 : Nat.Prime 587417 := by norm_num
theorem hc1587417 : (K28Cubic.c1 : ZMod 587417) ≠ 0 := by decide
theorem hpExp587417 : ¬ 587417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587429 : Nat.Prime 587429 := by norm_num
theorem hc1587429 : (K28Cubic.c1 : ZMod 587429) ≠ 0 := by decide
theorem hpExp587429 : ¬ 587429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587467 : Nat.Prime 587467 := by norm_num
theorem hc1587467 : (K28Cubic.c1 : ZMod 587467) ≠ 0 := by decide
theorem hpExp587467 : ¬ 587467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587473 : Nat.Prime 587473 := by norm_num
theorem hc1587473 : (K28Cubic.c1 : ZMod 587473) ≠ 0 := by decide
theorem hpExp587473 : ¬ 587473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587497 : Nat.Prime 587497 := by norm_num
theorem hc1587497 : (K28Cubic.c1 : ZMod 587497) ≠ 0 := by decide
theorem hpExp587497 : ¬ 587497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587513 : Nat.Prime 587513 := by norm_num
theorem hc1587513 : (K28Cubic.c1 : ZMod 587513) ≠ 0 := by decide
theorem hpExp587513 : ¬ 587513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587539 : Nat.Prime 587539 := by norm_num
theorem hc1587539 : (K28Cubic.c1 : ZMod 587539) ≠ 0 := by decide
theorem hpExp587539 : ¬ 587539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587599 : Nat.Prime 587599 := by norm_num
theorem hc1587599 : (K28Cubic.c1 : ZMod 587599) ≠ 0 := by decide
theorem hpExp587599 : ¬ 587599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587603 : Nat.Prime 587603 := by norm_num
theorem hc1587603 : (K28Cubic.c1 : ZMod 587603) ≠ 0 := by decide
theorem hpExp587603 : ¬ 587603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587617 : Nat.Prime 587617 := by norm_num
theorem hc1587617 : (K28Cubic.c1 : ZMod 587617) ≠ 0 := by decide
theorem hpExp587617 : ¬ 587617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587621 : Nat.Prime 587621 := by norm_num
theorem hc1587621 : (K28Cubic.c1 : ZMod 587621) ≠ 0 := by decide
theorem hpExp587621 : ¬ 587621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587623 : Nat.Prime 587623 := by norm_num
theorem hc1587623 : (K28Cubic.c1 : ZMod 587623) ≠ 0 := by decide
theorem hpExp587623 : ¬ 587623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587633 : Nat.Prime 587633 := by norm_num
theorem hc1587633 : (K28Cubic.c1 : ZMod 587633) ≠ 0 := by decide
theorem hpExp587633 : ¬ 587633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587659 : Nat.Prime 587659 := by norm_num
theorem hc1587659 : (K28Cubic.c1 : ZMod 587659) ≠ 0 := by decide
theorem hpExp587659 : ¬ 587659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587669 : Nat.Prime 587669 := by norm_num
theorem hc1587669 : (K28Cubic.c1 : ZMod 587669) ≠ 0 := by decide
theorem hpExp587669 : ¬ 587669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587677 : Nat.Prime 587677 := by norm_num
theorem hc1587677 : (K28Cubic.c1 : ZMod 587677) ≠ 0 := by decide
theorem hpExp587677 : ¬ 587677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587687 : Nat.Prime 587687 := by norm_num
theorem hc1587687 : (K28Cubic.c1 : ZMod 587687) ≠ 0 := by decide
theorem hpExp587687 : ¬ 587687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587711 : Nat.Prime 587711 := by norm_num
theorem hc1587711 : (K28Cubic.c1 : ZMod 587711) ≠ 0 := by decide
theorem hpExp587711 : ¬ 587711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587731 : Nat.Prime 587731 := by norm_num
theorem hc1587731 : (K28Cubic.c1 : ZMod 587731) ≠ 0 := by decide
theorem hpExp587731 : ¬ 587731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587737 : Nat.Prime 587737 := by norm_num
theorem hc1587737 : (K28Cubic.c1 : ZMod 587737) ≠ 0 := by decide
theorem hpExp587737 : ¬ 587737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587747 : Nat.Prime 587747 := by norm_num
theorem hc1587747 : (K28Cubic.c1 : ZMod 587747) ≠ 0 := by decide
theorem hpExp587747 : ¬ 587747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587749 : Nat.Prime 587749 := by norm_num
theorem hc1587749 : (K28Cubic.c1 : ZMod 587749) ≠ 0 := by decide
theorem hpExp587749 : ¬ 587749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp587753 : Nat.Prime 587753 := by norm_num
theorem hc1587753 : (K28Cubic.c1 : ZMod 587753) ≠ 0 := by decide
theorem hpExp587753 : ¬ 587753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 587753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block47872

/-- Raw-root certificates 47872 through 48127; original columns are stored explicitly. -/
def cert47872 : Fin 256 → RootCert := ![
  { original := ⟨47889, by norm_num⟩, p := 584531, hp := Block47872.hp584531, r := 320891, t := 188240, hrt := by decide, hc1 := Block47872.hc1584531, hpExp := Block47872.hpExp584531, ht := by decide },
  { original := ⟨47890, by norm_num⟩, p := 584557, hp := Block47872.hp584557, r := 2841, t := 430754, hrt := by decide, hc1 := Block47872.hc1584557, hpExp := Block47872.hpExp584557, ht := by decide },
  { original := ⟨47891, by norm_num⟩, p := 584557, hp := Block47872.hp584557, r := 283287, t := 376512, hrt := by decide, hc1 := Block47872.hc1584557, hpExp := Block47872.hpExp584557, ht := by decide },
  { original := ⟨47892, by norm_num⟩, p := 584557, hp := Block47872.hp584557, r := 422601, t := 361848, hrt := by decide, hc1 := Block47872.hc1584557, hpExp := Block47872.hpExp584557, ht := by decide },
  { original := ⟨47893, by norm_num⟩, p := 584561, hp := Block47872.hp584561, r := 302516, t := 317517, hrt := by decide, hc1 := Block47872.hc1584561, hpExp := Block47872.hpExp584561, ht := by decide },
  { original := ⟨47894, by norm_num⟩, p := 584561, hp := Block47872.hp584561, r := 368173, t := 138936, hrt := by decide, hc1 := Block47872.hc1584561, hpExp := Block47872.hpExp584561, ht := by decide },
  { original := ⟨47895, by norm_num⟩, p := 584561, hp := Block47872.hp584561, r := 467553, t := 128108, hrt := by decide, hc1 := Block47872.hc1584561, hpExp := Block47872.hpExp584561, ht := by decide },
  { original := ⟨47896, by norm_num⟩, p := 584587, hp := Block47872.hp584587, r := 77039, t := 341600, hrt := by decide, hc1 := Block47872.hc1584587, hpExp := Block47872.hpExp584587, ht := by decide },
  { original := ⟨47897, by norm_num⟩, p := 584587, hp := Block47872.hp584587, r := 85846, t := 277229, hrt := by decide, hc1 := Block47872.hc1584587, hpExp := Block47872.hpExp584587, ht := by decide },
  { original := ⟨47898, by norm_num⟩, p := 584587, hp := Block47872.hp584587, r := 406128, t := 550345, hrt := by decide, hc1 := Block47872.hc1584587, hpExp := Block47872.hpExp584587, ht := by decide },
  { original := ⟨47899, by norm_num⟩, p := 584603, hp := Block47872.hp584603, r := 144958, t := 530497, hrt := by decide, hc1 := Block47872.hc1584603, hpExp := Block47872.hpExp584603, ht := by decide },
  { original := ⟨47900, by norm_num⟩, p := 584659, hp := Block47872.hp584659, r := 128572, t := 189681, hrt := by decide, hc1 := Block47872.hc1584659, hpExp := Block47872.hpExp584659, ht := by decide },
  { original := ⟨47901, by norm_num⟩, p := 584677, hp := Block47872.hp584677, r := 315475, t := 544675, hrt := by decide, hc1 := Block47872.hc1584677, hpExp := Block47872.hpExp584677, ht := by decide },
  { original := ⟨47902, by norm_num⟩, p := 584693, hp := Block47872.hp584693, r := 343290, t := 341615, hrt := by decide, hc1 := Block47872.hc1584693, hpExp := Block47872.hpExp584693, ht := by decide },
  { original := ⟨47903, by norm_num⟩, p := 584699, hp := Block47872.hp584699, r := 345069, t := 237085, hrt := by decide, hc1 := Block47872.hc1584699, hpExp := Block47872.hpExp584699, ht := by decide },
  { original := ⟨47904, by norm_num⟩, p := 584707, hp := Block47872.hp584707, r := 90575, t := 541497, hrt := by decide, hc1 := Block47872.hc1584707, hpExp := Block47872.hpExp584707, ht := by decide },
  { original := ⟨47905, by norm_num⟩, p := 584713, hp := Block47872.hp584713, r := 259114, t := 558357, hrt := by decide, hc1 := Block47872.hc1584713, hpExp := Block47872.hpExp584713, ht := by decide },
  { original := ⟨47906, by norm_num⟩, p := 584719, hp := Block47872.hp584719, r := 21049, t := 161485, hrt := by decide, hc1 := Block47872.hc1584719, hpExp := Block47872.hpExp584719, ht := by decide },
  { original := ⟨47907, by norm_num⟩, p := 584723, hp := Block47872.hp584723, r := 58503, t := 58393, hrt := by decide, hc1 := Block47872.hc1584723, hpExp := Block47872.hpExp584723, ht := by decide },
  { original := ⟨47908, by norm_num⟩, p := 584767, hp := Block47872.hp584767, r := 162306, t := 69508, hrt := by decide, hc1 := Block47872.hc1584767, hpExp := Block47872.hpExp584767, ht := by decide },
  { original := ⟨47909, by norm_num⟩, p := 584777, hp := Block47872.hp584777, r := 9319, t := 405135, hrt := by decide, hc1 := Block47872.hc1584777, hpExp := Block47872.hpExp584777, ht := by decide },
  { original := ⟨47910, by norm_num⟩, p := 584777, hp := Block47872.hp584777, r := 391331, t := 363047, hrt := by decide, hc1 := Block47872.hc1584777, hpExp := Block47872.hpExp584777, ht := by decide },
  { original := ⟨47911, by norm_num⟩, p := 584777, hp := Block47872.hp584777, r := 483585, t := 401372, hrt := by decide, hc1 := Block47872.hc1584777, hpExp := Block47872.hpExp584777, ht := by decide },
  { original := ⟨47912, by norm_num⟩, p := 584789, hp := Block47872.hp584789, r := 476140, t := 391306, hrt := by decide, hc1 := Block47872.hc1584789, hpExp := Block47872.hpExp584789, ht := by decide },
  { original := ⟨47913, by norm_num⟩, p := 584791, hp := Block47872.hp584791, r := 419939, t := 50962, hrt := by decide, hc1 := Block47872.hc1584791, hpExp := Block47872.hpExp584791, ht := by decide },
  { original := ⟨47914, by norm_num⟩, p := 584809, hp := Block47872.hp584809, r := 248023, t := 409196, hrt := by decide, hc1 := Block47872.hc1584809, hpExp := Block47872.hpExp584809, ht := by decide },
  { original := ⟨47915, by norm_num⟩, p := 584849, hp := Block47872.hp584849, r := 131257, t := 157444, hrt := by decide, hc1 := Block47872.hc1584849, hpExp := Block47872.hpExp584849, ht := by decide },
  { original := ⟨47916, by norm_num⟩, p := 584863, hp := Block47872.hp584863, r := 238469, t := 269849, hrt := by decide, hc1 := Block47872.hc1584863, hpExp := Block47872.hpExp584863, ht := by decide },
  { original := ⟨47917, by norm_num⟩, p := 584863, hp := Block47872.hp584863, r := 259177, t := 25680, hrt := by decide, hc1 := Block47872.hc1584863, hpExp := Block47872.hpExp584863, ht := by decide },
  { original := ⟨47918, by norm_num⟩, p := 584863, hp := Block47872.hp584863, r := 561483, t := 289334, hrt := by decide, hc1 := Block47872.hc1584863, hpExp := Block47872.hpExp584863, ht := by decide },
  { original := ⟨47919, by norm_num⟩, p := 584869, hp := Block47872.hp584869, r := 208810, t := 335984, hrt := by decide, hc1 := Block47872.hc1584869, hpExp := Block47872.hpExp584869, ht := by decide },
  { original := ⟨47920, by norm_num⟩, p := 584873, hp := Block47872.hp584873, r := 458060, t := 540245, hrt := by decide, hc1 := Block47872.hc1584873, hpExp := Block47872.hpExp584873, ht := by decide },
  { original := ⟨47921, by norm_num⟩, p := 584879, hp := Block47872.hp584879, r := 124411, t := 61067, hrt := by decide, hc1 := Block47872.hc1584879, hpExp := Block47872.hpExp584879, ht := by decide },
  { original := ⟨47922, by norm_num⟩, p := 584917, hp := Block47872.hp584917, r := 351068, t := 545058, hrt := by decide, hc1 := Block47872.hc1584917, hpExp := Block47872.hpExp584917, ht := by decide },
  { original := ⟨47923, by norm_num⟩, p := 584923, hp := Block47872.hp584923, r := 126512, t := 363969, hrt := by decide, hc1 := Block47872.hc1584923, hpExp := Block47872.hpExp584923, ht := by decide },
  { original := ⟨47924, by norm_num⟩, p := 584951, hp := Block47872.hp584951, r := 193920, t := 148591, hrt := by decide, hc1 := Block47872.hc1584951, hpExp := Block47872.hpExp584951, ht := by decide },
  { original := ⟨47925, by norm_num⟩, p := 584951, hp := Block47872.hp584951, r := 299696, t := 232029, hrt := by decide, hc1 := Block47872.hc1584951, hpExp := Block47872.hpExp584951, ht := by decide },
  { original := ⟨47926, by norm_num⟩, p := 584951, hp := Block47872.hp584951, r := 315676, t := 204331, hrt := by decide, hc1 := Block47872.hc1584951, hpExp := Block47872.hpExp584951, ht := by decide },
  { original := ⟨47927, by norm_num⟩, p := 584971, hp := Block47872.hp584971, r := 262246, t := 439326, hrt := by decide, hc1 := Block47872.hc1584971, hpExp := Block47872.hpExp584971, ht := by decide },
  { original := ⟨47928, by norm_num⟩, p := 584999, hp := Block47872.hp584999, r := 119753, t := 444863, hrt := by decide, hc1 := Block47872.hc1584999, hpExp := Block47872.hpExp584999, ht := by decide },
  { original := ⟨47929, by norm_num⟩, p := 585023, hp := Block47872.hp585023, r := 39752, t := 457750, hrt := by decide, hc1 := Block47872.hc1585023, hpExp := Block47872.hpExp585023, ht := by decide },
  { original := ⟨47930, by norm_num⟩, p := 585031, hp := Block47872.hp585031, r := 323519, t := 492267, hrt := by decide, hc1 := Block47872.hc1585031, hpExp := Block47872.hpExp585031, ht := by decide },
  { original := ⟨47931, by norm_num⟩, p := 585037, hp := Block47872.hp585037, r := 144751, t := 28085, hrt := by decide, hc1 := Block47872.hc1585037, hpExp := Block47872.hpExp585037, ht := by decide },
  { original := ⟨47932, by norm_num⟩, p := 585043, hp := Block47872.hp585043, r := 395184, t := 196142, hrt := by decide, hc1 := Block47872.hc1585043, hpExp := Block47872.hpExp585043, ht := by decide },
  { original := ⟨47933, by norm_num⟩, p := 585049, hp := Block47872.hp585049, r := 34311, t := 442193, hrt := by decide, hc1 := Block47872.hc1585049, hpExp := Block47872.hpExp585049, ht := by decide },
  { original := ⟨47934, by norm_num⟩, p := 585049, hp := Block47872.hp585049, r := 90505, t := 237590, hrt := by decide, hc1 := Block47872.hc1585049, hpExp := Block47872.hpExp585049, ht := by decide },
  { original := ⟨47935, by norm_num⟩, p := 585049, hp := Block47872.hp585049, r := 438915, t := 490315, hrt := by decide, hc1 := Block47872.hc1585049, hpExp := Block47872.hpExp585049, ht := by decide },
  { original := ⟨47936, by norm_num⟩, p := 585061, hp := Block47872.hp585061, r := 330708, t := 493614, hrt := by decide, hc1 := Block47872.hc1585061, hpExp := Block47872.hpExp585061, ht := by decide },
  { original := ⟨47937, by norm_num⟩, p := 585071, hp := Block47872.hp585071, r := 355569, t := 240093, hrt := by decide, hc1 := Block47872.hc1585071, hpExp := Block47872.hpExp585071, ht := by decide },
  { original := ⟨47938, by norm_num⟩, p := 585077, hp := Block47872.hp585077, r := 113911, t := 407713, hrt := by decide, hc1 := Block47872.hc1585077, hpExp := Block47872.hpExp585077, ht := by decide },
  { original := ⟨47939, by norm_num⟩, p := 585107, hp := Block47872.hp585107, r := 48178, t := 2863, hrt := by decide, hc1 := Block47872.hc1585107, hpExp := Block47872.hpExp585107, ht := by decide },
  { original := ⟨47940, by norm_num⟩, p := 585107, hp := Block47872.hp585107, r := 49815, t := 61650, hrt := by decide, hc1 := Block47872.hc1585107, hpExp := Block47872.hpExp585107, ht := by decide },
  { original := ⟨47941, by norm_num⟩, p := 585107, hp := Block47872.hp585107, r := 428925, t := 520594, hrt := by decide, hc1 := Block47872.hc1585107, hpExp := Block47872.hpExp585107, ht := by decide },
  { original := ⟨47942, by norm_num⟩, p := 585113, hp := Block47872.hp585113, r := 457150, t := 545497, hrt := by decide, hc1 := Block47872.hc1585113, hpExp := Block47872.hpExp585113, ht := by decide },
  { original := ⟨47943, by norm_num⟩, p := 585131, hp := Block47872.hp585131, r := 401045, t := 482043, hrt := by decide, hc1 := Block47872.hc1585131, hpExp := Block47872.hpExp585131, ht := by decide },
  { original := ⟨47944, by norm_num⟩, p := 585163, hp := Block47872.hp585163, r := 290823, t := 423431, hrt := by decide, hc1 := Block47872.hc1585163, hpExp := Block47872.hpExp585163, ht := by decide },
  { original := ⟨47945, by norm_num⟩, p := 585217, hp := Block47872.hp585217, r := 55197, t := 131399, hrt := by decide, hc1 := Block47872.hc1585217, hpExp := Block47872.hpExp585217, ht := by decide },
  { original := ⟨47946, by norm_num⟩, p := 585269, hp := Block47872.hp585269, r := 248390, t := 312920, hrt := by decide, hc1 := Block47872.hc1585269, hpExp := Block47872.hpExp585269, ht := by decide },
  { original := ⟨47947, by norm_num⟩, p := 585283, hp := Block47872.hp585283, r := 395458, t := 263031, hrt := by decide, hc1 := Block47872.hc1585283, hpExp := Block47872.hpExp585283, ht := by decide },
  { original := ⟨47948, by norm_num⟩, p := 585289, hp := Block47872.hp585289, r := 107914, t := 296032, hrt := by decide, hc1 := Block47872.hc1585289, hpExp := Block47872.hpExp585289, ht := by decide },
  { original := ⟨47949, by norm_num⟩, p := 585289, hp := Block47872.hp585289, r := 155704, t := 93001, hrt := by decide, hc1 := Block47872.hc1585289, hpExp := Block47872.hpExp585289, ht := by decide },
  { original := ⟨47950, by norm_num⟩, p := 585289, hp := Block47872.hp585289, r := 418427, t := 196256, hrt := by decide, hc1 := Block47872.hc1585289, hpExp := Block47872.hpExp585289, ht := by decide },
  { original := ⟨47951, by norm_num⟩, p := 585313, hp := Block47872.hp585313, r := 36874, t := 313710, hrt := by decide, hc1 := Block47872.hc1585313, hpExp := Block47872.hpExp585313, ht := by decide },
  { original := ⟨47952, by norm_num⟩, p := 585317, hp := Block47872.hp585317, r := 134824, t := 491766, hrt := by decide, hc1 := Block47872.hc1585317, hpExp := Block47872.hpExp585317, ht := by decide },
  { original := ⟨47953, by norm_num⟩, p := 585337, hp := Block47872.hp585337, r := 214773, t := 46091, hrt := by decide, hc1 := Block47872.hc1585337, hpExp := Block47872.hpExp585337, ht := by decide },
  { original := ⟨47954, by norm_num⟩, p := 585341, hp := Block47872.hp585341, r := 400566, t := 463631, hrt := by decide, hc1 := Block47872.hc1585341, hpExp := Block47872.hpExp585341, ht := by decide },
  { original := ⟨47955, by norm_num⟩, p := 585383, hp := Block47872.hp585383, r := 325069, t := 207226, hrt := by decide, hc1 := Block47872.hc1585383, hpExp := Block47872.hpExp585383, ht := by decide },
  { original := ⟨47956, by norm_num⟩, p := 585391, hp := Block47872.hp585391, r := 14676, t := 392591, hrt := by decide, hc1 := Block47872.hc1585391, hpExp := Block47872.hpExp585391, ht := by decide },
  { original := ⟨47957, by norm_num⟩, p := 585437, hp := Block47872.hp585437, r := 394866, t := 438159, hrt := by decide, hc1 := Block47872.hc1585437, hpExp := Block47872.hpExp585437, ht := by decide },
  { original := ⟨47958, by norm_num⟩, p := 585443, hp := Block47872.hp585443, r := 492329, t := 514163, hrt := by decide, hc1 := Block47872.hc1585443, hpExp := Block47872.hpExp585443, ht := by decide },
  { original := ⟨47959, by norm_num⟩, p := 585493, hp := Block47872.hp585493, r := 5736, t := 56037, hrt := by decide, hc1 := Block47872.hc1585493, hpExp := Block47872.hpExp585493, ht := by decide },
  { original := ⟨47960, by norm_num⟩, p := 585493, hp := Block47872.hp585493, r := 152128, t := 148380, hrt := by decide, hc1 := Block47872.hc1585493, hpExp := Block47872.hpExp585493, ht := by decide },
  { original := ⟨47961, by norm_num⟩, p := 585493, hp := Block47872.hp585493, r := 392775, t := 381076, hrt := by decide, hc1 := Block47872.hc1585493, hpExp := Block47872.hpExp585493, ht := by decide },
  { original := ⟨47962, by norm_num⟩, p := 585547, hp := Block47872.hp585547, r := 548098, t := 568525, hrt := by decide, hc1 := Block47872.hc1585547, hpExp := Block47872.hpExp585547, ht := by decide },
  { original := ⟨47963, by norm_num⟩, p := 585551, hp := Block47872.hp585551, r := 81357, t := 169513, hrt := by decide, hc1 := Block47872.hc1585551, hpExp := Block47872.hpExp585551, ht := by decide },
  { original := ⟨47964, by norm_num⟩, p := 585577, hp := Block47872.hp585577, r := 237981, t := 160070, hrt := by decide, hc1 := Block47872.hc1585577, hpExp := Block47872.hpExp585577, ht := by decide },
  { original := ⟨47965, by norm_num⟩, p := 585581, hp := Block47872.hp585581, r := 401937, t := 574846, hrt := by decide, hc1 := Block47872.hc1585581, hpExp := Block47872.hpExp585581, ht := by decide },
  { original := ⟨47966, by norm_num⟩, p := 585593, hp := Block47872.hp585593, r := 289381, t := 492257, hrt := by decide, hc1 := Block47872.hc1585593, hpExp := Block47872.hpExp585593, ht := by decide },
  { original := ⟨47967, by norm_num⟩, p := 585601, hp := Block47872.hp585601, r := 121120, t := 230900, hrt := by decide, hc1 := Block47872.hc1585601, hpExp := Block47872.hpExp585601, ht := by decide },
  { original := ⟨47968, by norm_num⟩, p := 585601, hp := Block47872.hp585601, r := 158399, t := 167574, hrt := by decide, hc1 := Block47872.hc1585601, hpExp := Block47872.hpExp585601, ht := by decide },
  { original := ⟨47969, by norm_num⟩, p := 585601, hp := Block47872.hp585601, r := 225963, t := 187127, hrt := by decide, hc1 := Block47872.hc1585601, hpExp := Block47872.hpExp585601, ht := by decide },
  { original := ⟨47970, by norm_num⟩, p := 585619, hp := Block47872.hp585619, r := 242854, t := 12910, hrt := by decide, hc1 := Block47872.hc1585619, hpExp := Block47872.hpExp585619, ht := by decide },
  { original := ⟨47971, by norm_num⟩, p := 585677, hp := Block47872.hp585677, r := 131742, t := 383789, hrt := by decide, hc1 := Block47872.hc1585677, hpExp := Block47872.hpExp585677, ht := by decide },
  { original := ⟨47972, by norm_num⟩, p := 585691, hp := Block47872.hp585691, r := 347275, t := 209774, hrt := by decide, hc1 := Block47872.hc1585691, hpExp := Block47872.hpExp585691, ht := by decide },
  { original := ⟨47973, by norm_num⟩, p := 585727, hp := Block47872.hp585727, r := 106935, t := 451870, hrt := by decide, hc1 := Block47872.hc1585727, hpExp := Block47872.hpExp585727, ht := by decide },
  { original := ⟨47974, by norm_num⟩, p := 585727, hp := Block47872.hp585727, r := 154053, t := 486060, hrt := by decide, hc1 := Block47872.hc1585727, hpExp := Block47872.hpExp585727, ht := by decide },
  { original := ⟨47975, by norm_num⟩, p := 585727, hp := Block47872.hp585727, r := 461891, t := 233524, hrt := by decide, hc1 := Block47872.hc1585727, hpExp := Block47872.hpExp585727, ht := by decide },
  { original := ⟨47976, by norm_num⟩, p := 585733, hp := Block47872.hp585733, r := 232854, t := 276673, hrt := by decide, hc1 := Block47872.hc1585733, hpExp := Block47872.hpExp585733, ht := by decide },
  { original := ⟨47977, by norm_num⟩, p := 585733, hp := Block47872.hp585733, r := 277884, t := 117319, hrt := by decide, hc1 := Block47872.hc1585733, hpExp := Block47872.hpExp585733, ht := by decide },
  { original := ⟨47978, by norm_num⟩, p := 585733, hp := Block47872.hp585733, r := 438513, t := 191741, hrt := by decide, hc1 := Block47872.hc1585733, hpExp := Block47872.hpExp585733, ht := by decide },
  { original := ⟨47979, by norm_num⟩, p := 585737, hp := Block47872.hp585737, r := 438819, t := 102834, hrt := by decide, hc1 := Block47872.hc1585737, hpExp := Block47872.hpExp585737, ht := by decide },
  { original := ⟨47980, by norm_num⟩, p := 585757, hp := Block47872.hp585757, r := 246985, t := 157654, hrt := by decide, hc1 := Block47872.hc1585757, hpExp := Block47872.hpExp585757, ht := by decide },
  { original := ⟨47981, by norm_num⟩, p := 585791, hp := Block47872.hp585791, r := 427746, t := 189795, hrt := by decide, hc1 := Block47872.hc1585791, hpExp := Block47872.hpExp585791, ht := by decide },
  { original := ⟨47982, by norm_num⟩, p := 585799, hp := Block47872.hp585799, r := 53181, t := 530589, hrt := by decide, hc1 := Block47872.hc1585799, hpExp := Block47872.hpExp585799, ht := by decide },
  { original := ⟨47983, by norm_num⟩, p := 585799, hp := Block47872.hp585799, r := 345415, t := 538717, hrt := by decide, hc1 := Block47872.hc1585799, hpExp := Block47872.hpExp585799, ht := by decide },
  { original := ⟨47984, by norm_num⟩, p := 585799, hp := Block47872.hp585799, r := 541544, t := 102292, hrt := by decide, hc1 := Block47872.hc1585799, hpExp := Block47872.hpExp585799, ht := by decide },
  { original := ⟨47985, by norm_num⟩, p := 585839, hp := Block47872.hp585839, r := 382184, t := 415536, hrt := by decide, hc1 := Block47872.hc1585839, hpExp := Block47872.hpExp585839, ht := by decide },
  { original := ⟨47986, by norm_num⟩, p := 585841, hp := Block47872.hp585841, r := 309830, t := 462705, hrt := by decide, hc1 := Block47872.hc1585841, hpExp := Block47872.hpExp585841, ht := by decide },
  { original := ⟨47987, by norm_num⟩, p := 585863, hp := Block47872.hp585863, r := 290574, t := 387565, hrt := by decide, hc1 := Block47872.hc1585863, hpExp := Block47872.hpExp585863, ht := by decide },
  { original := ⟨47988, by norm_num⟩, p := 585877, hp := Block47872.hp585877, r := 287623, t := 466676, hrt := by decide, hc1 := Block47872.hc1585877, hpExp := Block47872.hpExp585877, ht := by decide },
  { original := ⟨47989, by norm_num⟩, p := 585881, hp := Block47872.hp585881, r := 177905, t := 86722, hrt := by decide, hc1 := Block47872.hc1585881, hpExp := Block47872.hpExp585881, ht := by decide },
  { original := ⟨47990, by norm_num⟩, p := 585883, hp := Block47872.hp585883, r := 127875, t := 120674, hrt := by decide, hc1 := Block47872.hc1585883, hpExp := Block47872.hpExp585883, ht := by decide },
  { original := ⟨47991, by norm_num⟩, p := 585899, hp := Block47872.hp585899, r := 479819, t := 232919, hrt := by decide, hc1 := Block47872.hc1585899, hpExp := Block47872.hpExp585899, ht := by decide },
  { original := ⟨47992, by norm_num⟩, p := 585911, hp := Block47872.hp585911, r := 258709, t := 582690, hrt := by decide, hc1 := Block47872.hc1585911, hpExp := Block47872.hpExp585911, ht := by decide },
  { original := ⟨47993, by norm_num⟩, p := 585913, hp := Block47872.hp585913, r := 88625, t := 541896, hrt := by decide, hc1 := Block47872.hc1585913, hpExp := Block47872.hpExp585913, ht := by decide },
  { original := ⟨47994, by norm_num⟩, p := 585913, hp := Block47872.hp585913, r := 204593, t := 362501, hrt := by decide, hc1 := Block47872.hc1585913, hpExp := Block47872.hpExp585913, ht := by decide },
  { original := ⟨47995, by norm_num⟩, p := 585913, hp := Block47872.hp585913, r := 211812, t := 267429, hrt := by decide, hc1 := Block47872.hc1585913, hpExp := Block47872.hpExp585913, ht := by decide },
  { original := ⟨47996, by norm_num⟩, p := 585917, hp := Block47872.hp585917, r := 141690, t := 237844, hrt := by decide, hc1 := Block47872.hc1585917, hpExp := Block47872.hpExp585917, ht := by decide },
  { original := ⟨47997, by norm_num⟩, p := 585919, hp := Block47872.hp585919, r := 449277, t := 17448, hrt := by decide, hc1 := Block47872.hc1585919, hpExp := Block47872.hpExp585919, ht := by decide },
  { original := ⟨47998, by norm_num⟩, p := 585953, hp := Block47872.hp585953, r := 437964, t := 285678, hrt := by decide, hc1 := Block47872.hc1585953, hpExp := Block47872.hpExp585953, ht := by decide },
  { original := ⟨47999, by norm_num⟩, p := 585989, hp := Block47872.hp585989, r := 45059, t := 389154, hrt := by decide, hc1 := Block47872.hc1585989, hpExp := Block47872.hpExp585989, ht := by decide },
  { original := ⟨48000, by norm_num⟩, p := 585997, hp := Block47872.hp585997, r := 396642, t := 68937, hrt := by decide, hc1 := Block47872.hc1585997, hpExp := Block47872.hpExp585997, ht := by decide },
  { original := ⟨48001, by norm_num⟩, p := 586037, hp := Block47872.hp586037, r := 343552, t := 62733, hrt := by decide, hc1 := Block47872.hc1586037, hpExp := Block47872.hpExp586037, ht := by decide },
  { original := ⟨48002, by norm_num⟩, p := 586037, hp := Block47872.hp586037, r := 349927, t := 146047, hrt := by decide, hc1 := Block47872.hc1586037, hpExp := Block47872.hpExp586037, ht := by decide },
  { original := ⟨48003, by norm_num⟩, p := 586037, hp := Block47872.hp586037, r := 351173, t := 377257, hrt := by decide, hc1 := Block47872.hc1586037, hpExp := Block47872.hpExp586037, ht := by decide },
  { original := ⟨48004, by norm_num⟩, p := 586057, hp := Block47872.hp586057, r := 99284, t := 213012, hrt := by decide, hc1 := Block47872.hc1586057, hpExp := Block47872.hpExp586057, ht := by decide },
  { original := ⟨48005, by norm_num⟩, p := 586067, hp := Block47872.hp586067, r := 318067, t := 142477, hrt := by decide, hc1 := Block47872.hc1586067, hpExp := Block47872.hpExp586067, ht := by decide },
  { original := ⟨48006, by norm_num⟩, p := 586073, hp := Block47872.hp586073, r := 82315, t := 266093, hrt := by decide, hc1 := Block47872.hc1586073, hpExp := Block47872.hpExp586073, ht := by decide },
  { original := ⟨48007, by norm_num⟩, p := 586087, hp := Block47872.hp586087, r := 278546, t := 119650, hrt := by decide, hc1 := Block47872.hc1586087, hpExp := Block47872.hpExp586087, ht := by decide },
  { original := ⟨48008, by norm_num⟩, p := 586087, hp := Block47872.hp586087, r := 390785, t := 227383, hrt := by decide, hc1 := Block47872.hc1586087, hpExp := Block47872.hpExp586087, ht := by decide },
  { original := ⟨48009, by norm_num⟩, p := 586087, hp := Block47872.hp586087, r := 399729, t := 239054, hrt := by decide, hc1 := Block47872.hc1586087, hpExp := Block47872.hpExp586087, ht := by decide },
  { original := ⟨48010, by norm_num⟩, p := 586111, hp := Block47872.hp586111, r := 528978, t := 383666, hrt := by decide, hc1 := Block47872.hc1586111, hpExp := Block47872.hpExp586111, ht := by decide },
  { original := ⟨48011, by norm_num⟩, p := 586121, hp := Block47872.hp586121, r := 100372, t := 255081, hrt := by decide, hc1 := Block47872.hc1586121, hpExp := Block47872.hpExp586121, ht := by decide },
  { original := ⟨48012, by norm_num⟩, p := 586123, hp := Block47872.hp586123, r := 576238, t := 556972, hrt := by decide, hc1 := Block47872.hc1586123, hpExp := Block47872.hpExp586123, ht := by decide },
  { original := ⟨48013, by norm_num⟩, p := 586129, hp := Block47872.hp586129, r := 521691, t := 234886, hrt := by decide, hc1 := Block47872.hc1586129, hpExp := Block47872.hpExp586129, ht := by decide },
  { original := ⟨48014, by norm_num⟩, p := 586139, hp := Block47872.hp586139, r := 7811, t := 358705, hrt := by decide, hc1 := Block47872.hc1586139, hpExp := Block47872.hpExp586139, ht := by decide },
  { original := ⟨48015, by norm_num⟩, p := 586153, hp := Block47872.hp586153, r := 491051, t := 340214, hrt := by decide, hc1 := Block47872.hc1586153, hpExp := Block47872.hpExp586153, ht := by decide },
  { original := ⟨48016, by norm_num⟩, p := 586213, hp := Block47872.hp586213, r := 190994, t := 96943, hrt := by decide, hc1 := Block47872.hc1586213, hpExp := Block47872.hpExp586213, ht := by decide },
  { original := ⟨48017, by norm_num⟩, p := 586213, hp := Block47872.hp586213, r := 328311, t := 178382, hrt := by decide, hc1 := Block47872.hc1586213, hpExp := Block47872.hpExp586213, ht := by decide },
  { original := ⟨48018, by norm_num⟩, p := 586213, hp := Block47872.hp586213, r := 525410, t := 310888, hrt := by decide, hc1 := Block47872.hc1586213, hpExp := Block47872.hpExp586213, ht := by decide },
  { original := ⟨48019, by norm_num⟩, p := 586237, hp := Block47872.hp586237, r := 302238, t := 380205, hrt := by decide, hc1 := Block47872.hc1586237, hpExp := Block47872.hpExp586237, ht := by decide },
  { original := ⟨48020, by norm_num⟩, p := 586273, hp := Block47872.hp586273, r := 122479, t := 109263, hrt := by decide, hc1 := Block47872.hc1586273, hpExp := Block47872.hpExp586273, ht := by decide },
  { original := ⟨48021, by norm_num⟩, p := 586277, hp := Block47872.hp586277, r := 442228, t := 170815, hrt := by decide, hc1 := Block47872.hc1586277, hpExp := Block47872.hpExp586277, ht := by decide },
  { original := ⟨48022, by norm_num⟩, p := 586277, hp := Block47872.hp586277, r := 496134, t := 458423, hrt := by decide, hc1 := Block47872.hc1586277, hpExp := Block47872.hpExp586277, ht := by decide },
  { original := ⟨48023, by norm_num⟩, p := 586277, hp := Block47872.hp586277, r := 566672, t := 543316, hrt := by decide, hc1 := Block47872.hc1586277, hpExp := Block47872.hpExp586277, ht := by decide },
  { original := ⟨48024, by norm_num⟩, p := 586301, hp := Block47872.hp586301, r := 385832, t := 295268, hrt := by decide, hc1 := Block47872.hc1586301, hpExp := Block47872.hpExp586301, ht := by decide },
  { original := ⟨48025, by norm_num⟩, p := 586319, hp := Block47872.hp586319, r := 16540, t := 538056, hrt := by decide, hc1 := Block47872.hc1586319, hpExp := Block47872.hpExp586319, ht := by decide },
  { original := ⟨48026, by norm_num⟩, p := 586349, hp := Block47872.hp586349, r := 368207, t := 224957, hrt := by decide, hc1 := Block47872.hc1586349, hpExp := Block47872.hpExp586349, ht := by decide },
  { original := ⟨48027, by norm_num⟩, p := 586361, hp := Block47872.hp586361, r := 411004, t := 332405, hrt := by decide, hc1 := Block47872.hc1586361, hpExp := Block47872.hpExp586361, ht := by decide },
  { original := ⟨48028, by norm_num⟩, p := 586361, hp := Block47872.hp586361, r := 467272, t := 475490, hrt := by decide, hc1 := Block47872.hc1586361, hpExp := Block47872.hpExp586361, ht := by decide },
  { original := ⟨48029, by norm_num⟩, p := 586361, hp := Block47872.hp586361, r := 535543, t := 364827, hrt := by decide, hc1 := Block47872.hc1586361, hpExp := Block47872.hpExp586361, ht := by decide },
  { original := ⟨48030, by norm_num⟩, p := 586367, hp := Block47872.hp586367, r := 181290, t := 385919, hrt := by decide, hc1 := Block47872.hc1586367, hpExp := Block47872.hpExp586367, ht := by decide },
  { original := ⟨48031, by norm_num⟩, p := 586387, hp := Block47872.hp586387, r := 233981, t := 14085, hrt := by decide, hc1 := Block47872.hc1586387, hpExp := Block47872.hpExp586387, ht := by decide },
  { original := ⟨48032, by norm_num⟩, p := 586403, hp := Block47872.hp586403, r := 358731, t := 55533, hrt := by decide, hc1 := Block47872.hc1586403, hpExp := Block47872.hpExp586403, ht := by decide },
  { original := ⟨48033, by norm_num⟩, p := 586429, hp := Block47872.hp586429, r := 350584, t := 338889, hrt := by decide, hc1 := Block47872.hc1586429, hpExp := Block47872.hpExp586429, ht := by decide },
  { original := ⟨48034, by norm_num⟩, p := 586433, hp := Block47872.hp586433, r := 473302, t := 402054, hrt := by decide, hc1 := Block47872.hc1586433, hpExp := Block47872.hpExp586433, ht := by decide },
  { original := ⟨48035, by norm_num⟩, p := 586459, hp := Block47872.hp586459, r := 506909, t := 183716, hrt := by decide, hc1 := Block47872.hc1586459, hpExp := Block47872.hpExp586459, ht := by decide },
  { original := ⟨48036, by norm_num⟩, p := 586463, hp := Block47872.hp586463, r := 359959, t := 539618, hrt := by decide, hc1 := Block47872.hc1586463, hpExp := Block47872.hpExp586463, ht := by decide },
  { original := ⟨48037, by norm_num⟩, p := 586471, hp := Block47872.hp586471, r := 397140, t := 576194, hrt := by decide, hc1 := Block47872.hc1586471, hpExp := Block47872.hpExp586471, ht := by decide },
  { original := ⟨48038, by norm_num⟩, p := 586493, hp := Block47872.hp586493, r := 339962, t := 204386, hrt := by decide, hc1 := Block47872.hc1586493, hpExp := Block47872.hpExp586493, ht := by decide },
  { original := ⟨48039, by norm_num⟩, p := 586541, hp := Block47872.hp586541, r := 134224, t := 220319, hrt := by decide, hc1 := Block47872.hc1586541, hpExp := Block47872.hpExp586541, ht := by decide },
  { original := ⟨48040, by norm_num⟩, p := 586567, hp := Block47872.hp586567, r := 176836, t := 584366, hrt := by decide, hc1 := Block47872.hc1586567, hpExp := Block47872.hpExp586567, ht := by decide },
  { original := ⟨48041, by norm_num⟩, p := 586567, hp := Block47872.hp586567, r := 221208, t := 300765, hrt := by decide, hc1 := Block47872.hc1586567, hpExp := Block47872.hpExp586567, ht := by decide },
  { original := ⟨48042, by norm_num⟩, p := 586567, hp := Block47872.hp586567, r := 477407, t := 288003, hrt := by decide, hc1 := Block47872.hc1586567, hpExp := Block47872.hpExp586567, ht := by decide },
  { original := ⟨48043, by norm_num⟩, p := 586577, hp := Block47872.hp586577, r := 237519, t := 75318, hrt := by decide, hc1 := Block47872.hc1586577, hpExp := Block47872.hpExp586577, ht := by decide },
  { original := ⟨48044, by norm_num⟩, p := 586577, hp := Block47872.hp586577, r := 470282, t := 49141, hrt := by decide, hc1 := Block47872.hc1586577, hpExp := Block47872.hpExp586577, ht := by decide },
  { original := ⟨48045, by norm_num⟩, p := 586577, hp := Block47872.hp586577, r := 508291, t := 462118, hrt := by decide, hc1 := Block47872.hc1586577, hpExp := Block47872.hpExp586577, ht := by decide },
  { original := ⟨48046, by norm_num⟩, p := 586589, hp := Block47872.hp586589, r := 567459, t := 226355, hrt := by decide, hc1 := Block47872.hc1586589, hpExp := Block47872.hpExp586589, ht := by decide },
  { original := ⟨48047, by norm_num⟩, p := 586603, hp := Block47872.hp586603, r := 49917, t := 509657, hrt := by decide, hc1 := Block47872.hc1586603, hpExp := Block47872.hpExp586603, ht := by decide },
  { original := ⟨48048, by norm_num⟩, p := 586603, hp := Block47872.hp586603, r := 161689, t := 29861, hrt := by decide, hc1 := Block47872.hc1586603, hpExp := Block47872.hpExp586603, ht := by decide },
  { original := ⟨48049, by norm_num⟩, p := 586603, hp := Block47872.hp586603, r := 358517, t := 47085, hrt := by decide, hc1 := Block47872.hc1586603, hpExp := Block47872.hpExp586603, ht := by decide },
  { original := ⟨48050, by norm_num⟩, p := 586609, hp := Block47872.hp586609, r := 100957, t := 184659, hrt := by decide, hc1 := Block47872.hc1586609, hpExp := Block47872.hpExp586609, ht := by decide },
  { original := ⟨48051, by norm_num⟩, p := 586627, hp := Block47872.hp586627, r := 19577, t := 586074, hrt := by decide, hc1 := Block47872.hc1586627, hpExp := Block47872.hpExp586627, ht := by decide },
  { original := ⟨48052, by norm_num⟩, p := 586627, hp := Block47872.hp586627, r := 157875, t := 206628, hrt := by decide, hc1 := Block47872.hc1586627, hpExp := Block47872.hpExp586627, ht := by decide },
  { original := ⟨48053, by norm_num⟩, p := 586627, hp := Block47872.hp586627, r := 470919, t := 380552, hrt := by decide, hc1 := Block47872.hc1586627, hpExp := Block47872.hpExp586627, ht := by decide },
  { original := ⟨48054, by norm_num⟩, p := 586633, hp := Block47872.hp586633, r := 102269, t := 434843, hrt := by decide, hc1 := Block47872.hc1586633, hpExp := Block47872.hpExp586633, ht := by decide },
  { original := ⟨48055, by norm_num⟩, p := 586667, hp := Block47872.hp586667, r := 400029, t := 240716, hrt := by decide, hc1 := Block47872.hc1586667, hpExp := Block47872.hpExp586667, ht := by decide },
  { original := ⟨48056, by norm_num⟩, p := 586667, hp := Block47872.hp586667, r := 486217, t := 34168, hrt := by decide, hc1 := Block47872.hc1586667, hpExp := Block47872.hpExp586667, ht := by decide },
  { original := ⟨48057, by norm_num⟩, p := 586667, hp := Block47872.hp586667, r := 529388, t := 311783, hrt := by decide, hc1 := Block47872.hc1586667, hpExp := Block47872.hpExp586667, ht := by decide },
  { original := ⟨48058, by norm_num⟩, p := 586679, hp := Block47872.hp586679, r := 230860, t := 324195, hrt := by decide, hc1 := Block47872.hc1586679, hpExp := Block47872.hpExp586679, ht := by decide },
  { original := ⟨48059, by norm_num⟩, p := 586679, hp := Block47872.hp586679, r := 415386, t := 363583, hrt := by decide, hc1 := Block47872.hc1586679, hpExp := Block47872.hpExp586679, ht := by decide },
  { original := ⟨48060, by norm_num⟩, p := 586679, hp := Block47872.hp586679, r := 533551, t := 485580, hrt := by decide, hc1 := Block47872.hc1586679, hpExp := Block47872.hpExp586679, ht := by decide },
  { original := ⟨48061, by norm_num⟩, p := 586723, hp := Block47872.hp586723, r := 187687, t := 180142, hrt := by decide, hc1 := Block47872.hc1586723, hpExp := Block47872.hpExp586723, ht := by decide },
  { original := ⟨48062, by norm_num⟩, p := 586741, hp := Block47872.hp586741, r := 225613, t := 160826, hrt := by decide, hc1 := Block47872.hc1586741, hpExp := Block47872.hpExp586741, ht := by decide },
  { original := ⟨48063, by norm_num⟩, p := 586769, hp := Block47872.hp586769, r := 485935, t := 234303, hrt := by decide, hc1 := Block47872.hc1586769, hpExp := Block47872.hpExp586769, ht := by decide },
  { original := ⟨48064, by norm_num⟩, p := 586787, hp := Block47872.hp586787, r := 281872, t := 489507, hrt := by decide, hc1 := Block47872.hc1586787, hpExp := Block47872.hpExp586787, ht := by decide },
  { original := ⟨48065, by norm_num⟩, p := 586813, hp := Block47872.hp586813, r := 297871, t := 231733, hrt := by decide, hc1 := Block47872.hc1586813, hpExp := Block47872.hpExp586813, ht := by decide },
  { original := ⟨48066, by norm_num⟩, p := 586819, hp := Block47872.hp586819, r := 136269, t := 151305, hrt := by decide, hc1 := Block47872.hc1586819, hpExp := Block47872.hpExp586819, ht := by decide },
  { original := ⟨48067, by norm_num⟩, p := 586819, hp := Block47872.hp586819, r := 226674, t := 479807, hrt := by decide, hc1 := Block47872.hc1586819, hpExp := Block47872.hpExp586819, ht := by decide },
  { original := ⟨48068, by norm_num⟩, p := 586819, hp := Block47872.hp586819, r := 474536, t := 542526, hrt := by decide, hc1 := Block47872.hc1586819, hpExp := Block47872.hpExp586819, ht := by decide },
  { original := ⟨48069, by norm_num⟩, p := 586871, hp := Block47872.hp586871, r := 27836, t := 561081, hrt := by decide, hc1 := Block47872.hc1586871, hpExp := Block47872.hpExp586871, ht := by decide },
  { original := ⟨48070, by norm_num⟩, p := 586871, hp := Block47872.hp586871, r := 194259, t := 267412, hrt := by decide, hc1 := Block47872.hc1586871, hpExp := Block47872.hpExp586871, ht := by decide },
  { original := ⟨48071, by norm_num⟩, p := 586871, hp := Block47872.hp586871, r := 292865, t := 345249, hrt := by decide, hc1 := Block47872.hc1586871, hpExp := Block47872.hpExp586871, ht := by decide },
  { original := ⟨48072, by norm_num⟩, p := 586903, hp := Block47872.hp586903, r := 264796, t := 284954, hrt := by decide, hc1 := Block47872.hc1586903, hpExp := Block47872.hpExp586903, ht := by decide },
  { original := ⟨48073, by norm_num⟩, p := 586909, hp := Block47872.hp586909, r := 117008, t := 567265, hrt := by decide, hc1 := Block47872.hc1586909, hpExp := Block47872.hpExp586909, ht := by decide },
  { original := ⟨48074, by norm_num⟩, p := 586921, hp := Block47872.hp586921, r := 535025, t := 199862, hrt := by decide, hc1 := Block47872.hc1586921, hpExp := Block47872.hpExp586921, ht := by decide },
  { original := ⟨48075, by norm_num⟩, p := 586933, hp := Block47872.hp586933, r := 312179, t := 233022, hrt := by decide, hc1 := Block47872.hc1586933, hpExp := Block47872.hpExp586933, ht := by decide },
  { original := ⟨48076, by norm_num⟩, p := 586951, hp := Block47872.hp586951, r := 21383, t := 147525, hrt := by decide, hc1 := Block47872.hc1586951, hpExp := Block47872.hpExp586951, ht := by decide },
  { original := ⟨48077, by norm_num⟩, p := 586973, hp := Block47872.hp586973, r := 548278, t := 184467, hrt := by decide, hc1 := Block47872.hc1586973, hpExp := Block47872.hpExp586973, ht := by decide },
  { original := ⟨48078, by norm_num⟩, p := 586979, hp := Block47872.hp586979, r := 381473, t := 483598, hrt := by decide, hc1 := Block47872.hc1586979, hpExp := Block47872.hpExp586979, ht := by decide },
  { original := ⟨48079, by norm_num⟩, p := 586981, hp := Block47872.hp586981, r := 211541, t := 507565, hrt := by decide, hc1 := Block47872.hc1586981, hpExp := Block47872.hpExp586981, ht := by decide },
  { original := ⟨48080, by norm_num⟩, p := 586981, hp := Block47872.hp586981, r := 400830, t := 46923, hrt := by decide, hc1 := Block47872.hc1586981, hpExp := Block47872.hpExp586981, ht := by decide },
  { original := ⟨48081, by norm_num⟩, p := 586981, hp := Block47872.hp586981, r := 539681, t := 32493, hrt := by decide, hc1 := Block47872.hc1586981, hpExp := Block47872.hpExp586981, ht := by decide },
  { original := ⟨48082, by norm_num⟩, p := 587017, hp := Block47872.hp587017, r := 108798, t := 245656, hrt := by decide, hc1 := Block47872.hc1587017, hpExp := Block47872.hpExp587017, ht := by decide },
  { original := ⟨48083, by norm_num⟩, p := 587021, hp := Block47872.hp587021, r := 22991, t := 423922, hrt := by decide, hc1 := Block47872.hc1587021, hpExp := Block47872.hpExp587021, ht := by decide },
  { original := ⟨48084, by norm_num⟩, p := 587051, hp := Block47872.hp587051, r := 371915, t := 352794, hrt := by decide, hc1 := Block47872.hc1587051, hpExp := Block47872.hpExp587051, ht := by decide },
  { original := ⟨48085, by norm_num⟩, p := 587051, hp := Block47872.hp587051, r := 472463, t := 555030, hrt := by decide, hc1 := Block47872.hc1587051, hpExp := Block47872.hpExp587051, ht := by decide },
  { original := ⟨48086, by norm_num⟩, p := 587051, hp := Block47872.hp587051, r := 570472, t := 266278, hrt := by decide, hc1 := Block47872.hc1587051, hpExp := Block47872.hpExp587051, ht := by decide },
  { original := ⟨48087, by norm_num⟩, p := 587053, hp := Block47872.hp587053, r := 490620, t := 191627, hrt := by decide, hc1 := Block47872.hc1587053, hpExp := Block47872.hpExp587053, ht := by decide },
  { original := ⟨48088, by norm_num⟩, p := 587057, hp := Block47872.hp587057, r := 402417, t := 308114, hrt := by decide, hc1 := Block47872.hc1587057, hpExp := Block47872.hpExp587057, ht := by decide },
  { original := ⟨48089, by norm_num⟩, p := 587063, hp := Block47872.hp587063, r := 183205, t := 9334, hrt := by decide, hc1 := Block47872.hc1587063, hpExp := Block47872.hpExp587063, ht := by decide },
  { original := ⟨48090, by norm_num⟩, p := 587087, hp := Block47872.hp587087, r := 575688, t := 359186, hrt := by decide, hc1 := Block47872.hc1587087, hpExp := Block47872.hpExp587087, ht := by decide },
  { original := ⟨48091, by norm_num⟩, p := 587101, hp := Block47872.hp587101, r := 232876, t := 98156, hrt := by decide, hc1 := Block47872.hc1587101, hpExp := Block47872.hpExp587101, ht := by decide },
  { original := ⟨48092, by norm_num⟩, p := 587107, hp := Block47872.hp587107, r := 421974, t := 398050, hrt := by decide, hc1 := Block47872.hc1587107, hpExp := Block47872.hpExp587107, ht := by decide },
  { original := ⟨48093, by norm_num⟩, p := 587131, hp := Block47872.hp587131, r := 436967, t := 440146, hrt := by decide, hc1 := Block47872.hc1587131, hpExp := Block47872.hpExp587131, ht := by decide },
  { original := ⟨48094, by norm_num⟩, p := 587137, hp := Block47872.hp587137, r := 379927, t := 270710, hrt := by decide, hc1 := Block47872.hc1587137, hpExp := Block47872.hpExp587137, ht := by decide },
  { original := ⟨48095, by norm_num⟩, p := 587143, hp := Block47872.hp587143, r := 340492, t := 248640, hrt := by decide, hc1 := Block47872.hc1587143, hpExp := Block47872.hpExp587143, ht := by decide },
  { original := ⟨48096, by norm_num⟩, p := 587173, hp := Block47872.hp587173, r := 175832, t := 513234, hrt := by decide, hc1 := Block47872.hc1587173, hpExp := Block47872.hpExp587173, ht := by decide },
  { original := ⟨48097, by norm_num⟩, p := 587173, hp := Block47872.hp587173, r := 184201, t := 489692, hrt := by decide, hc1 := Block47872.hc1587173, hpExp := Block47872.hpExp587173, ht := by decide },
  { original := ⟨48098, by norm_num⟩, p := 587173, hp := Block47872.hp587173, r := 442005, t := 171420, hrt := by decide, hc1 := Block47872.hc1587173, hpExp := Block47872.hpExp587173, ht := by decide },
  { original := ⟨48099, by norm_num⟩, p := 587179, hp := Block47872.hp587179, r := 558673, t := 370707, hrt := by decide, hc1 := Block47872.hc1587179, hpExp := Block47872.hpExp587179, ht := by decide },
  { original := ⟨48100, by norm_num⟩, p := 587201, hp := Block47872.hp587201, r := 362343, t := 196723, hrt := by decide, hc1 := Block47872.hc1587201, hpExp := Block47872.hpExp587201, ht := by decide },
  { original := ⟨48101, by norm_num⟩, p := 587263, hp := Block47872.hp587263, r := 108916, t := 271796, hrt := by decide, hc1 := Block47872.hc1587263, hpExp := Block47872.hpExp587263, ht := by decide },
  { original := ⟨48102, by norm_num⟩, p := 587263, hp := Block47872.hp587263, r := 441967, t := 126724, hrt := by decide, hc1 := Block47872.hc1587263, hpExp := Block47872.hpExp587263, ht := by decide },
  { original := ⟨48103, by norm_num⟩, p := 587263, hp := Block47872.hp587263, r := 539876, t := 188743, hrt := by decide, hc1 := Block47872.hc1587263, hpExp := Block47872.hpExp587263, ht := by decide },
  { original := ⟨48104, by norm_num⟩, p := 587269, hp := Block47872.hp587269, r := 190691, t := 59079, hrt := by decide, hc1 := Block47872.hc1587269, hpExp := Block47872.hpExp587269, ht := by decide },
  { original := ⟨48105, by norm_num⟩, p := 587287, hp := Block47872.hp587287, r := 224632, t := 409331, hrt := by decide, hc1 := Block47872.hc1587287, hpExp := Block47872.hpExp587287, ht := by decide },
  { original := ⟨48106, by norm_num⟩, p := 587303, hp := Block47872.hp587303, r := 349147, t := 382280, hrt := by decide, hc1 := Block47872.hc1587303, hpExp := Block47872.hpExp587303, ht := by decide },
  { original := ⟨48107, by norm_num⟩, p := 587371, hp := Block47872.hp587371, r := 272117, t := 521977, hrt := by decide, hc1 := Block47872.hc1587371, hpExp := Block47872.hpExp587371, ht := by decide },
  { original := ⟨48108, by norm_num⟩, p := 587381, hp := Block47872.hp587381, r := 308780, t := 452940, hrt := by decide, hc1 := Block47872.hc1587381, hpExp := Block47872.hpExp587381, ht := by decide },
  { original := ⟨48109, by norm_num⟩, p := 587387, hp := Block47872.hp587387, r := 538766, t := 93297, hrt := by decide, hc1 := Block47872.hc1587387, hpExp := Block47872.hpExp587387, ht := by decide },
  { original := ⟨48110, by norm_num⟩, p := 587417, hp := Block47872.hp587417, r := 470397, t := 444338, hrt := by decide, hc1 := Block47872.hc1587417, hpExp := Block47872.hpExp587417, ht := by decide },
  { original := ⟨48111, by norm_num⟩, p := 587429, hp := Block47872.hp587429, r := 277706, t := 37322, hrt := by decide, hc1 := Block47872.hc1587429, hpExp := Block47872.hpExp587429, ht := by decide },
  { original := ⟨48112, by norm_num⟩, p := 587467, hp := Block47872.hp587467, r := 107523, t := 462744, hrt := by decide, hc1 := Block47872.hc1587467, hpExp := Block47872.hpExp587467, ht := by decide },
  { original := ⟨48113, by norm_num⟩, p := 587467, hp := Block47872.hp587467, r := 364503, t := 476593, hrt := by decide, hc1 := Block47872.hc1587467, hpExp := Block47872.hpExp587467, ht := by decide },
  { original := ⟨48114, by norm_num⟩, p := 587467, hp := Block47872.hp587467, r := 542213, t := 235597, hrt := by decide, hc1 := Block47872.hc1587467, hpExp := Block47872.hpExp587467, ht := by decide },
  { original := ⟨48115, by norm_num⟩, p := 587473, hp := Block47872.hp587473, r := 584557, t := 520336, hrt := by decide, hc1 := Block47872.hc1587473, hpExp := Block47872.hpExp587473, ht := by decide },
  { original := ⟨48116, by norm_num⟩, p := 587497, hp := Block47872.hp587497, r := 452613, t := 294574, hrt := by decide, hc1 := Block47872.hc1587497, hpExp := Block47872.hpExp587497, ht := by decide },
  { original := ⟨48117, by norm_num⟩, p := 587513, hp := Block47872.hp587513, r := 4546, t := 536182, hrt := by decide, hc1 := Block47872.hc1587513, hpExp := Block47872.hpExp587513, ht := by decide },
  { original := ⟨48118, by norm_num⟩, p := 587539, hp := Block47872.hp587539, r := 223091, t := 428754, hrt := by decide, hc1 := Block47872.hc1587539, hpExp := Block47872.hpExp587539, ht := by decide },
  { original := ⟨48119, by norm_num⟩, p := 587599, hp := Block47872.hp587599, r := 19805, t := 154866, hrt := by decide, hc1 := Block47872.hc1587599, hpExp := Block47872.hpExp587599, ht := by decide },
  { original := ⟨48120, by norm_num⟩, p := 587599, hp := Block47872.hp587599, r := 200953, t := 136225, hrt := by decide, hc1 := Block47872.hc1587599, hpExp := Block47872.hpExp587599, ht := by decide },
  { original := ⟨48121, by norm_num⟩, p := 587599, hp := Block47872.hp587599, r := 299684, t := 296508, hrt := by decide, hc1 := Block47872.hc1587599, hpExp := Block47872.hpExp587599, ht := by decide },
  { original := ⟨48122, by norm_num⟩, p := 587603, hp := Block47872.hp587603, r := 12800, t := 573186, hrt := by decide, hc1 := Block47872.hc1587603, hpExp := Block47872.hpExp587603, ht := by decide },
  { original := ⟨48123, by norm_num⟩, p := 587603, hp := Block47872.hp587603, r := 313324, t := 318107, hrt := by decide, hc1 := Block47872.hc1587603, hpExp := Block47872.hpExp587603, ht := by decide },
  { original := ⟨48124, by norm_num⟩, p := 587603, hp := Block47872.hp587603, r := 552080, t := 283913, hrt := by decide, hc1 := Block47872.hc1587603, hpExp := Block47872.hpExp587603, ht := by decide },
  { original := ⟨48125, by norm_num⟩, p := 587617, hp := Block47872.hp587617, r := 9150, t := 68370, hrt := by decide, hc1 := Block47872.hc1587617, hpExp := Block47872.hpExp587617, ht := by decide },
  { original := ⟨48126, by norm_num⟩, p := 587621, hp := Block47872.hp587621, r := 14719, t := 141937, hrt := by decide, hc1 := Block47872.hc1587621, hpExp := Block47872.hpExp587621, ht := by decide },
  { original := ⟨48127, by norm_num⟩, p := 587621, hp := Block47872.hp587621, r := 97768, t := 488500, hrt := by decide, hc1 := Block47872.hc1587621, hpExp := Block47872.hpExp587621, ht := by decide },
  { original := ⟨48128, by norm_num⟩, p := 587621, hp := Block47872.hp587621, r := 496024, t := 544805, hrt := by decide, hc1 := Block47872.hc1587621, hpExp := Block47872.hpExp587621, ht := by decide },
  { original := ⟨48129, by norm_num⟩, p := 587623, hp := Block47872.hp587623, r := 314665, t := 541938, hrt := by decide, hc1 := Block47872.hc1587623, hpExp := Block47872.hpExp587623, ht := by decide },
  { original := ⟨48130, by norm_num⟩, p := 587623, hp := Block47872.hp587623, r := 369688, t := 496475, hrt := by decide, hc1 := Block47872.hc1587623, hpExp := Block47872.hpExp587623, ht := by decide },
  { original := ⟨48131, by norm_num⟩, p := 587623, hp := Block47872.hp587623, r := 569948, t := 136833, hrt := by decide, hc1 := Block47872.hc1587623, hpExp := Block47872.hpExp587623, ht := by decide },
  { original := ⟨48132, by norm_num⟩, p := 587633, hp := Block47872.hp587633, r := 99531, t := 189649, hrt := by decide, hc1 := Block47872.hc1587633, hpExp := Block47872.hpExp587633, ht := by decide },
  { original := ⟨48133, by norm_num⟩, p := 587659, hp := Block47872.hp587659, r := 513373, t := 264930, hrt := by decide, hc1 := Block47872.hc1587659, hpExp := Block47872.hpExp587659, ht := by decide },
  { original := ⟨48134, by norm_num⟩, p := 587669, hp := Block47872.hp587669, r := 184482, t := 525376, hrt := by decide, hc1 := Block47872.hc1587669, hpExp := Block47872.hpExp587669, ht := by decide },
  { original := ⟨48135, by norm_num⟩, p := 587677, hp := Block47872.hp587677, r := 379162, t := 301964, hrt := by decide, hc1 := Block47872.hc1587677, hpExp := Block47872.hpExp587677, ht := by decide },
  { original := ⟨48136, by norm_num⟩, p := 587687, hp := Block47872.hp587687, r := 370359, t := 80431, hrt := by decide, hc1 := Block47872.hc1587687, hpExp := Block47872.hpExp587687, ht := by decide },
  { original := ⟨48137, by norm_num⟩, p := 587711, hp := Block47872.hp587711, r := 215908, t := 526422, hrt := by decide, hc1 := Block47872.hc1587711, hpExp := Block47872.hpExp587711, ht := by decide },
  { original := ⟨48138, by norm_num⟩, p := 587711, hp := Block47872.hp587711, r := 471757, t := 207290, hrt := by decide, hc1 := Block47872.hc1587711, hpExp := Block47872.hpExp587711, ht := by decide },
  { original := ⟨48139, by norm_num⟩, p := 587711, hp := Block47872.hp587711, r := 580797, t := 441710, hrt := by decide, hc1 := Block47872.hc1587711, hpExp := Block47872.hpExp587711, ht := by decide },
  { original := ⟨48140, by norm_num⟩, p := 587731, hp := Block47872.hp587731, r := 45090, t := 319196, hrt := by decide, hc1 := Block47872.hc1587731, hpExp := Block47872.hpExp587731, ht := by decide },
  { original := ⟨48141, by norm_num⟩, p := 587737, hp := Block47872.hp587737, r := 166032, t := 236145, hrt := by decide, hc1 := Block47872.hc1587737, hpExp := Block47872.hpExp587737, ht := by decide },
  { original := ⟨48142, by norm_num⟩, p := 587747, hp := Block47872.hp587747, r := 455390, t := 546162, hrt := by decide, hc1 := Block47872.hc1587747, hpExp := Block47872.hpExp587747, ht := by decide },
  { original := ⟨48143, by norm_num⟩, p := 587749, hp := Block47872.hp587749, r := 565489, t := 98620, hrt := by decide, hc1 := Block47872.hc1587749, hpExp := Block47872.hpExp587749, ht := by decide },
  { original := ⟨48144, by norm_num⟩, p := 587753, hp := Block47872.hp587753, r := 42514, t := 76684, hrt := by decide, hc1 := Block47872.hc1587753, hpExp := Block47872.hpExp587753, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime47872 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert47872 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert47872_original : CertSeq 47872 cert47872 := by intro i; fin_cases i <;> rfl

theorem cert47872_rawRoot (i : Fin 256) : rawEval (cert47872 i).p (cert47872 i).r = 0 := by
  exact cert_rawRoot (cert47872 i)

@[simp] theorem prime47872_absNorm (i : Fin 256) :
    (prime47872 i).asIdeal.absNorm = (cert47872 i).p := by
  simp [prime47872]

@[simp] theorem prime47872_inertiaDeg (i : Fin 256) :
    (prime47872 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime47872]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert47872_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert47872_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47872_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47872_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
