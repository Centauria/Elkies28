import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block42752
theorem hp517721 : Nat.Prime 517721 := by norm_num
theorem hc1517721 : (K28Cubic.c1 : ZMod 517721) ≠ 0 := by decide
theorem hpExp517721 : ¬ 517721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517729 : Nat.Prime 517729 := by norm_num
theorem hc1517729 : (K28Cubic.c1 : ZMod 517729) ≠ 0 := by decide
theorem hpExp517729 : ¬ 517729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517739 : Nat.Prime 517739 := by norm_num
theorem hc1517739 : (K28Cubic.c1 : ZMod 517739) ≠ 0 := by decide
theorem hpExp517739 : ¬ 517739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517747 : Nat.Prime 517747 := by norm_num
theorem hc1517747 : (K28Cubic.c1 : ZMod 517747) ≠ 0 := by decide
theorem hpExp517747 : ¬ 517747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517831 : Nat.Prime 517831 := by norm_num
theorem hc1517831 : (K28Cubic.c1 : ZMod 517831) ≠ 0 := by decide
theorem hpExp517831 : ¬ 517831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517877 : Nat.Prime 517877 := by norm_num
theorem hc1517877 : (K28Cubic.c1 : ZMod 517877) ≠ 0 := by decide
theorem hpExp517877 : ¬ 517877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517919 : Nat.Prime 517919 := by norm_num
theorem hc1517919 : (K28Cubic.c1 : ZMod 517919) ≠ 0 := by decide
theorem hpExp517919 : ¬ 517919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517927 : Nat.Prime 517927 := by norm_num
theorem hc1517927 : (K28Cubic.c1 : ZMod 517927) ≠ 0 := by decide
theorem hpExp517927 : ¬ 517927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517931 : Nat.Prime 517931 := by norm_num
theorem hc1517931 : (K28Cubic.c1 : ZMod 517931) ≠ 0 := by decide
theorem hpExp517931 : ¬ 517931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517949 : Nat.Prime 517949 := by norm_num
theorem hc1517949 : (K28Cubic.c1 : ZMod 517949) ≠ 0 := by decide
theorem hpExp517949 : ¬ 517949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517967 : Nat.Prime 517967 := by norm_num
theorem hc1517967 : (K28Cubic.c1 : ZMod 517967) ≠ 0 := by decide
theorem hpExp517967 : ¬ 517967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517981 : Nat.Prime 517981 := by norm_num
theorem hc1517981 : (K28Cubic.c1 : ZMod 517981) ≠ 0 := by decide
theorem hpExp517981 : ¬ 517981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp517999 : Nat.Prime 517999 := by norm_num
theorem hc1517999 : (K28Cubic.c1 : ZMod 517999) ≠ 0 := by decide
theorem hpExp517999 : ¬ 517999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 517999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518047 : Nat.Prime 518047 := by norm_num
theorem hc1518047 : (K28Cubic.c1 : ZMod 518047) ≠ 0 := by decide
theorem hpExp518047 : ¬ 518047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518057 : Nat.Prime 518057 := by norm_num
theorem hc1518057 : (K28Cubic.c1 : ZMod 518057) ≠ 0 := by decide
theorem hpExp518057 : ¬ 518057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518059 : Nat.Prime 518059 := by norm_num
theorem hc1518059 : (K28Cubic.c1 : ZMod 518059) ≠ 0 := by decide
theorem hpExp518059 : ¬ 518059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518099 : Nat.Prime 518099 := by norm_num
theorem hc1518099 : (K28Cubic.c1 : ZMod 518099) ≠ 0 := by decide
theorem hpExp518099 : ¬ 518099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518101 : Nat.Prime 518101 := by norm_num
theorem hc1518101 : (K28Cubic.c1 : ZMod 518101) ≠ 0 := by decide
theorem hpExp518101 : ¬ 518101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518113 : Nat.Prime 518113 := by norm_num
theorem hc1518113 : (K28Cubic.c1 : ZMod 518113) ≠ 0 := by decide
theorem hpExp518113 : ¬ 518113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518123 : Nat.Prime 518123 := by norm_num
theorem hc1518123 : (K28Cubic.c1 : ZMod 518123) ≠ 0 := by decide
theorem hpExp518123 : ¬ 518123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518129 : Nat.Prime 518129 := by norm_num
theorem hc1518129 : (K28Cubic.c1 : ZMod 518129) ≠ 0 := by decide
theorem hpExp518129 : ¬ 518129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518131 : Nat.Prime 518131 := by norm_num
theorem hc1518131 : (K28Cubic.c1 : ZMod 518131) ≠ 0 := by decide
theorem hpExp518131 : ¬ 518131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518153 : Nat.Prime 518153 := by norm_num
theorem hc1518153 : (K28Cubic.c1 : ZMod 518153) ≠ 0 := by decide
theorem hpExp518153 : ¬ 518153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518159 : Nat.Prime 518159 := by norm_num
theorem hc1518159 : (K28Cubic.c1 : ZMod 518159) ≠ 0 := by decide
theorem hpExp518159 : ¬ 518159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518191 : Nat.Prime 518191 := by norm_num
theorem hc1518191 : (K28Cubic.c1 : ZMod 518191) ≠ 0 := by decide
theorem hpExp518191 : ¬ 518191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518207 : Nat.Prime 518207 := by norm_num
theorem hc1518207 : (K28Cubic.c1 : ZMod 518207) ≠ 0 := by decide
theorem hpExp518207 : ¬ 518207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518209 : Nat.Prime 518209 := by norm_num
theorem hc1518209 : (K28Cubic.c1 : ZMod 518209) ≠ 0 := by decide
theorem hpExp518209 : ¬ 518209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518233 : Nat.Prime 518233 := by norm_num
theorem hc1518233 : (K28Cubic.c1 : ZMod 518233) ≠ 0 := by decide
theorem hpExp518233 : ¬ 518233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518249 : Nat.Prime 518249 := by norm_num
theorem hc1518249 : (K28Cubic.c1 : ZMod 518249) ≠ 0 := by decide
theorem hpExp518249 : ¬ 518249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518291 : Nat.Prime 518291 := by norm_num
theorem hc1518291 : (K28Cubic.c1 : ZMod 518291) ≠ 0 := by decide
theorem hpExp518291 : ¬ 518291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518299 : Nat.Prime 518299 := by norm_num
theorem hc1518299 : (K28Cubic.c1 : ZMod 518299) ≠ 0 := by decide
theorem hpExp518299 : ¬ 518299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518311 : Nat.Prime 518311 := by norm_num
theorem hc1518311 : (K28Cubic.c1 : ZMod 518311) ≠ 0 := by decide
theorem hpExp518311 : ¬ 518311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518327 : Nat.Prime 518327 := by norm_num
theorem hc1518327 : (K28Cubic.c1 : ZMod 518327) ≠ 0 := by decide
theorem hpExp518327 : ¬ 518327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518341 : Nat.Prime 518341 := by norm_num
theorem hc1518341 : (K28Cubic.c1 : ZMod 518341) ≠ 0 := by decide
theorem hpExp518341 : ¬ 518341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518387 : Nat.Prime 518387 := by norm_num
theorem hc1518387 : (K28Cubic.c1 : ZMod 518387) ≠ 0 := by decide
theorem hpExp518387 : ¬ 518387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518389 : Nat.Prime 518389 := by norm_num
theorem hc1518389 : (K28Cubic.c1 : ZMod 518389) ≠ 0 := by decide
theorem hpExp518389 : ¬ 518389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518411 : Nat.Prime 518411 := by norm_num
theorem hc1518411 : (K28Cubic.c1 : ZMod 518411) ≠ 0 := by decide
theorem hpExp518411 : ¬ 518411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518417 : Nat.Prime 518417 := by norm_num
theorem hc1518417 : (K28Cubic.c1 : ZMod 518417) ≠ 0 := by decide
theorem hpExp518417 : ¬ 518417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518429 : Nat.Prime 518429 := by norm_num
theorem hc1518429 : (K28Cubic.c1 : ZMod 518429) ≠ 0 := by decide
theorem hpExp518429 : ¬ 518429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518431 : Nat.Prime 518431 := by norm_num
theorem hc1518431 : (K28Cubic.c1 : ZMod 518431) ≠ 0 := by decide
theorem hpExp518431 : ¬ 518431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518447 : Nat.Prime 518447 := by norm_num
theorem hc1518447 : (K28Cubic.c1 : ZMod 518447) ≠ 0 := by decide
theorem hpExp518447 : ¬ 518447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518509 : Nat.Prime 518509 := by norm_num
theorem hc1518509 : (K28Cubic.c1 : ZMod 518509) ≠ 0 := by decide
theorem hpExp518509 : ¬ 518509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518521 : Nat.Prime 518521 := by norm_num
theorem hc1518521 : (K28Cubic.c1 : ZMod 518521) ≠ 0 := by decide
theorem hpExp518521 : ¬ 518521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518533 : Nat.Prime 518533 := by norm_num
theorem hc1518533 : (K28Cubic.c1 : ZMod 518533) ≠ 0 := by decide
theorem hpExp518533 : ¬ 518533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518543 : Nat.Prime 518543 := by norm_num
theorem hc1518543 : (K28Cubic.c1 : ZMod 518543) ≠ 0 := by decide
theorem hpExp518543 : ¬ 518543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518587 : Nat.Prime 518587 := by norm_num
theorem hc1518587 : (K28Cubic.c1 : ZMod 518587) ≠ 0 := by decide
theorem hpExp518587 : ¬ 518587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518597 : Nat.Prime 518597 := by norm_num
theorem hc1518597 : (K28Cubic.c1 : ZMod 518597) ≠ 0 := by decide
theorem hpExp518597 : ¬ 518597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518621 : Nat.Prime 518621 := by norm_num
theorem hc1518621 : (K28Cubic.c1 : ZMod 518621) ≠ 0 := by decide
theorem hpExp518621 : ¬ 518621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518717 : Nat.Prime 518717 := by norm_num
theorem hc1518717 : (K28Cubic.c1 : ZMod 518717) ≠ 0 := by decide
theorem hpExp518717 : ¬ 518717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518729 : Nat.Prime 518729 := by norm_num
theorem hc1518729 : (K28Cubic.c1 : ZMod 518729) ≠ 0 := by decide
theorem hpExp518729 : ¬ 518729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518741 : Nat.Prime 518741 := by norm_num
theorem hc1518741 : (K28Cubic.c1 : ZMod 518741) ≠ 0 := by decide
theorem hpExp518741 : ¬ 518741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518759 : Nat.Prime 518759 := by norm_num
theorem hc1518759 : (K28Cubic.c1 : ZMod 518759) ≠ 0 := by decide
theorem hpExp518759 : ¬ 518759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518761 : Nat.Prime 518761 := by norm_num
theorem hc1518761 : (K28Cubic.c1 : ZMod 518761) ≠ 0 := by decide
theorem hpExp518761 : ¬ 518761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518767 : Nat.Prime 518767 := by norm_num
theorem hc1518767 : (K28Cubic.c1 : ZMod 518767) ≠ 0 := by decide
theorem hpExp518767 : ¬ 518767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518779 : Nat.Prime 518779 := by norm_num
theorem hc1518779 : (K28Cubic.c1 : ZMod 518779) ≠ 0 := by decide
theorem hpExp518779 : ¬ 518779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518801 : Nat.Prime 518801 := by norm_num
theorem hc1518801 : (K28Cubic.c1 : ZMod 518801) ≠ 0 := by decide
theorem hpExp518801 : ¬ 518801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518807 : Nat.Prime 518807 := by norm_num
theorem hc1518807 : (K28Cubic.c1 : ZMod 518807) ≠ 0 := by decide
theorem hpExp518807 : ¬ 518807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518813 : Nat.Prime 518813 := by norm_num
theorem hc1518813 : (K28Cubic.c1 : ZMod 518813) ≠ 0 := by decide
theorem hpExp518813 : ¬ 518813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518831 : Nat.Prime 518831 := by norm_num
theorem hc1518831 : (K28Cubic.c1 : ZMod 518831) ≠ 0 := by decide
theorem hpExp518831 : ¬ 518831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518863 : Nat.Prime 518863 := by norm_num
theorem hc1518863 : (K28Cubic.c1 : ZMod 518863) ≠ 0 := by decide
theorem hpExp518863 : ¬ 518863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518893 : Nat.Prime 518893 := by norm_num
theorem hc1518893 : (K28Cubic.c1 : ZMod 518893) ≠ 0 := by decide
theorem hpExp518893 : ¬ 518893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518933 : Nat.Prime 518933 := by norm_num
theorem hc1518933 : (K28Cubic.c1 : ZMod 518933) ≠ 0 := by decide
theorem hpExp518933 : ¬ 518933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518953 : Nat.Prime 518953 := by norm_num
theorem hc1518953 : (K28Cubic.c1 : ZMod 518953) ≠ 0 := by decide
theorem hpExp518953 : ¬ 518953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518983 : Nat.Prime 518983 := by norm_num
theorem hc1518983 : (K28Cubic.c1 : ZMod 518983) ≠ 0 := by decide
theorem hpExp518983 : ¬ 518983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp518989 : Nat.Prime 518989 := by norm_num
theorem hc1518989 : (K28Cubic.c1 : ZMod 518989) ≠ 0 := by decide
theorem hpExp518989 : ¬ 518989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 518989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519011 : Nat.Prime 519011 := by norm_num
theorem hc1519011 : (K28Cubic.c1 : ZMod 519011) ≠ 0 := by decide
theorem hpExp519011 : ¬ 519011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519031 : Nat.Prime 519031 := by norm_num
theorem hc1519031 : (K28Cubic.c1 : ZMod 519031) ≠ 0 := by decide
theorem hpExp519031 : ¬ 519031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519067 : Nat.Prime 519067 := by norm_num
theorem hc1519067 : (K28Cubic.c1 : ZMod 519067) ≠ 0 := by decide
theorem hpExp519067 : ¬ 519067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519083 : Nat.Prime 519083 := by norm_num
theorem hc1519083 : (K28Cubic.c1 : ZMod 519083) ≠ 0 := by decide
theorem hpExp519083 : ¬ 519083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519091 : Nat.Prime 519091 := by norm_num
theorem hc1519091 : (K28Cubic.c1 : ZMod 519091) ≠ 0 := by decide
theorem hpExp519091 : ¬ 519091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519097 : Nat.Prime 519097 := by norm_num
theorem hc1519097 : (K28Cubic.c1 : ZMod 519097) ≠ 0 := by decide
theorem hpExp519097 : ¬ 519097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519107 : Nat.Prime 519107 := by norm_num
theorem hc1519107 : (K28Cubic.c1 : ZMod 519107) ≠ 0 := by decide
theorem hpExp519107 : ¬ 519107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519119 : Nat.Prime 519119 := by norm_num
theorem hc1519119 : (K28Cubic.c1 : ZMod 519119) ≠ 0 := by decide
theorem hpExp519119 : ¬ 519119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519121 : Nat.Prime 519121 := by norm_num
theorem hc1519121 : (K28Cubic.c1 : ZMod 519121) ≠ 0 := by decide
theorem hpExp519121 : ¬ 519121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519131 : Nat.Prime 519131 := by norm_num
theorem hc1519131 : (K28Cubic.c1 : ZMod 519131) ≠ 0 := by decide
theorem hpExp519131 : ¬ 519131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519161 : Nat.Prime 519161 := by norm_num
theorem hc1519161 : (K28Cubic.c1 : ZMod 519161) ≠ 0 := by decide
theorem hpExp519161 : ¬ 519161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519227 : Nat.Prime 519227 := by norm_num
theorem hc1519227 : (K28Cubic.c1 : ZMod 519227) ≠ 0 := by decide
theorem hpExp519227 : ¬ 519227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519247 : Nat.Prime 519247 := by norm_num
theorem hc1519247 : (K28Cubic.c1 : ZMod 519247) ≠ 0 := by decide
theorem hpExp519247 : ¬ 519247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519257 : Nat.Prime 519257 := by norm_num
theorem hc1519257 : (K28Cubic.c1 : ZMod 519257) ≠ 0 := by decide
theorem hpExp519257 : ¬ 519257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519269 : Nat.Prime 519269 := by norm_num
theorem hc1519269 : (K28Cubic.c1 : ZMod 519269) ≠ 0 := by decide
theorem hpExp519269 : ¬ 519269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519283 : Nat.Prime 519283 := by norm_num
theorem hc1519283 : (K28Cubic.c1 : ZMod 519283) ≠ 0 := by decide
theorem hpExp519283 : ¬ 519283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519287 : Nat.Prime 519287 := by norm_num
theorem hc1519287 : (K28Cubic.c1 : ZMod 519287) ≠ 0 := by decide
theorem hpExp519287 : ¬ 519287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519307 : Nat.Prime 519307 := by norm_num
theorem hc1519307 : (K28Cubic.c1 : ZMod 519307) ≠ 0 := by decide
theorem hpExp519307 : ¬ 519307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519349 : Nat.Prime 519349 := by norm_num
theorem hc1519349 : (K28Cubic.c1 : ZMod 519349) ≠ 0 := by decide
theorem hpExp519349 : ¬ 519349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519373 : Nat.Prime 519373 := by norm_num
theorem hc1519373 : (K28Cubic.c1 : ZMod 519373) ≠ 0 := by decide
theorem hpExp519373 : ¬ 519373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519487 : Nat.Prime 519487 := by norm_num
theorem hc1519487 : (K28Cubic.c1 : ZMod 519487) ≠ 0 := by decide
theorem hpExp519487 : ¬ 519487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519509 : Nat.Prime 519509 := by norm_num
theorem hc1519509 : (K28Cubic.c1 : ZMod 519509) ≠ 0 := by decide
theorem hpExp519509 : ¬ 519509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519521 : Nat.Prime 519521 := by norm_num
theorem hc1519521 : (K28Cubic.c1 : ZMod 519521) ≠ 0 := by decide
theorem hpExp519521 : ¬ 519521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519523 : Nat.Prime 519523 := by norm_num
theorem hc1519523 : (K28Cubic.c1 : ZMod 519523) ≠ 0 := by decide
theorem hpExp519523 : ¬ 519523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519551 : Nat.Prime 519551 := by norm_num
theorem hc1519551 : (K28Cubic.c1 : ZMod 519551) ≠ 0 := by decide
theorem hpExp519551 : ¬ 519551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519553 : Nat.Prime 519553 := by norm_num
theorem hc1519553 : (K28Cubic.c1 : ZMod 519553) ≠ 0 := by decide
theorem hpExp519553 : ¬ 519553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519577 : Nat.Prime 519577 := by norm_num
theorem hc1519577 : (K28Cubic.c1 : ZMod 519577) ≠ 0 := by decide
theorem hpExp519577 : ¬ 519577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519611 : Nat.Prime 519611 := by norm_num
theorem hc1519611 : (K28Cubic.c1 : ZMod 519611) ≠ 0 := by decide
theorem hpExp519611 : ¬ 519611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519643 : Nat.Prime 519643 := by norm_num
theorem hc1519643 : (K28Cubic.c1 : ZMod 519643) ≠ 0 := by decide
theorem hpExp519643 : ¬ 519643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519647 : Nat.Prime 519647 := by norm_num
theorem hc1519647 : (K28Cubic.c1 : ZMod 519647) ≠ 0 := by decide
theorem hpExp519647 : ¬ 519647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519667 : Nat.Prime 519667 := by norm_num
theorem hc1519667 : (K28Cubic.c1 : ZMod 519667) ≠ 0 := by decide
theorem hpExp519667 : ¬ 519667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519683 : Nat.Prime 519683 := by norm_num
theorem hc1519683 : (K28Cubic.c1 : ZMod 519683) ≠ 0 := by decide
theorem hpExp519683 : ¬ 519683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519691 : Nat.Prime 519691 := by norm_num
theorem hc1519691 : (K28Cubic.c1 : ZMod 519691) ≠ 0 := by decide
theorem hpExp519691 : ¬ 519691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519703 : Nat.Prime 519703 := by norm_num
theorem hc1519703 : (K28Cubic.c1 : ZMod 519703) ≠ 0 := by decide
theorem hpExp519703 : ¬ 519703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519713 : Nat.Prime 519713 := by norm_num
theorem hc1519713 : (K28Cubic.c1 : ZMod 519713) ≠ 0 := by decide
theorem hpExp519713 : ¬ 519713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519737 : Nat.Prime 519737 := by norm_num
theorem hc1519737 : (K28Cubic.c1 : ZMod 519737) ≠ 0 := by decide
theorem hpExp519737 : ¬ 519737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519793 : Nat.Prime 519793 := by norm_num
theorem hc1519793 : (K28Cubic.c1 : ZMod 519793) ≠ 0 := by decide
theorem hpExp519793 : ¬ 519793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519803 : Nat.Prime 519803 := by norm_num
theorem hc1519803 : (K28Cubic.c1 : ZMod 519803) ≠ 0 := by decide
theorem hpExp519803 : ¬ 519803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519817 : Nat.Prime 519817 := by norm_num
theorem hc1519817 : (K28Cubic.c1 : ZMod 519817) ≠ 0 := by decide
theorem hpExp519817 : ¬ 519817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519881 : Nat.Prime 519881 := by norm_num
theorem hc1519881 : (K28Cubic.c1 : ZMod 519881) ≠ 0 := by decide
theorem hpExp519881 : ¬ 519881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519907 : Nat.Prime 519907 := by norm_num
theorem hc1519907 : (K28Cubic.c1 : ZMod 519907) ≠ 0 := by decide
theorem hpExp519907 : ¬ 519907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519917 : Nat.Prime 519917 := by norm_num
theorem hc1519917 : (K28Cubic.c1 : ZMod 519917) ≠ 0 := by decide
theorem hpExp519917 : ¬ 519917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519923 : Nat.Prime 519923 := by norm_num
theorem hc1519923 : (K28Cubic.c1 : ZMod 519923) ≠ 0 := by decide
theorem hpExp519923 : ¬ 519923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519943 : Nat.Prime 519943 := by norm_num
theorem hc1519943 : (K28Cubic.c1 : ZMod 519943) ≠ 0 := by decide
theorem hpExp519943 : ¬ 519943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519947 : Nat.Prime 519947 := by norm_num
theorem hc1519947 : (K28Cubic.c1 : ZMod 519947) ≠ 0 := by decide
theorem hpExp519947 : ¬ 519947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp519989 : Nat.Prime 519989 := by norm_num
theorem hc1519989 : (K28Cubic.c1 : ZMod 519989) ≠ 0 := by decide
theorem hpExp519989 : ¬ 519989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 519989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520019 : Nat.Prime 520019 := by norm_num
theorem hc1520019 : (K28Cubic.c1 : ZMod 520019) ≠ 0 := by decide
theorem hpExp520019 : ¬ 520019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520063 : Nat.Prime 520063 := by norm_num
theorem hc1520063 : (K28Cubic.c1 : ZMod 520063) ≠ 0 := by decide
theorem hpExp520063 : ¬ 520063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520067 : Nat.Prime 520067 := by norm_num
theorem hc1520067 : (K28Cubic.c1 : ZMod 520067) ≠ 0 := by decide
theorem hpExp520067 : ¬ 520067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520103 : Nat.Prime 520103 := by norm_num
theorem hc1520103 : (K28Cubic.c1 : ZMod 520103) ≠ 0 := by decide
theorem hpExp520103 : ¬ 520103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520111 : Nat.Prime 520111 := by norm_num
theorem hc1520111 : (K28Cubic.c1 : ZMod 520111) ≠ 0 := by decide
theorem hpExp520111 : ¬ 520111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520123 : Nat.Prime 520123 := by norm_num
theorem hc1520123 : (K28Cubic.c1 : ZMod 520123) ≠ 0 := by decide
theorem hpExp520123 : ¬ 520123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520151 : Nat.Prime 520151 := by norm_num
theorem hc1520151 : (K28Cubic.c1 : ZMod 520151) ≠ 0 := by decide
theorem hpExp520151 : ¬ 520151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520193 : Nat.Prime 520193 := by norm_num
theorem hc1520193 : (K28Cubic.c1 : ZMod 520193) ≠ 0 := by decide
theorem hpExp520193 : ¬ 520193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520213 : Nat.Prime 520213 := by norm_num
theorem hc1520213 : (K28Cubic.c1 : ZMod 520213) ≠ 0 := by decide
theorem hpExp520213 : ¬ 520213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520241 : Nat.Prime 520241 := by norm_num
theorem hc1520241 : (K28Cubic.c1 : ZMod 520241) ≠ 0 := by decide
theorem hpExp520241 : ¬ 520241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520297 : Nat.Prime 520297 := by norm_num
theorem hc1520297 : (K28Cubic.c1 : ZMod 520297) ≠ 0 := by decide
theorem hpExp520297 : ¬ 520297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520309 : Nat.Prime 520309 := by norm_num
theorem hc1520309 : (K28Cubic.c1 : ZMod 520309) ≠ 0 := by decide
theorem hpExp520309 : ¬ 520309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520313 : Nat.Prime 520313 := by norm_num
theorem hc1520313 : (K28Cubic.c1 : ZMod 520313) ≠ 0 := by decide
theorem hpExp520313 : ¬ 520313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520339 : Nat.Prime 520339 := by norm_num
theorem hc1520339 : (K28Cubic.c1 : ZMod 520339) ≠ 0 := by decide
theorem hpExp520339 : ¬ 520339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520349 : Nat.Prime 520349 := by norm_num
theorem hc1520349 : (K28Cubic.c1 : ZMod 520349) ≠ 0 := by decide
theorem hpExp520349 : ¬ 520349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520357 : Nat.Prime 520357 := by norm_num
theorem hc1520357 : (K28Cubic.c1 : ZMod 520357) ≠ 0 := by decide
theorem hpExp520357 : ¬ 520357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520361 : Nat.Prime 520361 := by norm_num
theorem hc1520361 : (K28Cubic.c1 : ZMod 520361) ≠ 0 := by decide
theorem hpExp520361 : ¬ 520361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520363 : Nat.Prime 520363 := by norm_num
theorem hc1520363 : (K28Cubic.c1 : ZMod 520363) ≠ 0 := by decide
theorem hpExp520363 : ¬ 520363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520379 : Nat.Prime 520379 := by norm_num
theorem hc1520379 : (K28Cubic.c1 : ZMod 520379) ≠ 0 := by decide
theorem hpExp520379 : ¬ 520379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520381 : Nat.Prime 520381 := by norm_num
theorem hc1520381 : (K28Cubic.c1 : ZMod 520381) ≠ 0 := by decide
theorem hpExp520381 : ¬ 520381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520393 : Nat.Prime 520393 := by norm_num
theorem hc1520393 : (K28Cubic.c1 : ZMod 520393) ≠ 0 := by decide
theorem hpExp520393 : ¬ 520393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520409 : Nat.Prime 520409 := by norm_num
theorem hc1520409 : (K28Cubic.c1 : ZMod 520409) ≠ 0 := by decide
theorem hpExp520409 : ¬ 520409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520411 : Nat.Prime 520411 := by norm_num
theorem hc1520411 : (K28Cubic.c1 : ZMod 520411) ≠ 0 := by decide
theorem hpExp520411 : ¬ 520411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520423 : Nat.Prime 520423 := by norm_num
theorem hc1520423 : (K28Cubic.c1 : ZMod 520423) ≠ 0 := by decide
theorem hpExp520423 : ¬ 520423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520433 : Nat.Prime 520433 := by norm_num
theorem hc1520433 : (K28Cubic.c1 : ZMod 520433) ≠ 0 := by decide
theorem hpExp520433 : ¬ 520433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520447 : Nat.Prime 520447 := by norm_num
theorem hc1520447 : (K28Cubic.c1 : ZMod 520447) ≠ 0 := by decide
theorem hpExp520447 : ¬ 520447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520451 : Nat.Prime 520451 := by norm_num
theorem hc1520451 : (K28Cubic.c1 : ZMod 520451) ≠ 0 := by decide
theorem hpExp520451 : ¬ 520451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520529 : Nat.Prime 520529 := by norm_num
theorem hc1520529 : (K28Cubic.c1 : ZMod 520529) ≠ 0 := by decide
theorem hpExp520529 : ¬ 520529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520547 : Nat.Prime 520547 := by norm_num
theorem hc1520547 : (K28Cubic.c1 : ZMod 520547) ≠ 0 := by decide
theorem hpExp520547 : ¬ 520547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520549 : Nat.Prime 520549 := by norm_num
theorem hc1520549 : (K28Cubic.c1 : ZMod 520549) ≠ 0 := by decide
theorem hpExp520549 : ¬ 520549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520571 : Nat.Prime 520571 := by norm_num
theorem hc1520571 : (K28Cubic.c1 : ZMod 520571) ≠ 0 := by decide
theorem hpExp520571 : ¬ 520571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520589 : Nat.Prime 520589 := by norm_num
theorem hc1520589 : (K28Cubic.c1 : ZMod 520589) ≠ 0 := by decide
theorem hpExp520589 : ¬ 520589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520609 : Nat.Prime 520609 := by norm_num
theorem hc1520609 : (K28Cubic.c1 : ZMod 520609) ≠ 0 := by decide
theorem hpExp520609 : ¬ 520609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520621 : Nat.Prime 520621 := by norm_num
theorem hc1520621 : (K28Cubic.c1 : ZMod 520621) ≠ 0 := by decide
theorem hpExp520621 : ¬ 520621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520633 : Nat.Prime 520633 := by norm_num
theorem hc1520633 : (K28Cubic.c1 : ZMod 520633) ≠ 0 := by decide
theorem hpExp520633 : ¬ 520633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520679 : Nat.Prime 520679 := by norm_num
theorem hc1520679 : (K28Cubic.c1 : ZMod 520679) ≠ 0 := by decide
theorem hpExp520679 : ¬ 520679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520691 : Nat.Prime 520691 := by norm_num
theorem hc1520691 : (K28Cubic.c1 : ZMod 520691) ≠ 0 := by decide
theorem hpExp520691 : ¬ 520691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520699 : Nat.Prime 520699 := by norm_num
theorem hc1520699 : (K28Cubic.c1 : ZMod 520699) ≠ 0 := by decide
theorem hpExp520699 : ¬ 520699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520717 : Nat.Prime 520717 := by norm_num
theorem hc1520717 : (K28Cubic.c1 : ZMod 520717) ≠ 0 := by decide
theorem hpExp520717 : ¬ 520717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520747 : Nat.Prime 520747 := by norm_num
theorem hc1520747 : (K28Cubic.c1 : ZMod 520747) ≠ 0 := by decide
theorem hpExp520747 : ¬ 520747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520759 : Nat.Prime 520759 := by norm_num
theorem hc1520759 : (K28Cubic.c1 : ZMod 520759) ≠ 0 := by decide
theorem hpExp520759 : ¬ 520759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520763 : Nat.Prime 520763 := by norm_num
theorem hc1520763 : (K28Cubic.c1 : ZMod 520763) ≠ 0 := by decide
theorem hpExp520763 : ¬ 520763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520813 : Nat.Prime 520813 := by norm_num
theorem hc1520813 : (K28Cubic.c1 : ZMod 520813) ≠ 0 := by decide
theorem hpExp520813 : ¬ 520813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520837 : Nat.Prime 520837 := by norm_num
theorem hc1520837 : (K28Cubic.c1 : ZMod 520837) ≠ 0 := by decide
theorem hpExp520837 : ¬ 520837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520841 : Nat.Prime 520841 := by norm_num
theorem hc1520841 : (K28Cubic.c1 : ZMod 520841) ≠ 0 := by decide
theorem hpExp520841 : ¬ 520841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520853 : Nat.Prime 520853 := by norm_num
theorem hc1520853 : (K28Cubic.c1 : ZMod 520853) ≠ 0 := by decide
theorem hpExp520853 : ¬ 520853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520889 : Nat.Prime 520889 := by norm_num
theorem hc1520889 : (K28Cubic.c1 : ZMod 520889) ≠ 0 := by decide
theorem hpExp520889 : ¬ 520889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520913 : Nat.Prime 520913 := by norm_num
theorem hc1520913 : (K28Cubic.c1 : ZMod 520913) ≠ 0 := by decide
theorem hpExp520913 : ¬ 520913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520957 : Nat.Prime 520957 := by norm_num
theorem hc1520957 : (K28Cubic.c1 : ZMod 520957) ≠ 0 := by decide
theorem hpExp520957 : ¬ 520957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520967 : Nat.Prime 520967 := by norm_num
theorem hc1520967 : (K28Cubic.c1 : ZMod 520967) ≠ 0 := by decide
theorem hpExp520967 : ¬ 520967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520969 : Nat.Prime 520969 := by norm_num
theorem hc1520969 : (K28Cubic.c1 : ZMod 520969) ≠ 0 := by decide
theorem hpExp520969 : ¬ 520969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp520981 : Nat.Prime 520981 := by norm_num
theorem hc1520981 : (K28Cubic.c1 : ZMod 520981) ≠ 0 := by decide
theorem hpExp520981 : ¬ 520981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 520981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521009 : Nat.Prime 521009 := by norm_num
theorem hc1521009 : (K28Cubic.c1 : ZMod 521009) ≠ 0 := by decide
theorem hpExp521009 : ¬ 521009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521021 : Nat.Prime 521021 := by norm_num
theorem hc1521021 : (K28Cubic.c1 : ZMod 521021) ≠ 0 := by decide
theorem hpExp521021 : ¬ 521021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521023 : Nat.Prime 521023 := by norm_num
theorem hc1521023 : (K28Cubic.c1 : ZMod 521023) ≠ 0 := by decide
theorem hpExp521023 : ¬ 521023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521039 : Nat.Prime 521039 := by norm_num
theorem hc1521039 : (K28Cubic.c1 : ZMod 521039) ≠ 0 := by decide
theorem hpExp521039 : ¬ 521039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521047 : Nat.Prime 521047 := by norm_num
theorem hc1521047 : (K28Cubic.c1 : ZMod 521047) ≠ 0 := by decide
theorem hpExp521047 : ¬ 521047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521051 : Nat.Prime 521051 := by norm_num
theorem hc1521051 : (K28Cubic.c1 : ZMod 521051) ≠ 0 := by decide
theorem hpExp521051 : ¬ 521051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521063 : Nat.Prime 521063 := by norm_num
theorem hc1521063 : (K28Cubic.c1 : ZMod 521063) ≠ 0 := by decide
theorem hpExp521063 : ¬ 521063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521107 : Nat.Prime 521107 := by norm_num
theorem hc1521107 : (K28Cubic.c1 : ZMod 521107) ≠ 0 := by decide
theorem hpExp521107 : ¬ 521107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521137 : Nat.Prime 521137 := by norm_num
theorem hc1521137 : (K28Cubic.c1 : ZMod 521137) ≠ 0 := by decide
theorem hpExp521137 : ¬ 521137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521153 : Nat.Prime 521153 := by norm_num
theorem hc1521153 : (K28Cubic.c1 : ZMod 521153) ≠ 0 := by decide
theorem hpExp521153 : ¬ 521153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521167 : Nat.Prime 521167 := by norm_num
theorem hc1521167 : (K28Cubic.c1 : ZMod 521167) ≠ 0 := by decide
theorem hpExp521167 : ¬ 521167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521173 : Nat.Prime 521173 := by norm_num
theorem hc1521173 : (K28Cubic.c1 : ZMod 521173) ≠ 0 := by decide
theorem hpExp521173 : ¬ 521173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521201 : Nat.Prime 521201 := by norm_num
theorem hc1521201 : (K28Cubic.c1 : ZMod 521201) ≠ 0 := by decide
theorem hpExp521201 : ¬ 521201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521231 : Nat.Prime 521231 := by norm_num
theorem hc1521231 : (K28Cubic.c1 : ZMod 521231) ≠ 0 := by decide
theorem hpExp521231 : ¬ 521231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521251 : Nat.Prime 521251 := by norm_num
theorem hc1521251 : (K28Cubic.c1 : ZMod 521251) ≠ 0 := by decide
theorem hpExp521251 : ¬ 521251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521267 : Nat.Prime 521267 := by norm_num
theorem hc1521267 : (K28Cubic.c1 : ZMod 521267) ≠ 0 := by decide
theorem hpExp521267 : ¬ 521267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521281 : Nat.Prime 521281 := by norm_num
theorem hc1521281 : (K28Cubic.c1 : ZMod 521281) ≠ 0 := by decide
theorem hpExp521281 : ¬ 521281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521299 : Nat.Prime 521299 := by norm_num
theorem hc1521299 : (K28Cubic.c1 : ZMod 521299) ≠ 0 := by decide
theorem hpExp521299 : ¬ 521299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521309 : Nat.Prime 521309 := by norm_num
theorem hc1521309 : (K28Cubic.c1 : ZMod 521309) ≠ 0 := by decide
theorem hpExp521309 : ¬ 521309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521329 : Nat.Prime 521329 := by norm_num
theorem hc1521329 : (K28Cubic.c1 : ZMod 521329) ≠ 0 := by decide
theorem hpExp521329 : ¬ 521329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp521359 : Nat.Prime 521359 := by norm_num
theorem hc1521359 : (K28Cubic.c1 : ZMod 521359) ≠ 0 := by decide
theorem hpExp521359 : ¬ 521359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 521359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block42752

/-- Raw-root certificates 42752 through 43007; original columns are stored explicitly. -/
def cert42752 : Fin 256 → RootCert := ![
  { original := ⟨42769, by norm_num⟩, p := 517721, hp := Block42752.hp517721, r := 276442, t := 324857, hrt := by decide, hc1 := Block42752.hc1517721, hpExp := Block42752.hpExp517721, ht := by decide },
  { original := ⟨42770, by norm_num⟩, p := 517729, hp := Block42752.hp517729, r := 224059, t := 93029, hrt := by decide, hc1 := Block42752.hc1517729, hpExp := Block42752.hpExp517729, ht := by decide },
  { original := ⟨42771, by norm_num⟩, p := 517729, hp := Block42752.hp517729, r := 328146, t := 1731, hrt := by decide, hc1 := Block42752.hc1517729, hpExp := Block42752.hpExp517729, ht := by decide },
  { original := ⟨42772, by norm_num⟩, p := 517729, hp := Block42752.hp517729, r := 506367, t := 422969, hrt := by decide, hc1 := Block42752.hc1517729, hpExp := Block42752.hpExp517729, ht := by decide },
  { original := ⟨42773, by norm_num⟩, p := 517739, hp := Block42752.hp517739, r := 362858, t := 393689, hrt := by decide, hc1 := Block42752.hc1517739, hpExp := Block42752.hpExp517739, ht := by decide },
  { original := ⟨42774, by norm_num⟩, p := 517747, hp := Block42752.hp517747, r := 173275, t := 459684, hrt := by decide, hc1 := Block42752.hc1517747, hpExp := Block42752.hpExp517747, ht := by decide },
  { original := ⟨42775, by norm_num⟩, p := 517831, hp := Block42752.hp517831, r := 277157, t := 73996, hrt := by decide, hc1 := Block42752.hc1517831, hpExp := Block42752.hpExp517831, ht := by decide },
  { original := ⟨42776, by norm_num⟩, p := 517877, hp := Block42752.hp517877, r := 14333, t := 259607, hrt := by decide, hc1 := Block42752.hc1517877, hpExp := Block42752.hpExp517877, ht := by decide },
  { original := ⟨42777, by norm_num⟩, p := 517919, hp := Block42752.hp517919, r := 318718, t := 139405, hrt := by decide, hc1 := Block42752.hc1517919, hpExp := Block42752.hpExp517919, ht := by decide },
  { original := ⟨42778, by norm_num⟩, p := 517927, hp := Block42752.hp517927, r := 268511, t := 345561, hrt := by decide, hc1 := Block42752.hc1517927, hpExp := Block42752.hpExp517927, ht := by decide },
  { original := ⟨42779, by norm_num⟩, p := 517931, hp := Block42752.hp517931, r := 100408, t := 69860, hrt := by decide, hc1 := Block42752.hc1517931, hpExp := Block42752.hpExp517931, ht := by decide },
  { original := ⟨42780, by norm_num⟩, p := 517949, hp := Block42752.hp517949, r := 34215, t := 270614, hrt := by decide, hc1 := Block42752.hc1517949, hpExp := Block42752.hpExp517949, ht := by decide },
  { original := ⟨42781, by norm_num⟩, p := 517949, hp := Block42752.hp517949, r := 194462, t := 131649, hrt := by decide, hc1 := Block42752.hc1517949, hpExp := Block42752.hpExp517949, ht := by decide },
  { original := ⟨42782, by norm_num⟩, p := 517949, hp := Block42752.hp517949, r := 506576, t := 115686, hrt := by decide, hc1 := Block42752.hc1517949, hpExp := Block42752.hpExp517949, ht := by decide },
  { original := ⟨42783, by norm_num⟩, p := 517967, hp := Block42752.hp517967, r := 262800, t := 361146, hrt := by decide, hc1 := Block42752.hc1517967, hpExp := Block42752.hpExp517967, ht := by decide },
  { original := ⟨42784, by norm_num⟩, p := 517981, hp := Block42752.hp517981, r := 1010, t := 288447, hrt := by decide, hc1 := Block42752.hc1517981, hpExp := Block42752.hpExp517981, ht := by decide },
  { original := ⟨42785, by norm_num⟩, p := 517999, hp := Block42752.hp517999, r := 228356, t := 151356, hrt := by decide, hc1 := Block42752.hc1517999, hpExp := Block42752.hpExp517999, ht := by decide },
  { original := ⟨42786, by norm_num⟩, p := 517999, hp := Block42752.hp517999, r := 295667, t := 447171, hrt := by decide, hc1 := Block42752.hc1517999, hpExp := Block42752.hpExp517999, ht := by decide },
  { original := ⟨42787, by norm_num⟩, p := 517999, hp := Block42752.hp517999, r := 481527, t := 437471, hrt := by decide, hc1 := Block42752.hc1517999, hpExp := Block42752.hpExp517999, ht := by decide },
  { original := ⟨42788, by norm_num⟩, p := 518047, hp := Block42752.hp518047, r := 59261, t := 466626, hrt := by decide, hc1 := Block42752.hc1518047, hpExp := Block42752.hpExp518047, ht := by decide },
  { original := ⟨42789, by norm_num⟩, p := 518047, hp := Block42752.hp518047, r := 127865, t := 414742, hrt := by decide, hc1 := Block42752.hc1518047, hpExp := Block42752.hpExp518047, ht := by decide },
  { original := ⟨42790, by norm_num⟩, p := 518047, hp := Block42752.hp518047, r := 294025, t := 154726, hrt := by decide, hc1 := Block42752.hc1518047, hpExp := Block42752.hpExp518047, ht := by decide },
  { original := ⟨42791, by norm_num⟩, p := 518057, hp := Block42752.hp518057, r := 348296, t := 167913, hrt := by decide, hc1 := Block42752.hc1518057, hpExp := Block42752.hpExp518057, ht := by decide },
  { original := ⟨42792, by norm_num⟩, p := 518057, hp := Block42752.hp518057, r := 415604, t := 1421, hrt := by decide, hc1 := Block42752.hc1518057, hpExp := Block42752.hpExp518057, ht := by decide },
  { original := ⟨42793, by norm_num⟩, p := 518057, hp := Block42752.hp518057, r := 497505, t := 348723, hrt := by decide, hc1 := Block42752.hc1518057, hpExp := Block42752.hpExp518057, ht := by decide },
  { original := ⟨42794, by norm_num⟩, p := 518059, hp := Block42752.hp518059, r := 240215, t := 128837, hrt := by decide, hc1 := Block42752.hc1518059, hpExp := Block42752.hpExp518059, ht := by decide },
  { original := ⟨42795, by norm_num⟩, p := 518099, hp := Block42752.hp518099, r := 219658, t := 348236, hrt := by decide, hc1 := Block42752.hc1518099, hpExp := Block42752.hpExp518099, ht := by decide },
  { original := ⟨42796, by norm_num⟩, p := 518101, hp := Block42752.hp518101, r := 237730, t := 321761, hrt := by decide, hc1 := Block42752.hc1518101, hpExp := Block42752.hpExp518101, ht := by decide },
  { original := ⟨42797, by norm_num⟩, p := 518113, hp := Block42752.hp518113, r := 388349, t := 482688, hrt := by decide, hc1 := Block42752.hc1518113, hpExp := Block42752.hpExp518113, ht := by decide },
  { original := ⟨42798, by norm_num⟩, p := 518113, hp := Block42752.hp518113, r := 441048, t := 262953, hrt := by decide, hc1 := Block42752.hc1518113, hpExp := Block42752.hpExp518113, ht := by decide },
  { original := ⟨42799, by norm_num⟩, p := 518113, hp := Block42752.hp518113, r := 482442, t := 290585, hrt := by decide, hc1 := Block42752.hc1518113, hpExp := Block42752.hpExp518113, ht := by decide },
  { original := ⟨42800, by norm_num⟩, p := 518123, hp := Block42752.hp518123, r := 329147, t := 243539, hrt := by decide, hc1 := Block42752.hc1518123, hpExp := Block42752.hpExp518123, ht := by decide },
  { original := ⟨42801, by norm_num⟩, p := 518129, hp := Block42752.hp518129, r := 196635, t := 195897, hrt := by decide, hc1 := Block42752.hc1518129, hpExp := Block42752.hpExp518129, ht := by decide },
  { original := ⟨42802, by norm_num⟩, p := 518129, hp := Block42752.hp518129, r := 243099, t := 365183, hrt := by decide, hc1 := Block42752.hc1518129, hpExp := Block42752.hpExp518129, ht := by decide },
  { original := ⟨42803, by norm_num⟩, p := 518129, hp := Block42752.hp518129, r := 369168, t := 475178, hrt := by decide, hc1 := Block42752.hc1518129, hpExp := Block42752.hpExp518129, ht := by decide },
  { original := ⟨42804, by norm_num⟩, p := 518131, hp := Block42752.hp518131, r := 158498, t := 341476, hrt := by decide, hc1 := Block42752.hc1518131, hpExp := Block42752.hpExp518131, ht := by decide },
  { original := ⟨42805, by norm_num⟩, p := 518131, hp := Block42752.hp518131, r := 462005, t := 381881, hrt := by decide, hc1 := Block42752.hc1518131, hpExp := Block42752.hpExp518131, ht := by decide },
  { original := ⟨42806, by norm_num⟩, p := 518131, hp := Block42752.hp518131, r := 467426, t := 312905, hrt := by decide, hc1 := Block42752.hc1518131, hpExp := Block42752.hpExp518131, ht := by decide },
  { original := ⟨42807, by norm_num⟩, p := 518153, hp := Block42752.hp518153, r := 268757, t := 13852, hrt := by decide, hc1 := Block42752.hc1518153, hpExp := Block42752.hpExp518153, ht := by decide },
  { original := ⟨42808, by norm_num⟩, p := 518153, hp := Block42752.hp518153, r := 431673, t := 142559, hrt := by decide, hc1 := Block42752.hc1518153, hpExp := Block42752.hpExp518153, ht := by decide },
  { original := ⟨42809, by norm_num⟩, p := 518153, hp := Block42752.hp518153, r := 497084, t := 361742, hrt := by decide, hc1 := Block42752.hc1518153, hpExp := Block42752.hpExp518153, ht := by decide },
  { original := ⟨42810, by norm_num⟩, p := 518159, hp := Block42752.hp518159, r := 120481, t := 155308, hrt := by decide, hc1 := Block42752.hc1518159, hpExp := Block42752.hpExp518159, ht := by decide },
  { original := ⟨42811, by norm_num⟩, p := 518191, hp := Block42752.hp518191, r := 334829, t := 512132, hrt := by decide, hc1 := Block42752.hc1518191, hpExp := Block42752.hpExp518191, ht := by decide },
  { original := ⟨42812, by norm_num⟩, p := 518191, hp := Block42752.hp518191, r := 464245, t := 85418, hrt := by decide, hc1 := Block42752.hc1518191, hpExp := Block42752.hpExp518191, ht := by decide },
  { original := ⟨42813, by norm_num⟩, p := 518191, hp := Block42752.hp518191, r := 504808, t := 438832, hrt := by decide, hc1 := Block42752.hc1518191, hpExp := Block42752.hpExp518191, ht := by decide },
  { original := ⟨42814, by norm_num⟩, p := 518207, hp := Block42752.hp518207, r := 129982, t := 489853, hrt := by decide, hc1 := Block42752.hc1518207, hpExp := Block42752.hpExp518207, ht := by decide },
  { original := ⟨42815, by norm_num⟩, p := 518209, hp := Block42752.hp518209, r := 22830, t := 195089, hrt := by decide, hc1 := Block42752.hc1518209, hpExp := Block42752.hpExp518209, ht := by decide },
  { original := ⟨42816, by norm_num⟩, p := 518233, hp := Block42752.hp518233, r := 269911, t := 378853, hrt := by decide, hc1 := Block42752.hc1518233, hpExp := Block42752.hpExp518233, ht := by decide },
  { original := ⟨42817, by norm_num⟩, p := 518249, hp := Block42752.hp518249, r := 173915, t := 291013, hrt := by decide, hc1 := Block42752.hc1518249, hpExp := Block42752.hpExp518249, ht := by decide },
  { original := ⟨42818, by norm_num⟩, p := 518249, hp := Block42752.hp518249, r := 420921, t := 276612, hrt := by decide, hc1 := Block42752.hc1518249, hpExp := Block42752.hpExp518249, ht := by decide },
  { original := ⟨42819, by norm_num⟩, p := 518249, hp := Block42752.hp518249, r := 514568, t := 468873, hrt := by decide, hc1 := Block42752.hc1518249, hpExp := Block42752.hpExp518249, ht := by decide },
  { original := ⟨42820, by norm_num⟩, p := 518291, hp := Block42752.hp518291, r := 174712, t := 3674, hrt := by decide, hc1 := Block42752.hc1518291, hpExp := Block42752.hpExp518291, ht := by decide },
  { original := ⟨42821, by norm_num⟩, p := 518291, hp := Block42752.hp518291, r := 478946, t := 434383, hrt := by decide, hc1 := Block42752.hc1518291, hpExp := Block42752.hpExp518291, ht := by decide },
  { original := ⟨42822, by norm_num⟩, p := 518291, hp := Block42752.hp518291, r := 503218, t := 80234, hrt := by decide, hc1 := Block42752.hc1518291, hpExp := Block42752.hpExp518291, ht := by decide },
  { original := ⟨42823, by norm_num⟩, p := 518299, hp := Block42752.hp518299, r := 157944, t := 279968, hrt := by decide, hc1 := Block42752.hc1518299, hpExp := Block42752.hpExp518299, ht := by decide },
  { original := ⟨42824, by norm_num⟩, p := 518311, hp := Block42752.hp518311, r := 442506, t := 56084, hrt := by decide, hc1 := Block42752.hc1518311, hpExp := Block42752.hpExp518311, ht := by decide },
  { original := ⟨42825, by norm_num⟩, p := 518327, hp := Block42752.hp518327, r := 96357, t := 412504, hrt := by decide, hc1 := Block42752.hc1518327, hpExp := Block42752.hpExp518327, ht := by decide },
  { original := ⟨42826, by norm_num⟩, p := 518341, hp := Block42752.hp518341, r := 33700, t := 304111, hrt := by decide, hc1 := Block42752.hc1518341, hpExp := Block42752.hpExp518341, ht := by decide },
  { original := ⟨42827, by norm_num⟩, p := 518387, hp := Block42752.hp518387, r := 471790, t := 412343, hrt := by decide, hc1 := Block42752.hc1518387, hpExp := Block42752.hpExp518387, ht := by decide },
  { original := ⟨42828, by norm_num⟩, p := 518389, hp := Block42752.hp518389, r := 92072, t := 237516, hrt := by decide, hc1 := Block42752.hc1518389, hpExp := Block42752.hpExp518389, ht := by decide },
  { original := ⟨42829, by norm_num⟩, p := 518389, hp := Block42752.hp518389, r := 429478, t := 387448, hrt := by decide, hc1 := Block42752.hc1518389, hpExp := Block42752.hpExp518389, ht := by decide },
  { original := ⟨42830, by norm_num⟩, p := 518389, hp := Block42752.hp518389, r := 494974, t := 411814, hrt := by decide, hc1 := Block42752.hc1518389, hpExp := Block42752.hpExp518389, ht := by decide },
  { original := ⟨42831, by norm_num⟩, p := 518411, hp := Block42752.hp518411, r := 187678, t := 2879, hrt := by decide, hc1 := Block42752.hc1518411, hpExp := Block42752.hpExp518411, ht := by decide },
  { original := ⟨42832, by norm_num⟩, p := 518417, hp := Block42752.hp518417, r := 342777, t := 7019, hrt := by decide, hc1 := Block42752.hc1518417, hpExp := Block42752.hpExp518417, ht := by decide },
  { original := ⟨42833, by norm_num⟩, p := 518429, hp := Block42752.hp518429, r := 90925, t := 231812, hrt := by decide, hc1 := Block42752.hc1518429, hpExp := Block42752.hpExp518429, ht := by decide },
  { original := ⟨42834, by norm_num⟩, p := 518431, hp := Block42752.hp518431, r := 325867, t := 416097, hrt := by decide, hc1 := Block42752.hc1518431, hpExp := Block42752.hpExp518431, ht := by decide },
  { original := ⟨42835, by norm_num⟩, p := 518447, hp := Block42752.hp518447, r := 452703, t := 189657, hrt := by decide, hc1 := Block42752.hc1518447, hpExp := Block42752.hpExp518447, ht := by decide },
  { original := ⟨42836, by norm_num⟩, p := 518509, hp := Block42752.hp518509, r := 247008, t := 350578, hrt := by decide, hc1 := Block42752.hc1518509, hpExp := Block42752.hpExp518509, ht := by decide },
  { original := ⟨42837, by norm_num⟩, p := 518521, hp := Block42752.hp518521, r := 301113, t := 27664, hrt := by decide, hc1 := Block42752.hc1518521, hpExp := Block42752.hpExp518521, ht := by decide },
  { original := ⟨42838, by norm_num⟩, p := 518521, hp := Block42752.hp518521, r := 407778, t := 4932, hrt := by decide, hc1 := Block42752.hc1518521, hpExp := Block42752.hpExp518521, ht := by decide },
  { original := ⟨42839, by norm_num⟩, p := 518521, hp := Block42752.hp518521, r := 498195, t := 485925, hrt := by decide, hc1 := Block42752.hc1518521, hpExp := Block42752.hpExp518521, ht := by decide },
  { original := ⟨42840, by norm_num⟩, p := 518533, hp := Block42752.hp518533, r := 266644, t := 367216, hrt := by decide, hc1 := Block42752.hc1518533, hpExp := Block42752.hpExp518533, ht := by decide },
  { original := ⟨42841, by norm_num⟩, p := 518543, hp := Block42752.hp518543, r := 73832, t := 98733, hrt := by decide, hc1 := Block42752.hc1518543, hpExp := Block42752.hpExp518543, ht := by decide },
  { original := ⟨42842, by norm_num⟩, p := 518543, hp := Block42752.hp518543, r := 359403, t := 146517, hrt := by decide, hc1 := Block42752.hc1518543, hpExp := Block42752.hpExp518543, ht := by decide },
  { original := ⟨42843, by norm_num⟩, p := 518543, hp := Block42752.hp518543, r := 434257, t := 273293, hrt := by decide, hc1 := Block42752.hc1518543, hpExp := Block42752.hpExp518543, ht := by decide },
  { original := ⟨42844, by norm_num⟩, p := 518587, hp := Block42752.hp518587, r := 295883, t := 321385, hrt := by decide, hc1 := Block42752.hc1518587, hpExp := Block42752.hpExp518587, ht := by decide },
  { original := ⟨42845, by norm_num⟩, p := 518597, hp := Block42752.hp518597, r := 27580, t := 28060, hrt := by decide, hc1 := Block42752.hc1518597, hpExp := Block42752.hpExp518597, ht := by decide },
  { original := ⟨42846, by norm_num⟩, p := 518597, hp := Block42752.hp518597, r := 61211, t := 49441, hrt := by decide, hc1 := Block42752.hc1518597, hpExp := Block42752.hpExp518597, ht := by decide },
  { original := ⟨42847, by norm_num⟩, p := 518597, hp := Block42752.hp518597, r := 478660, t := 441096, hrt := by decide, hc1 := Block42752.hc1518597, hpExp := Block42752.hpExp518597, ht := by decide },
  { original := ⟨42848, by norm_num⟩, p := 518621, hp := Block42752.hp518621, r := 453590, t := 400299, hrt := by decide, hc1 := Block42752.hc1518621, hpExp := Block42752.hpExp518621, ht := by decide },
  { original := ⟨42849, by norm_num⟩, p := 518717, hp := Block42752.hp518717, r := 472740, t := 171908, hrt := by decide, hc1 := Block42752.hc1518717, hpExp := Block42752.hpExp518717, ht := by decide },
  { original := ⟨42850, by norm_num⟩, p := 518729, hp := Block42752.hp518729, r := 465690, t := 312239, hrt := by decide, hc1 := Block42752.hc1518729, hpExp := Block42752.hpExp518729, ht := by decide },
  { original := ⟨42851, by norm_num⟩, p := 518741, hp := Block42752.hp518741, r := 184910, t := 98789, hrt := by decide, hc1 := Block42752.hc1518741, hpExp := Block42752.hpExp518741, ht := by decide },
  { original := ⟨42852, by norm_num⟩, p := 518759, hp := Block42752.hp518759, r := 393426, t := 286837, hrt := by decide, hc1 := Block42752.hc1518759, hpExp := Block42752.hpExp518759, ht := by decide },
  { original := ⟨42853, by norm_num⟩, p := 518761, hp := Block42752.hp518761, r := 143848, t := 269764, hrt := by decide, hc1 := Block42752.hc1518761, hpExp := Block42752.hpExp518761, ht := by decide },
  { original := ⟨42854, by norm_num⟩, p := 518761, hp := Block42752.hp518761, r := 185921, t := 455474, hrt := by decide, hc1 := Block42752.hc1518761, hpExp := Block42752.hpExp518761, ht := by decide },
  { original := ⟨42855, by norm_num⟩, p := 518761, hp := Block42752.hp518761, r := 406730, t := 312284, hrt := by decide, hc1 := Block42752.hc1518761, hpExp := Block42752.hpExp518761, ht := by decide },
  { original := ⟨42856, by norm_num⟩, p := 518767, hp := Block42752.hp518767, r := 168716, t := 1092, hrt := by decide, hc1 := Block42752.hc1518767, hpExp := Block42752.hpExp518767, ht := by decide },
  { original := ⟨42857, by norm_num⟩, p := 518779, hp := Block42752.hp518779, r := 227220, t := 382881, hrt := by decide, hc1 := Block42752.hc1518779, hpExp := Block42752.hpExp518779, ht := by decide },
  { original := ⟨42858, by norm_num⟩, p := 518779, hp := Block42752.hp518779, r := 413580, t := 409314, hrt := by decide, hc1 := Block42752.hc1518779, hpExp := Block42752.hpExp518779, ht := by decide },
  { original := ⟨42859, by norm_num⟩, p := 518779, hp := Block42752.hp518779, r := 479410, t := 245363, hrt := by decide, hc1 := Block42752.hc1518779, hpExp := Block42752.hpExp518779, ht := by decide },
  { original := ⟨42860, by norm_num⟩, p := 518801, hp := Block42752.hp518801, r := 455162, t := 298433, hrt := by decide, hc1 := Block42752.hc1518801, hpExp := Block42752.hpExp518801, ht := by decide },
  { original := ⟨42861, by norm_num⟩, p := 518807, hp := Block42752.hp518807, r := 374148, t := 42642, hrt := by decide, hc1 := Block42752.hc1518807, hpExp := Block42752.hpExp518807, ht := by decide },
  { original := ⟨42862, by norm_num⟩, p := 518813, hp := Block42752.hp518813, r := 437991, t := 447241, hrt := by decide, hc1 := Block42752.hc1518813, hpExp := Block42752.hpExp518813, ht := by decide },
  { original := ⟨42863, by norm_num⟩, p := 518831, hp := Block42752.hp518831, r := 211194, t := 452109, hrt := by decide, hc1 := Block42752.hc1518831, hpExp := Block42752.hpExp518831, ht := by decide },
  { original := ⟨42864, by norm_num⟩, p := 518863, hp := Block42752.hp518863, r := 266053, t := 256064, hrt := by decide, hc1 := Block42752.hc1518863, hpExp := Block42752.hpExp518863, ht := by decide },
  { original := ⟨42865, by norm_num⟩, p := 518893, hp := Block42752.hp518893, r := 379216, t := 173154, hrt := by decide, hc1 := Block42752.hc1518893, hpExp := Block42752.hpExp518893, ht := by decide },
  { original := ⟨42866, by norm_num⟩, p := 518933, hp := Block42752.hp518933, r := 395228, t := 180700, hrt := by decide, hc1 := Block42752.hc1518933, hpExp := Block42752.hpExp518933, ht := by decide },
  { original := ⟨42867, by norm_num⟩, p := 518953, hp := Block42752.hp518953, r := 109973, t := 338228, hrt := by decide, hc1 := Block42752.hc1518953, hpExp := Block42752.hpExp518953, ht := by decide },
  { original := ⟨42868, by norm_num⟩, p := 518983, hp := Block42752.hp518983, r := 460213, t := 429117, hrt := by decide, hc1 := Block42752.hc1518983, hpExp := Block42752.hpExp518983, ht := by decide },
  { original := ⟨42869, by norm_num⟩, p := 518989, hp := Block42752.hp518989, r := 121526, t := 382625, hrt := by decide, hc1 := Block42752.hc1518989, hpExp := Block42752.hpExp518989, ht := by decide },
  { original := ⟨42870, by norm_num⟩, p := 519011, hp := Block42752.hp519011, r := 133678, t := 185298, hrt := by decide, hc1 := Block42752.hc1519011, hpExp := Block42752.hpExp519011, ht := by decide },
  { original := ⟨42871, by norm_num⟩, p := 519031, hp := Block42752.hp519031, r := 409426, t := 473671, hrt := by decide, hc1 := Block42752.hc1519031, hpExp := Block42752.hpExp519031, ht := by decide },
  { original := ⟨42872, by norm_num⟩, p := 519067, hp := Block42752.hp519067, r := 159172, t := 271448, hrt := by decide, hc1 := Block42752.hc1519067, hpExp := Block42752.hpExp519067, ht := by decide },
  { original := ⟨42873, by norm_num⟩, p := 519083, hp := Block42752.hp519083, r := 354482, t := 349957, hrt := by decide, hc1 := Block42752.hc1519083, hpExp := Block42752.hpExp519083, ht := by decide },
  { original := ⟨42874, by norm_num⟩, p := 519091, hp := Block42752.hp519091, r := 207024, t := 420921, hrt := by decide, hc1 := Block42752.hc1519091, hpExp := Block42752.hpExp519091, ht := by decide },
  { original := ⟨42875, by norm_num⟩, p := 519097, hp := Block42752.hp519097, r := 129658, t := 184039, hrt := by decide, hc1 := Block42752.hc1519097, hpExp := Block42752.hpExp519097, ht := by decide },
  { original := ⟨42876, by norm_num⟩, p := 519097, hp := Block42752.hp519097, r := 362572, t := 406639, hrt := by decide, hc1 := Block42752.hc1519097, hpExp := Block42752.hpExp519097, ht := by decide },
  { original := ⟨42877, by norm_num⟩, p := 519097, hp := Block42752.hp519097, r := 391645, t := 447516, hrt := by decide, hc1 := Block42752.hc1519097, hpExp := Block42752.hpExp519097, ht := by decide },
  { original := ⟨42878, by norm_num⟩, p := 519107, hp := Block42752.hp519107, r := 328125, t := 37069, hrt := by decide, hc1 := Block42752.hc1519107, hpExp := Block42752.hpExp519107, ht := by decide },
  { original := ⟨42879, by norm_num⟩, p := 519119, hp := Block42752.hp519119, r := 259205, t := 6063, hrt := by decide, hc1 := Block42752.hc1519119, hpExp := Block42752.hpExp519119, ht := by decide },
  { original := ⟨42880, by norm_num⟩, p := 519119, hp := Block42752.hp519119, r := 438018, t := 267769, hrt := by decide, hc1 := Block42752.hc1519119, hpExp := Block42752.hpExp519119, ht := by decide },
  { original := ⟨42881, by norm_num⟩, p := 519119, hp := Block42752.hp519119, r := 513224, t := 245287, hrt := by decide, hc1 := Block42752.hc1519119, hpExp := Block42752.hpExp519119, ht := by decide },
  { original := ⟨42882, by norm_num⟩, p := 519121, hp := Block42752.hp519121, r := 34617, t := 2291, hrt := by decide, hc1 := Block42752.hc1519121, hpExp := Block42752.hpExp519121, ht := by decide },
  { original := ⟨42883, by norm_num⟩, p := 519131, hp := Block42752.hp519131, r := 20809, t := 474771, hrt := by decide, hc1 := Block42752.hc1519131, hpExp := Block42752.hpExp519131, ht := by decide },
  { original := ⟨42884, by norm_num⟩, p := 519161, hp := Block42752.hp519161, r := 26796, t := 230173, hrt := by decide, hc1 := Block42752.hc1519161, hpExp := Block42752.hpExp519161, ht := by decide },
  { original := ⟨42885, by norm_num⟩, p := 519227, hp := Block42752.hp519227, r := 183005, t := 423192, hrt := by decide, hc1 := Block42752.hc1519227, hpExp := Block42752.hpExp519227, ht := by decide },
  { original := ⟨42886, by norm_num⟩, p := 519227, hp := Block42752.hp519227, r := 224039, t := 324432, hrt := by decide, hc1 := Block42752.hc1519227, hpExp := Block42752.hpExp519227, ht := by decide },
  { original := ⟨42887, by norm_num⟩, p := 519227, hp := Block42752.hp519227, r := 495595, t := 290830, hrt := by decide, hc1 := Block42752.hc1519227, hpExp := Block42752.hpExp519227, ht := by decide },
  { original := ⟨42888, by norm_num⟩, p := 519247, hp := Block42752.hp519247, r := 460048, t := 31457, hrt := by decide, hc1 := Block42752.hc1519247, hpExp := Block42752.hpExp519247, ht := by decide },
  { original := ⟨42889, by norm_num⟩, p := 519257, hp := Block42752.hp519257, r := 339945, t := 434854, hrt := by decide, hc1 := Block42752.hc1519257, hpExp := Block42752.hpExp519257, ht := by decide },
  { original := ⟨42890, by norm_num⟩, p := 519269, hp := Block42752.hp519269, r := 233788, t := 63175, hrt := by decide, hc1 := Block42752.hc1519269, hpExp := Block42752.hpExp519269, ht := by decide },
  { original := ⟨42891, by norm_num⟩, p := 519283, hp := Block42752.hp519283, r := 78183, t := 105670, hrt := by decide, hc1 := Block42752.hc1519283, hpExp := Block42752.hpExp519283, ht := by decide },
  { original := ⟨42892, by norm_num⟩, p := 519287, hp := Block42752.hp519287, r := 352756, t := 156684, hrt := by decide, hc1 := Block42752.hc1519287, hpExp := Block42752.hpExp519287, ht := by decide },
  { original := ⟨42893, by norm_num⟩, p := 519307, hp := Block42752.hp519307, r := 357955, t := 110428, hrt := by decide, hc1 := Block42752.hc1519307, hpExp := Block42752.hpExp519307, ht := by decide },
  { original := ⟨42894, by norm_num⟩, p := 519349, hp := Block42752.hp519349, r := 367707, t := 74557, hrt := by decide, hc1 := Block42752.hc1519349, hpExp := Block42752.hpExp519349, ht := by decide },
  { original := ⟨42895, by norm_num⟩, p := 519373, hp := Block42752.hp519373, r := 283882, t := 14558, hrt := by decide, hc1 := Block42752.hc1519373, hpExp := Block42752.hpExp519373, ht := by decide },
  { original := ⟨42896, by norm_num⟩, p := 519487, hp := Block42752.hp519487, r := 378331, t := 421842, hrt := by decide, hc1 := Block42752.hc1519487, hpExp := Block42752.hpExp519487, ht := by decide },
  { original := ⟨42897, by norm_num⟩, p := 519509, hp := Block42752.hp519509, r := 450534, t := 361584, hrt := by decide, hc1 := Block42752.hc1519509, hpExp := Block42752.hpExp519509, ht := by decide },
  { original := ⟨42898, by norm_num⟩, p := 519521, hp := Block42752.hp519521, r := 300907, t := 34102, hrt := by decide, hc1 := Block42752.hc1519521, hpExp := Block42752.hpExp519521, ht := by decide },
  { original := ⟨42899, by norm_num⟩, p := 519523, hp := Block42752.hp519523, r := 292111, t := 115467, hrt := by decide, hc1 := Block42752.hc1519523, hpExp := Block42752.hpExp519523, ht := by decide },
  { original := ⟨42900, by norm_num⟩, p := 519551, hp := Block42752.hp519551, r := 413450, t := 470294, hrt := by decide, hc1 := Block42752.hc1519551, hpExp := Block42752.hpExp519551, ht := by decide },
  { original := ⟨42901, by norm_num⟩, p := 519553, hp := Block42752.hp519553, r := 236673, t := 478397, hrt := by decide, hc1 := Block42752.hc1519553, hpExp := Block42752.hpExp519553, ht := by decide },
  { original := ⟨42902, by norm_num⟩, p := 519577, hp := Block42752.hp519577, r := 329393, t := 443891, hrt := by decide, hc1 := Block42752.hc1519577, hpExp := Block42752.hpExp519577, ht := by decide },
  { original := ⟨42903, by norm_num⟩, p := 519611, hp := Block42752.hp519611, r := 221691, t := 216889, hrt := by decide, hc1 := Block42752.hc1519611, hpExp := Block42752.hpExp519611, ht := by decide },
  { original := ⟨42904, by norm_num⟩, p := 519643, hp := Block42752.hp519643, r := 220973, t := 92229, hrt := by decide, hc1 := Block42752.hc1519643, hpExp := Block42752.hpExp519643, ht := by decide },
  { original := ⟨42905, by norm_num⟩, p := 519647, hp := Block42752.hp519647, r := 477111, t := 167652, hrt := by decide, hc1 := Block42752.hc1519647, hpExp := Block42752.hpExp519647, ht := by decide },
  { original := ⟨42906, by norm_num⟩, p := 519667, hp := Block42752.hp519667, r := 200013, t := 414528, hrt := by decide, hc1 := Block42752.hc1519667, hpExp := Block42752.hpExp519667, ht := by decide },
  { original := ⟨42907, by norm_num⟩, p := 519683, hp := Block42752.hp519683, r := 320768, t := 382513, hrt := by decide, hc1 := Block42752.hc1519683, hpExp := Block42752.hpExp519683, ht := by decide },
  { original := ⟨42908, by norm_num⟩, p := 519691, hp := Block42752.hp519691, r := 151011, t := 246093, hrt := by decide, hc1 := Block42752.hc1519691, hpExp := Block42752.hpExp519691, ht := by decide },
  { original := ⟨42909, by norm_num⟩, p := 519703, hp := Block42752.hp519703, r := 430619, t := 305549, hrt := by decide, hc1 := Block42752.hc1519703, hpExp := Block42752.hpExp519703, ht := by decide },
  { original := ⟨42910, by norm_num⟩, p := 519713, hp := Block42752.hp519713, r := 245778, t := 229709, hrt := by decide, hc1 := Block42752.hc1519713, hpExp := Block42752.hpExp519713, ht := by decide },
  { original := ⟨42911, by norm_num⟩, p := 519737, hp := Block42752.hp519737, r := 473633, t := 45571, hrt := by decide, hc1 := Block42752.hc1519737, hpExp := Block42752.hpExp519737, ht := by decide },
  { original := ⟨42912, by norm_num⟩, p := 519793, hp := Block42752.hp519793, r := 328229, t := 142635, hrt := by decide, hc1 := Block42752.hc1519793, hpExp := Block42752.hpExp519793, ht := by decide },
  { original := ⟨42913, by norm_num⟩, p := 519803, hp := Block42752.hp519803, r := 50268, t := 39117, hrt := by decide, hc1 := Block42752.hc1519803, hpExp := Block42752.hpExp519803, ht := by decide },
  { original := ⟨42914, by norm_num⟩, p := 519817, hp := Block42752.hp519817, r := 82318, t := 484070, hrt := by decide, hc1 := Block42752.hc1519817, hpExp := Block42752.hpExp519817, ht := by decide },
  { original := ⟨42915, by norm_num⟩, p := 519881, hp := Block42752.hp519881, r := 328487, t := 399273, hrt := by decide, hc1 := Block42752.hc1519881, hpExp := Block42752.hpExp519881, ht := by decide },
  { original := ⟨42916, by norm_num⟩, p := 519907, hp := Block42752.hp519907, r := 123201, t := 327842, hrt := by decide, hc1 := Block42752.hc1519907, hpExp := Block42752.hpExp519907, ht := by decide },
  { original := ⟨42917, by norm_num⟩, p := 519907, hp := Block42752.hp519907, r := 377856, t := 395048, hrt := by decide, hc1 := Block42752.hc1519907, hpExp := Block42752.hpExp519907, ht := by decide },
  { original := ⟨42918, by norm_num⟩, p := 519907, hp := Block42752.hp519907, r := 381122, t := 316924, hrt := by decide, hc1 := Block42752.hc1519907, hpExp := Block42752.hpExp519907, ht := by decide },
  { original := ⟨42919, by norm_num⟩, p := 519917, hp := Block42752.hp519917, r := 40196, t := 109030, hrt := by decide, hc1 := Block42752.hc1519917, hpExp := Block42752.hpExp519917, ht := by decide },
  { original := ⟨42920, by norm_num⟩, p := 519923, hp := Block42752.hp519923, r := 490814, t := 278833, hrt := by decide, hc1 := Block42752.hc1519923, hpExp := Block42752.hpExp519923, ht := by decide },
  { original := ⟨42921, by norm_num⟩, p := 519943, hp := Block42752.hp519943, r := 5024, t := 515131, hrt := by decide, hc1 := Block42752.hc1519943, hpExp := Block42752.hpExp519943, ht := by decide },
  { original := ⟨42922, by norm_num⟩, p := 519947, hp := Block42752.hp519947, r := 159981, t := 341938, hrt := by decide, hc1 := Block42752.hc1519947, hpExp := Block42752.hpExp519947, ht := by decide },
  { original := ⟨42923, by norm_num⟩, p := 519989, hp := Block42752.hp519989, r := 98951, t := 466564, hrt := by decide, hc1 := Block42752.hc1519989, hpExp := Block42752.hpExp519989, ht := by decide },
  { original := ⟨42924, by norm_num⟩, p := 519989, hp := Block42752.hp519989, r := 193619, t := 262532, hrt := by decide, hc1 := Block42752.hc1519989, hpExp := Block42752.hpExp519989, ht := by decide },
  { original := ⟨42925, by norm_num⟩, p := 519989, hp := Block42752.hp519989, r := 509329, t := 310882, hrt := by decide, hc1 := Block42752.hc1519989, hpExp := Block42752.hpExp519989, ht := by decide },
  { original := ⟨42926, by norm_num⟩, p := 520019, hp := Block42752.hp520019, r := 295096, t := 411364, hrt := by decide, hc1 := Block42752.hc1520019, hpExp := Block42752.hpExp520019, ht := by decide },
  { original := ⟨42927, by norm_num⟩, p := 520063, hp := Block42752.hp520063, r := 173130, t := 481415, hrt := by decide, hc1 := Block42752.hc1520063, hpExp := Block42752.hpExp520063, ht := by decide },
  { original := ⟨42928, by norm_num⟩, p := 520067, hp := Block42752.hp520067, r := 170116, t := 230175, hrt := by decide, hc1 := Block42752.hc1520067, hpExp := Block42752.hpExp520067, ht := by decide },
  { original := ⟨42929, by norm_num⟩, p := 520067, hp := Block42752.hp520067, r := 226834, t := 308366, hrt := by decide, hc1 := Block42752.hc1520067, hpExp := Block42752.hpExp520067, ht := by decide },
  { original := ⟨42930, by norm_num⟩, p := 520067, hp := Block42752.hp520067, r := 487078, t := 501593, hrt := by decide, hc1 := Block42752.hc1520067, hpExp := Block42752.hpExp520067, ht := by decide },
  { original := ⟨42931, by norm_num⟩, p := 520103, hp := Block42752.hp520103, r := 290593, t := 144535, hrt := by decide, hc1 := Block42752.hc1520103, hpExp := Block42752.hpExp520103, ht := by decide },
  { original := ⟨42932, by norm_num⟩, p := 520103, hp := Block42752.hp520103, r := 329643, t := 330355, hrt := by decide, hc1 := Block42752.hc1520103, hpExp := Block42752.hpExp520103, ht := by decide },
  { original := ⟨42933, by norm_num⟩, p := 520103, hp := Block42752.hp520103, r := 462457, t := 45213, hrt := by decide, hc1 := Block42752.hc1520103, hpExp := Block42752.hpExp520103, ht := by decide },
  { original := ⟨42934, by norm_num⟩, p := 520111, hp := Block42752.hp520111, r := 44477, t := 234253, hrt := by decide, hc1 := Block42752.hc1520111, hpExp := Block42752.hpExp520111, ht := by decide },
  { original := ⟨42935, by norm_num⟩, p := 520123, hp := Block42752.hp520123, r := 86790, t := 177650, hrt := by decide, hc1 := Block42752.hc1520123, hpExp := Block42752.hpExp520123, ht := by decide },
  { original := ⟨42936, by norm_num⟩, p := 520123, hp := Block42752.hp520123, r := 269426, t := 156172, hrt := by decide, hc1 := Block42752.hc1520123, hpExp := Block42752.hpExp520123, ht := by decide },
  { original := ⟨42937, by norm_num⟩, p := 520123, hp := Block42752.hp520123, r := 512427, t := 186301, hrt := by decide, hc1 := Block42752.hc1520123, hpExp := Block42752.hpExp520123, ht := by decide },
  { original := ⟨42938, by norm_num⟩, p := 520151, hp := Block42752.hp520151, r := 139617, t := 171095, hrt := by decide, hc1 := Block42752.hc1520151, hpExp := Block42752.hpExp520151, ht := by decide },
  { original := ⟨42939, by norm_num⟩, p := 520151, hp := Block42752.hp520151, r := 214052, t := 331661, hrt := by decide, hc1 := Block42752.hc1520151, hpExp := Block42752.hpExp520151, ht := by decide },
  { original := ⟨42940, by norm_num⟩, p := 520151, hp := Block42752.hp520151, r := 425842, t := 17395, hrt := by decide, hc1 := Block42752.hc1520151, hpExp := Block42752.hpExp520151, ht := by decide },
  { original := ⟨42941, by norm_num⟩, p := 520193, hp := Block42752.hp520193, r := 127385, t := 407098, hrt := by decide, hc1 := Block42752.hc1520193, hpExp := Block42752.hpExp520193, ht := by decide },
  { original := ⟨42942, by norm_num⟩, p := 520193, hp := Block42752.hp520193, r := 172359, t := 216311, hrt := by decide, hc1 := Block42752.hc1520193, hpExp := Block42752.hpExp520193, ht := by decide },
  { original := ⟨42943, by norm_num⟩, p := 520193, hp := Block42752.hp520193, r := 175285, t := 416977, hrt := by decide, hc1 := Block42752.hc1520193, hpExp := Block42752.hpExp520193, ht := by decide },
  { original := ⟨42944, by norm_num⟩, p := 520213, hp := Block42752.hp520213, r := 225730, t := 78252, hrt := by decide, hc1 := Block42752.hc1520213, hpExp := Block42752.hpExp520213, ht := by decide },
  { original := ⟨42945, by norm_num⟩, p := 520241, hp := Block42752.hp520241, r := 128698, t := 449489, hrt := by decide, hc1 := Block42752.hc1520241, hpExp := Block42752.hpExp520241, ht := by decide },
  { original := ⟨42946, by norm_num⟩, p := 520297, hp := Block42752.hp520297, r := 32619, t := 221252, hrt := by decide, hc1 := Block42752.hc1520297, hpExp := Block42752.hpExp520297, ht := by decide },
  { original := ⟨42947, by norm_num⟩, p := 520309, hp := Block42752.hp520309, r := 23140, t := 392745, hrt := by decide, hc1 := Block42752.hc1520309, hpExp := Block42752.hpExp520309, ht := by decide },
  { original := ⟨42948, by norm_num⟩, p := 520309, hp := Block42752.hp520309, r := 472219, t := 400819, hrt := by decide, hc1 := Block42752.hc1520309, hpExp := Block42752.hpExp520309, ht := by decide },
  { original := ⟨42949, by norm_num⟩, p := 520309, hp := Block42752.hp520309, r := 512453, t := 247054, hrt := by decide, hc1 := Block42752.hc1520309, hpExp := Block42752.hpExp520309, ht := by decide },
  { original := ⟨42950, by norm_num⟩, p := 520313, hp := Block42752.hp520313, r := 378014, t := 225824, hrt := by decide, hc1 := Block42752.hc1520313, hpExp := Block42752.hpExp520313, ht := by decide },
  { original := ⟨42951, by norm_num⟩, p := 520339, hp := Block42752.hp520339, r := 132755, t := 486285, hrt := by decide, hc1 := Block42752.hc1520339, hpExp := Block42752.hpExp520339, ht := by decide },
  { original := ⟨42952, by norm_num⟩, p := 520349, hp := Block42752.hp520349, r := 243174, t := 227671, hrt := by decide, hc1 := Block42752.hc1520349, hpExp := Block42752.hpExp520349, ht := by decide },
  { original := ⟨42953, by norm_num⟩, p := 520357, hp := Block42752.hp520357, r := 310431, t := 97374, hrt := by decide, hc1 := Block42752.hc1520357, hpExp := Block42752.hpExp520357, ht := by decide },
  { original := ⟨42954, by norm_num⟩, p := 520361, hp := Block42752.hp520361, r := 67255, t := 454834, hrt := by decide, hc1 := Block42752.hc1520361, hpExp := Block42752.hpExp520361, ht := by decide },
  { original := ⟨42955, by norm_num⟩, p := 520363, hp := Block42752.hp520363, r := 419685, t := 331459, hrt := by decide, hc1 := Block42752.hc1520363, hpExp := Block42752.hpExp520363, ht := by decide },
  { original := ⟨42956, by norm_num⟩, p := 520379, hp := Block42752.hp520379, r := 116923, t := 363738, hrt := by decide, hc1 := Block42752.hc1520379, hpExp := Block42752.hpExp520379, ht := by decide },
  { original := ⟨42957, by norm_num⟩, p := 520381, hp := Block42752.hp520381, r := 163049, t := 212972, hrt := by decide, hc1 := Block42752.hc1520381, hpExp := Block42752.hpExp520381, ht := by decide },
  { original := ⟨42958, by norm_num⟩, p := 520393, hp := Block42752.hp520393, r := 156266, t := 201577, hrt := by decide, hc1 := Block42752.hc1520393, hpExp := Block42752.hpExp520393, ht := by decide },
  { original := ⟨42959, by norm_num⟩, p := 520393, hp := Block42752.hp520393, r := 449580, t := 5068, hrt := by decide, hc1 := Block42752.hc1520393, hpExp := Block42752.hpExp520393, ht := by decide },
  { original := ⟨42960, by norm_num⟩, p := 520393, hp := Block42752.hp520393, r := 506015, t := 313748, hrt := by decide, hc1 := Block42752.hc1520393, hpExp := Block42752.hpExp520393, ht := by decide },
  { original := ⟨42961, by norm_num⟩, p := 520409, hp := Block42752.hp520409, r := 429837, t := 262544, hrt := by decide, hc1 := Block42752.hc1520409, hpExp := Block42752.hpExp520409, ht := by decide },
  { original := ⟨42962, by norm_num⟩, p := 520411, hp := Block42752.hp520411, r := 16832, t := 264559, hrt := by decide, hc1 := Block42752.hc1520411, hpExp := Block42752.hpExp520411, ht := by decide },
  { original := ⟨42963, by norm_num⟩, p := 520423, hp := Block42752.hp520423, r := 495529, t := 324865, hrt := by decide, hc1 := Block42752.hc1520423, hpExp := Block42752.hpExp520423, ht := by decide },
  { original := ⟨42964, by norm_num⟩, p := 520433, hp := Block42752.hp520433, r := 445537, t := 70543, hrt := by decide, hc1 := Block42752.hc1520433, hpExp := Block42752.hpExp520433, ht := by decide },
  { original := ⟨42965, by norm_num⟩, p := 520447, hp := Block42752.hp520447, r := 273947, t := 60869, hrt := by decide, hc1 := Block42752.hc1520447, hpExp := Block42752.hpExp520447, ht := by decide },
  { original := ⟨42966, by norm_num⟩, p := 520447, hp := Block42752.hp520447, r := 285183, t := 487580, hrt := by decide, hc1 := Block42752.hc1520447, hpExp := Block42752.hpExp520447, ht := by decide },
  { original := ⟨42967, by norm_num⟩, p := 520447, hp := Block42752.hp520447, r := 360044, t := 492445, hrt := by decide, hc1 := Block42752.hc1520447, hpExp := Block42752.hpExp520447, ht := by decide },
  { original := ⟨42968, by norm_num⟩, p := 520451, hp := Block42752.hp520451, r := 43972, t := 372127, hrt := by decide, hc1 := Block42752.hc1520451, hpExp := Block42752.hpExp520451, ht := by decide },
  { original := ⟨42969, by norm_num⟩, p := 520451, hp := Block42752.hp520451, r := 105279, t := 229474, hrt := by decide, hc1 := Block42752.hc1520451, hpExp := Block42752.hpExp520451, ht := by decide },
  { original := ⟨42970, by norm_num⟩, p := 520451, hp := Block42752.hp520451, r := 460529, t := 439301, hrt := by decide, hc1 := Block42752.hc1520451, hpExp := Block42752.hpExp520451, ht := by decide },
  { original := ⟨42971, by norm_num⟩, p := 520529, hp := Block42752.hp520529, r := 131966, t := 55634, hrt := by decide, hc1 := Block42752.hc1520529, hpExp := Block42752.hpExp520529, ht := by decide },
  { original := ⟨42972, by norm_num⟩, p := 520547, hp := Block42752.hp520547, r := 32269, t := 441513, hrt := by decide, hc1 := Block42752.hc1520547, hpExp := Block42752.hpExp520547, ht := by decide },
  { original := ⟨42973, by norm_num⟩, p := 520549, hp := Block42752.hp520549, r := 149045, t := 256439, hrt := by decide, hc1 := Block42752.hc1520549, hpExp := Block42752.hpExp520549, ht := by decide },
  { original := ⟨42974, by norm_num⟩, p := 520571, hp := Block42752.hp520571, r := 260181, t := 284470, hrt := by decide, hc1 := Block42752.hc1520571, hpExp := Block42752.hpExp520571, ht := by decide },
  { original := ⟨42975, by norm_num⟩, p := 520589, hp := Block42752.hp520589, r := 348524, t := 335648, hrt := by decide, hc1 := Block42752.hc1520589, hpExp := Block42752.hpExp520589, ht := by decide },
  { original := ⟨42976, by norm_num⟩, p := 520609, hp := Block42752.hp520609, r := 158584, t := 512044, hrt := by decide, hc1 := Block42752.hc1520609, hpExp := Block42752.hpExp520609, ht := by decide },
  { original := ⟨42977, by norm_num⟩, p := 520609, hp := Block42752.hp520609, r := 293321, t := 153230, hrt := by decide, hc1 := Block42752.hc1520609, hpExp := Block42752.hpExp520609, ht := by decide },
  { original := ⟨42978, by norm_num⟩, p := 520609, hp := Block42752.hp520609, r := 490286, t := 375944, hrt := by decide, hc1 := Block42752.hc1520609, hpExp := Block42752.hpExp520609, ht := by decide },
  { original := ⟨42979, by norm_num⟩, p := 520621, hp := Block42752.hp520621, r := 164643, t := 251235, hrt := by decide, hc1 := Block42752.hc1520621, hpExp := Block42752.hpExp520621, ht := by decide },
  { original := ⟨42980, by norm_num⟩, p := 520633, hp := Block42752.hp520633, r := 246559, t := 436744, hrt := by decide, hc1 := Block42752.hc1520633, hpExp := Block42752.hpExp520633, ht := by decide },
  { original := ⟨42981, by norm_num⟩, p := 520679, hp := Block42752.hp520679, r := 51877, t := 477356, hrt := by decide, hc1 := Block42752.hc1520679, hpExp := Block42752.hpExp520679, ht := by decide },
  { original := ⟨42982, by norm_num⟩, p := 520691, hp := Block42752.hp520691, r := 166435, t := 373640, hrt := by decide, hc1 := Block42752.hc1520691, hpExp := Block42752.hpExp520691, ht := by decide },
  { original := ⟨42983, by norm_num⟩, p := 520699, hp := Block42752.hp520699, r := 284641, t := 481930, hrt := by decide, hc1 := Block42752.hc1520699, hpExp := Block42752.hpExp520699, ht := by decide },
  { original := ⟨42984, by norm_num⟩, p := 520717, hp := Block42752.hp520717, r := 424719, t := 27582, hrt := by decide, hc1 := Block42752.hc1520717, hpExp := Block42752.hpExp520717, ht := by decide },
  { original := ⟨42985, by norm_num⟩, p := 520747, hp := Block42752.hp520747, r := 62303, t := 446240, hrt := by decide, hc1 := Block42752.hc1520747, hpExp := Block42752.hpExp520747, ht := by decide },
  { original := ⟨42986, by norm_num⟩, p := 520747, hp := Block42752.hp520747, r := 66968, t := 316300, hrt := by decide, hc1 := Block42752.hc1520747, hpExp := Block42752.hpExp520747, ht := by decide },
  { original := ⟨42987, by norm_num⟩, p := 520747, hp := Block42752.hp520747, r := 445143, t := 278954, hrt := by decide, hc1 := Block42752.hc1520747, hpExp := Block42752.hpExp520747, ht := by decide },
  { original := ⟨42988, by norm_num⟩, p := 520759, hp := Block42752.hp520759, r := 446023, t := 233041, hrt := by decide, hc1 := Block42752.hc1520759, hpExp := Block42752.hpExp520759, ht := by decide },
  { original := ⟨42989, by norm_num⟩, p := 520763, hp := Block42752.hp520763, r := 218009, t := 454755, hrt := by decide, hc1 := Block42752.hc1520763, hpExp := Block42752.hpExp520763, ht := by decide },
  { original := ⟨42990, by norm_num⟩, p := 520813, hp := Block42752.hp520813, r := 416240, t := 103667, hrt := by decide, hc1 := Block42752.hc1520813, hpExp := Block42752.hpExp520813, ht := by decide },
  { original := ⟨42991, by norm_num⟩, p := 520837, hp := Block42752.hp520837, r := 139283, t := 473374, hrt := by decide, hc1 := Block42752.hc1520837, hpExp := Block42752.hpExp520837, ht := by decide },
  { original := ⟨42992, by norm_num⟩, p := 520841, hp := Block42752.hp520841, r := 109204, t := 261108, hrt := by decide, hc1 := Block42752.hc1520841, hpExp := Block42752.hpExp520841, ht := by decide },
  { original := ⟨42993, by norm_num⟩, p := 520841, hp := Block42752.hp520841, r := 308488, t := 348386, hrt := by decide, hc1 := Block42752.hc1520841, hpExp := Block42752.hpExp520841, ht := by decide },
  { original := ⟨42994, by norm_num⟩, p := 520841, hp := Block42752.hp520841, r := 354870, t := 432188, hrt := by decide, hc1 := Block42752.hc1520841, hpExp := Block42752.hpExp520841, ht := by decide },
  { original := ⟨42995, by norm_num⟩, p := 520853, hp := Block42752.hp520853, r := 82004, t := 89763, hrt := by decide, hc1 := Block42752.hc1520853, hpExp := Block42752.hpExp520853, ht := by decide },
  { original := ⟨42996, by norm_num⟩, p := 520889, hp := Block42752.hp520889, r := 506063, t := 49494, hrt := by decide, hc1 := Block42752.hc1520889, hpExp := Block42752.hpExp520889, ht := by decide },
  { original := ⟨42997, by norm_num⟩, p := 520913, hp := Block42752.hp520913, r := 284851, t := 260827, hrt := by decide, hc1 := Block42752.hc1520913, hpExp := Block42752.hpExp520913, ht := by decide },
  { original := ⟨42998, by norm_num⟩, p := 520957, hp := Block42752.hp520957, r := 246149, t := 363083, hrt := by decide, hc1 := Block42752.hc1520957, hpExp := Block42752.hpExp520957, ht := by decide },
  { original := ⟨42999, by norm_num⟩, p := 520967, hp := Block42752.hp520967, r := 56330, t := 392810, hrt := by decide, hc1 := Block42752.hc1520967, hpExp := Block42752.hpExp520967, ht := by decide },
  { original := ⟨43000, by norm_num⟩, p := 520969, hp := Block42752.hp520969, r := 257883, t := 21643, hrt := by decide, hc1 := Block42752.hc1520969, hpExp := Block42752.hpExp520969, ht := by decide },
  { original := ⟨43001, by norm_num⟩, p := 520981, hp := Block42752.hp520981, r := 379453, t := 275415, hrt := by decide, hc1 := Block42752.hc1520981, hpExp := Block42752.hpExp520981, ht := by decide },
  { original := ⟨43002, by norm_num⟩, p := 521009, hp := Block42752.hp521009, r := 77726, t := 273292, hrt := by decide, hc1 := Block42752.hc1521009, hpExp := Block42752.hpExp521009, ht := by decide },
  { original := ⟨43003, by norm_num⟩, p := 521009, hp := Block42752.hp521009, r := 194496, t := 81753, hrt := by decide, hc1 := Block42752.hc1521009, hpExp := Block42752.hpExp521009, ht := by decide },
  { original := ⟨43004, by norm_num⟩, p := 521009, hp := Block42752.hp521009, r := 413804, t := 165964, hrt := by decide, hc1 := Block42752.hc1521009, hpExp := Block42752.hpExp521009, ht := by decide },
  { original := ⟨43005, by norm_num⟩, p := 521021, hp := Block42752.hp521021, r := 84755, t := 511739, hrt := by decide, hc1 := Block42752.hc1521021, hpExp := Block42752.hpExp521021, ht := by decide },
  { original := ⟨43006, by norm_num⟩, p := 521023, hp := Block42752.hp521023, r := 27617, t := 213566, hrt := by decide, hc1 := Block42752.hc1521023, hpExp := Block42752.hpExp521023, ht := by decide },
  { original := ⟨43007, by norm_num⟩, p := 521039, hp := Block42752.hp521039, r := 296467, t := 8544, hrt := by decide, hc1 := Block42752.hc1521039, hpExp := Block42752.hpExp521039, ht := by decide },
  { original := ⟨43008, by norm_num⟩, p := 521047, hp := Block42752.hp521047, r := 34683, t := 259505, hrt := by decide, hc1 := Block42752.hc1521047, hpExp := Block42752.hpExp521047, ht := by decide },
  { original := ⟨43009, by norm_num⟩, p := 521051, hp := Block42752.hp521051, r := 87977, t := 185205, hrt := by decide, hc1 := Block42752.hc1521051, hpExp := Block42752.hpExp521051, ht := by decide },
  { original := ⟨43010, by norm_num⟩, p := 521063, hp := Block42752.hp521063, r := 70520, t := 262738, hrt := by decide, hc1 := Block42752.hc1521063, hpExp := Block42752.hpExp521063, ht := by decide },
  { original := ⟨43011, by norm_num⟩, p := 521107, hp := Block42752.hp521107, r := 261898, t := 370075, hrt := by decide, hc1 := Block42752.hc1521107, hpExp := Block42752.hpExp521107, ht := by decide },
  { original := ⟨43012, by norm_num⟩, p := 521137, hp := Block42752.hp521137, r := 370234, t := 199784, hrt := by decide, hc1 := Block42752.hc1521137, hpExp := Block42752.hpExp521137, ht := by decide },
  { original := ⟨43013, by norm_num⟩, p := 521153, hp := Block42752.hp521153, r := 416020, t := 455353, hrt := by decide, hc1 := Block42752.hc1521153, hpExp := Block42752.hpExp521153, ht := by decide },
  { original := ⟨43014, by norm_num⟩, p := 521167, hp := Block42752.hp521167, r := 287087, t := 452105, hrt := by decide, hc1 := Block42752.hc1521167, hpExp := Block42752.hpExp521167, ht := by decide },
  { original := ⟨43015, by norm_num⟩, p := 521173, hp := Block42752.hp521173, r := 180940, t := 61530, hrt := by decide, hc1 := Block42752.hc1521173, hpExp := Block42752.hpExp521173, ht := by decide },
  { original := ⟨43016, by norm_num⟩, p := 521201, hp := Block42752.hp521201, r := 250194, t := 430858, hrt := by decide, hc1 := Block42752.hc1521201, hpExp := Block42752.hpExp521201, ht := by decide },
  { original := ⟨43017, by norm_num⟩, p := 521231, hp := Block42752.hp521231, r := 2694, t := 316986, hrt := by decide, hc1 := Block42752.hc1521231, hpExp := Block42752.hpExp521231, ht := by decide },
  { original := ⟨43018, by norm_num⟩, p := 521251, hp := Block42752.hp521251, r := 102706, t := 66972, hrt := by decide, hc1 := Block42752.hc1521251, hpExp := Block42752.hpExp521251, ht := by decide },
  { original := ⟨43019, by norm_num⟩, p := 521267, hp := Block42752.hp521267, r := 453033, t := 401831, hrt := by decide, hc1 := Block42752.hc1521267, hpExp := Block42752.hpExp521267, ht := by decide },
  { original := ⟨43020, by norm_num⟩, p := 521281, hp := Block42752.hp521281, r := 26606, t := 423, hrt := by decide, hc1 := Block42752.hc1521281, hpExp := Block42752.hpExp521281, ht := by decide },
  { original := ⟨43021, by norm_num⟩, p := 521299, hp := Block42752.hp521299, r := 243241, t := 477965, hrt := by decide, hc1 := Block42752.hc1521299, hpExp := Block42752.hpExp521299, ht := by decide },
  { original := ⟨43022, by norm_num⟩, p := 521309, hp := Block42752.hp521309, r := 403942, t := 181046, hrt := by decide, hc1 := Block42752.hc1521309, hpExp := Block42752.hpExp521309, ht := by decide },
  { original := ⟨43023, by norm_num⟩, p := 521329, hp := Block42752.hp521329, r := 510451, t := 304853, hrt := by decide, hc1 := Block42752.hc1521329, hpExp := Block42752.hpExp521329, ht := by decide },
  { original := ⟨43024, by norm_num⟩, p := 521359, hp := Block42752.hp521359, r := 283236, t := 28516, hrt := by decide, hc1 := Block42752.hc1521359, hpExp := Block42752.hpExp521359, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime42752 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert42752 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert42752_original : CertSeq 42752 cert42752 := by intro i; fin_cases i <;> rfl

theorem cert42752_rawRoot (i : Fin 256) : rawEval (cert42752 i).p (cert42752 i).r = 0 := by
  exact cert_rawRoot (cert42752 i)

@[simp] theorem prime42752_absNorm (i : Fin 256) :
    (prime42752 i).asIdeal.absNorm = (cert42752 i).p := by
  simp [prime42752]

@[simp] theorem prime42752_inertiaDeg (i : Fin 256) :
    (prime42752 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime42752]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert42752_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert42752_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime42752_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime42752_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
