import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block31488
theorem hp370241 : Nat.Prime 370241 := by norm_num
theorem hc1370241 : (K28Cubic.c1 : ZMod 370241) ≠ 0 := by decide
theorem hpExp370241 : ¬ 370241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370247 : Nat.Prime 370247 := by norm_num
theorem hc1370247 : (K28Cubic.c1 : ZMod 370247) ≠ 0 := by decide
theorem hpExp370247 : ¬ 370247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370373 : Nat.Prime 370373 := by norm_num
theorem hc1370373 : (K28Cubic.c1 : ZMod 370373) ≠ 0 := by decide
theorem hpExp370373 : ¬ 370373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370387 : Nat.Prime 370387 := by norm_num
theorem hc1370387 : (K28Cubic.c1 : ZMod 370387) ≠ 0 := by decide
theorem hpExp370387 : ¬ 370387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370411 : Nat.Prime 370411 := by norm_num
theorem hc1370411 : (K28Cubic.c1 : ZMod 370411) ≠ 0 := by decide
theorem hpExp370411 : ¬ 370411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370421 : Nat.Prime 370421 := by norm_num
theorem hc1370421 : (K28Cubic.c1 : ZMod 370421) ≠ 0 := by decide
theorem hpExp370421 : ¬ 370421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370423 : Nat.Prime 370423 := by norm_num
theorem hc1370423 : (K28Cubic.c1 : ZMod 370423) ≠ 0 := by decide
theorem hpExp370423 : ¬ 370423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370427 : Nat.Prime 370427 := by norm_num
theorem hc1370427 : (K28Cubic.c1 : ZMod 370427) ≠ 0 := by decide
theorem hpExp370427 : ¬ 370427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370439 : Nat.Prime 370439 := by norm_num
theorem hc1370439 : (K28Cubic.c1 : ZMod 370439) ≠ 0 := by decide
theorem hpExp370439 : ¬ 370439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370441 : Nat.Prime 370441 := by norm_num
theorem hc1370441 : (K28Cubic.c1 : ZMod 370441) ≠ 0 := by decide
theorem hpExp370441 : ¬ 370441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370451 : Nat.Prime 370451 := by norm_num
theorem hc1370451 : (K28Cubic.c1 : ZMod 370451) ≠ 0 := by decide
theorem hpExp370451 : ¬ 370451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370463 : Nat.Prime 370463 := by norm_num
theorem hc1370463 : (K28Cubic.c1 : ZMod 370463) ≠ 0 := by decide
theorem hpExp370463 : ¬ 370463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370471 : Nat.Prime 370471 := by norm_num
theorem hc1370471 : (K28Cubic.c1 : ZMod 370471) ≠ 0 := by decide
theorem hpExp370471 : ¬ 370471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370477 : Nat.Prime 370477 := by norm_num
theorem hc1370477 : (K28Cubic.c1 : ZMod 370477) ≠ 0 := by decide
theorem hpExp370477 : ¬ 370477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370483 : Nat.Prime 370483 := by norm_num
theorem hc1370483 : (K28Cubic.c1 : ZMod 370483) ≠ 0 := by decide
theorem hpExp370483 : ¬ 370483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370511 : Nat.Prime 370511 := by norm_num
theorem hc1370511 : (K28Cubic.c1 : ZMod 370511) ≠ 0 := by decide
theorem hpExp370511 : ¬ 370511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370529 : Nat.Prime 370529 := by norm_num
theorem hc1370529 : (K28Cubic.c1 : ZMod 370529) ≠ 0 := by decide
theorem hpExp370529 : ¬ 370529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370547 : Nat.Prime 370547 := by norm_num
theorem hc1370547 : (K28Cubic.c1 : ZMod 370547) ≠ 0 := by decide
theorem hpExp370547 : ¬ 370547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370561 : Nat.Prime 370561 := by norm_num
theorem hc1370561 : (K28Cubic.c1 : ZMod 370561) ≠ 0 := by decide
theorem hpExp370561 : ¬ 370561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370571 : Nat.Prime 370571 := by norm_num
theorem hc1370571 : (K28Cubic.c1 : ZMod 370571) ≠ 0 := by decide
theorem hpExp370571 : ¬ 370571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370603 : Nat.Prime 370603 := by norm_num
theorem hc1370603 : (K28Cubic.c1 : ZMod 370603) ≠ 0 := by decide
theorem hpExp370603 : ¬ 370603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370609 : Nat.Prime 370609 := by norm_num
theorem hc1370609 : (K28Cubic.c1 : ZMod 370609) ≠ 0 := by decide
theorem hpExp370609 : ¬ 370609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370619 : Nat.Prime 370619 := by norm_num
theorem hc1370619 : (K28Cubic.c1 : ZMod 370619) ≠ 0 := by decide
theorem hpExp370619 : ¬ 370619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370631 : Nat.Prime 370631 := by norm_num
theorem hc1370631 : (K28Cubic.c1 : ZMod 370631) ≠ 0 := by decide
theorem hpExp370631 : ¬ 370631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370663 : Nat.Prime 370663 := by norm_num
theorem hc1370663 : (K28Cubic.c1 : ZMod 370663) ≠ 0 := by decide
theorem hpExp370663 : ¬ 370663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370673 : Nat.Prime 370673 := by norm_num
theorem hc1370673 : (K28Cubic.c1 : ZMod 370673) ≠ 0 := by decide
theorem hpExp370673 : ¬ 370673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370679 : Nat.Prime 370679 := by norm_num
theorem hc1370679 : (K28Cubic.c1 : ZMod 370679) ≠ 0 := by decide
theorem hpExp370679 : ¬ 370679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370693 : Nat.Prime 370693 := by norm_num
theorem hc1370693 : (K28Cubic.c1 : ZMod 370693) ≠ 0 := by decide
theorem hpExp370693 : ¬ 370693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370723 : Nat.Prime 370723 := by norm_num
theorem hc1370723 : (K28Cubic.c1 : ZMod 370723) ≠ 0 := by decide
theorem hpExp370723 : ¬ 370723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370759 : Nat.Prime 370759 := by norm_num
theorem hc1370759 : (K28Cubic.c1 : ZMod 370759) ≠ 0 := by decide
theorem hpExp370759 : ¬ 370759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370793 : Nat.Prime 370793 := by norm_num
theorem hc1370793 : (K28Cubic.c1 : ZMod 370793) ≠ 0 := by decide
theorem hpExp370793 : ¬ 370793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370801 : Nat.Prime 370801 := by norm_num
theorem hc1370801 : (K28Cubic.c1 : ZMod 370801) ≠ 0 := by decide
theorem hpExp370801 : ¬ 370801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370813 : Nat.Prime 370813 := by norm_num
theorem hc1370813 : (K28Cubic.c1 : ZMod 370813) ≠ 0 := by decide
theorem hpExp370813 : ¬ 370813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370837 : Nat.Prime 370837 := by norm_num
theorem hc1370837 : (K28Cubic.c1 : ZMod 370837) ≠ 0 := by decide
theorem hpExp370837 : ¬ 370837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370871 : Nat.Prime 370871 := by norm_num
theorem hc1370871 : (K28Cubic.c1 : ZMod 370871) ≠ 0 := by decide
theorem hpExp370871 : ¬ 370871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370879 : Nat.Prime 370879 := by norm_num
theorem hc1370879 : (K28Cubic.c1 : ZMod 370879) ≠ 0 := by decide
theorem hpExp370879 : ¬ 370879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370883 : Nat.Prime 370883 := by norm_num
theorem hc1370883 : (K28Cubic.c1 : ZMod 370883) ≠ 0 := by decide
theorem hpExp370883 : ¬ 370883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370919 : Nat.Prime 370919 := by norm_num
theorem hc1370919 : (K28Cubic.c1 : ZMod 370919) ≠ 0 := by decide
theorem hpExp370919 : ¬ 370919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp370949 : Nat.Prime 370949 := by norm_num
theorem hc1370949 : (K28Cubic.c1 : ZMod 370949) ≠ 0 := by decide
theorem hpExp370949 : ¬ 370949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 370949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371027 : Nat.Prime 371027 := by norm_num
theorem hc1371027 : (K28Cubic.c1 : ZMod 371027) ≠ 0 := by decide
theorem hpExp371027 : ¬ 371027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371029 : Nat.Prime 371029 := by norm_num
theorem hc1371029 : (K28Cubic.c1 : ZMod 371029) ≠ 0 := by decide
theorem hpExp371029 : ¬ 371029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371057 : Nat.Prime 371057 := by norm_num
theorem hc1371057 : (K28Cubic.c1 : ZMod 371057) ≠ 0 := by decide
theorem hpExp371057 : ¬ 371057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371069 : Nat.Prime 371069 := by norm_num
theorem hc1371069 : (K28Cubic.c1 : ZMod 371069) ≠ 0 := by decide
theorem hpExp371069 : ¬ 371069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371071 : Nat.Prime 371071 := by norm_num
theorem hc1371071 : (K28Cubic.c1 : ZMod 371071) ≠ 0 := by decide
theorem hpExp371071 : ¬ 371071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371087 : Nat.Prime 371087 := by norm_num
theorem hc1371087 : (K28Cubic.c1 : ZMod 371087) ≠ 0 := by decide
theorem hpExp371087 : ¬ 371087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371141 : Nat.Prime 371141 := by norm_num
theorem hc1371141 : (K28Cubic.c1 : ZMod 371141) ≠ 0 := by decide
theorem hpExp371141 : ¬ 371141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371143 : Nat.Prime 371143 := by norm_num
theorem hc1371143 : (K28Cubic.c1 : ZMod 371143) ≠ 0 := by decide
theorem hpExp371143 : ¬ 371143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371153 : Nat.Prime 371153 := by norm_num
theorem hc1371153 : (K28Cubic.c1 : ZMod 371153) ≠ 0 := by decide
theorem hpExp371153 : ¬ 371153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371177 : Nat.Prime 371177 := by norm_num
theorem hc1371177 : (K28Cubic.c1 : ZMod 371177) ≠ 0 := by decide
theorem hpExp371177 : ¬ 371177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371191 : Nat.Prime 371191 := by norm_num
theorem hc1371191 : (K28Cubic.c1 : ZMod 371191) ≠ 0 := by decide
theorem hpExp371191 : ¬ 371191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371233 : Nat.Prime 371233 := by norm_num
theorem hc1371233 : (K28Cubic.c1 : ZMod 371233) ≠ 0 := by decide
theorem hpExp371233 : ¬ 371233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371249 : Nat.Prime 371249 := by norm_num
theorem hc1371249 : (K28Cubic.c1 : ZMod 371249) ≠ 0 := by decide
theorem hpExp371249 : ¬ 371249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371281 : Nat.Prime 371281 := by norm_num
theorem hc1371281 : (K28Cubic.c1 : ZMod 371281) ≠ 0 := by decide
theorem hpExp371281 : ¬ 371281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371299 : Nat.Prime 371299 := by norm_num
theorem hc1371299 : (K28Cubic.c1 : ZMod 371299) ≠ 0 := by decide
theorem hpExp371299 : ¬ 371299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371311 : Nat.Prime 371311 := by norm_num
theorem hc1371311 : (K28Cubic.c1 : ZMod 371311) ≠ 0 := by decide
theorem hpExp371311 : ¬ 371311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371321 : Nat.Prime 371321 := by norm_num
theorem hc1371321 : (K28Cubic.c1 : ZMod 371321) ≠ 0 := by decide
theorem hpExp371321 : ¬ 371321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371339 : Nat.Prime 371339 := by norm_num
theorem hc1371339 : (K28Cubic.c1 : ZMod 371339) ≠ 0 := by decide
theorem hpExp371339 : ¬ 371339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371353 : Nat.Prime 371353 := by norm_num
theorem hc1371353 : (K28Cubic.c1 : ZMod 371353) ≠ 0 := by decide
theorem hpExp371353 : ¬ 371353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371383 : Nat.Prime 371383 := by norm_num
theorem hc1371383 : (K28Cubic.c1 : ZMod 371383) ≠ 0 := by decide
theorem hpExp371383 : ¬ 371383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371387 : Nat.Prime 371387 := by norm_num
theorem hc1371387 : (K28Cubic.c1 : ZMod 371387) ≠ 0 := by decide
theorem hpExp371387 : ¬ 371387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371389 : Nat.Prime 371389 := by norm_num
theorem hc1371389 : (K28Cubic.c1 : ZMod 371389) ≠ 0 := by decide
theorem hpExp371389 : ¬ 371389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371447 : Nat.Prime 371447 := by norm_num
theorem hc1371447 : (K28Cubic.c1 : ZMod 371447) ≠ 0 := by decide
theorem hpExp371447 : ¬ 371447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371453 : Nat.Prime 371453 := by norm_num
theorem hc1371453 : (K28Cubic.c1 : ZMod 371453) ≠ 0 := by decide
theorem hpExp371453 : ¬ 371453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371471 : Nat.Prime 371471 := by norm_num
theorem hc1371471 : (K28Cubic.c1 : ZMod 371471) ≠ 0 := by decide
theorem hpExp371471 : ¬ 371471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371479 : Nat.Prime 371479 := by norm_num
theorem hc1371479 : (K28Cubic.c1 : ZMod 371479) ≠ 0 := by decide
theorem hpExp371479 : ¬ 371479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371509 : Nat.Prime 371509 := by norm_num
theorem hc1371509 : (K28Cubic.c1 : ZMod 371509) ≠ 0 := by decide
theorem hpExp371509 : ¬ 371509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371513 : Nat.Prime 371513 := by norm_num
theorem hc1371513 : (K28Cubic.c1 : ZMod 371513) ≠ 0 := by decide
theorem hpExp371513 : ¬ 371513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371561 : Nat.Prime 371561 := by norm_num
theorem hc1371561 : (K28Cubic.c1 : ZMod 371561) ≠ 0 := by decide
theorem hpExp371561 : ¬ 371561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371573 : Nat.Prime 371573 := by norm_num
theorem hc1371573 : (K28Cubic.c1 : ZMod 371573) ≠ 0 := by decide
theorem hpExp371573 : ¬ 371573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371587 : Nat.Prime 371587 := by norm_num
theorem hc1371587 : (K28Cubic.c1 : ZMod 371587) ≠ 0 := by decide
theorem hpExp371587 : ¬ 371587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371617 : Nat.Prime 371617 := by norm_num
theorem hc1371617 : (K28Cubic.c1 : ZMod 371617) ≠ 0 := by decide
theorem hpExp371617 : ¬ 371617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371627 : Nat.Prime 371627 := by norm_num
theorem hc1371627 : (K28Cubic.c1 : ZMod 371627) ≠ 0 := by decide
theorem hpExp371627 : ¬ 371627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371633 : Nat.Prime 371633 := by norm_num
theorem hc1371633 : (K28Cubic.c1 : ZMod 371633) ≠ 0 := by decide
theorem hpExp371633 : ¬ 371633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371639 : Nat.Prime 371639 := by norm_num
theorem hc1371639 : (K28Cubic.c1 : ZMod 371639) ≠ 0 := by decide
theorem hpExp371639 : ¬ 371639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371663 : Nat.Prime 371663 := by norm_num
theorem hc1371663 : (K28Cubic.c1 : ZMod 371663) ≠ 0 := by decide
theorem hpExp371663 : ¬ 371663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371669 : Nat.Prime 371669 := by norm_num
theorem hc1371669 : (K28Cubic.c1 : ZMod 371669) ≠ 0 := by decide
theorem hpExp371669 : ¬ 371669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371779 : Nat.Prime 371779 := by norm_num
theorem hc1371779 : (K28Cubic.c1 : ZMod 371779) ≠ 0 := by decide
theorem hpExp371779 : ¬ 371779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371797 : Nat.Prime 371797 := by norm_num
theorem hc1371797 : (K28Cubic.c1 : ZMod 371797) ≠ 0 := by decide
theorem hpExp371797 : ¬ 371797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371831 : Nat.Prime 371831 := by norm_num
theorem hc1371831 : (K28Cubic.c1 : ZMod 371831) ≠ 0 := by decide
theorem hpExp371831 : ¬ 371831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371837 : Nat.Prime 371837 := by norm_num
theorem hc1371837 : (K28Cubic.c1 : ZMod 371837) ≠ 0 := by decide
theorem hpExp371837 : ¬ 371837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371857 : Nat.Prime 371857 := by norm_num
theorem hc1371857 : (K28Cubic.c1 : ZMod 371857) ≠ 0 := by decide
theorem hpExp371857 : ¬ 371857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371869 : Nat.Prime 371869 := by norm_num
theorem hc1371869 : (K28Cubic.c1 : ZMod 371869) ≠ 0 := by decide
theorem hpExp371869 : ¬ 371869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371873 : Nat.Prime 371873 := by norm_num
theorem hc1371873 : (K28Cubic.c1 : ZMod 371873) ≠ 0 := by decide
theorem hpExp371873 : ¬ 371873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371929 : Nat.Prime 371929 := by norm_num
theorem hc1371929 : (K28Cubic.c1 : ZMod 371929) ≠ 0 := by decide
theorem hpExp371929 : ¬ 371929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371939 : Nat.Prime 371939 := by norm_num
theorem hc1371939 : (K28Cubic.c1 : ZMod 371939) ≠ 0 := by decide
theorem hpExp371939 : ¬ 371939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371941 : Nat.Prime 371941 := by norm_num
theorem hc1371941 : (K28Cubic.c1 : ZMod 371941) ≠ 0 := by decide
theorem hpExp371941 : ¬ 371941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371951 : Nat.Prime 371951 := by norm_num
theorem hc1371951 : (K28Cubic.c1 : ZMod 371951) ≠ 0 := by decide
theorem hpExp371951 : ¬ 371951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371971 : Nat.Prime 371971 := by norm_num
theorem hc1371971 : (K28Cubic.c1 : ZMod 371971) ≠ 0 := by decide
theorem hpExp371971 : ¬ 371971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp371999 : Nat.Prime 371999 := by norm_num
theorem hc1371999 : (K28Cubic.c1 : ZMod 371999) ≠ 0 := by decide
theorem hpExp371999 : ¬ 371999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 371999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372013 : Nat.Prime 372013 := by norm_num
theorem hc1372013 : (K28Cubic.c1 : ZMod 372013) ≠ 0 := by decide
theorem hpExp372013 : ¬ 372013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372037 : Nat.Prime 372037 := by norm_num
theorem hc1372037 : (K28Cubic.c1 : ZMod 372037) ≠ 0 := by decide
theorem hpExp372037 : ¬ 372037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372049 : Nat.Prime 372049 := by norm_num
theorem hc1372049 : (K28Cubic.c1 : ZMod 372049) ≠ 0 := by decide
theorem hpExp372049 : ¬ 372049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372059 : Nat.Prime 372059 := by norm_num
theorem hc1372059 : (K28Cubic.c1 : ZMod 372059) ≠ 0 := by decide
theorem hpExp372059 : ¬ 372059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372061 : Nat.Prime 372061 := by norm_num
theorem hc1372061 : (K28Cubic.c1 : ZMod 372061) ≠ 0 := by decide
theorem hpExp372061 : ¬ 372061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372107 : Nat.Prime 372107 := by norm_num
theorem hc1372107 : (K28Cubic.c1 : ZMod 372107) ≠ 0 := by decide
theorem hpExp372107 : ¬ 372107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372121 : Nat.Prime 372121 := by norm_num
theorem hc1372121 : (K28Cubic.c1 : ZMod 372121) ≠ 0 := by decide
theorem hpExp372121 : ¬ 372121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372137 : Nat.Prime 372137 := by norm_num
theorem hc1372137 : (K28Cubic.c1 : ZMod 372137) ≠ 0 := by decide
theorem hpExp372137 : ¬ 372137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372149 : Nat.Prime 372149 := by norm_num
theorem hc1372149 : (K28Cubic.c1 : ZMod 372149) ≠ 0 := by decide
theorem hpExp372149 : ¬ 372149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372173 : Nat.Prime 372173 := by norm_num
theorem hc1372173 : (K28Cubic.c1 : ZMod 372173) ≠ 0 := by decide
theorem hpExp372173 : ¬ 372173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372179 : Nat.Prime 372179 := by norm_num
theorem hc1372179 : (K28Cubic.c1 : ZMod 372179) ≠ 0 := by decide
theorem hpExp372179 : ¬ 372179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372223 : Nat.Prime 372223 := by norm_num
theorem hc1372223 : (K28Cubic.c1 : ZMod 372223) ≠ 0 := by decide
theorem hpExp372223 : ¬ 372223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372241 : Nat.Prime 372241 := by norm_num
theorem hc1372241 : (K28Cubic.c1 : ZMod 372241) ≠ 0 := by decide
theorem hpExp372241 : ¬ 372241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372263 : Nat.Prime 372263 := by norm_num
theorem hc1372263 : (K28Cubic.c1 : ZMod 372263) ≠ 0 := by decide
theorem hpExp372263 : ¬ 372263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372269 : Nat.Prime 372269 := by norm_num
theorem hc1372269 : (K28Cubic.c1 : ZMod 372269) ≠ 0 := by decide
theorem hpExp372269 : ¬ 372269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372271 : Nat.Prime 372271 := by norm_num
theorem hc1372271 : (K28Cubic.c1 : ZMod 372271) ≠ 0 := by decide
theorem hpExp372271 : ¬ 372271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372277 : Nat.Prime 372277 := by norm_num
theorem hc1372277 : (K28Cubic.c1 : ZMod 372277) ≠ 0 := by decide
theorem hpExp372277 : ¬ 372277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372313 : Nat.Prime 372313 := by norm_num
theorem hc1372313 : (K28Cubic.c1 : ZMod 372313) ≠ 0 := by decide
theorem hpExp372313 : ¬ 372313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372353 : Nat.Prime 372353 := by norm_num
theorem hc1372353 : (K28Cubic.c1 : ZMod 372353) ≠ 0 := by decide
theorem hpExp372353 : ¬ 372353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372397 : Nat.Prime 372397 := by norm_num
theorem hc1372397 : (K28Cubic.c1 : ZMod 372397) ≠ 0 := by decide
theorem hpExp372397 : ¬ 372397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372401 : Nat.Prime 372401 := by norm_num
theorem hc1372401 : (K28Cubic.c1 : ZMod 372401) ≠ 0 := by decide
theorem hpExp372401 : ¬ 372401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372413 : Nat.Prime 372413 := by norm_num
theorem hc1372413 : (K28Cubic.c1 : ZMod 372413) ≠ 0 := by decide
theorem hpExp372413 : ¬ 372413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372443 : Nat.Prime 372443 := by norm_num
theorem hc1372443 : (K28Cubic.c1 : ZMod 372443) ≠ 0 := by decide
theorem hpExp372443 : ¬ 372443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372451 : Nat.Prime 372451 := by norm_num
theorem hc1372451 : (K28Cubic.c1 : ZMod 372451) ≠ 0 := by decide
theorem hpExp372451 : ¬ 372451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372461 : Nat.Prime 372461 := by norm_num
theorem hc1372461 : (K28Cubic.c1 : ZMod 372461) ≠ 0 := by decide
theorem hpExp372461 : ¬ 372461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372481 : Nat.Prime 372481 := by norm_num
theorem hc1372481 : (K28Cubic.c1 : ZMod 372481) ≠ 0 := by decide
theorem hpExp372481 : ¬ 372481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372497 : Nat.Prime 372497 := by norm_num
theorem hc1372497 : (K28Cubic.c1 : ZMod 372497) ≠ 0 := by decide
theorem hpExp372497 : ¬ 372497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372523 : Nat.Prime 372523 := by norm_num
theorem hc1372523 : (K28Cubic.c1 : ZMod 372523) ≠ 0 := by decide
theorem hpExp372523 : ¬ 372523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372539 : Nat.Prime 372539 := by norm_num
theorem hc1372539 : (K28Cubic.c1 : ZMod 372539) ≠ 0 := by decide
theorem hpExp372539 : ¬ 372539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372611 : Nat.Prime 372611 := by norm_num
theorem hc1372611 : (K28Cubic.c1 : ZMod 372611) ≠ 0 := by decide
theorem hpExp372611 : ¬ 372611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372629 : Nat.Prime 372629 := by norm_num
theorem hc1372629 : (K28Cubic.c1 : ZMod 372629) ≠ 0 := by decide
theorem hpExp372629 : ¬ 372629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372637 : Nat.Prime 372637 := by norm_num
theorem hc1372637 : (K28Cubic.c1 : ZMod 372637) ≠ 0 := by decide
theorem hpExp372637 : ¬ 372637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372653 : Nat.Prime 372653 := by norm_num
theorem hc1372653 : (K28Cubic.c1 : ZMod 372653) ≠ 0 := by decide
theorem hpExp372653 : ¬ 372653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372667 : Nat.Prime 372667 := by norm_num
theorem hc1372667 : (K28Cubic.c1 : ZMod 372667) ≠ 0 := by decide
theorem hpExp372667 : ¬ 372667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372677 : Nat.Prime 372677 := by norm_num
theorem hc1372677 : (K28Cubic.c1 : ZMod 372677) ≠ 0 := by decide
theorem hpExp372677 : ¬ 372677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372689 : Nat.Prime 372689 := by norm_num
theorem hc1372689 : (K28Cubic.c1 : ZMod 372689) ≠ 0 := by decide
theorem hpExp372689 : ¬ 372689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372709 : Nat.Prime 372709 := by norm_num
theorem hc1372709 : (K28Cubic.c1 : ZMod 372709) ≠ 0 := by decide
theorem hpExp372709 : ¬ 372709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372733 : Nat.Prime 372733 := by norm_num
theorem hc1372733 : (K28Cubic.c1 : ZMod 372733) ≠ 0 := by decide
theorem hpExp372733 : ¬ 372733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372739 : Nat.Prime 372739 := by norm_num
theorem hc1372739 : (K28Cubic.c1 : ZMod 372739) ≠ 0 := by decide
theorem hpExp372739 : ¬ 372739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372751 : Nat.Prime 372751 := by norm_num
theorem hc1372751 : (K28Cubic.c1 : ZMod 372751) ≠ 0 := by decide
theorem hpExp372751 : ¬ 372751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372763 : Nat.Prime 372763 := by norm_num
theorem hc1372763 : (K28Cubic.c1 : ZMod 372763) ≠ 0 := by decide
theorem hpExp372763 : ¬ 372763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372769 : Nat.Prime 372769 := by norm_num
theorem hc1372769 : (K28Cubic.c1 : ZMod 372769) ≠ 0 := by decide
theorem hpExp372769 : ¬ 372769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372803 : Nat.Prime 372803 := by norm_num
theorem hc1372803 : (K28Cubic.c1 : ZMod 372803) ≠ 0 := by decide
theorem hpExp372803 : ¬ 372803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372809 : Nat.Prime 372809 := by norm_num
theorem hc1372809 : (K28Cubic.c1 : ZMod 372809) ≠ 0 := by decide
theorem hpExp372809 : ¬ 372809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372817 : Nat.Prime 372817 := by norm_num
theorem hc1372817 : (K28Cubic.c1 : ZMod 372817) ≠ 0 := by decide
theorem hpExp372817 : ¬ 372817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372839 : Nat.Prime 372839 := by norm_num
theorem hc1372839 : (K28Cubic.c1 : ZMod 372839) ≠ 0 := by decide
theorem hpExp372839 : ¬ 372839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372871 : Nat.Prime 372871 := by norm_num
theorem hc1372871 : (K28Cubic.c1 : ZMod 372871) ≠ 0 := by decide
theorem hpExp372871 : ¬ 372871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372881 : Nat.Prime 372881 := by norm_num
theorem hc1372881 : (K28Cubic.c1 : ZMod 372881) ≠ 0 := by decide
theorem hpExp372881 : ¬ 372881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372901 : Nat.Prime 372901 := by norm_num
theorem hc1372901 : (K28Cubic.c1 : ZMod 372901) ≠ 0 := by decide
theorem hpExp372901 : ¬ 372901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372941 : Nat.Prime 372941 := by norm_num
theorem hc1372941 : (K28Cubic.c1 : ZMod 372941) ≠ 0 := by decide
theorem hpExp372941 : ¬ 372941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372943 : Nat.Prime 372943 := by norm_num
theorem hc1372943 : (K28Cubic.c1 : ZMod 372943) ≠ 0 := by decide
theorem hpExp372943 : ¬ 372943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372971 : Nat.Prime 372971 := by norm_num
theorem hc1372971 : (K28Cubic.c1 : ZMod 372971) ≠ 0 := by decide
theorem hpExp372971 : ¬ 372971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp372979 : Nat.Prime 372979 := by norm_num
theorem hc1372979 : (K28Cubic.c1 : ZMod 372979) ≠ 0 := by decide
theorem hpExp372979 : ¬ 372979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 372979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373003 : Nat.Prime 373003 := by norm_num
theorem hc1373003 : (K28Cubic.c1 : ZMod 373003) ≠ 0 := by decide
theorem hpExp373003 : ¬ 373003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373007 : Nat.Prime 373007 := by norm_num
theorem hc1373007 : (K28Cubic.c1 : ZMod 373007) ≠ 0 := by decide
theorem hpExp373007 : ¬ 373007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373019 : Nat.Prime 373019 := by norm_num
theorem hc1373019 : (K28Cubic.c1 : ZMod 373019) ≠ 0 := by decide
theorem hpExp373019 : ¬ 373019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373049 : Nat.Prime 373049 := by norm_num
theorem hc1373049 : (K28Cubic.c1 : ZMod 373049) ≠ 0 := by decide
theorem hpExp373049 : ¬ 373049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373063 : Nat.Prime 373063 := by norm_num
theorem hc1373063 : (K28Cubic.c1 : ZMod 373063) ≠ 0 := by decide
theorem hpExp373063 : ¬ 373063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373073 : Nat.Prime 373073 := by norm_num
theorem hc1373073 : (K28Cubic.c1 : ZMod 373073) ≠ 0 := by decide
theorem hpExp373073 : ¬ 373073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373127 : Nat.Prime 373127 := by norm_num
theorem hc1373127 : (K28Cubic.c1 : ZMod 373127) ≠ 0 := by decide
theorem hpExp373127 : ¬ 373127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373151 : Nat.Prime 373151 := by norm_num
theorem hc1373151 : (K28Cubic.c1 : ZMod 373151) ≠ 0 := by decide
theorem hpExp373151 : ¬ 373151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373157 : Nat.Prime 373157 := by norm_num
theorem hc1373157 : (K28Cubic.c1 : ZMod 373157) ≠ 0 := by decide
theorem hpExp373157 : ¬ 373157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373171 : Nat.Prime 373171 := by norm_num
theorem hc1373171 : (K28Cubic.c1 : ZMod 373171) ≠ 0 := by decide
theorem hpExp373171 : ¬ 373171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373181 : Nat.Prime 373181 := by norm_num
theorem hc1373181 : (K28Cubic.c1 : ZMod 373181) ≠ 0 := by decide
theorem hpExp373181 : ¬ 373181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373187 : Nat.Prime 373187 := by norm_num
theorem hc1373187 : (K28Cubic.c1 : ZMod 373187) ≠ 0 := by decide
theorem hpExp373187 : ¬ 373187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373199 : Nat.Prime 373199 := by norm_num
theorem hc1373199 : (K28Cubic.c1 : ZMod 373199) ≠ 0 := by decide
theorem hpExp373199 : ¬ 373199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373207 : Nat.Prime 373207 := by norm_num
theorem hc1373207 : (K28Cubic.c1 : ZMod 373207) ≠ 0 := by decide
theorem hpExp373207 : ¬ 373207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373211 : Nat.Prime 373211 := by norm_num
theorem hc1373211 : (K28Cubic.c1 : ZMod 373211) ≠ 0 := by decide
theorem hpExp373211 : ¬ 373211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373213 : Nat.Prime 373213 := by norm_num
theorem hc1373213 : (K28Cubic.c1 : ZMod 373213) ≠ 0 := by decide
theorem hpExp373213 : ¬ 373213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373229 : Nat.Prime 373229 := by norm_num
theorem hc1373229 : (K28Cubic.c1 : ZMod 373229) ≠ 0 := by decide
theorem hpExp373229 : ¬ 373229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373273 : Nat.Prime 373273 := by norm_num
theorem hc1373273 : (K28Cubic.c1 : ZMod 373273) ≠ 0 := by decide
theorem hpExp373273 : ¬ 373273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373291 : Nat.Prime 373291 := by norm_num
theorem hc1373291 : (K28Cubic.c1 : ZMod 373291) ≠ 0 := by decide
theorem hpExp373291 : ¬ 373291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373301 : Nat.Prime 373301 := by norm_num
theorem hc1373301 : (K28Cubic.c1 : ZMod 373301) ≠ 0 := by decide
theorem hpExp373301 : ¬ 373301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373339 : Nat.Prime 373339 := by norm_num
theorem hc1373339 : (K28Cubic.c1 : ZMod 373339) ≠ 0 := by decide
theorem hpExp373339 : ¬ 373339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373349 : Nat.Prime 373349 := by norm_num
theorem hc1373349 : (K28Cubic.c1 : ZMod 373349) ≠ 0 := by decide
theorem hpExp373349 : ¬ 373349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373363 : Nat.Prime 373363 := by norm_num
theorem hc1373363 : (K28Cubic.c1 : ZMod 373363) ≠ 0 := by decide
theorem hpExp373363 : ¬ 373363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373379 : Nat.Prime 373379 := by norm_num
theorem hc1373379 : (K28Cubic.c1 : ZMod 373379) ≠ 0 := by decide
theorem hpExp373379 : ¬ 373379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373393 : Nat.Prime 373393 := by norm_num
theorem hc1373393 : (K28Cubic.c1 : ZMod 373393) ≠ 0 := by decide
theorem hpExp373393 : ¬ 373393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp373447 : Nat.Prime 373447 := by norm_num
theorem hc1373447 : (K28Cubic.c1 : ZMod 373447) ≠ 0 := by decide
theorem hpExp373447 : ¬ 373447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block31488

/-- Raw-root certificates 31488 through 31743; original columns are stored explicitly. -/
def cert31488 : Fin 256 → RootCert := ![
  { original := ⟨31505, by norm_num⟩, p := 370241, hp := Block31488.hp370241, r := 50540, t := 228386, hrt := by decide, hc1 := Block31488.hc1370241, hpExp := Block31488.hpExp370241, ht := by decide },
  { original := ⟨31506, by norm_num⟩, p := 370241, hp := Block31488.hp370241, r := 272635, t := 247579, hrt := by decide, hc1 := Block31488.hc1370241, hpExp := Block31488.hpExp370241, ht := by decide },
  { original := ⟨31507, by norm_num⟩, p := 370241, hp := Block31488.hp370241, r := 302121, t := 264517, hrt := by decide, hc1 := Block31488.hc1370241, hpExp := Block31488.hpExp370241, ht := by decide },
  { original := ⟨31508, by norm_num⟩, p := 370247, hp := Block31488.hp370247, r := 16676, t := 260129, hrt := by decide, hc1 := Block31488.hc1370247, hpExp := Block31488.hpExp370247, ht := by decide },
  { original := ⟨31509, by norm_num⟩, p := 370373, hp := Block31488.hp370373, r := 286858, t := 241418, hrt := by decide, hc1 := Block31488.hc1370373, hpExp := Block31488.hpExp370373, ht := by decide },
  { original := ⟨31510, by norm_num⟩, p := 370387, hp := Block31488.hp370387, r := 163994, t := 147172, hrt := by decide, hc1 := Block31488.hc1370387, hpExp := Block31488.hpExp370387, ht := by decide },
  { original := ⟨31511, by norm_num⟩, p := 370411, hp := Block31488.hp370411, r := 241893, t := 222890, hrt := by decide, hc1 := Block31488.hc1370411, hpExp := Block31488.hpExp370411, ht := by decide },
  { original := ⟨31512, by norm_num⟩, p := 370421, hp := Block31488.hp370421, r := 38755, t := 318793, hrt := by decide, hc1 := Block31488.hc1370421, hpExp := Block31488.hpExp370421, ht := by decide },
  { original := ⟨31513, by norm_num⟩, p := 370423, hp := Block31488.hp370423, r := 180779, t := 210977, hrt := by decide, hc1 := Block31488.hc1370423, hpExp := Block31488.hpExp370423, ht := by decide },
  { original := ⟨31514, by norm_num⟩, p := 370427, hp := Block31488.hp370427, r := 249972, t := 210840, hrt := by decide, hc1 := Block31488.hc1370427, hpExp := Block31488.hpExp370427, ht := by decide },
  { original := ⟨31515, by norm_num⟩, p := 370439, hp := Block31488.hp370439, r := 347861, t := 76341, hrt := by decide, hc1 := Block31488.hc1370439, hpExp := Block31488.hpExp370439, ht := by decide },
  { original := ⟨31516, by norm_num⟩, p := 370441, hp := Block31488.hp370441, r := 199507, t := 107109, hrt := by decide, hc1 := Block31488.hc1370441, hpExp := Block31488.hpExp370441, ht := by decide },
  { original := ⟨31517, by norm_num⟩, p := 370451, hp := Block31488.hp370451, r := 85320, t := 139676, hrt := by decide, hc1 := Block31488.hc1370451, hpExp := Block31488.hpExp370451, ht := by decide },
  { original := ⟨31518, by norm_num⟩, p := 370451, hp := Block31488.hp370451, r := 127633, t := 218693, hrt := by decide, hc1 := Block31488.hc1370451, hpExp := Block31488.hpExp370451, ht := by decide },
  { original := ⟨31519, by norm_num⟩, p := 370451, hp := Block31488.hp370451, r := 170450, t := 12082, hrt := by decide, hc1 := Block31488.hc1370451, hpExp := Block31488.hpExp370451, ht := by decide },
  { original := ⟨31520, by norm_num⟩, p := 370463, hp := Block31488.hp370463, r := 198585, t := 87735, hrt := by decide, hc1 := Block31488.hc1370463, hpExp := Block31488.hpExp370463, ht := by decide },
  { original := ⟨31521, by norm_num⟩, p := 370463, hp := Block31488.hp370463, r := 259302, t := 214425, hrt := by decide, hc1 := Block31488.hc1370463, hpExp := Block31488.hpExp370463, ht := by decide },
  { original := ⟨31522, by norm_num⟩, p := 370463, hp := Block31488.hp370463, r := 276348, t := 68303, hrt := by decide, hc1 := Block31488.hc1370463, hpExp := Block31488.hpExp370463, ht := by decide },
  { original := ⟨31523, by norm_num⟩, p := 370471, hp := Block31488.hp370471, r := 160507, t := 171486, hrt := by decide, hc1 := Block31488.hc1370471, hpExp := Block31488.hpExp370471, ht := by decide },
  { original := ⟨31524, by norm_num⟩, p := 370471, hp := Block31488.hp370471, r := 165444, t := 20760, hrt := by decide, hc1 := Block31488.hc1370471, hpExp := Block31488.hpExp370471, ht := by decide },
  { original := ⟨31525, by norm_num⟩, p := 370471, hp := Block31488.hp370471, r := 302995, t := 178225, hrt := by decide, hc1 := Block31488.hc1370471, hpExp := Block31488.hpExp370471, ht := by decide },
  { original := ⟨31526, by norm_num⟩, p := 370477, hp := Block31488.hp370477, r := 185048, t := 303777, hrt := by decide, hc1 := Block31488.hc1370477, hpExp := Block31488.hpExp370477, ht := by decide },
  { original := ⟨31527, by norm_num⟩, p := 370483, hp := Block31488.hp370483, r := 270586, t := 20167, hrt := by decide, hc1 := Block31488.hc1370483, hpExp := Block31488.hpExp370483, ht := by decide },
  { original := ⟨31528, by norm_num⟩, p := 370511, hp := Block31488.hp370511, r := 104201, t := 80153, hrt := by decide, hc1 := Block31488.hc1370511, hpExp := Block31488.hpExp370511, ht := by decide },
  { original := ⟨31529, by norm_num⟩, p := 370529, hp := Block31488.hp370529, r := 236917, t := 818, hrt := by decide, hc1 := Block31488.hc1370529, hpExp := Block31488.hpExp370529, ht := by decide },
  { original := ⟨31530, by norm_num⟩, p := 370547, hp := Block31488.hp370547, r := 306373, t := 212998, hrt := by decide, hc1 := Block31488.hc1370547, hpExp := Block31488.hpExp370547, ht := by decide },
  { original := ⟨31531, by norm_num⟩, p := 370561, hp := Block31488.hp370561, r := 101659, t := 272543, hrt := by decide, hc1 := Block31488.hc1370561, hpExp := Block31488.hpExp370561, ht := by decide },
  { original := ⟨31532, by norm_num⟩, p := 370561, hp := Block31488.hp370561, r := 273887, t := 147071, hrt := by decide, hc1 := Block31488.hc1370561, hpExp := Block31488.hpExp370561, ht := by decide },
  { original := ⟨31533, by norm_num⟩, p := 370561, hp := Block31488.hp370561, r := 297330, t := 321508, hrt := by decide, hc1 := Block31488.hc1370561, hpExp := Block31488.hpExp370561, ht := by decide },
  { original := ⟨31534, by norm_num⟩, p := 370571, hp := Block31488.hp370571, r := 217063, t := 263991, hrt := by decide, hc1 := Block31488.hc1370571, hpExp := Block31488.hpExp370571, ht := by decide },
  { original := ⟨31535, by norm_num⟩, p := 370603, hp := Block31488.hp370603, r := 142226, t := 232484, hrt := by decide, hc1 := Block31488.hc1370603, hpExp := Block31488.hpExp370603, ht := by decide },
  { original := ⟨31536, by norm_num⟩, p := 370609, hp := Block31488.hp370609, r := 77089, t := 363927, hrt := by decide, hc1 := Block31488.hc1370609, hpExp := Block31488.hpExp370609, ht := by decide },
  { original := ⟨31537, by norm_num⟩, p := 370619, hp := Block31488.hp370619, r := 182001, t := 10720, hrt := by decide, hc1 := Block31488.hc1370619, hpExp := Block31488.hpExp370619, ht := by decide },
  { original := ⟨31538, by norm_num⟩, p := 370631, hp := Block31488.hp370631, r := 281425, t := 283362, hrt := by decide, hc1 := Block31488.hc1370631, hpExp := Block31488.hpExp370631, ht := by decide },
  { original := ⟨31539, by norm_num⟩, p := 370663, hp := Block31488.hp370663, r := 189114, t := 112832, hrt := by decide, hc1 := Block31488.hc1370663, hpExp := Block31488.hpExp370663, ht := by decide },
  { original := ⟨31540, by norm_num⟩, p := 370673, hp := Block31488.hp370673, r := 191944, t := 93123, hrt := by decide, hc1 := Block31488.hc1370673, hpExp := Block31488.hpExp370673, ht := by decide },
  { original := ⟨31541, by norm_num⟩, p := 370679, hp := Block31488.hp370679, r := 219091, t := 77726, hrt := by decide, hc1 := Block31488.hc1370679, hpExp := Block31488.hpExp370679, ht := by decide },
  { original := ⟨31542, by norm_num⟩, p := 370679, hp := Block31488.hp370679, r := 228197, t := 162122, hrt := by decide, hc1 := Block31488.hc1370679, hpExp := Block31488.hpExp370679, ht := by decide },
  { original := ⟨31543, by norm_num⟩, p := 370679, hp := Block31488.hp370679, r := 303730, t := 130831, hrt := by decide, hc1 := Block31488.hc1370679, hpExp := Block31488.hpExp370679, ht := by decide },
  { original := ⟨31544, by norm_num⟩, p := 370693, hp := Block31488.hp370693, r := 226418, t := 150540, hrt := by decide, hc1 := Block31488.hc1370693, hpExp := Block31488.hpExp370693, ht := by decide },
  { original := ⟨31545, by norm_num⟩, p := 370693, hp := Block31488.hp370693, r := 294899, t := 342570, hrt := by decide, hc1 := Block31488.hc1370693, hpExp := Block31488.hpExp370693, ht := by decide },
  { original := ⟨31546, by norm_num⟩, p := 370693, hp := Block31488.hp370693, r := 337403, t := 248276, hrt := by decide, hc1 := Block31488.hc1370693, hpExp := Block31488.hpExp370693, ht := by decide },
  { original := ⟨31547, by norm_num⟩, p := 370723, hp := Block31488.hp370723, r := 261617, t := 272666, hrt := by decide, hc1 := Block31488.hc1370723, hpExp := Block31488.hpExp370723, ht := by decide },
  { original := ⟨31548, by norm_num⟩, p := 370759, hp := Block31488.hp370759, r := 317173, t := 164680, hrt := by decide, hc1 := Block31488.hc1370759, hpExp := Block31488.hpExp370759, ht := by decide },
  { original := ⟨31549, by norm_num⟩, p := 370793, hp := Block31488.hp370793, r := 216522, t := 50405, hrt := by decide, hc1 := Block31488.hc1370793, hpExp := Block31488.hpExp370793, ht := by decide },
  { original := ⟨31550, by norm_num⟩, p := 370793, hp := Block31488.hp370793, r := 261838, t := 265410, hrt := by decide, hc1 := Block31488.hc1370793, hpExp := Block31488.hpExp370793, ht := by decide },
  { original := ⟨31551, by norm_num⟩, p := 370793, hp := Block31488.hp370793, r := 336092, t := 54978, hrt := by decide, hc1 := Block31488.hc1370793, hpExp := Block31488.hpExp370793, ht := by decide },
  { original := ⟨31552, by norm_num⟩, p := 370801, hp := Block31488.hp370801, r := 63712, t := 94351, hrt := by decide, hc1 := Block31488.hc1370801, hpExp := Block31488.hpExp370801, ht := by decide },
  { original := ⟨31553, by norm_num⟩, p := 370813, hp := Block31488.hp370813, r := 153340, t := 312927, hrt := by decide, hc1 := Block31488.hc1370813, hpExp := Block31488.hpExp370813, ht := by decide },
  { original := ⟨31554, by norm_num⟩, p := 370837, hp := Block31488.hp370837, r := 17415, t := 282773, hrt := by decide, hc1 := Block31488.hc1370837, hpExp := Block31488.hpExp370837, ht := by decide },
  { original := ⟨31555, by norm_num⟩, p := 370871, hp := Block31488.hp370871, r := 19616, t := 245997, hrt := by decide, hc1 := Block31488.hc1370871, hpExp := Block31488.hpExp370871, ht := by decide },
  { original := ⟨31556, by norm_num⟩, p := 370879, hp := Block31488.hp370879, r := 3745, t := 67369, hrt := by decide, hc1 := Block31488.hc1370879, hpExp := Block31488.hpExp370879, ht := by decide },
  { original := ⟨31557, by norm_num⟩, p := 370883, hp := Block31488.hp370883, r := 10183, t := 54405, hrt := by decide, hc1 := Block31488.hc1370883, hpExp := Block31488.hpExp370883, ht := by decide },
  { original := ⟨31558, by norm_num⟩, p := 370883, hp := Block31488.hp370883, r := 147804, t := 43606, hrt := by decide, hc1 := Block31488.hc1370883, hpExp := Block31488.hpExp370883, ht := by decide },
  { original := ⟨31559, by norm_num⟩, p := 370883, hp := Block31488.hp370883, r := 364854, t := 272872, hrt := by decide, hc1 := Block31488.hc1370883, hpExp := Block31488.hpExp370883, ht := by decide },
  { original := ⟨31560, by norm_num⟩, p := 370919, hp := Block31488.hp370919, r := 234577, t := 27993, hrt := by decide, hc1 := Block31488.hc1370919, hpExp := Block31488.hpExp370919, ht := by decide },
  { original := ⟨31561, by norm_num⟩, p := 370949, hp := Block31488.hp370949, r := 163151, t := 284835, hrt := by decide, hc1 := Block31488.hc1370949, hpExp := Block31488.hpExp370949, ht := by decide },
  { original := ⟨31562, by norm_num⟩, p := 371027, hp := Block31488.hp371027, r := 42295, t := 279044, hrt := by decide, hc1 := Block31488.hc1371027, hpExp := Block31488.hpExp371027, ht := by decide },
  { original := ⟨31563, by norm_num⟩, p := 371029, hp := Block31488.hp371029, r := 83072, t := 167427, hrt := by decide, hc1 := Block31488.hc1371029, hpExp := Block31488.hpExp371029, ht := by decide },
  { original := ⟨31564, by norm_num⟩, p := 371057, hp := Block31488.hp371057, r := 53391, t := 168309, hrt := by decide, hc1 := Block31488.hc1371057, hpExp := Block31488.hpExp371057, ht := by decide },
  { original := ⟨31565, by norm_num⟩, p := 371057, hp := Block31488.hp371057, r := 297389, t := 150304, hrt := by decide, hc1 := Block31488.hc1371057, hpExp := Block31488.hpExp371057, ht := by decide },
  { original := ⟨31566, by norm_num⟩, p := 371057, hp := Block31488.hp371057, r := 299766, t := 52444, hrt := by decide, hc1 := Block31488.hc1371057, hpExp := Block31488.hpExp371057, ht := by decide },
  { original := ⟨31567, by norm_num⟩, p := 371069, hp := Block31488.hp371069, r := 203243, t := 193332, hrt := by decide, hc1 := Block31488.hc1371069, hpExp := Block31488.hpExp371069, ht := by decide },
  { original := ⟨31568, by norm_num⟩, p := 371071, hp := Block31488.hp371071, r := 289280, t := 260198, hrt := by decide, hc1 := Block31488.hc1371071, hpExp := Block31488.hpExp371071, ht := by decide },
  { original := ⟨31569, by norm_num⟩, p := 371087, hp := Block31488.hp371087, r := 43885, t := 3457, hrt := by decide, hc1 := Block31488.hc1371087, hpExp := Block31488.hpExp371087, ht := by decide },
  { original := ⟨31570, by norm_num⟩, p := 371087, hp := Block31488.hp371087, r := 260834, t := 117029, hrt := by decide, hc1 := Block31488.hc1371087, hpExp := Block31488.hpExp371087, ht := by decide },
  { original := ⟨31571, by norm_num⟩, p := 371087, hp := Block31488.hp371087, r := 294862, t := 250601, hrt := by decide, hc1 := Block31488.hc1371087, hpExp := Block31488.hpExp371087, ht := by decide },
  { original := ⟨31572, by norm_num⟩, p := 371141, hp := Block31488.hp371141, r := 64869, t := 368048, hrt := by decide, hc1 := Block31488.hc1371141, hpExp := Block31488.hpExp371141, ht := by decide },
  { original := ⟨31573, by norm_num⟩, p := 371143, hp := Block31488.hp371143, r := 103767, t := 85940, hrt := by decide, hc1 := Block31488.hc1371143, hpExp := Block31488.hpExp371143, ht := by decide },
  { original := ⟨31574, by norm_num⟩, p := 371153, hp := Block31488.hp371153, r := 100663, t := 177728, hrt := by decide, hc1 := Block31488.hc1371153, hpExp := Block31488.hpExp371153, ht := by decide },
  { original := ⟨31575, by norm_num⟩, p := 371177, hp := Block31488.hp371177, r := 9284, t := 54434, hrt := by decide, hc1 := Block31488.hc1371177, hpExp := Block31488.hpExp371177, ht := by decide },
  { original := ⟨31576, by norm_num⟩, p := 371191, hp := Block31488.hp371191, r := 132249, t := 281288, hrt := by decide, hc1 := Block31488.hc1371191, hpExp := Block31488.hpExp371191, ht := by decide },
  { original := ⟨31577, by norm_num⟩, p := 371233, hp := Block31488.hp371233, r := 359753, t := 101485, hrt := by decide, hc1 := Block31488.hc1371233, hpExp := Block31488.hpExp371233, ht := by decide },
  { original := ⟨31578, by norm_num⟩, p := 371249, hp := Block31488.hp371249, r := 10949, t := 324249, hrt := by decide, hc1 := Block31488.hc1371249, hpExp := Block31488.hpExp371249, ht := by decide },
  { original := ⟨31579, by norm_num⟩, p := 371249, hp := Block31488.hp371249, r := 148750, t := 190137, hrt := by decide, hc1 := Block31488.hc1371249, hpExp := Block31488.hpExp371249, ht := by decide },
  { original := ⟨31580, by norm_num⟩, p := 371249, hp := Block31488.hp371249, r := 158448, t := 228112, hrt := by decide, hc1 := Block31488.hc1371249, hpExp := Block31488.hpExp371249, ht := by decide },
  { original := ⟨31581, by norm_num⟩, p := 371281, hp := Block31488.hp371281, r := 176379, t := 290808, hrt := by decide, hc1 := Block31488.hc1371281, hpExp := Block31488.hpExp371281, ht := by decide },
  { original := ⟨31582, by norm_num⟩, p := 371299, hp := Block31488.hp371299, r := 312105, t := 12792, hrt := by decide, hc1 := Block31488.hc1371299, hpExp := Block31488.hpExp371299, ht := by decide },
  { original := ⟨31583, by norm_num⟩, p := 371311, hp := Block31488.hp371311, r := 65470, t := 243435, hrt := by decide, hc1 := Block31488.hc1371311, hpExp := Block31488.hpExp371311, ht := by decide },
  { original := ⟨31584, by norm_num⟩, p := 371321, hp := Block31488.hp371321, r := 30691, t := 357540, hrt := by decide, hc1 := Block31488.hc1371321, hpExp := Block31488.hpExp371321, ht := by decide },
  { original := ⟨31585, by norm_num⟩, p := 371339, hp := Block31488.hp371339, r := 351078, t := 98091, hrt := by decide, hc1 := Block31488.hc1371339, hpExp := Block31488.hpExp371339, ht := by decide },
  { original := ⟨31586, by norm_num⟩, p := 371353, hp := Block31488.hp371353, r := 83495, t := 341526, hrt := by decide, hc1 := Block31488.hc1371353, hpExp := Block31488.hpExp371353, ht := by decide },
  { original := ⟨31587, by norm_num⟩, p := 371383, hp := Block31488.hp371383, r := 273461, t := 138615, hrt := by decide, hc1 := Block31488.hc1371383, hpExp := Block31488.hpExp371383, ht := by decide },
  { original := ⟨31588, by norm_num⟩, p := 371387, hp := Block31488.hp371387, r := 251328, t := 285221, hrt := by decide, hc1 := Block31488.hc1371387, hpExp := Block31488.hpExp371387, ht := by decide },
  { original := ⟨31589, by norm_num⟩, p := 371389, hp := Block31488.hp371389, r := 102499, t := 279898, hrt := by decide, hc1 := Block31488.hc1371389, hpExp := Block31488.hpExp371389, ht := by decide },
  { original := ⟨31590, by norm_num⟩, p := 371447, hp := Block31488.hp371447, r := 52368, t := 5902, hrt := by decide, hc1 := Block31488.hc1371447, hpExp := Block31488.hpExp371447, ht := by decide },
  { original := ⟨31591, by norm_num⟩, p := 371447, hp := Block31488.hp371447, r := 108075, t := 52192, hrt := by decide, hc1 := Block31488.hc1371447, hpExp := Block31488.hpExp371447, ht := by decide },
  { original := ⟨31592, by norm_num⟩, p := 371447, hp := Block31488.hp371447, r := 280888, t := 313353, hrt := by decide, hc1 := Block31488.hc1371447, hpExp := Block31488.hpExp371447, ht := by decide },
  { original := ⟨31593, by norm_num⟩, p := 371453, hp := Block31488.hp371453, r := 163045, t := 50977, hrt := by decide, hc1 := Block31488.hc1371453, hpExp := Block31488.hpExp371453, ht := by decide },
  { original := ⟨31594, by norm_num⟩, p := 371453, hp := Block31488.hp371453, r := 229105, t := 233887, hrt := by decide, hc1 := Block31488.hc1371453, hpExp := Block31488.hpExp371453, ht := by decide },
  { original := ⟨31595, by norm_num⟩, p := 371453, hp := Block31488.hp371453, r := 257301, t := 86589, hrt := by decide, hc1 := Block31488.hc1371453, hpExp := Block31488.hpExp371453, ht := by decide },
  { original := ⟨31596, by norm_num⟩, p := 371471, hp := Block31488.hp371471, r := 39214, t := 47359, hrt := by decide, hc1 := Block31488.hc1371471, hpExp := Block31488.hpExp371471, ht := by decide },
  { original := ⟨31597, by norm_num⟩, p := 371471, hp := Block31488.hp371471, r := 96349, t := 118393, hrt := by decide, hc1 := Block31488.hc1371471, hpExp := Block31488.hpExp371471, ht := by decide },
  { original := ⟨31598, by norm_num⟩, p := 371471, hp := Block31488.hp371471, r := 169569, t := 205719, hrt := by decide, hc1 := Block31488.hc1371471, hpExp := Block31488.hpExp371471, ht := by decide },
  { original := ⟨31599, by norm_num⟩, p := 371479, hp := Block31488.hp371479, r := 73394, t := 262382, hrt := by decide, hc1 := Block31488.hc1371479, hpExp := Block31488.hpExp371479, ht := by decide },
  { original := ⟨31600, by norm_num⟩, p := 371509, hp := Block31488.hp371509, r := 64284, t := 139279, hrt := by decide, hc1 := Block31488.hc1371509, hpExp := Block31488.hpExp371509, ht := by decide },
  { original := ⟨31601, by norm_num⟩, p := 371509, hp := Block31488.hp371509, r := 198312, t := 171555, hrt := by decide, hc1 := Block31488.hc1371509, hpExp := Block31488.hpExp371509, ht := by decide },
  { original := ⟨31602, by norm_num⟩, p := 371509, hp := Block31488.hp371509, r := 221128, t := 60675, hrt := by decide, hc1 := Block31488.hc1371509, hpExp := Block31488.hpExp371509, ht := by decide },
  { original := ⟨31603, by norm_num⟩, p := 371513, hp := Block31488.hp371513, r := 119910, t := 165685, hrt := by decide, hc1 := Block31488.hc1371513, hpExp := Block31488.hpExp371513, ht := by decide },
  { original := ⟨31604, by norm_num⟩, p := 371561, hp := Block31488.hp371561, r := 54398, t := 159805, hrt := by decide, hc1 := Block31488.hc1371561, hpExp := Block31488.hpExp371561, ht := by decide },
  { original := ⟨31605, by norm_num⟩, p := 371573, hp := Block31488.hp371573, r := 306578, t := 40477, hrt := by decide, hc1 := Block31488.hc1371573, hpExp := Block31488.hpExp371573, ht := by decide },
  { original := ⟨31606, by norm_num⟩, p := 371587, hp := Block31488.hp371587, r := 256148, t := 280312, hrt := by decide, hc1 := Block31488.hc1371587, hpExp := Block31488.hpExp371587, ht := by decide },
  { original := ⟨31607, by norm_num⟩, p := 371617, hp := Block31488.hp371617, r := 294211, t := 148144, hrt := by decide, hc1 := Block31488.hc1371617, hpExp := Block31488.hpExp371617, ht := by decide },
  { original := ⟨31608, by norm_num⟩, p := 371627, hp := Block31488.hp371627, r := 249899, t := 335473, hrt := by decide, hc1 := Block31488.hc1371627, hpExp := Block31488.hpExp371627, ht := by decide },
  { original := ⟨31609, by norm_num⟩, p := 371633, hp := Block31488.hp371633, r := 98435, t := 56516, hrt := by decide, hc1 := Block31488.hc1371633, hpExp := Block31488.hpExp371633, ht := by decide },
  { original := ⟨31610, by norm_num⟩, p := 371633, hp := Block31488.hp371633, r := 252236, t := 137788, hrt := by decide, hc1 := Block31488.hc1371633, hpExp := Block31488.hpExp371633, ht := by decide },
  { original := ⟨31611, by norm_num⟩, p := 371633, hp := Block31488.hp371633, r := 298398, t := 177329, hrt := by decide, hc1 := Block31488.hc1371633, hpExp := Block31488.hpExp371633, ht := by decide },
  { original := ⟨31612, by norm_num⟩, p := 371639, hp := Block31488.hp371639, r := 68506, t := 2847, hrt := by decide, hc1 := Block31488.hc1371639, hpExp := Block31488.hpExp371639, ht := by decide },
  { original := ⟨31613, by norm_num⟩, p := 371663, hp := Block31488.hp371663, r := 45110, t := 346523, hrt := by decide, hc1 := Block31488.hc1371663, hpExp := Block31488.hpExp371663, ht := by decide },
  { original := ⟨31614, by norm_num⟩, p := 371663, hp := Block31488.hp371663, r := 101433, t := 264786, hrt := by decide, hc1 := Block31488.hc1371663, hpExp := Block31488.hpExp371663, ht := by decide },
  { original := ⟨31615, by norm_num⟩, p := 371663, hp := Block31488.hp371663, r := 153216, t := 132017, hrt := by decide, hc1 := Block31488.hc1371663, hpExp := Block31488.hpExp371663, ht := by decide },
  { original := ⟨31616, by norm_num⟩, p := 371669, hp := Block31488.hp371669, r := 360360, t := 263258, hrt := by decide, hc1 := Block31488.hc1371669, hpExp := Block31488.hpExp371669, ht := by decide },
  { original := ⟨31617, by norm_num⟩, p := 371779, hp := Block31488.hp371779, r := 11529, t := 155358, hrt := by decide, hc1 := Block31488.hc1371779, hpExp := Block31488.hpExp371779, ht := by decide },
  { original := ⟨31618, by norm_num⟩, p := 371779, hp := Block31488.hp371779, r := 178782, t := 69327, hrt := by decide, hc1 := Block31488.hc1371779, hpExp := Block31488.hpExp371779, ht := by decide },
  { original := ⟨31619, by norm_num⟩, p := 371779, hp := Block31488.hp371779, r := 292444, t := 147094, hrt := by decide, hc1 := Block31488.hc1371779, hpExp := Block31488.hpExp371779, ht := by decide },
  { original := ⟨31620, by norm_num⟩, p := 371797, hp := Block31488.hp371797, r := 45291, t := 360137, hrt := by decide, hc1 := Block31488.hc1371797, hpExp := Block31488.hpExp371797, ht := by decide },
  { original := ⟨31621, by norm_num⟩, p := 371831, hp := Block31488.hp371831, r := 102406, t := 26346, hrt := by decide, hc1 := Block31488.hc1371831, hpExp := Block31488.hpExp371831, ht := by decide },
  { original := ⟨31622, by norm_num⟩, p := 371837, hp := Block31488.hp371837, r := 182008, t := 66242, hrt := by decide, hc1 := Block31488.hc1371837, hpExp := Block31488.hpExp371837, ht := by decide },
  { original := ⟨31623, by norm_num⟩, p := 371837, hp := Block31488.hp371837, r := 217129, t := 70753, hrt := by decide, hc1 := Block31488.hc1371837, hpExp := Block31488.hpExp371837, ht := by decide },
  { original := ⟨31624, by norm_num⟩, p := 371837, hp := Block31488.hp371837, r := 299776, t := 234842, hrt := by decide, hc1 := Block31488.hc1371837, hpExp := Block31488.hpExp371837, ht := by decide },
  { original := ⟨31625, by norm_num⟩, p := 371857, hp := Block31488.hp371857, r := 70029, t := 4155, hrt := by decide, hc1 := Block31488.hc1371857, hpExp := Block31488.hpExp371857, ht := by decide },
  { original := ⟨31626, by norm_num⟩, p := 371869, hp := Block31488.hp371869, r := 288853, t := 122518, hrt := by decide, hc1 := Block31488.hc1371869, hpExp := Block31488.hpExp371869, ht := by decide },
  { original := ⟨31627, by norm_num⟩, p := 371873, hp := Block31488.hp371873, r := 231576, t := 222766, hrt := by decide, hc1 := Block31488.hc1371873, hpExp := Block31488.hpExp371873, ht := by decide },
  { original := ⟨31628, by norm_num⟩, p := 371873, hp := Block31488.hp371873, r := 303634, t := 350720, hrt := by decide, hc1 := Block31488.hc1371873, hpExp := Block31488.hpExp371873, ht := by decide },
  { original := ⟨31629, by norm_num⟩, p := 371873, hp := Block31488.hp371873, r := 322572, t := 170260, hrt := by decide, hc1 := Block31488.hc1371873, hpExp := Block31488.hpExp371873, ht := by decide },
  { original := ⟨31630, by norm_num⟩, p := 371929, hp := Block31488.hp371929, r := 261932, t := 199723, hrt := by decide, hc1 := Block31488.hc1371929, hpExp := Block31488.hpExp371929, ht := by decide },
  { original := ⟨31631, by norm_num⟩, p := 371929, hp := Block31488.hp371929, r := 274659, t := 120301, hrt := by decide, hc1 := Block31488.hc1371929, hpExp := Block31488.hpExp371929, ht := by decide },
  { original := ⟨31632, by norm_num⟩, p := 371929, hp := Block31488.hp371929, r := 316742, t := 51905, hrt := by decide, hc1 := Block31488.hc1371929, hpExp := Block31488.hpExp371929, ht := by decide },
  { original := ⟨31633, by norm_num⟩, p := 371939, hp := Block31488.hp371939, r := 311528, t := 10388, hrt := by decide, hc1 := Block31488.hc1371939, hpExp := Block31488.hpExp371939, ht := by decide },
  { original := ⟨31634, by norm_num⟩, p := 371941, hp := Block31488.hp371941, r := 107638, t := 351971, hrt := by decide, hc1 := Block31488.hc1371941, hpExp := Block31488.hpExp371941, ht := by decide },
  { original := ⟨31635, by norm_num⟩, p := 371941, hp := Block31488.hp371941, r := 151151, t := 67051, hrt := by decide, hc1 := Block31488.hc1371941, hpExp := Block31488.hpExp371941, ht := by decide },
  { original := ⟨31636, by norm_num⟩, p := 371941, hp := Block31488.hp371941, r := 348787, t := 324860, hrt := by decide, hc1 := Block31488.hc1371941, hpExp := Block31488.hpExp371941, ht := by decide },
  { original := ⟨31637, by norm_num⟩, p := 371951, hp := Block31488.hp371951, r := 66686, t := 254720, hrt := by decide, hc1 := Block31488.hc1371951, hpExp := Block31488.hpExp371951, ht := by decide },
  { original := ⟨31638, by norm_num⟩, p := 371971, hp := Block31488.hp371971, r := 13292, t := 70202, hrt := by decide, hc1 := Block31488.hc1371971, hpExp := Block31488.hpExp371971, ht := by decide },
  { original := ⟨31639, by norm_num⟩, p := 371999, hp := Block31488.hp371999, r := 353755, t := 937, hrt := by decide, hc1 := Block31488.hc1371999, hpExp := Block31488.hpExp371999, ht := by decide },
  { original := ⟨31640, by norm_num⟩, p := 372013, hp := Block31488.hp372013, r := 57555, t := 321393, hrt := by decide, hc1 := Block31488.hc1372013, hpExp := Block31488.hpExp372013, ht := by decide },
  { original := ⟨31641, by norm_num⟩, p := 372037, hp := Block31488.hp372037, r := 108437, t := 333193, hrt := by decide, hc1 := Block31488.hc1372037, hpExp := Block31488.hpExp372037, ht := by decide },
  { original := ⟨31642, by norm_num⟩, p := 372037, hp := Block31488.hp372037, r := 121317, t := 139199, hrt := by decide, hc1 := Block31488.hc1372037, hpExp := Block31488.hpExp372037, ht := by decide },
  { original := ⟨31643, by norm_num⟩, p := 372037, hp := Block31488.hp372037, r := 141138, t := 271682, hrt := by decide, hc1 := Block31488.hc1372037, hpExp := Block31488.hpExp372037, ht := by decide },
  { original := ⟨31644, by norm_num⟩, p := 372049, hp := Block31488.hp372049, r := 296259, t := 39545, hrt := by decide, hc1 := Block31488.hc1372049, hpExp := Block31488.hpExp372049, ht := by decide },
  { original := ⟨31645, by norm_num⟩, p := 372059, hp := Block31488.hp372059, r := 10862, t := 112176, hrt := by decide, hc1 := Block31488.hc1372059, hpExp := Block31488.hpExp372059, ht := by decide },
  { original := ⟨31646, by norm_num⟩, p := 372061, hp := Block31488.hp372061, r := 356475, t := 255879, hrt := by decide, hc1 := Block31488.hc1372061, hpExp := Block31488.hpExp372061, ht := by decide },
  { original := ⟨31647, by norm_num⟩, p := 372107, hp := Block31488.hp372107, r := 34696, t := 223213, hrt := by decide, hc1 := Block31488.hc1372107, hpExp := Block31488.hpExp372107, ht := by decide },
  { original := ⟨31648, by norm_num⟩, p := 372121, hp := Block31488.hp372121, r := 192656, t := 302752, hrt := by decide, hc1 := Block31488.hc1372121, hpExp := Block31488.hpExp372121, ht := by decide },
  { original := ⟨31649, by norm_num⟩, p := 372137, hp := Block31488.hp372137, r := 68000, t := 187154, hrt := by decide, hc1 := Block31488.hc1372137, hpExp := Block31488.hpExp372137, ht := by decide },
  { original := ⟨31650, by norm_num⟩, p := 372149, hp := Block31488.hp372149, r := 227372, t := 292588, hrt := by decide, hc1 := Block31488.hc1372149, hpExp := Block31488.hpExp372149, ht := by decide },
  { original := ⟨31651, by norm_num⟩, p := 372149, hp := Block31488.hp372149, r := 265797, t := 127807, hrt := by decide, hc1 := Block31488.hc1372149, hpExp := Block31488.hpExp372149, ht := by decide },
  { original := ⟨31652, by norm_num⟩, p := 372149, hp := Block31488.hp372149, r := 338270, t := 323903, hrt := by decide, hc1 := Block31488.hc1372149, hpExp := Block31488.hpExp372149, ht := by decide },
  { original := ⟨31653, by norm_num⟩, p := 372173, hp := Block31488.hp372173, r := 78123, t := 276718, hrt := by decide, hc1 := Block31488.hc1372173, hpExp := Block31488.hpExp372173, ht := by decide },
  { original := ⟨31654, by norm_num⟩, p := 372173, hp := Block31488.hp372173, r := 189835, t := 247780, hrt := by decide, hc1 := Block31488.hc1372173, hpExp := Block31488.hpExp372173, ht := by decide },
  { original := ⟨31655, by norm_num⟩, p := 372173, hp := Block31488.hp372173, r := 298075, t := 219848, hrt := by decide, hc1 := Block31488.hc1372173, hpExp := Block31488.hpExp372173, ht := by decide },
  { original := ⟨31656, by norm_num⟩, p := 372179, hp := Block31488.hp372179, r := 136213, t := 225184, hrt := by decide, hc1 := Block31488.hc1372179, hpExp := Block31488.hpExp372179, ht := by decide },
  { original := ⟨31657, by norm_num⟩, p := 372223, hp := Block31488.hp372223, r := 79813, t := 343480, hrt := by decide, hc1 := Block31488.hc1372223, hpExp := Block31488.hpExp372223, ht := by decide },
  { original := ⟨31658, by norm_num⟩, p := 372241, hp := Block31488.hp372241, r := 92271, t := 146136, hrt := by decide, hc1 := Block31488.hc1372241, hpExp := Block31488.hpExp372241, ht := by decide },
  { original := ⟨31659, by norm_num⟩, p := 372263, hp := Block31488.hp372263, r := 23061, t := 342135, hrt := by decide, hc1 := Block31488.hc1372263, hpExp := Block31488.hpExp372263, ht := by decide },
  { original := ⟨31660, by norm_num⟩, p := 372263, hp := Block31488.hp372263, r := 240438, t := 168293, hrt := by decide, hc1 := Block31488.hc1372263, hpExp := Block31488.hpExp372263, ht := by decide },
  { original := ⟨31661, by norm_num⟩, p := 372263, hp := Block31488.hp372263, r := 349767, t := 234098, hrt := by decide, hc1 := Block31488.hc1372263, hpExp := Block31488.hpExp372263, ht := by decide },
  { original := ⟨31662, by norm_num⟩, p := 372269, hp := Block31488.hp372269, r := 282205, t := 294802, hrt := by decide, hc1 := Block31488.hc1372269, hpExp := Block31488.hpExp372269, ht := by decide },
  { original := ⟨31663, by norm_num⟩, p := 372271, hp := Block31488.hp372271, r := 318271, t := 159323, hrt := by decide, hc1 := Block31488.hc1372271, hpExp := Block31488.hpExp372271, ht := by decide },
  { original := ⟨31664, by norm_num⟩, p := 372277, hp := Block31488.hp372277, r := 253981, t := 239067, hrt := by decide, hc1 := Block31488.hc1372277, hpExp := Block31488.hpExp372277, ht := by decide },
  { original := ⟨31665, by norm_num⟩, p := 372313, hp := Block31488.hp372313, r := 247102, t := 251556, hrt := by decide, hc1 := Block31488.hc1372313, hpExp := Block31488.hpExp372313, ht := by decide },
  { original := ⟨31666, by norm_num⟩, p := 372353, hp := Block31488.hp372353, r := 151665, t := 20811, hrt := by decide, hc1 := Block31488.hc1372353, hpExp := Block31488.hpExp372353, ht := by decide },
  { original := ⟨31667, by norm_num⟩, p := 372397, hp := Block31488.hp372397, r := 24057, t := 297497, hrt := by decide, hc1 := Block31488.hc1372397, hpExp := Block31488.hpExp372397, ht := by decide },
  { original := ⟨31668, by norm_num⟩, p := 372401, hp := Block31488.hp372401, r := 63459, t := 362957, hrt := by decide, hc1 := Block31488.hc1372401, hpExp := Block31488.hpExp372401, ht := by decide },
  { original := ⟨31669, by norm_num⟩, p := 372401, hp := Block31488.hp372401, r := 67003, t := 328536, hrt := by decide, hc1 := Block31488.hc1372401, hpExp := Block31488.hpExp372401, ht := by decide },
  { original := ⟨31670, by norm_num⟩, p := 372401, hp := Block31488.hp372401, r := 257301, t := 53309, hrt := by decide, hc1 := Block31488.hc1372401, hpExp := Block31488.hpExp372401, ht := by decide },
  { original := ⟨31671, by norm_num⟩, p := 372413, hp := Block31488.hp372413, r := 300960, t := 296874, hrt := by decide, hc1 := Block31488.hc1372413, hpExp := Block31488.hpExp372413, ht := by decide },
  { original := ⟨31672, by norm_num⟩, p := 372443, hp := Block31488.hp372443, r := 167191, t := 179074, hrt := by decide, hc1 := Block31488.hc1372443, hpExp := Block31488.hpExp372443, ht := by decide },
  { original := ⟨31673, by norm_num⟩, p := 372443, hp := Block31488.hp372443, r := 178429, t := 314535, hrt := by decide, hc1 := Block31488.hc1372443, hpExp := Block31488.hpExp372443, ht := by decide },
  { original := ⟨31674, by norm_num⟩, p := 372443, hp := Block31488.hp372443, r := 193329, t := 251277, hrt := by decide, hc1 := Block31488.hc1372443, hpExp := Block31488.hpExp372443, ht := by decide },
  { original := ⟨31675, by norm_num⟩, p := 372451, hp := Block31488.hp372451, r := 298994, t := 191273, hrt := by decide, hc1 := Block31488.hc1372451, hpExp := Block31488.hpExp372451, ht := by decide },
  { original := ⟨31676, by norm_num⟩, p := 372461, hp := Block31488.hp372461, r := 7288, t := 100774, hrt := by decide, hc1 := Block31488.hc1372461, hpExp := Block31488.hpExp372461, ht := by decide },
  { original := ⟨31677, by norm_num⟩, p := 372481, hp := Block31488.hp372481, r := 344901, t := 318947, hrt := by decide, hc1 := Block31488.hc1372481, hpExp := Block31488.hpExp372481, ht := by decide },
  { original := ⟨31678, by norm_num⟩, p := 372497, hp := Block31488.hp372497, r := 287861, t := 262507, hrt := by decide, hc1 := Block31488.hc1372497, hpExp := Block31488.hpExp372497, ht := by decide },
  { original := ⟨31679, by norm_num⟩, p := 372523, hp := Block31488.hp372523, r := 222969, t := 371416, hrt := by decide, hc1 := Block31488.hc1372523, hpExp := Block31488.hpExp372523, ht := by decide },
  { original := ⟨31680, by norm_num⟩, p := 372539, hp := Block31488.hp372539, r := 344487, t := 360401, hrt := by decide, hc1 := Block31488.hc1372539, hpExp := Block31488.hpExp372539, ht := by decide },
  { original := ⟨31681, by norm_num⟩, p := 372611, hp := Block31488.hp372611, r := 250163, t := 112005, hrt := by decide, hc1 := Block31488.hc1372611, hpExp := Block31488.hpExp372611, ht := by decide },
  { original := ⟨31682, by norm_num⟩, p := 372629, hp := Block31488.hp372629, r := 9656, t := 98150, hrt := by decide, hc1 := Block31488.hc1372629, hpExp := Block31488.hpExp372629, ht := by decide },
  { original := ⟨31683, by norm_num⟩, p := 372637, hp := Block31488.hp372637, r := 155701, t := 317827, hrt := by decide, hc1 := Block31488.hc1372637, hpExp := Block31488.hpExp372637, ht := by decide },
  { original := ⟨31684, by norm_num⟩, p := 372637, hp := Block31488.hp372637, r := 175799, t := 118729, hrt := by decide, hc1 := Block31488.hc1372637, hpExp := Block31488.hpExp372637, ht := by decide },
  { original := ⟨31685, by norm_num⟩, p := 372637, hp := Block31488.hp372637, r := 370057, t := 308718, hrt := by decide, hc1 := Block31488.hc1372637, hpExp := Block31488.hpExp372637, ht := by decide },
  { original := ⟨31686, by norm_num⟩, p := 372653, hp := Block31488.hp372653, r := 24325, t := 70549, hrt := by decide, hc1 := Block31488.hc1372653, hpExp := Block31488.hpExp372653, ht := by decide },
  { original := ⟨31687, by norm_num⟩, p := 372667, hp := Block31488.hp372667, r := 253880, t := 259788, hrt := by decide, hc1 := Block31488.hc1372667, hpExp := Block31488.hpExp372667, ht := by decide },
  { original := ⟨31688, by norm_num⟩, p := 372677, hp := Block31488.hp372677, r := 240263, t := 156550, hrt := by decide, hc1 := Block31488.hc1372677, hpExp := Block31488.hpExp372677, ht := by decide },
  { original := ⟨31689, by norm_num⟩, p := 372689, hp := Block31488.hp372689, r := 178772, t := 10411, hrt := by decide, hc1 := Block31488.hc1372689, hpExp := Block31488.hpExp372689, ht := by decide },
  { original := ⟨31690, by norm_num⟩, p := 372689, hp := Block31488.hp372689, r := 183859, t := 311575, hrt := by decide, hc1 := Block31488.hc1372689, hpExp := Block31488.hpExp372689, ht := by decide },
  { original := ⟨31691, by norm_num⟩, p := 372689, hp := Block31488.hp372689, r := 327853, t := 50703, hrt := by decide, hc1 := Block31488.hc1372689, hpExp := Block31488.hpExp372689, ht := by decide },
  { original := ⟨31692, by norm_num⟩, p := 372709, hp := Block31488.hp372709, r := 324378, t := 275660, hrt := by decide, hc1 := Block31488.hc1372709, hpExp := Block31488.hpExp372709, ht := by decide },
  { original := ⟨31693, by norm_num⟩, p := 372733, hp := Block31488.hp372733, r := 173137, t := 252282, hrt := by decide, hc1 := Block31488.hc1372733, hpExp := Block31488.hpExp372733, ht := by decide },
  { original := ⟨31694, by norm_num⟩, p := 372739, hp := Block31488.hp372739, r := 154663, t := 186574, hrt := by decide, hc1 := Block31488.hc1372739, hpExp := Block31488.hpExp372739, ht := by decide },
  { original := ⟨31695, by norm_num⟩, p := 372751, hp := Block31488.hp372751, r := 9654, t := 259298, hrt := by decide, hc1 := Block31488.hc1372751, hpExp := Block31488.hpExp372751, ht := by decide },
  { original := ⟨31696, by norm_num⟩, p := 372763, hp := Block31488.hp372763, r := 43069, t := 324692, hrt := by decide, hc1 := Block31488.hc1372763, hpExp := Block31488.hpExp372763, ht := by decide },
  { original := ⟨31697, by norm_num⟩, p := 372763, hp := Block31488.hp372763, r := 259753, t := 218901, hrt := by decide, hc1 := Block31488.hc1372763, hpExp := Block31488.hpExp372763, ht := by decide },
  { original := ⟨31698, by norm_num⟩, p := 372763, hp := Block31488.hp372763, r := 330025, t := 201933, hrt := by decide, hc1 := Block31488.hc1372763, hpExp := Block31488.hpExp372763, ht := by decide },
  { original := ⟨31699, by norm_num⟩, p := 372769, hp := Block31488.hp372769, r := 92155, t := 143844, hrt := by decide, hc1 := Block31488.hc1372769, hpExp := Block31488.hpExp372769, ht := by decide },
  { original := ⟨31700, by norm_num⟩, p := 372803, hp := Block31488.hp372803, r := 314155, t := 73207, hrt := by decide, hc1 := Block31488.hc1372803, hpExp := Block31488.hpExp372803, ht := by decide },
  { original := ⟨31701, by norm_num⟩, p := 372809, hp := Block31488.hp372809, r := 315496, t := 282060, hrt := by decide, hc1 := Block31488.hc1372809, hpExp := Block31488.hpExp372809, ht := by decide },
  { original := ⟨31702, by norm_num⟩, p := 372817, hp := Block31488.hp372817, r := 206695, t := 324370, hrt := by decide, hc1 := Block31488.hc1372817, hpExp := Block31488.hpExp372817, ht := by decide },
  { original := ⟨31703, by norm_num⟩, p := 372839, hp := Block31488.hp372839, r := 104161, t := 109433, hrt := by decide, hc1 := Block31488.hc1372839, hpExp := Block31488.hpExp372839, ht := by decide },
  { original := ⟨31704, by norm_num⟩, p := 372871, hp := Block31488.hp372871, r := 105632, t := 6222, hrt := by decide, hc1 := Block31488.hc1372871, hpExp := Block31488.hpExp372871, ht := by decide },
  { original := ⟨31705, by norm_num⟩, p := 372881, hp := Block31488.hp372881, r := 330634, t := 263844, hrt := by decide, hc1 := Block31488.hc1372881, hpExp := Block31488.hpExp372881, ht := by decide },
  { original := ⟨31706, by norm_num⟩, p := 372901, hp := Block31488.hp372901, r := 274873, t := 75841, hrt := by decide, hc1 := Block31488.hc1372901, hpExp := Block31488.hpExp372901, ht := by decide },
  { original := ⟨31707, by norm_num⟩, p := 372941, hp := Block31488.hp372941, r := 49961, t := 62901, hrt := by decide, hc1 := Block31488.hc1372941, hpExp := Block31488.hpExp372941, ht := by decide },
  { original := ⟨31708, by norm_num⟩, p := 372943, hp := Block31488.hp372943, r := 47833, t := 372863, hrt := by decide, hc1 := Block31488.hc1372943, hpExp := Block31488.hpExp372943, ht := by decide },
  { original := ⟨31709, by norm_num⟩, p := 372971, hp := Block31488.hp372971, r := 45495, t := 328013, hrt := by decide, hc1 := Block31488.hc1372971, hpExp := Block31488.hpExp372971, ht := by decide },
  { original := ⟨31710, by norm_num⟩, p := 372971, hp := Block31488.hp372971, r := 210076, t := 341094, hrt := by decide, hc1 := Block31488.hc1372971, hpExp := Block31488.hpExp372971, ht := by decide },
  { original := ⟨31711, by norm_num⟩, p := 372971, hp := Block31488.hp372971, r := 274268, t := 76835, hrt := by decide, hc1 := Block31488.hc1372971, hpExp := Block31488.hpExp372971, ht := by decide },
  { original := ⟨31712, by norm_num⟩, p := 372979, hp := Block31488.hp372979, r := 5458, t := 364534, hrt := by decide, hc1 := Block31488.hc1372979, hpExp := Block31488.hpExp372979, ht := by decide },
  { original := ⟨31713, by norm_num⟩, p := 373003, hp := Block31488.hp373003, r := 121436, t := 20894, hrt := by decide, hc1 := Block31488.hc1373003, hpExp := Block31488.hpExp373003, ht := by decide },
  { original := ⟨31714, by norm_num⟩, p := 373003, hp := Block31488.hp373003, r := 131784, t := 141209, hrt := by decide, hc1 := Block31488.hc1373003, hpExp := Block31488.hpExp373003, ht := by decide },
  { original := ⟨31715, by norm_num⟩, p := 373003, hp := Block31488.hp373003, r := 294677, t := 210900, hrt := by decide, hc1 := Block31488.hc1373003, hpExp := Block31488.hpExp373003, ht := by decide },
  { original := ⟨31716, by norm_num⟩, p := 373007, hp := Block31488.hp373007, r := 134300, t := 188271, hrt := by decide, hc1 := Block31488.hc1373007, hpExp := Block31488.hpExp373007, ht := by decide },
  { original := ⟨31717, by norm_num⟩, p := 373007, hp := Block31488.hp373007, r := 290379, t := 265970, hrt := by decide, hc1 := Block31488.hc1373007, hpExp := Block31488.hpExp373007, ht := by decide },
  { original := ⟨31718, by norm_num⟩, p := 373007, hp := Block31488.hp373007, r := 292145, t := 291773, hrt := by decide, hc1 := Block31488.hc1373007, hpExp := Block31488.hpExp373007, ht := by decide },
  { original := ⟨31719, by norm_num⟩, p := 373019, hp := Block31488.hp373019, r := 199862, t := 16234, hrt := by decide, hc1 := Block31488.hc1373019, hpExp := Block31488.hpExp373019, ht := by decide },
  { original := ⟨31720, by norm_num⟩, p := 373049, hp := Block31488.hp373049, r := 130080, t := 178799, hrt := by decide, hc1 := Block31488.hc1373049, hpExp := Block31488.hpExp373049, ht := by decide },
  { original := ⟨31721, by norm_num⟩, p := 373049, hp := Block31488.hp373049, r := 141878, t := 259104, hrt := by decide, hc1 := Block31488.hc1373049, hpExp := Block31488.hpExp373049, ht := by decide },
  { original := ⟨31722, by norm_num⟩, p := 373049, hp := Block31488.hp373049, r := 249259, t := 308195, hrt := by decide, hc1 := Block31488.hc1373049, hpExp := Block31488.hpExp373049, ht := by decide },
  { original := ⟨31723, by norm_num⟩, p := 373063, hp := Block31488.hp373063, r := 52205, t := 213920, hrt := by decide, hc1 := Block31488.hc1373063, hpExp := Block31488.hpExp373063, ht := by decide },
  { original := ⟨31724, by norm_num⟩, p := 373073, hp := Block31488.hp373073, r := 137759, t := 176837, hrt := by decide, hc1 := Block31488.hc1373073, hpExp := Block31488.hpExp373073, ht := by decide },
  { original := ⟨31725, by norm_num⟩, p := 373073, hp := Block31488.hp373073, r := 194947, t := 255003, hrt := by decide, hc1 := Block31488.hc1373073, hpExp := Block31488.hpExp373073, ht := by decide },
  { original := ⟨31726, by norm_num⟩, p := 373073, hp := Block31488.hp373073, r := 274522, t := 314306, hrt := by decide, hc1 := Block31488.hc1373073, hpExp := Block31488.hpExp373073, ht := by decide },
  { original := ⟨31727, by norm_num⟩, p := 373127, hp := Block31488.hp373127, r := 298332, t := 103342, hrt := by decide, hc1 := Block31488.hc1373127, hpExp := Block31488.hpExp373127, ht := by decide },
  { original := ⟨31728, by norm_num⟩, p := 373151, hp := Block31488.hp373151, r := 51750, t := 235668, hrt := by decide, hc1 := Block31488.hc1373151, hpExp := Block31488.hpExp373151, ht := by decide },
  { original := ⟨31729, by norm_num⟩, p := 373151, hp := Block31488.hp373151, r := 85841, t := 194096, hrt := by decide, hc1 := Block31488.hc1373151, hpExp := Block31488.hpExp373151, ht := by decide },
  { original := ⟨31730, by norm_num⟩, p := 373151, hp := Block31488.hp373151, r := 246222, t := 316538, hrt := by decide, hc1 := Block31488.hc1373151, hpExp := Block31488.hpExp373151, ht := by decide },
  { original := ⟨31731, by norm_num⟩, p := 373157, hp := Block31488.hp373157, r := 110388, t := 347888, hrt := by decide, hc1 := Block31488.hc1373157, hpExp := Block31488.hpExp373157, ht := by decide },
  { original := ⟨31732, by norm_num⟩, p := 373171, hp := Block31488.hp373171, r := 101309, t := 86656, hrt := by decide, hc1 := Block31488.hc1373171, hpExp := Block31488.hpExp373171, ht := by decide },
  { original := ⟨31733, by norm_num⟩, p := 373181, hp := Block31488.hp373181, r := 357620, t := 94602, hrt := by decide, hc1 := Block31488.hc1373181, hpExp := Block31488.hpExp373181, ht := by decide },
  { original := ⟨31734, by norm_num⟩, p := 373187, hp := Block31488.hp373187, r := 55875, t := 291728, hrt := by decide, hc1 := Block31488.hc1373187, hpExp := Block31488.hpExp373187, ht := by decide },
  { original := ⟨31735, by norm_num⟩, p := 373187, hp := Block31488.hp373187, r := 273845, t := 321543, hrt := by decide, hc1 := Block31488.hc1373187, hpExp := Block31488.hpExp373187, ht := by decide },
  { original := ⟨31736, by norm_num⟩, p := 373187, hp := Block31488.hp373187, r := 351718, t := 133103, hrt := by decide, hc1 := Block31488.hc1373187, hpExp := Block31488.hpExp373187, ht := by decide },
  { original := ⟨31737, by norm_num⟩, p := 373199, hp := Block31488.hp373199, r := 96083, t := 66372, hrt := by decide, hc1 := Block31488.hc1373199, hpExp := Block31488.hpExp373199, ht := by decide },
  { original := ⟨31738, by norm_num⟩, p := 373199, hp := Block31488.hp373199, r := 149320, t := 351683, hrt := by decide, hc1 := Block31488.hc1373199, hpExp := Block31488.hpExp373199, ht := by decide },
  { original := ⟨31739, by norm_num⟩, p := 373199, hp := Block31488.hp373199, r := 367739, t := 328343, hrt := by decide, hc1 := Block31488.hc1373199, hpExp := Block31488.hpExp373199, ht := by decide },
  { original := ⟨31740, by norm_num⟩, p := 373207, hp := Block31488.hp373207, r := 153578, t := 314104, hrt := by decide, hc1 := Block31488.hc1373207, hpExp := Block31488.hpExp373207, ht := by decide },
  { original := ⟨31741, by norm_num⟩, p := 373207, hp := Block31488.hp373207, r := 180935, t := 335392, hrt := by decide, hc1 := Block31488.hc1373207, hpExp := Block31488.hpExp373207, ht := by decide },
  { original := ⟨31742, by norm_num⟩, p := 373207, hp := Block31488.hp373207, r := 335303, t := 96918, hrt := by decide, hc1 := Block31488.hc1373207, hpExp := Block31488.hpExp373207, ht := by decide },
  { original := ⟨31743, by norm_num⟩, p := 373211, hp := Block31488.hp373211, r := 371959, t := 319480, hrt := by decide, hc1 := Block31488.hc1373211, hpExp := Block31488.hpExp373211, ht := by decide },
  { original := ⟨31744, by norm_num⟩, p := 373213, hp := Block31488.hp373213, r := 161009, t := 120921, hrt := by decide, hc1 := Block31488.hc1373213, hpExp := Block31488.hpExp373213, ht := by decide },
  { original := ⟨31745, by norm_num⟩, p := 373229, hp := Block31488.hp373229, r := 64852, t := 354414, hrt := by decide, hc1 := Block31488.hc1373229, hpExp := Block31488.hpExp373229, ht := by decide },
  { original := ⟨31746, by norm_num⟩, p := 373273, hp := Block31488.hp373273, r := 75080, t := 116441, hrt := by decide, hc1 := Block31488.hc1373273, hpExp := Block31488.hpExp373273, ht := by decide },
  { original := ⟨31747, by norm_num⟩, p := 373273, hp := Block31488.hp373273, r := 188436, t := 119420, hrt := by decide, hc1 := Block31488.hc1373273, hpExp := Block31488.hpExp373273, ht := by decide },
  { original := ⟨31748, by norm_num⟩, p := 373273, hp := Block31488.hp373273, r := 282767, t := 137412, hrt := by decide, hc1 := Block31488.hc1373273, hpExp := Block31488.hpExp373273, ht := by decide },
  { original := ⟨31749, by norm_num⟩, p := 373291, hp := Block31488.hp373291, r := 318673, t := 311860, hrt := by decide, hc1 := Block31488.hc1373291, hpExp := Block31488.hpExp373291, ht := by decide },
  { original := ⟨31750, by norm_num⟩, p := 373301, hp := Block31488.hp373301, r := 156816, t := 247406, hrt := by decide, hc1 := Block31488.hc1373301, hpExp := Block31488.hpExp373301, ht := by decide },
  { original := ⟨31751, by norm_num⟩, p := 373339, hp := Block31488.hp373339, r := 331460, t := 66192, hrt := by decide, hc1 := Block31488.hc1373339, hpExp := Block31488.hpExp373339, ht := by decide },
  { original := ⟨31752, by norm_num⟩, p := 373349, hp := Block31488.hp373349, r := 204343, t := 54587, hrt := by decide, hc1 := Block31488.hc1373349, hpExp := Block31488.hpExp373349, ht := by decide },
  { original := ⟨31753, by norm_num⟩, p := 373349, hp := Block31488.hp373349, r := 216707, t := 21358, hrt := by decide, hc1 := Block31488.hc1373349, hpExp := Block31488.hpExp373349, ht := by decide },
  { original := ⟨31754, by norm_num⟩, p := 373349, hp := Block31488.hp373349, r := 248766, t := 297404, hrt := by decide, hc1 := Block31488.hc1373349, hpExp := Block31488.hpExp373349, ht := by decide },
  { original := ⟨31755, by norm_num⟩, p := 373363, hp := Block31488.hp373363, r := 273736, t := 11026, hrt := by decide, hc1 := Block31488.hc1373363, hpExp := Block31488.hpExp373363, ht := by decide },
  { original := ⟨31756, by norm_num⟩, p := 373379, hp := Block31488.hp373379, r := 193271, t := 364213, hrt := by decide, hc1 := Block31488.hc1373379, hpExp := Block31488.hpExp373379, ht := by decide },
  { original := ⟨31757, by norm_num⟩, p := 373393, hp := Block31488.hp373393, r := 8912, t := 31430, hrt := by decide, hc1 := Block31488.hc1373393, hpExp := Block31488.hpExp373393, ht := by decide },
  { original := ⟨31758, by norm_num⟩, p := 373393, hp := Block31488.hp373393, r := 114426, t := 272940, hrt := by decide, hc1 := Block31488.hc1373393, hpExp := Block31488.hpExp373393, ht := by decide },
  { original := ⟨31759, by norm_num⟩, p := 373393, hp := Block31488.hp373393, r := 114956, t := 69023, hrt := by decide, hc1 := Block31488.hc1373393, hpExp := Block31488.hpExp373393, ht := by decide },
  { original := ⟨31760, by norm_num⟩, p := 373447, hp := Block31488.hp373447, r := 339026, t := 29728, hrt := by decide, hc1 := Block31488.hc1373447, hpExp := Block31488.hpExp373447, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime31488 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert31488 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert31488_original : CertSeq 31488 cert31488 := by intro i; fin_cases i <;> rfl

theorem cert31488_rawRoot (i : Fin 256) : rawEval (cert31488 i).p (cert31488 i).r = 0 := by
  exact cert_rawRoot (cert31488 i)

@[simp] theorem prime31488_absNorm (i : Fin 256) :
    (prime31488 i).asIdeal.absNorm = (cert31488 i).p := by
  simp [prime31488]

@[simp] theorem prime31488_inertiaDeg (i : Fin 256) :
    (prime31488 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime31488]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert31488_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert31488_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime31488_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime31488_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
