import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block37376
theorem hp446759 : Nat.Prime 446759 := by norm_num
theorem hc1446759 : (K28Cubic.c1 : ZMod 446759) ≠ 0 := by decide
theorem hpExp446759 : ¬ 446759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446767 : Nat.Prime 446767 := by norm_num
theorem hc1446767 : (K28Cubic.c1 : ZMod 446767) ≠ 0 := by decide
theorem hpExp446767 : ¬ 446767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446773 : Nat.Prime 446773 := by norm_num
theorem hc1446773 : (K28Cubic.c1 : ZMod 446773) ≠ 0 := by decide
theorem hpExp446773 : ¬ 446773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446819 : Nat.Prime 446819 := by norm_num
theorem hc1446819 : (K28Cubic.c1 : ZMod 446819) ≠ 0 := by decide
theorem hpExp446819 : ¬ 446819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446827 : Nat.Prime 446827 := by norm_num
theorem hc1446827 : (K28Cubic.c1 : ZMod 446827) ≠ 0 := by decide
theorem hpExp446827 : ¬ 446827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446839 : Nat.Prime 446839 := by norm_num
theorem hc1446839 : (K28Cubic.c1 : ZMod 446839) ≠ 0 := by decide
theorem hpExp446839 : ¬ 446839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446863 : Nat.Prime 446863 := by norm_num
theorem hc1446863 : (K28Cubic.c1 : ZMod 446863) ≠ 0 := by decide
theorem hpExp446863 : ¬ 446863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446881 : Nat.Prime 446881 := by norm_num
theorem hc1446881 : (K28Cubic.c1 : ZMod 446881) ≠ 0 := by decide
theorem hpExp446881 : ¬ 446881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446893 : Nat.Prime 446893 := by norm_num
theorem hc1446893 : (K28Cubic.c1 : ZMod 446893) ≠ 0 := by decide
theorem hpExp446893 : ¬ 446893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446911 : Nat.Prime 446911 := by norm_num
theorem hc1446911 : (K28Cubic.c1 : ZMod 446911) ≠ 0 := by decide
theorem hpExp446911 : ¬ 446911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446921 : Nat.Prime 446921 := by norm_num
theorem hc1446921 : (K28Cubic.c1 : ZMod 446921) ≠ 0 := by decide
theorem hpExp446921 : ¬ 446921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446933 : Nat.Prime 446933 := by norm_num
theorem hc1446933 : (K28Cubic.c1 : ZMod 446933) ≠ 0 := by decide
theorem hpExp446933 : ¬ 446933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446951 : Nat.Prime 446951 := by norm_num
theorem hc1446951 : (K28Cubic.c1 : ZMod 446951) ≠ 0 := by decide
theorem hpExp446951 : ¬ 446951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp446969 : Nat.Prime 446969 := by norm_num
theorem hc1446969 : (K28Cubic.c1 : ZMod 446969) ≠ 0 := by decide
theorem hpExp446969 : ¬ 446969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 446969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447001 : Nat.Prime 447001 := by norm_num
theorem hc1447001 : (K28Cubic.c1 : ZMod 447001) ≠ 0 := by decide
theorem hpExp447001 : ¬ 447001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447011 : Nat.Prime 447011 := by norm_num
theorem hc1447011 : (K28Cubic.c1 : ZMod 447011) ≠ 0 := by decide
theorem hpExp447011 : ¬ 447011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447079 : Nat.Prime 447079 := by norm_num
theorem hc1447079 : (K28Cubic.c1 : ZMod 447079) ≠ 0 := by decide
theorem hpExp447079 : ¬ 447079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447107 : Nat.Prime 447107 := by norm_num
theorem hc1447107 : (K28Cubic.c1 : ZMod 447107) ≠ 0 := by decide
theorem hpExp447107 : ¬ 447107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447119 : Nat.Prime 447119 := by norm_num
theorem hc1447119 : (K28Cubic.c1 : ZMod 447119) ≠ 0 := by decide
theorem hpExp447119 : ¬ 447119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447133 : Nat.Prime 447133 := by norm_num
theorem hc1447133 : (K28Cubic.c1 : ZMod 447133) ≠ 0 := by decide
theorem hpExp447133 : ¬ 447133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447137 : Nat.Prime 447137 := by norm_num
theorem hc1447137 : (K28Cubic.c1 : ZMod 447137) ≠ 0 := by decide
theorem hpExp447137 : ¬ 447137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447173 : Nat.Prime 447173 := by norm_num
theorem hc1447173 : (K28Cubic.c1 : ZMod 447173) ≠ 0 := by decide
theorem hpExp447173 : ¬ 447173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447197 : Nat.Prime 447197 := by norm_num
theorem hc1447197 : (K28Cubic.c1 : ZMod 447197) ≠ 0 := by decide
theorem hpExp447197 : ¬ 447197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447217 : Nat.Prime 447217 := by norm_num
theorem hc1447217 : (K28Cubic.c1 : ZMod 447217) ≠ 0 := by decide
theorem hpExp447217 : ¬ 447217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447233 : Nat.Prime 447233 := by norm_num
theorem hc1447233 : (K28Cubic.c1 : ZMod 447233) ≠ 0 := by decide
theorem hpExp447233 : ¬ 447233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447247 : Nat.Prime 447247 := by norm_num
theorem hc1447247 : (K28Cubic.c1 : ZMod 447247) ≠ 0 := by decide
theorem hpExp447247 : ¬ 447247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447259 : Nat.Prime 447259 := by norm_num
theorem hc1447259 : (K28Cubic.c1 : ZMod 447259) ≠ 0 := by decide
theorem hpExp447259 : ¬ 447259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447311 : Nat.Prime 447311 := by norm_num
theorem hc1447311 : (K28Cubic.c1 : ZMod 447311) ≠ 0 := by decide
theorem hpExp447311 : ¬ 447311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447319 : Nat.Prime 447319 := by norm_num
theorem hc1447319 : (K28Cubic.c1 : ZMod 447319) ≠ 0 := by decide
theorem hpExp447319 : ¬ 447319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447323 : Nat.Prime 447323 := by norm_num
theorem hc1447323 : (K28Cubic.c1 : ZMod 447323) ≠ 0 := by decide
theorem hpExp447323 : ¬ 447323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447353 : Nat.Prime 447353 := by norm_num
theorem hc1447353 : (K28Cubic.c1 : ZMod 447353) ≠ 0 := by decide
theorem hpExp447353 : ¬ 447353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447401 : Nat.Prime 447401 := by norm_num
theorem hc1447401 : (K28Cubic.c1 : ZMod 447401) ≠ 0 := by decide
theorem hpExp447401 : ¬ 447401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447409 : Nat.Prime 447409 := by norm_num
theorem hc1447409 : (K28Cubic.c1 : ZMod 447409) ≠ 0 := by decide
theorem hpExp447409 : ¬ 447409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447427 : Nat.Prime 447427 := by norm_num
theorem hc1447427 : (K28Cubic.c1 : ZMod 447427) ≠ 0 := by decide
theorem hpExp447427 : ¬ 447427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447439 : Nat.Prime 447439 := by norm_num
theorem hc1447439 : (K28Cubic.c1 : ZMod 447439) ≠ 0 := by decide
theorem hpExp447439 : ¬ 447439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447443 : Nat.Prime 447443 := by norm_num
theorem hc1447443 : (K28Cubic.c1 : ZMod 447443) ≠ 0 := by decide
theorem hpExp447443 : ¬ 447443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447451 : Nat.Prime 447451 := by norm_num
theorem hc1447451 : (K28Cubic.c1 : ZMod 447451) ≠ 0 := by decide
theorem hpExp447451 : ¬ 447451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447463 : Nat.Prime 447463 := by norm_num
theorem hc1447463 : (K28Cubic.c1 : ZMod 447463) ≠ 0 := by decide
theorem hpExp447463 : ¬ 447463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447467 : Nat.Prime 447467 := by norm_num
theorem hc1447467 : (K28Cubic.c1 : ZMod 447467) ≠ 0 := by decide
theorem hpExp447467 : ¬ 447467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447521 : Nat.Prime 447521 := by norm_num
theorem hc1447521 : (K28Cubic.c1 : ZMod 447521) ≠ 0 := by decide
theorem hpExp447521 : ¬ 447521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447571 : Nat.Prime 447571 := by norm_num
theorem hc1447571 : (K28Cubic.c1 : ZMod 447571) ≠ 0 := by decide
theorem hpExp447571 : ¬ 447571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447617 : Nat.Prime 447617 := by norm_num
theorem hc1447617 : (K28Cubic.c1 : ZMod 447617) ≠ 0 := by decide
theorem hpExp447617 : ¬ 447617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447677 : Nat.Prime 447677 := by norm_num
theorem hc1447677 : (K28Cubic.c1 : ZMod 447677) ≠ 0 := by decide
theorem hpExp447677 : ¬ 447677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447703 : Nat.Prime 447703 := by norm_num
theorem hc1447703 : (K28Cubic.c1 : ZMod 447703) ≠ 0 := by decide
theorem hpExp447703 : ¬ 447703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447743 : Nat.Prime 447743 := by norm_num
theorem hc1447743 : (K28Cubic.c1 : ZMod 447743) ≠ 0 := by decide
theorem hpExp447743 : ¬ 447743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447749 : Nat.Prime 447749 := by norm_num
theorem hc1447749 : (K28Cubic.c1 : ZMod 447749) ≠ 0 := by decide
theorem hpExp447749 : ¬ 447749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447791 : Nat.Prime 447791 := by norm_num
theorem hc1447791 : (K28Cubic.c1 : ZMod 447791) ≠ 0 := by decide
theorem hpExp447791 : ¬ 447791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447817 : Nat.Prime 447817 := by norm_num
theorem hc1447817 : (K28Cubic.c1 : ZMod 447817) ≠ 0 := by decide
theorem hpExp447817 : ¬ 447817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447823 : Nat.Prime 447823 := by norm_num
theorem hc1447823 : (K28Cubic.c1 : ZMod 447823) ≠ 0 := by decide
theorem hpExp447823 : ¬ 447823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447859 : Nat.Prime 447859 := by norm_num
theorem hc1447859 : (K28Cubic.c1 : ZMod 447859) ≠ 0 := by decide
theorem hpExp447859 : ¬ 447859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447883 : Nat.Prime 447883 := by norm_num
theorem hc1447883 : (K28Cubic.c1 : ZMod 447883) ≠ 0 := by decide
theorem hpExp447883 : ¬ 447883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447893 : Nat.Prime 447893 := by norm_num
theorem hc1447893 : (K28Cubic.c1 : ZMod 447893) ≠ 0 := by decide
theorem hpExp447893 : ¬ 447893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447907 : Nat.Prime 447907 := by norm_num
theorem hc1447907 : (K28Cubic.c1 : ZMod 447907) ≠ 0 := by decide
theorem hpExp447907 : ¬ 447907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447943 : Nat.Prime 447943 := by norm_num
theorem hc1447943 : (K28Cubic.c1 : ZMod 447943) ≠ 0 := by decide
theorem hpExp447943 : ¬ 447943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447961 : Nat.Prime 447961 := by norm_num
theorem hc1447961 : (K28Cubic.c1 : ZMod 447961) ≠ 0 := by decide
theorem hpExp447961 : ¬ 447961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp447983 : Nat.Prime 447983 := by norm_num
theorem hc1447983 : (K28Cubic.c1 : ZMod 447983) ≠ 0 := by decide
theorem hpExp447983 : ¬ 447983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 447983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448003 : Nat.Prime 448003 := by norm_num
theorem hc1448003 : (K28Cubic.c1 : ZMod 448003) ≠ 0 := by decide
theorem hpExp448003 : ¬ 448003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448027 : Nat.Prime 448027 := by norm_num
theorem hc1448027 : (K28Cubic.c1 : ZMod 448027) ≠ 0 := by decide
theorem hpExp448027 : ¬ 448027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448031 : Nat.Prime 448031 := by norm_num
theorem hc1448031 : (K28Cubic.c1 : ZMod 448031) ≠ 0 := by decide
theorem hpExp448031 : ¬ 448031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448057 : Nat.Prime 448057 := by norm_num
theorem hc1448057 : (K28Cubic.c1 : ZMod 448057) ≠ 0 := by decide
theorem hpExp448057 : ¬ 448057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448067 : Nat.Prime 448067 := by norm_num
theorem hc1448067 : (K28Cubic.c1 : ZMod 448067) ≠ 0 := by decide
theorem hpExp448067 : ¬ 448067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448073 : Nat.Prime 448073 := by norm_num
theorem hc1448073 : (K28Cubic.c1 : ZMod 448073) ≠ 0 := by decide
theorem hpExp448073 : ¬ 448073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448139 : Nat.Prime 448139 := by norm_num
theorem hc1448139 : (K28Cubic.c1 : ZMod 448139) ≠ 0 := by decide
theorem hpExp448139 : ¬ 448139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448157 : Nat.Prime 448157 := by norm_num
theorem hc1448157 : (K28Cubic.c1 : ZMod 448157) ≠ 0 := by decide
theorem hpExp448157 : ¬ 448157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448177 : Nat.Prime 448177 := by norm_num
theorem hc1448177 : (K28Cubic.c1 : ZMod 448177) ≠ 0 := by decide
theorem hpExp448177 : ¬ 448177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448187 : Nat.Prime 448187 := by norm_num
theorem hc1448187 : (K28Cubic.c1 : ZMod 448187) ≠ 0 := by decide
theorem hpExp448187 : ¬ 448187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448193 : Nat.Prime 448193 := by norm_num
theorem hc1448193 : (K28Cubic.c1 : ZMod 448193) ≠ 0 := by decide
theorem hpExp448193 : ¬ 448193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448199 : Nat.Prime 448199 := by norm_num
theorem hc1448199 : (K28Cubic.c1 : ZMod 448199) ≠ 0 := by decide
theorem hpExp448199 : ¬ 448199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448249 : Nat.Prime 448249 := by norm_num
theorem hc1448249 : (K28Cubic.c1 : ZMod 448249) ≠ 0 := by decide
theorem hpExp448249 : ¬ 448249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448309 : Nat.Prime 448309 := by norm_num
theorem hc1448309 : (K28Cubic.c1 : ZMod 448309) ≠ 0 := by decide
theorem hpExp448309 : ¬ 448309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448321 : Nat.Prime 448321 := by norm_num
theorem hc1448321 : (K28Cubic.c1 : ZMod 448321) ≠ 0 := by decide
theorem hpExp448321 : ¬ 448321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448351 : Nat.Prime 448351 := by norm_num
theorem hc1448351 : (K28Cubic.c1 : ZMod 448351) ≠ 0 := by decide
theorem hpExp448351 : ¬ 448351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448363 : Nat.Prime 448363 := by norm_num
theorem hc1448363 : (K28Cubic.c1 : ZMod 448363) ≠ 0 := by decide
theorem hpExp448363 : ¬ 448363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448421 : Nat.Prime 448421 := by norm_num
theorem hc1448421 : (K28Cubic.c1 : ZMod 448421) ≠ 0 := by decide
theorem hpExp448421 : ¬ 448421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448451 : Nat.Prime 448451 := by norm_num
theorem hc1448451 : (K28Cubic.c1 : ZMod 448451) ≠ 0 := by decide
theorem hpExp448451 : ¬ 448451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448561 : Nat.Prime 448561 := by norm_num
theorem hc1448561 : (K28Cubic.c1 : ZMod 448561) ≠ 0 := by decide
theorem hpExp448561 : ¬ 448561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448607 : Nat.Prime 448607 := by norm_num
theorem hc1448607 : (K28Cubic.c1 : ZMod 448607) ≠ 0 := by decide
theorem hpExp448607 : ¬ 448607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448667 : Nat.Prime 448667 := by norm_num
theorem hc1448667 : (K28Cubic.c1 : ZMod 448667) ≠ 0 := by decide
theorem hpExp448667 : ¬ 448667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448687 : Nat.Prime 448687 := by norm_num
theorem hc1448687 : (K28Cubic.c1 : ZMod 448687) ≠ 0 := by decide
theorem hpExp448687 : ¬ 448687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448703 : Nat.Prime 448703 := by norm_num
theorem hc1448703 : (K28Cubic.c1 : ZMod 448703) ≠ 0 := by decide
theorem hpExp448703 : ¬ 448703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448727 : Nat.Prime 448727 := by norm_num
theorem hc1448727 : (K28Cubic.c1 : ZMod 448727) ≠ 0 := by decide
theorem hpExp448727 : ¬ 448727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448741 : Nat.Prime 448741 := by norm_num
theorem hc1448741 : (K28Cubic.c1 : ZMod 448741) ≠ 0 := by decide
theorem hpExp448741 : ¬ 448741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448769 : Nat.Prime 448769 := by norm_num
theorem hc1448769 : (K28Cubic.c1 : ZMod 448769) ≠ 0 := by decide
theorem hpExp448769 : ¬ 448769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448807 : Nat.Prime 448807 := by norm_num
theorem hc1448807 : (K28Cubic.c1 : ZMod 448807) ≠ 0 := by decide
theorem hpExp448807 : ¬ 448807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448843 : Nat.Prime 448843 := by norm_num
theorem hc1448843 : (K28Cubic.c1 : ZMod 448843) ≠ 0 := by decide
theorem hpExp448843 : ¬ 448843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448853 : Nat.Prime 448853 := by norm_num
theorem hc1448853 : (K28Cubic.c1 : ZMod 448853) ≠ 0 := by decide
theorem hpExp448853 : ¬ 448853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448867 : Nat.Prime 448867 := by norm_num
theorem hc1448867 : (K28Cubic.c1 : ZMod 448867) ≠ 0 := by decide
theorem hpExp448867 : ¬ 448867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448871 : Nat.Prime 448871 := by norm_num
theorem hc1448871 : (K28Cubic.c1 : ZMod 448871) ≠ 0 := by decide
theorem hpExp448871 : ¬ 448871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448873 : Nat.Prime 448873 := by norm_num
theorem hc1448873 : (K28Cubic.c1 : ZMod 448873) ≠ 0 := by decide
theorem hpExp448873 : ¬ 448873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448907 : Nat.Prime 448907 := by norm_num
theorem hc1448907 : (K28Cubic.c1 : ZMod 448907) ≠ 0 := by decide
theorem hpExp448907 : ¬ 448907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448927 : Nat.Prime 448927 := by norm_num
theorem hc1448927 : (K28Cubic.c1 : ZMod 448927) ≠ 0 := by decide
theorem hpExp448927 : ¬ 448927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448939 : Nat.Prime 448939 := by norm_num
theorem hc1448939 : (K28Cubic.c1 : ZMod 448939) ≠ 0 := by decide
theorem hpExp448939 : ¬ 448939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448969 : Nat.Prime 448969 := by norm_num
theorem hc1448969 : (K28Cubic.c1 : ZMod 448969) ≠ 0 := by decide
theorem hpExp448969 : ¬ 448969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448997 : Nat.Prime 448997 := by norm_num
theorem hc1448997 : (K28Cubic.c1 : ZMod 448997) ≠ 0 := by decide
theorem hpExp448997 : ¬ 448997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp448999 : Nat.Prime 448999 := by norm_num
theorem hc1448999 : (K28Cubic.c1 : ZMod 448999) ≠ 0 := by decide
theorem hpExp448999 : ¬ 448999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 448999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449003 : Nat.Prime 449003 := by norm_num
theorem hc1449003 : (K28Cubic.c1 : ZMod 449003) ≠ 0 := by decide
theorem hpExp449003 : ¬ 449003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449011 : Nat.Prime 449011 := by norm_num
theorem hc1449011 : (K28Cubic.c1 : ZMod 449011) ≠ 0 := by decide
theorem hpExp449011 : ¬ 449011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449051 : Nat.Prime 449051 := by norm_num
theorem hc1449051 : (K28Cubic.c1 : ZMod 449051) ≠ 0 := by decide
theorem hpExp449051 : ¬ 449051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449083 : Nat.Prime 449083 := by norm_num
theorem hc1449083 : (K28Cubic.c1 : ZMod 449083) ≠ 0 := by decide
theorem hpExp449083 : ¬ 449083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449107 : Nat.Prime 449107 := by norm_num
theorem hc1449107 : (K28Cubic.c1 : ZMod 449107) ≠ 0 := by decide
theorem hpExp449107 : ¬ 449107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449129 : Nat.Prime 449129 := by norm_num
theorem hc1449129 : (K28Cubic.c1 : ZMod 449129) ≠ 0 := by decide
theorem hpExp449129 : ¬ 449129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449131 : Nat.Prime 449131 := by norm_num
theorem hc1449131 : (K28Cubic.c1 : ZMod 449131) ≠ 0 := by decide
theorem hpExp449131 : ¬ 449131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449149 : Nat.Prime 449149 := by norm_num
theorem hc1449149 : (K28Cubic.c1 : ZMod 449149) ≠ 0 := by decide
theorem hpExp449149 : ¬ 449149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449153 : Nat.Prime 449153 := by norm_num
theorem hc1449153 : (K28Cubic.c1 : ZMod 449153) ≠ 0 := by decide
theorem hpExp449153 : ¬ 449153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449161 : Nat.Prime 449161 := by norm_num
theorem hc1449161 : (K28Cubic.c1 : ZMod 449161) ≠ 0 := by decide
theorem hpExp449161 : ¬ 449161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449171 : Nat.Prime 449171 := by norm_num
theorem hc1449171 : (K28Cubic.c1 : ZMod 449171) ≠ 0 := by decide
theorem hpExp449171 : ¬ 449171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449173 : Nat.Prime 449173 := by norm_num
theorem hc1449173 : (K28Cubic.c1 : ZMod 449173) ≠ 0 := by decide
theorem hpExp449173 : ¬ 449173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449201 : Nat.Prime 449201 := by norm_num
theorem hc1449201 : (K28Cubic.c1 : ZMod 449201) ≠ 0 := by decide
theorem hpExp449201 : ¬ 449201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449209 : Nat.Prime 449209 := by norm_num
theorem hc1449209 : (K28Cubic.c1 : ZMod 449209) ≠ 0 := by decide
theorem hpExp449209 : ¬ 449209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449227 : Nat.Prime 449227 := by norm_num
theorem hc1449227 : (K28Cubic.c1 : ZMod 449227) ≠ 0 := by decide
theorem hpExp449227 : ¬ 449227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449261 : Nat.Prime 449261 := by norm_num
theorem hc1449261 : (K28Cubic.c1 : ZMod 449261) ≠ 0 := by decide
theorem hpExp449261 : ¬ 449261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449269 : Nat.Prime 449269 := by norm_num
theorem hc1449269 : (K28Cubic.c1 : ZMod 449269) ≠ 0 := by decide
theorem hpExp449269 : ¬ 449269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449287 : Nat.Prime 449287 := by norm_num
theorem hc1449287 : (K28Cubic.c1 : ZMod 449287) ≠ 0 := by decide
theorem hpExp449287 : ¬ 449287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449303 : Nat.Prime 449303 := by norm_num
theorem hc1449303 : (K28Cubic.c1 : ZMod 449303) ≠ 0 := by decide
theorem hpExp449303 : ¬ 449303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449353 : Nat.Prime 449353 := by norm_num
theorem hc1449353 : (K28Cubic.c1 : ZMod 449353) ≠ 0 := by decide
theorem hpExp449353 : ¬ 449353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449381 : Nat.Prime 449381 := by norm_num
theorem hc1449381 : (K28Cubic.c1 : ZMod 449381) ≠ 0 := by decide
theorem hpExp449381 : ¬ 449381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449399 : Nat.Prime 449399 := by norm_num
theorem hc1449399 : (K28Cubic.c1 : ZMod 449399) ≠ 0 := by decide
theorem hpExp449399 : ¬ 449399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449411 : Nat.Prime 449411 := by norm_num
theorem hc1449411 : (K28Cubic.c1 : ZMod 449411) ≠ 0 := by decide
theorem hpExp449411 : ¬ 449411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449417 : Nat.Prime 449417 := by norm_num
theorem hc1449417 : (K28Cubic.c1 : ZMod 449417) ≠ 0 := by decide
theorem hpExp449417 : ¬ 449417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449419 : Nat.Prime 449419 := by norm_num
theorem hc1449419 : (K28Cubic.c1 : ZMod 449419) ≠ 0 := by decide
theorem hpExp449419 : ¬ 449419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449437 : Nat.Prime 449437 := by norm_num
theorem hc1449437 : (K28Cubic.c1 : ZMod 449437) ≠ 0 := by decide
theorem hpExp449437 : ¬ 449437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449441 : Nat.Prime 449441 := by norm_num
theorem hc1449441 : (K28Cubic.c1 : ZMod 449441) ≠ 0 := by decide
theorem hpExp449441 : ¬ 449441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449459 : Nat.Prime 449459 := by norm_num
theorem hc1449459 : (K28Cubic.c1 : ZMod 449459) ≠ 0 := by decide
theorem hpExp449459 : ¬ 449459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449473 : Nat.Prime 449473 := by norm_num
theorem hc1449473 : (K28Cubic.c1 : ZMod 449473) ≠ 0 := by decide
theorem hpExp449473 : ¬ 449473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449543 : Nat.Prime 449543 := by norm_num
theorem hc1449543 : (K28Cubic.c1 : ZMod 449543) ≠ 0 := by decide
theorem hpExp449543 : ¬ 449543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449549 : Nat.Prime 449549 := by norm_num
theorem hc1449549 : (K28Cubic.c1 : ZMod 449549) ≠ 0 := by decide
theorem hpExp449549 : ¬ 449549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449557 : Nat.Prime 449557 := by norm_num
theorem hc1449557 : (K28Cubic.c1 : ZMod 449557) ≠ 0 := by decide
theorem hpExp449557 : ¬ 449557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449563 : Nat.Prime 449563 := by norm_num
theorem hc1449563 : (K28Cubic.c1 : ZMod 449563) ≠ 0 := by decide
theorem hpExp449563 : ¬ 449563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449591 : Nat.Prime 449591 := by norm_num
theorem hc1449591 : (K28Cubic.c1 : ZMod 449591) ≠ 0 := by decide
theorem hpExp449591 : ¬ 449591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449609 : Nat.Prime 449609 := by norm_num
theorem hc1449609 : (K28Cubic.c1 : ZMod 449609) ≠ 0 := by decide
theorem hpExp449609 : ¬ 449609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449621 : Nat.Prime 449621 := by norm_num
theorem hc1449621 : (K28Cubic.c1 : ZMod 449621) ≠ 0 := by decide
theorem hpExp449621 : ¬ 449621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449629 : Nat.Prime 449629 := by norm_num
theorem hc1449629 : (K28Cubic.c1 : ZMod 449629) ≠ 0 := by decide
theorem hpExp449629 : ¬ 449629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449663 : Nat.Prime 449663 := by norm_num
theorem hc1449663 : (K28Cubic.c1 : ZMod 449663) ≠ 0 := by decide
theorem hpExp449663 : ¬ 449663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449671 : Nat.Prime 449671 := by norm_num
theorem hc1449671 : (K28Cubic.c1 : ZMod 449671) ≠ 0 := by decide
theorem hpExp449671 : ¬ 449671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449677 : Nat.Prime 449677 := by norm_num
theorem hc1449677 : (K28Cubic.c1 : ZMod 449677) ≠ 0 := by decide
theorem hpExp449677 : ¬ 449677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449689 : Nat.Prime 449689 := by norm_num
theorem hc1449689 : (K28Cubic.c1 : ZMod 449689) ≠ 0 := by decide
theorem hpExp449689 : ¬ 449689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449693 : Nat.Prime 449693 := by norm_num
theorem hc1449693 : (K28Cubic.c1 : ZMod 449693) ≠ 0 := by decide
theorem hpExp449693 : ¬ 449693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449699 : Nat.Prime 449699 := by norm_num
theorem hc1449699 : (K28Cubic.c1 : ZMod 449699) ≠ 0 := by decide
theorem hpExp449699 : ¬ 449699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449759 : Nat.Prime 449759 := by norm_num
theorem hc1449759 : (K28Cubic.c1 : ZMod 449759) ≠ 0 := by decide
theorem hpExp449759 : ¬ 449759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449767 : Nat.Prime 449767 := by norm_num
theorem hc1449767 : (K28Cubic.c1 : ZMod 449767) ≠ 0 := by decide
theorem hpExp449767 : ¬ 449767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449773 : Nat.Prime 449773 := by norm_num
theorem hc1449773 : (K28Cubic.c1 : ZMod 449773) ≠ 0 := by decide
theorem hpExp449773 : ¬ 449773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449783 : Nat.Prime 449783 := by norm_num
theorem hc1449783 : (K28Cubic.c1 : ZMod 449783) ≠ 0 := by decide
theorem hpExp449783 : ¬ 449783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449821 : Nat.Prime 449821 := by norm_num
theorem hc1449821 : (K28Cubic.c1 : ZMod 449821) ≠ 0 := by decide
theorem hpExp449821 : ¬ 449821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449833 : Nat.Prime 449833 := by norm_num
theorem hc1449833 : (K28Cubic.c1 : ZMod 449833) ≠ 0 := by decide
theorem hpExp449833 : ¬ 449833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449851 : Nat.Prime 449851 := by norm_num
theorem hc1449851 : (K28Cubic.c1 : ZMod 449851) ≠ 0 := by decide
theorem hpExp449851 : ¬ 449851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449921 : Nat.Prime 449921 := by norm_num
theorem hc1449921 : (K28Cubic.c1 : ZMod 449921) ≠ 0 := by decide
theorem hpExp449921 : ¬ 449921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449929 : Nat.Prime 449929 := by norm_num
theorem hc1449929 : (K28Cubic.c1 : ZMod 449929) ≠ 0 := by decide
theorem hpExp449929 : ¬ 449929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449941 : Nat.Prime 449941 := by norm_num
theorem hc1449941 : (K28Cubic.c1 : ZMod 449941) ≠ 0 := by decide
theorem hpExp449941 : ¬ 449941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449959 : Nat.Prime 449959 := by norm_num
theorem hc1449959 : (K28Cubic.c1 : ZMod 449959) ≠ 0 := by decide
theorem hpExp449959 : ¬ 449959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp449987 : Nat.Prime 449987 := by norm_num
theorem hc1449987 : (K28Cubic.c1 : ZMod 449987) ≠ 0 := by decide
theorem hpExp449987 : ¬ 449987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 449987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450001 : Nat.Prime 450001 := by norm_num
theorem hc1450001 : (K28Cubic.c1 : ZMod 450001) ≠ 0 := by decide
theorem hpExp450001 : ¬ 450001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450011 : Nat.Prime 450011 := by norm_num
theorem hc1450011 : (K28Cubic.c1 : ZMod 450011) ≠ 0 := by decide
theorem hpExp450011 : ¬ 450011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450019 : Nat.Prime 450019 := by norm_num
theorem hc1450019 : (K28Cubic.c1 : ZMod 450019) ≠ 0 := by decide
theorem hpExp450019 : ¬ 450019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450071 : Nat.Prime 450071 := by norm_num
theorem hc1450071 : (K28Cubic.c1 : ZMod 450071) ≠ 0 := by decide
theorem hpExp450071 : ¬ 450071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450083 : Nat.Prime 450083 := by norm_num
theorem hc1450083 : (K28Cubic.c1 : ZMod 450083) ≠ 0 := by decide
theorem hpExp450083 : ¬ 450083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450103 : Nat.Prime 450103 := by norm_num
theorem hc1450103 : (K28Cubic.c1 : ZMod 450103) ≠ 0 := by decide
theorem hpExp450103 : ¬ 450103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450113 : Nat.Prime 450113 := by norm_num
theorem hc1450113 : (K28Cubic.c1 : ZMod 450113) ≠ 0 := by decide
theorem hpExp450113 : ¬ 450113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450127 : Nat.Prime 450127 := by norm_num
theorem hc1450127 : (K28Cubic.c1 : ZMod 450127) ≠ 0 := by decide
theorem hpExp450127 : ¬ 450127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450137 : Nat.Prime 450137 := by norm_num
theorem hc1450137 : (K28Cubic.c1 : ZMod 450137) ≠ 0 := by decide
theorem hpExp450137 : ¬ 450137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450161 : Nat.Prime 450161 := by norm_num
theorem hc1450161 : (K28Cubic.c1 : ZMod 450161) ≠ 0 := by decide
theorem hpExp450161 : ¬ 450161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450169 : Nat.Prime 450169 := by norm_num
theorem hc1450169 : (K28Cubic.c1 : ZMod 450169) ≠ 0 := by decide
theorem hpExp450169 : ¬ 450169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450193 : Nat.Prime 450193 := by norm_num
theorem hc1450193 : (K28Cubic.c1 : ZMod 450193) ≠ 0 := by decide
theorem hpExp450193 : ¬ 450193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450209 : Nat.Prime 450209 := by norm_num
theorem hc1450209 : (K28Cubic.c1 : ZMod 450209) ≠ 0 := by decide
theorem hpExp450209 : ¬ 450209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450223 : Nat.Prime 450223 := by norm_num
theorem hc1450223 : (K28Cubic.c1 : ZMod 450223) ≠ 0 := by decide
theorem hpExp450223 : ¬ 450223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450277 : Nat.Prime 450277 := by norm_num
theorem hc1450277 : (K28Cubic.c1 : ZMod 450277) ≠ 0 := by decide
theorem hpExp450277 : ¬ 450277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450287 : Nat.Prime 450287 := by norm_num
theorem hc1450287 : (K28Cubic.c1 : ZMod 450287) ≠ 0 := by decide
theorem hpExp450287 : ¬ 450287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450293 : Nat.Prime 450293 := by norm_num
theorem hc1450293 : (K28Cubic.c1 : ZMod 450293) ≠ 0 := by decide
theorem hpExp450293 : ¬ 450293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp450311 : Nat.Prime 450311 := by norm_num
theorem hc1450311 : (K28Cubic.c1 : ZMod 450311) ≠ 0 := by decide
theorem hpExp450311 : ¬ 450311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 450311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block37376

/-- Raw-root certificates 37376 through 37631; original columns are stored explicitly. -/
def cert37376 : Fin 256 → RootCert := ![
  { original := ⟨37393, by norm_num⟩, p := 446759, hp := Block37376.hp446759, r := 422248, t := 33309, hrt := by decide, hc1 := Block37376.hc1446759, hpExp := Block37376.hpExp446759, ht := by decide },
  { original := ⟨37394, by norm_num⟩, p := 446767, hp := Block37376.hp446767, r := 80670, t := 125410, hrt := by decide, hc1 := Block37376.hc1446767, hpExp := Block37376.hpExp446767, ht := by decide },
  { original := ⟨37395, by norm_num⟩, p := 446767, hp := Block37376.hp446767, r := 164333, t := 210666, hrt := by decide, hc1 := Block37376.hc1446767, hpExp := Block37376.hpExp446767, ht := by decide },
  { original := ⟨37396, by norm_num⟩, p := 446767, hp := Block37376.hp446767, r := 437779, t := 110691, hrt := by decide, hc1 := Block37376.hc1446767, hpExp := Block37376.hpExp446767, ht := by decide },
  { original := ⟨37397, by norm_num⟩, p := 446773, hp := Block37376.hp446773, r := 80756, t := 49627, hrt := by decide, hc1 := Block37376.hc1446773, hpExp := Block37376.hpExp446773, ht := by decide },
  { original := ⟨37398, by norm_num⟩, p := 446773, hp := Block37376.hp446773, r := 127853, t := 322587, hrt := by decide, hc1 := Block37376.hc1446773, hpExp := Block37376.hpExp446773, ht := by decide },
  { original := ⟨37399, by norm_num⟩, p := 446773, hp := Block37376.hp446773, r := 274681, t := 74559, hrt := by decide, hc1 := Block37376.hc1446773, hpExp := Block37376.hpExp446773, ht := by decide },
  { original := ⟨37400, by norm_num⟩, p := 446819, hp := Block37376.hp446819, r := 119095, t := 37988, hrt := by decide, hc1 := Block37376.hc1446819, hpExp := Block37376.hpExp446819, ht := by decide },
  { original := ⟨37401, by norm_num⟩, p := 446827, hp := Block37376.hp446827, r := 35821, t := 274120, hrt := by decide, hc1 := Block37376.hc1446827, hpExp := Block37376.hpExp446827, ht := by decide },
  { original := ⟨37402, by norm_num⟩, p := 446839, hp := Block37376.hp446839, r := 157633, t := 220317, hrt := by decide, hc1 := Block37376.hc1446839, hpExp := Block37376.hpExp446839, ht := by decide },
  { original := ⟨37403, by norm_num⟩, p := 446863, hp := Block37376.hp446863, r := 212495, t := 404481, hrt := by decide, hc1 := Block37376.hc1446863, hpExp := Block37376.hpExp446863, ht := by decide },
  { original := ⟨37404, by norm_num⟩, p := 446863, hp := Block37376.hp446863, r := 346279, t := 442438, hrt := by decide, hc1 := Block37376.hc1446863, hpExp := Block37376.hpExp446863, ht := by decide },
  { original := ⟨37405, by norm_num⟩, p := 446863, hp := Block37376.hp446863, r := 387850, t := 46807, hrt := by decide, hc1 := Block37376.hc1446863, hpExp := Block37376.hpExp446863, ht := by decide },
  { original := ⟨37406, by norm_num⟩, p := 446881, hp := Block37376.hp446881, r := 394665, t := 580, hrt := by decide, hc1 := Block37376.hc1446881, hpExp := Block37376.hpExp446881, ht := by decide },
  { original := ⟨37407, by norm_num⟩, p := 446893, hp := Block37376.hp446893, r := 118601, t := 5627, hrt := by decide, hc1 := Block37376.hc1446893, hpExp := Block37376.hpExp446893, ht := by decide },
  { original := ⟨37408, by norm_num⟩, p := 446911, hp := Block37376.hp446911, r := 349967, t := 148181, hrt := by decide, hc1 := Block37376.hc1446911, hpExp := Block37376.hpExp446911, ht := by decide },
  { original := ⟨37409, by norm_num⟩, p := 446921, hp := Block37376.hp446921, r := 374827, t := 220778, hrt := by decide, hc1 := Block37376.hc1446921, hpExp := Block37376.hpExp446921, ht := by decide },
  { original := ⟨37410, by norm_num⟩, p := 446933, hp := Block37376.hp446933, r := 94392, t := 430686, hrt := by decide, hc1 := Block37376.hc1446933, hpExp := Block37376.hpExp446933, ht := by decide },
  { original := ⟨37411, by norm_num⟩, p := 446951, hp := Block37376.hp446951, r := 436674, t := 151493, hrt := by decide, hc1 := Block37376.hc1446951, hpExp := Block37376.hpExp446951, ht := by decide },
  { original := ⟨37412, by norm_num⟩, p := 446969, hp := Block37376.hp446969, r := 252435, t := 267784, hrt := by decide, hc1 := Block37376.hc1446969, hpExp := Block37376.hpExp446969, ht := by decide },
  { original := ⟨37413, by norm_num⟩, p := 447001, hp := Block37376.hp447001, r := 360211, t := 281321, hrt := by decide, hc1 := Block37376.hc1447001, hpExp := Block37376.hpExp447001, ht := by decide },
  { original := ⟨37414, by norm_num⟩, p := 447011, hp := Block37376.hp447011, r := 65397, t := 139181, hrt := by decide, hc1 := Block37376.hc1447011, hpExp := Block37376.hpExp447011, ht := by decide },
  { original := ⟨37415, by norm_num⟩, p := 447079, hp := Block37376.hp447079, r := 326004, t := 63068, hrt := by decide, hc1 := Block37376.hc1447079, hpExp := Block37376.hpExp447079, ht := by decide },
  { original := ⟨37416, by norm_num⟩, p := 447107, hp := Block37376.hp447107, r := 372335, t := 63027, hrt := by decide, hc1 := Block37376.hc1447107, hpExp := Block37376.hpExp447107, ht := by decide },
  { original := ⟨37417, by norm_num⟩, p := 447119, hp := Block37376.hp447119, r := 340661, t := 139920, hrt := by decide, hc1 := Block37376.hc1447119, hpExp := Block37376.hpExp447119, ht := by decide },
  { original := ⟨37418, by norm_num⟩, p := 447133, hp := Block37376.hp447133, r := 74183, t := 283156, hrt := by decide, hc1 := Block37376.hc1447133, hpExp := Block37376.hpExp447133, ht := by decide },
  { original := ⟨37419, by norm_num⟩, p := 447137, hp := Block37376.hp447137, r := 26094, t := 166023, hrt := by decide, hc1 := Block37376.hc1447137, hpExp := Block37376.hpExp447137, ht := by decide },
  { original := ⟨37420, by norm_num⟩, p := 447173, hp := Block37376.hp447173, r := 159531, t := 90814, hrt := by decide, hc1 := Block37376.hc1447173, hpExp := Block37376.hpExp447173, ht := by decide },
  { original := ⟨37421, by norm_num⟩, p := 447197, hp := Block37376.hp447197, r := 303899, t := 54926, hrt := by decide, hc1 := Block37376.hc1447197, hpExp := Block37376.hpExp447197, ht := by decide },
  { original := ⟨37422, by norm_num⟩, p := 447197, hp := Block37376.hp447197, r := 367437, t := 314524, hrt := by decide, hc1 := Block37376.hc1447197, hpExp := Block37376.hpExp447197, ht := by decide },
  { original := ⟨37423, by norm_num⟩, p := 447197, hp := Block37376.hp447197, r := 381171, t := 77747, hrt := by decide, hc1 := Block37376.hc1447197, hpExp := Block37376.hpExp447197, ht := by decide },
  { original := ⟨37424, by norm_num⟩, p := 447217, hp := Block37376.hp447217, r := 208955, t := 74041, hrt := by decide, hc1 := Block37376.hc1447217, hpExp := Block37376.hpExp447217, ht := by decide },
  { original := ⟨37425, by norm_num⟩, p := 447233, hp := Block37376.hp447233, r := 51925, t := 389661, hrt := by decide, hc1 := Block37376.hc1447233, hpExp := Block37376.hpExp447233, ht := by decide },
  { original := ⟨37426, by norm_num⟩, p := 447233, hp := Block37376.hp447233, r := 259690, t := 57650, hrt := by decide, hc1 := Block37376.hc1447233, hpExp := Block37376.hpExp447233, ht := by decide },
  { original := ⟨37427, by norm_num⟩, p := 447233, hp := Block37376.hp447233, r := 259799, t := 447155, hrt := by decide, hc1 := Block37376.hc1447233, hpExp := Block37376.hpExp447233, ht := by decide },
  { original := ⟨37428, by norm_num⟩, p := 447247, hp := Block37376.hp447247, r := 264097, t := 444128, hrt := by decide, hc1 := Block37376.hc1447247, hpExp := Block37376.hpExp447247, ht := by decide },
  { original := ⟨37429, by norm_num⟩, p := 447259, hp := Block37376.hp447259, r := 101079, t := 74070, hrt := by decide, hc1 := Block37376.hc1447259, hpExp := Block37376.hpExp447259, ht := by decide },
  { original := ⟨37430, by norm_num⟩, p := 447259, hp := Block37376.hp447259, r := 122090, t := 323483, hrt := by decide, hc1 := Block37376.hc1447259, hpExp := Block37376.hpExp447259, ht := by decide },
  { original := ⟨37431, by norm_num⟩, p := 447259, hp := Block37376.hp447259, r := 247918, t := 49706, hrt := by decide, hc1 := Block37376.hc1447259, hpExp := Block37376.hpExp447259, ht := by decide },
  { original := ⟨37432, by norm_num⟩, p := 447311, hp := Block37376.hp447311, r := 53915, t := 65325, hrt := by decide, hc1 := Block37376.hc1447311, hpExp := Block37376.hpExp447311, ht := by decide },
  { original := ⟨37433, by norm_num⟩, p := 447319, hp := Block37376.hp447319, r := 93456, t := 259730, hrt := by decide, hc1 := Block37376.hc1447319, hpExp := Block37376.hpExp447319, ht := by decide },
  { original := ⟨37434, by norm_num⟩, p := 447323, hp := Block37376.hp447323, r := 407623, t := 222022, hrt := by decide, hc1 := Block37376.hc1447323, hpExp := Block37376.hpExp447323, ht := by decide },
  { original := ⟨37435, by norm_num⟩, p := 447353, hp := Block37376.hp447353, r := 16051, t := 418376, hrt := by decide, hc1 := Block37376.hc1447353, hpExp := Block37376.hpExp447353, ht := by decide },
  { original := ⟨37436, by norm_num⟩, p := 447353, hp := Block37376.hp447353, r := 121452, t := 45864, hrt := by decide, hc1 := Block37376.hc1447353, hpExp := Block37376.hpExp447353, ht := by decide },
  { original := ⟨37437, by norm_num⟩, p := 447353, hp := Block37376.hp447353, r := 419587, t := 430466, hrt := by decide, hc1 := Block37376.hc1447353, hpExp := Block37376.hpExp447353, ht := by decide },
  { original := ⟨37438, by norm_num⟩, p := 447401, hp := Block37376.hp447401, r := 435131, t := 99737, hrt := by decide, hc1 := Block37376.hc1447401, hpExp := Block37376.hpExp447401, ht := by decide },
  { original := ⟨37439, by norm_num⟩, p := 447409, hp := Block37376.hp447409, r := 82626, t := 2422, hrt := by decide, hc1 := Block37376.hc1447409, hpExp := Block37376.hpExp447409, ht := by decide },
  { original := ⟨37440, by norm_num⟩, p := 447409, hp := Block37376.hp447409, r := 182423, t := 291534, hrt := by decide, hc1 := Block37376.hc1447409, hpExp := Block37376.hpExp447409, ht := by decide },
  { original := ⟨37441, by norm_num⟩, p := 447409, hp := Block37376.hp447409, r := 317029, t := 153453, hrt := by decide, hc1 := Block37376.hc1447409, hpExp := Block37376.hpExp447409, ht := by decide },
  { original := ⟨37442, by norm_num⟩, p := 447427, hp := Block37376.hp447427, r := 149939, t := 199588, hrt := by decide, hc1 := Block37376.hc1447427, hpExp := Block37376.hpExp447427, ht := by decide },
  { original := ⟨37443, by norm_num⟩, p := 447439, hp := Block37376.hp447439, r := 177342, t := 415817, hrt := by decide, hc1 := Block37376.hc1447439, hpExp := Block37376.hpExp447439, ht := by decide },
  { original := ⟨37444, by norm_num⟩, p := 447443, hp := Block37376.hp447443, r := 200475, t := 109540, hrt := by decide, hc1 := Block37376.hc1447443, hpExp := Block37376.hpExp447443, ht := by decide },
  { original := ⟨37445, by norm_num⟩, p := 447451, hp := Block37376.hp447451, r := 267379, t := 371210, hrt := by decide, hc1 := Block37376.hc1447451, hpExp := Block37376.hpExp447451, ht := by decide },
  { original := ⟨37446, by norm_num⟩, p := 447451, hp := Block37376.hp447451, r := 335020, t := 287584, hrt := by decide, hc1 := Block37376.hc1447451, hpExp := Block37376.hpExp447451, ht := by decide },
  { original := ⟨37447, by norm_num⟩, p := 447451, hp := Block37376.hp447451, r := 347945, t := 236108, hrt := by decide, hc1 := Block37376.hc1447451, hpExp := Block37376.hpExp447451, ht := by decide },
  { original := ⟨37448, by norm_num⟩, p := 447463, hp := Block37376.hp447463, r := 218019, t := 83172, hrt := by decide, hc1 := Block37376.hc1447463, hpExp := Block37376.hpExp447463, ht := by decide },
  { original := ⟨37449, by norm_num⟩, p := 447463, hp := Block37376.hp447463, r := 253809, t := 407277, hrt := by decide, hc1 := Block37376.hc1447463, hpExp := Block37376.hpExp447463, ht := by decide },
  { original := ⟨37450, by norm_num⟩, p := 447463, hp := Block37376.hp447463, r := 340002, t := 404477, hrt := by decide, hc1 := Block37376.hc1447463, hpExp := Block37376.hpExp447463, ht := by decide },
  { original := ⟨37451, by norm_num⟩, p := 447467, hp := Block37376.hp447467, r := 83773, t := 104188, hrt := by decide, hc1 := Block37376.hc1447467, hpExp := Block37376.hpExp447467, ht := by decide },
  { original := ⟨37452, by norm_num⟩, p := 447521, hp := Block37376.hp447521, r := 397567, t := 258529, hrt := by decide, hc1 := Block37376.hc1447521, hpExp := Block37376.hpExp447521, ht := by decide },
  { original := ⟨37453, by norm_num⟩, p := 447571, hp := Block37376.hp447571, r := 6224, t := 193497, hrt := by decide, hc1 := Block37376.hc1447571, hpExp := Block37376.hpExp447571, ht := by decide },
  { original := ⟨37454, by norm_num⟩, p := 447571, hp := Block37376.hp447571, r := 199915, t := 125252, hrt := by decide, hc1 := Block37376.hc1447571, hpExp := Block37376.hpExp447571, ht := by decide },
  { original := ⟨37455, by norm_num⟩, p := 447571, hp := Block37376.hp447571, r := 398271, t := 128822, hrt := by decide, hc1 := Block37376.hc1447571, hpExp := Block37376.hpExp447571, ht := by decide },
  { original := ⟨37456, by norm_num⟩, p := 447617, hp := Block37376.hp447617, r := 315824, t := 195005, hrt := by decide, hc1 := Block37376.hc1447617, hpExp := Block37376.hpExp447617, ht := by decide },
  { original := ⟨37457, by norm_num⟩, p := 447677, hp := Block37376.hp447677, r := 7740, t := 195959, hrt := by decide, hc1 := Block37376.hc1447677, hpExp := Block37376.hpExp447677, ht := by decide },
  { original := ⟨37458, by norm_num⟩, p := 447677, hp := Block37376.hp447677, r := 57350, t := 325863, hrt := by decide, hc1 := Block37376.hc1447677, hpExp := Block37376.hpExp447677, ht := by decide },
  { original := ⟨37459, by norm_num⟩, p := 447677, hp := Block37376.hp447677, r := 285436, t := 373532, hrt := by decide, hc1 := Block37376.hc1447677, hpExp := Block37376.hpExp447677, ht := by decide },
  { original := ⟨37460, by norm_num⟩, p := 447703, hp := Block37376.hp447703, r := 98290, t := 325199, hrt := by decide, hc1 := Block37376.hc1447703, hpExp := Block37376.hpExp447703, ht := by decide },
  { original := ⟨37461, by norm_num⟩, p := 447743, hp := Block37376.hp447743, r := 245407, t := 18443, hrt := by decide, hc1 := Block37376.hc1447743, hpExp := Block37376.hpExp447743, ht := by decide },
  { original := ⟨37462, by norm_num⟩, p := 447749, hp := Block37376.hp447749, r := 335323, t := 100979, hrt := by decide, hc1 := Block37376.hc1447749, hpExp := Block37376.hpExp447749, ht := by decide },
  { original := ⟨37463, by norm_num⟩, p := 447791, hp := Block37376.hp447791, r := 199131, t := 339315, hrt := by decide, hc1 := Block37376.hc1447791, hpExp := Block37376.hpExp447791, ht := by decide },
  { original := ⟨37464, by norm_num⟩, p := 447817, hp := Block37376.hp447817, r := 109002, t := 356738, hrt := by decide, hc1 := Block37376.hc1447817, hpExp := Block37376.hpExp447817, ht := by decide },
  { original := ⟨37465, by norm_num⟩, p := 447817, hp := Block37376.hp447817, r := 118561, t := 445335, hrt := by decide, hc1 := Block37376.hc1447817, hpExp := Block37376.hpExp447817, ht := by decide },
  { original := ⟨37466, by norm_num⟩, p := 447817, hp := Block37376.hp447817, r := 323048, t := 93561, hrt := by decide, hc1 := Block37376.hc1447817, hpExp := Block37376.hpExp447817, ht := by decide },
  { original := ⟨37467, by norm_num⟩, p := 447823, hp := Block37376.hp447823, r := 210308, t := 48062, hrt := by decide, hc1 := Block37376.hc1447823, hpExp := Block37376.hpExp447823, ht := by decide },
  { original := ⟨37468, by norm_num⟩, p := 447823, hp := Block37376.hp447823, r := 317567, t := 234948, hrt := by decide, hc1 := Block37376.hc1447823, hpExp := Block37376.hpExp447823, ht := by decide },
  { original := ⟨37469, by norm_num⟩, p := 447823, hp := Block37376.hp447823, r := 356642, t := 164813, hrt := by decide, hc1 := Block37376.hc1447823, hpExp := Block37376.hpExp447823, ht := by decide },
  { original := ⟨37470, by norm_num⟩, p := 447859, hp := Block37376.hp447859, r := 15101, t := 397264, hrt := by decide, hc1 := Block37376.hc1447859, hpExp := Block37376.hpExp447859, ht := by decide },
  { original := ⟨37471, by norm_num⟩, p := 447859, hp := Block37376.hp447859, r := 38429, t := 278173, hrt := by decide, hc1 := Block37376.hc1447859, hpExp := Block37376.hpExp447859, ht := by decide },
  { original := ⟨37472, by norm_num⟩, p := 447859, hp := Block37376.hp447859, r := 275295, t := 220281, hrt := by decide, hc1 := Block37376.hc1447859, hpExp := Block37376.hpExp447859, ht := by decide },
  { original := ⟨37473, by norm_num⟩, p := 447883, hp := Block37376.hp447883, r := 219057, t := 397159, hrt := by decide, hc1 := Block37376.hc1447883, hpExp := Block37376.hpExp447883, ht := by decide },
  { original := ⟨37474, by norm_num⟩, p := 447893, hp := Block37376.hp447893, r := 227440, t := 330196, hrt := by decide, hc1 := Block37376.hc1447893, hpExp := Block37376.hpExp447893, ht := by decide },
  { original := ⟨37475, by norm_num⟩, p := 447907, hp := Block37376.hp447907, r := 219495, t := 362087, hrt := by decide, hc1 := Block37376.hc1447907, hpExp := Block37376.hpExp447907, ht := by decide },
  { original := ⟨37476, by norm_num⟩, p := 447907, hp := Block37376.hp447907, r := 372797, t := 112067, hrt := by decide, hc1 := Block37376.hc1447907, hpExp := Block37376.hpExp447907, ht := by decide },
  { original := ⟨37477, by norm_num⟩, p := 447907, hp := Block37376.hp447907, r := 426104, t := 421660, hrt := by decide, hc1 := Block37376.hc1447907, hpExp := Block37376.hpExp447907, ht := by decide },
  { original := ⟨37478, by norm_num⟩, p := 447943, hp := Block37376.hp447943, r := 136816, t := 415726, hrt := by decide, hc1 := Block37376.hc1447943, hpExp := Block37376.hpExp447943, ht := by decide },
  { original := ⟨37479, by norm_num⟩, p := 447943, hp := Block37376.hp447943, r := 169124, t := 228033, hrt := by decide, hc1 := Block37376.hc1447943, hpExp := Block37376.hpExp447943, ht := by decide },
  { original := ⟨37480, by norm_num⟩, p := 447943, hp := Block37376.hp447943, r := 373902, t := 252127, hrt := by decide, hc1 := Block37376.hc1447943, hpExp := Block37376.hpExp447943, ht := by decide },
  { original := ⟨37481, by norm_num⟩, p := 447961, hp := Block37376.hp447961, r := 429762, t := 406688, hrt := by decide, hc1 := Block37376.hc1447961, hpExp := Block37376.hpExp447961, ht := by decide },
  { original := ⟨37482, by norm_num⟩, p := 447983, hp := Block37376.hp447983, r := 374698, t := 313217, hrt := by decide, hc1 := Block37376.hc1447983, hpExp := Block37376.hpExp447983, ht := by decide },
  { original := ⟨37483, by norm_num⟩, p := 448003, hp := Block37376.hp448003, r := 43796, t := 2808, hrt := by decide, hc1 := Block37376.hc1448003, hpExp := Block37376.hpExp448003, ht := by decide },
  { original := ⟨37484, by norm_num⟩, p := 448003, hp := Block37376.hp448003, r := 75318, t := 159357, hrt := by decide, hc1 := Block37376.hc1448003, hpExp := Block37376.hpExp448003, ht := by decide },
  { original := ⟨37485, by norm_num⟩, p := 448003, hp := Block37376.hp448003, r := 233871, t := 285838, hrt := by decide, hc1 := Block37376.hc1448003, hpExp := Block37376.hpExp448003, ht := by decide },
  { original := ⟨37486, by norm_num⟩, p := 448027, hp := Block37376.hp448027, r := 238319, t := 324523, hrt := by decide, hc1 := Block37376.hc1448027, hpExp := Block37376.hpExp448027, ht := by decide },
  { original := ⟨37487, by norm_num⟩, p := 448031, hp := Block37376.hp448031, r := 304195, t := 83722, hrt := by decide, hc1 := Block37376.hc1448031, hpExp := Block37376.hpExp448031, ht := by decide },
  { original := ⟨37488, by norm_num⟩, p := 448057, hp := Block37376.hp448057, r := 305005, t := 92925, hrt := by decide, hc1 := Block37376.hc1448057, hpExp := Block37376.hpExp448057, ht := by decide },
  { original := ⟨37489, by norm_num⟩, p := 448067, hp := Block37376.hp448067, r := 168751, t := 55198, hrt := by decide, hc1 := Block37376.hc1448067, hpExp := Block37376.hpExp448067, ht := by decide },
  { original := ⟨37490, by norm_num⟩, p := 448073, hp := Block37376.hp448073, r := 112807, t := 60810, hrt := by decide, hc1 := Block37376.hc1448073, hpExp := Block37376.hpExp448073, ht := by decide },
  { original := ⟨37491, by norm_num⟩, p := 448073, hp := Block37376.hp448073, r := 233161, t := 355026, hrt := by decide, hc1 := Block37376.hc1448073, hpExp := Block37376.hpExp448073, ht := by decide },
  { original := ⟨37492, by norm_num⟩, p := 448073, hp := Block37376.hp448073, r := 416029, t := 32237, hrt := by decide, hc1 := Block37376.hc1448073, hpExp := Block37376.hpExp448073, ht := by decide },
  { original := ⟨37493, by norm_num⟩, p := 448139, hp := Block37376.hp448139, r := 207452, t := 212521, hrt := by decide, hc1 := Block37376.hc1448139, hpExp := Block37376.hpExp448139, ht := by decide },
  { original := ⟨37494, by norm_num⟩, p := 448157, hp := Block37376.hp448157, r := 96267, t := 181150, hrt := by decide, hc1 := Block37376.hc1448157, hpExp := Block37376.hpExp448157, ht := by decide },
  { original := ⟨37495, by norm_num⟩, p := 448157, hp := Block37376.hp448157, r := 109463, t := 354472, hrt := by decide, hc1 := Block37376.hc1448157, hpExp := Block37376.hpExp448157, ht := by decide },
  { original := ⟨37496, by norm_num⟩, p := 448157, hp := Block37376.hp448157, r := 314837, t := 360692, hrt := by decide, hc1 := Block37376.hc1448157, hpExp := Block37376.hpExp448157, ht := by decide },
  { original := ⟨37497, by norm_num⟩, p := 448177, hp := Block37376.hp448177, r := 210006, t := 400243, hrt := by decide, hc1 := Block37376.hc1448177, hpExp := Block37376.hpExp448177, ht := by decide },
  { original := ⟨37498, by norm_num⟩, p := 448187, hp := Block37376.hp448187, r := 86896, t := 435335, hrt := by decide, hc1 := Block37376.hc1448187, hpExp := Block37376.hpExp448187, ht := by decide },
  { original := ⟨37499, by norm_num⟩, p := 448193, hp := Block37376.hp448193, r := 333610, t := 175184, hrt := by decide, hc1 := Block37376.hc1448193, hpExp := Block37376.hpExp448193, ht := by decide },
  { original := ⟨37500, by norm_num⟩, p := 448193, hp := Block37376.hp448193, r := 373293, t := 392627, hrt := by decide, hc1 := Block37376.hc1448193, hpExp := Block37376.hpExp448193, ht := by decide },
  { original := ⟨37501, by norm_num⟩, p := 448193, hp := Block37376.hp448193, r := 424297, t := 328575, hrt := by decide, hc1 := Block37376.hc1448193, hpExp := Block37376.hpExp448193, ht := by decide },
  { original := ⟨37502, by norm_num⟩, p := 448199, hp := Block37376.hp448199, r := 29367, t := 46917, hrt := by decide, hc1 := Block37376.hc1448199, hpExp := Block37376.hpExp448199, ht := by decide },
  { original := ⟨37503, by norm_num⟩, p := 448199, hp := Block37376.hp448199, r := 53428, t := 193011, hrt := by decide, hc1 := Block37376.hc1448199, hpExp := Block37376.hpExp448199, ht := by decide },
  { original := ⟨37504, by norm_num⟩, p := 448199, hp := Block37376.hp448199, r := 136829, t := 208271, hrt := by decide, hc1 := Block37376.hc1448199, hpExp := Block37376.hpExp448199, ht := by decide },
  { original := ⟨37505, by norm_num⟩, p := 448249, hp := Block37376.hp448249, r := 417483, t := 371381, hrt := by decide, hc1 := Block37376.hc1448249, hpExp := Block37376.hpExp448249, ht := by decide },
  { original := ⟨37506, by norm_num⟩, p := 448309, hp := Block37376.hp448309, r := 424800, t := 49391, hrt := by decide, hc1 := Block37376.hc1448309, hpExp := Block37376.hpExp448309, ht := by decide },
  { original := ⟨37507, by norm_num⟩, p := 448321, hp := Block37376.hp448321, r := 381244, t := 154511, hrt := by decide, hc1 := Block37376.hc1448321, hpExp := Block37376.hpExp448321, ht := by decide },
  { original := ⟨37508, by norm_num⟩, p := 448351, hp := Block37376.hp448351, r := 304475, t := 401549, hrt := by decide, hc1 := Block37376.hc1448351, hpExp := Block37376.hpExp448351, ht := by decide },
  { original := ⟨37509, by norm_num⟩, p := 448363, hp := Block37376.hp448363, r := 156555, t := 401613, hrt := by decide, hc1 := Block37376.hc1448363, hpExp := Block37376.hpExp448363, ht := by decide },
  { original := ⟨37510, by norm_num⟩, p := 448421, hp := Block37376.hp448421, r := 354919, t := 39331, hrt := by decide, hc1 := Block37376.hc1448421, hpExp := Block37376.hpExp448421, ht := by decide },
  { original := ⟨37511, by norm_num⟩, p := 448451, hp := Block37376.hp448451, r := 324076, t := 258988, hrt := by decide, hc1 := Block37376.hc1448451, hpExp := Block37376.hpExp448451, ht := by decide },
  { original := ⟨37512, by norm_num⟩, p := 448451, hp := Block37376.hp448451, r := 411733, t := 370718, hrt := by decide, hc1 := Block37376.hc1448451, hpExp := Block37376.hpExp448451, ht := by decide },
  { original := ⟨37513, by norm_num⟩, p := 448451, hp := Block37376.hp448451, r := 443718, t := 267196, hrt := by decide, hc1 := Block37376.hc1448451, hpExp := Block37376.hpExp448451, ht := by decide },
  { original := ⟨37514, by norm_num⟩, p := 448561, hp := Block37376.hp448561, r := 177150, t := 358536, hrt := by decide, hc1 := Block37376.hc1448561, hpExp := Block37376.hpExp448561, ht := by decide },
  { original := ⟨37515, by norm_num⟩, p := 448607, hp := Block37376.hp448607, r := 53033, t := 164926, hrt := by decide, hc1 := Block37376.hc1448607, hpExp := Block37376.hpExp448607, ht := by decide },
  { original := ⟨37516, by norm_num⟩, p := 448667, hp := Block37376.hp448667, r := 184747, t := 13773, hrt := by decide, hc1 := Block37376.hc1448667, hpExp := Block37376.hpExp448667, ht := by decide },
  { original := ⟨37517, by norm_num⟩, p := 448687, hp := Block37376.hp448687, r := 304078, t := 159362, hrt := by decide, hc1 := Block37376.hc1448687, hpExp := Block37376.hpExp448687, ht := by decide },
  { original := ⟨37518, by norm_num⟩, p := 448703, hp := Block37376.hp448703, r := 19862, t := 250210, hrt := by decide, hc1 := Block37376.hc1448703, hpExp := Block37376.hpExp448703, ht := by decide },
  { original := ⟨37519, by norm_num⟩, p := 448727, hp := Block37376.hp448727, r := 194832, t := 200823, hrt := by decide, hc1 := Block37376.hc1448727, hpExp := Block37376.hpExp448727, ht := by decide },
  { original := ⟨37520, by norm_num⟩, p := 448741, hp := Block37376.hp448741, r := 149957, t := 93738, hrt := by decide, hc1 := Block37376.hc1448741, hpExp := Block37376.hpExp448741, ht := by decide },
  { original := ⟨37521, by norm_num⟩, p := 448769, hp := Block37376.hp448769, r := 206032, t := 285288, hrt := by decide, hc1 := Block37376.hc1448769, hpExp := Block37376.hpExp448769, ht := by decide },
  { original := ⟨37522, by norm_num⟩, p := 448807, hp := Block37376.hp448807, r := 90875, t := 255915, hrt := by decide, hc1 := Block37376.hc1448807, hpExp := Block37376.hpExp448807, ht := by decide },
  { original := ⟨37523, by norm_num⟩, p := 448807, hp := Block37376.hp448807, r := 210529, t := 191928, hrt := by decide, hc1 := Block37376.hc1448807, hpExp := Block37376.hpExp448807, ht := by decide },
  { original := ⟨37524, by norm_num⟩, p := 448807, hp := Block37376.hp448807, r := 426869, t := 964, hrt := by decide, hc1 := Block37376.hc1448807, hpExp := Block37376.hpExp448807, ht := by decide },
  { original := ⟨37525, by norm_num⟩, p := 448843, hp := Block37376.hp448843, r := 260322, t := 442689, hrt := by decide, hc1 := Block37376.hc1448843, hpExp := Block37376.hpExp448843, ht := by decide },
  { original := ⟨37526, by norm_num⟩, p := 448853, hp := Block37376.hp448853, r := 324117, t := 146297, hrt := by decide, hc1 := Block37376.hc1448853, hpExp := Block37376.hpExp448853, ht := by decide },
  { original := ⟨37527, by norm_num⟩, p := 448867, hp := Block37376.hp448867, r := 87306, t := 439191, hrt := by decide, hc1 := Block37376.hc1448867, hpExp := Block37376.hpExp448867, ht := by decide },
  { original := ⟨37528, by norm_num⟩, p := 448871, hp := Block37376.hp448871, r := 341351, t := 345581, hrt := by decide, hc1 := Block37376.hc1448871, hpExp := Block37376.hpExp448871, ht := by decide },
  { original := ⟨37529, by norm_num⟩, p := 448873, hp := Block37376.hp448873, r := 58363, t := 273412, hrt := by decide, hc1 := Block37376.hc1448873, hpExp := Block37376.hpExp448873, ht := by decide },
  { original := ⟨37530, by norm_num⟩, p := 448907, hp := Block37376.hp448907, r := 373119, t := 261242, hrt := by decide, hc1 := Block37376.hc1448907, hpExp := Block37376.hpExp448907, ht := by decide },
  { original := ⟨37531, by norm_num⟩, p := 448927, hp := Block37376.hp448927, r := 205692, t := 433584, hrt := by decide, hc1 := Block37376.hc1448927, hpExp := Block37376.hpExp448927, ht := by decide },
  { original := ⟨37532, by norm_num⟩, p := 448939, hp := Block37376.hp448939, r := 387515, t := 373530, hrt := by decide, hc1 := Block37376.hc1448939, hpExp := Block37376.hpExp448939, ht := by decide },
  { original := ⟨37533, by norm_num⟩, p := 448969, hp := Block37376.hp448969, r := 288599, t := 296851, hrt := by decide, hc1 := Block37376.hc1448969, hpExp := Block37376.hpExp448969, ht := by decide },
  { original := ⟨37534, by norm_num⟩, p := 448997, hp := Block37376.hp448997, r := 60185, t := 364203, hrt := by decide, hc1 := Block37376.hc1448997, hpExp := Block37376.hpExp448997, ht := by decide },
  { original := ⟨37535, by norm_num⟩, p := 448997, hp := Block37376.hp448997, r := 60315, t := 83010, hrt := by decide, hc1 := Block37376.hc1448997, hpExp := Block37376.hpExp448997, ht := by decide },
  { original := ⟨37536, by norm_num⟩, p := 448997, hp := Block37376.hp448997, r := 258384, t := 1784, hrt := by decide, hc1 := Block37376.hc1448997, hpExp := Block37376.hpExp448997, ht := by decide },
  { original := ⟨37537, by norm_num⟩, p := 448999, hp := Block37376.hp448999, r := 263290, t := 413945, hrt := by decide, hc1 := Block37376.hc1448999, hpExp := Block37376.hpExp448999, ht := by decide },
  { original := ⟨37538, by norm_num⟩, p := 449003, hp := Block37376.hp449003, r := 55963, t := 16455, hrt := by decide, hc1 := Block37376.hc1449003, hpExp := Block37376.hpExp449003, ht := by decide },
  { original := ⟨37539, by norm_num⟩, p := 449003, hp := Block37376.hp449003, r := 128658, t := 92074, hrt := by decide, hc1 := Block37376.hc1449003, hpExp := Block37376.hpExp449003, ht := by decide },
  { original := ⟨37540, by norm_num⟩, p := 449003, hp := Block37376.hp449003, r := 360494, t := 340474, hrt := by decide, hc1 := Block37376.hc1449003, hpExp := Block37376.hpExp449003, ht := by decide },
  { original := ⟨37541, by norm_num⟩, p := 449011, hp := Block37376.hp449011, r := 69165, t := 206289, hrt := by decide, hc1 := Block37376.hc1449011, hpExp := Block37376.hpExp449011, ht := by decide },
  { original := ⟨37542, by norm_num⟩, p := 449051, hp := Block37376.hp449051, r := 427235, t := 352713, hrt := by decide, hc1 := Block37376.hc1449051, hpExp := Block37376.hpExp449051, ht := by decide },
  { original := ⟨37543, by norm_num⟩, p := 449083, hp := Block37376.hp449083, r := 215523, t := 347285, hrt := by decide, hc1 := Block37376.hc1449083, hpExp := Block37376.hpExp449083, ht := by decide },
  { original := ⟨37544, by norm_num⟩, p := 449107, hp := Block37376.hp449107, r := 48048, t := 379975, hrt := by decide, hc1 := Block37376.hc1449107, hpExp := Block37376.hpExp449107, ht := by decide },
  { original := ⟨37545, by norm_num⟩, p := 449129, hp := Block37376.hp449129, r := 255428, t := 442576, hrt := by decide, hc1 := Block37376.hc1449129, hpExp := Block37376.hpExp449129, ht := by decide },
  { original := ⟨37546, by norm_num⟩, p := 449131, hp := Block37376.hp449131, r := 145489, t := 281786, hrt := by decide, hc1 := Block37376.hc1449131, hpExp := Block37376.hpExp449131, ht := by decide },
  { original := ⟨37547, by norm_num⟩, p := 449149, hp := Block37376.hp449149, r := 45445, t := 44320, hrt := by decide, hc1 := Block37376.hc1449149, hpExp := Block37376.hpExp449149, ht := by decide },
  { original := ⟨37548, by norm_num⟩, p := 449153, hp := Block37376.hp449153, r := 346233, t := 46602, hrt := by decide, hc1 := Block37376.hc1449153, hpExp := Block37376.hpExp449153, ht := by decide },
  { original := ⟨37549, by norm_num⟩, p := 449161, hp := Block37376.hp449161, r := 210366, t := 200674, hrt := by decide, hc1 := Block37376.hc1449161, hpExp := Block37376.hpExp449161, ht := by decide },
  { original := ⟨37550, by norm_num⟩, p := 449171, hp := Block37376.hp449171, r := 337315, t := 333088, hrt := by decide, hc1 := Block37376.hc1449171, hpExp := Block37376.hpExp449171, ht := by decide },
  { original := ⟨37551, by norm_num⟩, p := 449173, hp := Block37376.hp449173, r := 340312, t := 154873, hrt := by decide, hc1 := Block37376.hc1449173, hpExp := Block37376.hpExp449173, ht := by decide },
  { original := ⟨37552, by norm_num⟩, p := 449201, hp := Block37376.hp449201, r := 82834, t := 426633, hrt := by decide, hc1 := Block37376.hc1449201, hpExp := Block37376.hpExp449201, ht := by decide },
  { original := ⟨37553, by norm_num⟩, p := 449201, hp := Block37376.hp449201, r := 115383, t := 296089, hrt := by decide, hc1 := Block37376.hc1449201, hpExp := Block37376.hpExp449201, ht := by decide },
  { original := ⟨37554, by norm_num⟩, p := 449201, hp := Block37376.hp449201, r := 256408, t := 175680, hrt := by decide, hc1 := Block37376.hc1449201, hpExp := Block37376.hpExp449201, ht := by decide },
  { original := ⟨37555, by norm_num⟩, p := 449209, hp := Block37376.hp449209, r := 12702, t := 118370, hrt := by decide, hc1 := Block37376.hc1449209, hpExp := Block37376.hpExp449209, ht := by decide },
  { original := ⟨37556, by norm_num⟩, p := 449227, hp := Block37376.hp449227, r := 394219, t := 148592, hrt := by decide, hc1 := Block37376.hc1449227, hpExp := Block37376.hpExp449227, ht := by decide },
  { original := ⟨37557, by norm_num⟩, p := 449261, hp := Block37376.hp449261, r := 17536, t := 5912, hrt := by decide, hc1 := Block37376.hc1449261, hpExp := Block37376.hpExp449261, ht := by decide },
  { original := ⟨37558, by norm_num⟩, p := 449269, hp := Block37376.hp449269, r := 248985, t := 426459, hrt := by decide, hc1 := Block37376.hc1449269, hpExp := Block37376.hpExp449269, ht := by decide },
  { original := ⟨37559, by norm_num⟩, p := 449269, hp := Block37376.hp449269, r := 281448, t := 299876, hrt := by decide, hc1 := Block37376.hc1449269, hpExp := Block37376.hpExp449269, ht := by decide },
  { original := ⟨37560, by norm_num⟩, p := 449269, hp := Block37376.hp449269, r := 331319, t := 172203, hrt := by decide, hc1 := Block37376.hc1449269, hpExp := Block37376.hpExp449269, ht := by decide },
  { original := ⟨37561, by norm_num⟩, p := 449287, hp := Block37376.hp449287, r := 45350, t := 141133, hrt := by decide, hc1 := Block37376.hc1449287, hpExp := Block37376.hpExp449287, ht := by decide },
  { original := ⟨37562, by norm_num⟩, p := 449287, hp := Block37376.hp449287, r := 108222, t := 295745, hrt := by decide, hc1 := Block37376.hc1449287, hpExp := Block37376.hpExp449287, ht := by decide },
  { original := ⟨37563, by norm_num⟩, p := 449287, hp := Block37376.hp449287, r := 359846, t := 12409, hrt := by decide, hc1 := Block37376.hc1449287, hpExp := Block37376.hpExp449287, ht := by decide },
  { original := ⟨37564, by norm_num⟩, p := 449303, hp := Block37376.hp449303, r := 153910, t := 233738, hrt := by decide, hc1 := Block37376.hc1449303, hpExp := Block37376.hpExp449303, ht := by decide },
  { original := ⟨37565, by norm_num⟩, p := 449353, hp := Block37376.hp449353, r := 38125, t := 257216, hrt := by decide, hc1 := Block37376.hc1449353, hpExp := Block37376.hpExp449353, ht := by decide },
  { original := ⟨37566, by norm_num⟩, p := 449353, hp := Block37376.hp449353, r := 115352, t := 201554, hrt := by decide, hc1 := Block37376.hc1449353, hpExp := Block37376.hpExp449353, ht := by decide },
  { original := ⟨37567, by norm_num⟩, p := 449353, hp := Block37376.hp449353, r := 246238, t := 439936, hrt := by decide, hc1 := Block37376.hc1449353, hpExp := Block37376.hpExp449353, ht := by decide },
  { original := ⟨37568, by norm_num⟩, p := 449381, hp := Block37376.hp449381, r := 401093, t := 421963, hrt := by decide, hc1 := Block37376.hc1449381, hpExp := Block37376.hpExp449381, ht := by decide },
  { original := ⟨37569, by norm_num⟩, p := 449399, hp := Block37376.hp449399, r := 369151, t := 265569, hrt := by decide, hc1 := Block37376.hc1449399, hpExp := Block37376.hpExp449399, ht := by decide },
  { original := ⟨37570, by norm_num⟩, p := 449411, hp := Block37376.hp449411, r := 366164, t := 301695, hrt := by decide, hc1 := Block37376.hc1449411, hpExp := Block37376.hpExp449411, ht := by decide },
  { original := ⟨37571, by norm_num⟩, p := 449417, hp := Block37376.hp449417, r := 95138, t := 410818, hrt := by decide, hc1 := Block37376.hc1449417, hpExp := Block37376.hpExp449417, ht := by decide },
  { original := ⟨37572, by norm_num⟩, p := 449419, hp := Block37376.hp449419, r := 231845, t := 245621, hrt := by decide, hc1 := Block37376.hc1449419, hpExp := Block37376.hpExp449419, ht := by decide },
  { original := ⟨37573, by norm_num⟩, p := 449437, hp := Block37376.hp449437, r := 136093, t := 305327, hrt := by decide, hc1 := Block37376.hc1449437, hpExp := Block37376.hpExp449437, ht := by decide },
  { original := ⟨37574, by norm_num⟩, p := 449437, hp := Block37376.hp449437, r := 252671, t := 412608, hrt := by decide, hc1 := Block37376.hc1449437, hpExp := Block37376.hpExp449437, ht := by decide },
  { original := ⟨37575, by norm_num⟩, p := 449437, hp := Block37376.hp449437, r := 445528, t := 180939, hrt := by decide, hc1 := Block37376.hc1449437, hpExp := Block37376.hpExp449437, ht := by decide },
  { original := ⟨37576, by norm_num⟩, p := 449441, hp := Block37376.hp449441, r := 188130, t := 359597, hrt := by decide, hc1 := Block37376.hc1449441, hpExp := Block37376.hpExp449441, ht := by decide },
  { original := ⟨37577, by norm_num⟩, p := 449459, hp := Block37376.hp449459, r := 446778, t := 239092, hrt := by decide, hc1 := Block37376.hc1449459, hpExp := Block37376.hpExp449459, ht := by decide },
  { original := ⟨37578, by norm_num⟩, p := 449473, hp := Block37376.hp449473, r := 429981, t := 99289, hrt := by decide, hc1 := Block37376.hc1449473, hpExp := Block37376.hpExp449473, ht := by decide },
  { original := ⟨37579, by norm_num⟩, p := 449543, hp := Block37376.hp449543, r := 148089, t := 2887, hrt := by decide, hc1 := Block37376.hc1449543, hpExp := Block37376.hpExp449543, ht := by decide },
  { original := ⟨37580, by norm_num⟩, p := 449549, hp := Block37376.hp449549, r := 254298, t := 104647, hrt := by decide, hc1 := Block37376.hc1449549, hpExp := Block37376.hpExp449549, ht := by decide },
  { original := ⟨37581, by norm_num⟩, p := 449549, hp := Block37376.hp449549, r := 259452, t := 145696, hrt := by decide, hc1 := Block37376.hc1449549, hpExp := Block37376.hpExp449549, ht := by decide },
  { original := ⟨37582, by norm_num⟩, p := 449549, hp := Block37376.hp449549, r := 417203, t := 199206, hrt := by decide, hc1 := Block37376.hc1449549, hpExp := Block37376.hpExp449549, ht := by decide },
  { original := ⟨37583, by norm_num⟩, p := 449557, hp := Block37376.hp449557, r := 390832, t := 363655, hrt := by decide, hc1 := Block37376.hc1449557, hpExp := Block37376.hpExp449557, ht := by decide },
  { original := ⟨37584, by norm_num⟩, p := 449563, hp := Block37376.hp449563, r := 29896, t := 322232, hrt := by decide, hc1 := Block37376.hc1449563, hpExp := Block37376.hpExp449563, ht := by decide },
  { original := ⟨37585, by norm_num⟩, p := 449591, hp := Block37376.hp449591, r := 12974, t := 363848, hrt := by decide, hc1 := Block37376.hc1449591, hpExp := Block37376.hpExp449591, ht := by decide },
  { original := ⟨37586, by norm_num⟩, p := 449591, hp := Block37376.hp449591, r := 219387, t := 274799, hrt := by decide, hc1 := Block37376.hc1449591, hpExp := Block37376.hpExp449591, ht := by decide },
  { original := ⟨37587, by norm_num⟩, p := 449591, hp := Block37376.hp449591, r := 267395, t := 260535, hrt := by decide, hc1 := Block37376.hc1449591, hpExp := Block37376.hpExp449591, ht := by decide },
  { original := ⟨37588, by norm_num⟩, p := 449609, hp := Block37376.hp449609, r := 151757, t := 213409, hrt := by decide, hc1 := Block37376.hc1449609, hpExp := Block37376.hpExp449609, ht := by decide },
  { original := ⟨37589, by norm_num⟩, p := 449621, hp := Block37376.hp449621, r := 288080, t := 129313, hrt := by decide, hc1 := Block37376.hc1449621, hpExp := Block37376.hpExp449621, ht := by decide },
  { original := ⟨37590, by norm_num⟩, p := 449629, hp := Block37376.hp449629, r := 138891, t := 200039, hrt := by decide, hc1 := Block37376.hc1449629, hpExp := Block37376.hpExp449629, ht := by decide },
  { original := ⟨37591, by norm_num⟩, p := 449663, hp := Block37376.hp449663, r := 6476, t := 241168, hrt := by decide, hc1 := Block37376.hc1449663, hpExp := Block37376.hpExp449663, ht := by decide },
  { original := ⟨37592, by norm_num⟩, p := 449663, hp := Block37376.hp449663, r := 311481, t := 155135, hrt := by decide, hc1 := Block37376.hc1449663, hpExp := Block37376.hpExp449663, ht := by decide },
  { original := ⟨37593, by norm_num⟩, p := 449663, hp := Block37376.hp449663, r := 315279, t := 53360, hrt := by decide, hc1 := Block37376.hc1449663, hpExp := Block37376.hpExp449663, ht := by decide },
  { original := ⟨37594, by norm_num⟩, p := 449671, hp := Block37376.hp449671, r := 255403, t := 148986, hrt := by decide, hc1 := Block37376.hc1449671, hpExp := Block37376.hpExp449671, ht := by decide },
  { original := ⟨37595, by norm_num⟩, p := 449677, hp := Block37376.hp449677, r := 435033, t := 49375, hrt := by decide, hc1 := Block37376.hc1449677, hpExp := Block37376.hpExp449677, ht := by decide },
  { original := ⟨37596, by norm_num⟩, p := 449689, hp := Block37376.hp449689, r := 233477, t := 32847, hrt := by decide, hc1 := Block37376.hc1449689, hpExp := Block37376.hpExp449689, ht := by decide },
  { original := ⟨37597, by norm_num⟩, p := 449689, hp := Block37376.hp449689, r := 294322, t := 275156, hrt := by decide, hc1 := Block37376.hc1449689, hpExp := Block37376.hpExp449689, ht := by decide },
  { original := ⟨37598, by norm_num⟩, p := 449689, hp := Block37376.hp449689, r := 419677, t := 141686, hrt := by decide, hc1 := Block37376.hc1449689, hpExp := Block37376.hpExp449689, ht := by decide },
  { original := ⟨37599, by norm_num⟩, p := 449693, hp := Block37376.hp449693, r := 279506, t := 238797, hrt := by decide, hc1 := Block37376.hc1449693, hpExp := Block37376.hpExp449693, ht := by decide },
  { original := ⟨37600, by norm_num⟩, p := 449699, hp := Block37376.hp449699, r := 77353, t := 146825, hrt := by decide, hc1 := Block37376.hc1449699, hpExp := Block37376.hpExp449699, ht := by decide },
  { original := ⟨37601, by norm_num⟩, p := 449759, hp := Block37376.hp449759, r := 66836, t := 402523, hrt := by decide, hc1 := Block37376.hc1449759, hpExp := Block37376.hpExp449759, ht := by decide },
  { original := ⟨37602, by norm_num⟩, p := 449759, hp := Block37376.hp449759, r := 85910, t := 110624, hrt := by decide, hc1 := Block37376.hc1449759, hpExp := Block37376.hpExp449759, ht := by decide },
  { original := ⟨37603, by norm_num⟩, p := 449759, hp := Block37376.hp449759, r := 405614, t := 386371, hrt := by decide, hc1 := Block37376.hc1449759, hpExp := Block37376.hpExp449759, ht := by decide },
  { original := ⟨37604, by norm_num⟩, p := 449767, hp := Block37376.hp449767, r := 315757, t := 212375, hrt := by decide, hc1 := Block37376.hc1449767, hpExp := Block37376.hpExp449767, ht := by decide },
  { original := ⟨37605, by norm_num⟩, p := 449773, hp := Block37376.hp449773, r := 272964, t := 277161, hrt := by decide, hc1 := Block37376.hc1449773, hpExp := Block37376.hpExp449773, ht := by decide },
  { original := ⟨37606, by norm_num⟩, p := 449773, hp := Block37376.hp449773, r := 407783, t := 354662, hrt := by decide, hc1 := Block37376.hc1449773, hpExp := Block37376.hpExp449773, ht := by decide },
  { original := ⟨37607, by norm_num⟩, p := 449773, hp := Block37376.hp449773, r := 410285, t := 267723, hrt := by decide, hc1 := Block37376.hc1449773, hpExp := Block37376.hpExp449773, ht := by decide },
  { original := ⟨37608, by norm_num⟩, p := 449783, hp := Block37376.hp449783, r := 229510, t := 253350, hrt := by decide, hc1 := Block37376.hc1449783, hpExp := Block37376.hpExp449783, ht := by decide },
  { original := ⟨37609, by norm_num⟩, p := 449821, hp := Block37376.hp449821, r := 141849, t := 375261, hrt := by decide, hc1 := Block37376.hc1449821, hpExp := Block37376.hpExp449821, ht := by decide },
  { original := ⟨37610, by norm_num⟩, p := 449833, hp := Block37376.hp449833, r := 151823, t := 352631, hrt := by decide, hc1 := Block37376.hc1449833, hpExp := Block37376.hpExp449833, ht := by decide },
  { original := ⟨37611, by norm_num⟩, p := 449851, hp := Block37376.hp449851, r := 298661, t := 250003, hrt := by decide, hc1 := Block37376.hc1449851, hpExp := Block37376.hpExp449851, ht := by decide },
  { original := ⟨37612, by norm_num⟩, p := 449921, hp := Block37376.hp449921, r := 57065, t := 264682, hrt := by decide, hc1 := Block37376.hc1449921, hpExp := Block37376.hpExp449921, ht := by decide },
  { original := ⟨37613, by norm_num⟩, p := 449921, hp := Block37376.hp449921, r := 102949, t := 384199, hrt := by decide, hc1 := Block37376.hc1449921, hpExp := Block37376.hpExp449921, ht := by decide },
  { original := ⟨37614, by norm_num⟩, p := 449921, hp := Block37376.hp449921, r := 159172, t := 250961, hrt := by decide, hc1 := Block37376.hc1449921, hpExp := Block37376.hpExp449921, ht := by decide },
  { original := ⟨37615, by norm_num⟩, p := 449929, hp := Block37376.hp449929, r := 387667, t := 354136, hrt := by decide, hc1 := Block37376.hc1449929, hpExp := Block37376.hpExp449929, ht := by decide },
  { original := ⟨37616, by norm_num⟩, p := 449941, hp := Block37376.hp449941, r := 410078, t := 265718, hrt := by decide, hc1 := Block37376.hc1449941, hpExp := Block37376.hpExp449941, ht := by decide },
  { original := ⟨37617, by norm_num⟩, p := 449959, hp := Block37376.hp449959, r := 162526, t := 343144, hrt := by decide, hc1 := Block37376.hc1449959, hpExp := Block37376.hpExp449959, ht := by decide },
  { original := ⟨37618, by norm_num⟩, p := 449959, hp := Block37376.hp449959, r := 292337, t := 376084, hrt := by decide, hc1 := Block37376.hc1449959, hpExp := Block37376.hpExp449959, ht := by decide },
  { original := ⟨37619, by norm_num⟩, p := 449959, hp := Block37376.hp449959, r := 444178, t := 180690, hrt := by decide, hc1 := Block37376.hc1449959, hpExp := Block37376.hpExp449959, ht := by decide },
  { original := ⟨37620, by norm_num⟩, p := 449987, hp := Block37376.hp449987, r := 59410, t := 396160, hrt := by decide, hc1 := Block37376.hc1449987, hpExp := Block37376.hpExp449987, ht := by decide },
  { original := ⟨37621, by norm_num⟩, p := 450001, hp := Block37376.hp450001, r := 279106, t := 448831, hrt := by decide, hc1 := Block37376.hc1450001, hpExp := Block37376.hpExp450001, ht := by decide },
  { original := ⟨37622, by norm_num⟩, p := 450011, hp := Block37376.hp450011, r := 341147, t := 76757, hrt := by decide, hc1 := Block37376.hc1450011, hpExp := Block37376.hpExp450011, ht := by decide },
  { original := ⟨37623, by norm_num⟩, p := 450019, hp := Block37376.hp450019, r := 120366, t := 16385, hrt := by decide, hc1 := Block37376.hc1450019, hpExp := Block37376.hpExp450019, ht := by decide },
  { original := ⟨37624, by norm_num⟩, p := 450071, hp := Block37376.hp450071, r := 406761, t := 98326, hrt := by decide, hc1 := Block37376.hc1450071, hpExp := Block37376.hpExp450071, ht := by decide },
  { original := ⟨37625, by norm_num⟩, p := 450083, hp := Block37376.hp450083, r := 182763, t := 30718, hrt := by decide, hc1 := Block37376.hc1450083, hpExp := Block37376.hpExp450083, ht := by decide },
  { original := ⟨37626, by norm_num⟩, p := 450103, hp := Block37376.hp450103, r := 281519, t := 133883, hrt := by decide, hc1 := Block37376.hc1450103, hpExp := Block37376.hpExp450103, ht := by decide },
  { original := ⟨37627, by norm_num⟩, p := 450113, hp := Block37376.hp450113, r := 131336, t := 284690, hrt := by decide, hc1 := Block37376.hc1450113, hpExp := Block37376.hpExp450113, ht := by decide },
  { original := ⟨37628, by norm_num⟩, p := 450127, hp := Block37376.hp450127, r := 318382, t := 290818, hrt := by decide, hc1 := Block37376.hc1450127, hpExp := Block37376.hpExp450127, ht := by decide },
  { original := ⟨37629, by norm_num⟩, p := 450137, hp := Block37376.hp450137, r := 169390, t := 95578, hrt := by decide, hc1 := Block37376.hc1450137, hpExp := Block37376.hpExp450137, ht := by decide },
  { original := ⟨37630, by norm_num⟩, p := 450137, hp := Block37376.hp450137, r := 249231, t := 321769, hrt := by decide, hc1 := Block37376.hc1450137, hpExp := Block37376.hpExp450137, ht := by decide },
  { original := ⟨37631, by norm_num⟩, p := 450137, hp := Block37376.hp450137, r := 260526, t := 32790, hrt := by decide, hc1 := Block37376.hc1450137, hpExp := Block37376.hpExp450137, ht := by decide },
  { original := ⟨37632, by norm_num⟩, p := 450161, hp := Block37376.hp450161, r := 145163, t := 345352, hrt := by decide, hc1 := Block37376.hc1450161, hpExp := Block37376.hpExp450161, ht := by decide },
  { original := ⟨37633, by norm_num⟩, p := 450161, hp := Block37376.hp450161, r := 318636, t := 288592, hrt := by decide, hc1 := Block37376.hc1450161, hpExp := Block37376.hpExp450161, ht := by decide },
  { original := ⟨37634, by norm_num⟩, p := 450161, hp := Block37376.hp450161, r := 350188, t := 266378, hrt := by decide, hc1 := Block37376.hc1450161, hpExp := Block37376.hpExp450161, ht := by decide },
  { original := ⟨37635, by norm_num⟩, p := 450169, hp := Block37376.hp450169, r := 21156, t := 393373, hrt := by decide, hc1 := Block37376.hc1450169, hpExp := Block37376.hpExp450169, ht := by decide },
  { original := ⟨37636, by norm_num⟩, p := 450169, hp := Block37376.hp450169, r := 376298, t := 241569, hrt := by decide, hc1 := Block37376.hc1450169, hpExp := Block37376.hpExp450169, ht := by decide },
  { original := ⟨37637, by norm_num⟩, p := 450169, hp := Block37376.hp450169, r := 442845, t := 265396, hrt := by decide, hc1 := Block37376.hc1450169, hpExp := Block37376.hpExp450169, ht := by decide },
  { original := ⟨37638, by norm_num⟩, p := 450193, hp := Block37376.hp450193, r := 141189, t := 168774, hrt := by decide, hc1 := Block37376.hc1450193, hpExp := Block37376.hpExp450193, ht := by decide },
  { original := ⟨37639, by norm_num⟩, p := 450193, hp := Block37376.hp450193, r := 251910, t := 150011, hrt := by decide, hc1 := Block37376.hc1450193, hpExp := Block37376.hpExp450193, ht := by decide },
  { original := ⟨37640, by norm_num⟩, p := 450193, hp := Block37376.hp450193, r := 327016, t := 131408, hrt := by decide, hc1 := Block37376.hc1450193, hpExp := Block37376.hpExp450193, ht := by decide },
  { original := ⟨37641, by norm_num⟩, p := 450209, hp := Block37376.hp450209, r := 30501, t := 71812, hrt := by decide, hc1 := Block37376.hc1450209, hpExp := Block37376.hpExp450209, ht := by decide },
  { original := ⟨37642, by norm_num⟩, p := 450209, hp := Block37376.hp450209, r := 32549, t := 331220, hrt := by decide, hc1 := Block37376.hc1450209, hpExp := Block37376.hpExp450209, ht := by decide },
  { original := ⟨37643, by norm_num⟩, p := 450209, hp := Block37376.hp450209, r := 438613, t := 47177, hrt := by decide, hc1 := Block37376.hc1450209, hpExp := Block37376.hpExp450209, ht := by decide },
  { original := ⟨37644, by norm_num⟩, p := 450223, hp := Block37376.hp450223, r := 79040, t := 396633, hrt := by decide, hc1 := Block37376.hc1450223, hpExp := Block37376.hpExp450223, ht := by decide },
  { original := ⟨37645, by norm_num⟩, p := 450277, hp := Block37376.hp450277, r := 147418, t := 253853, hrt := by decide, hc1 := Block37376.hc1450277, hpExp := Block37376.hpExp450277, ht := by decide },
  { original := ⟨37646, by norm_num⟩, p := 450287, hp := Block37376.hp450287, r := 144466, t := 19966, hrt := by decide, hc1 := Block37376.hc1450287, hpExp := Block37376.hpExp450287, ht := by decide },
  { original := ⟨37647, by norm_num⟩, p := 450293, hp := Block37376.hp450293, r := 447113, t := 399272, hrt := by decide, hc1 := Block37376.hc1450293, hpExp := Block37376.hpExp450293, ht := by decide },
  { original := ⟨37648, by norm_num⟩, p := 450311, hp := Block37376.hp450311, r := 79679, t := 20829, hrt := by decide, hc1 := Block37376.hc1450311, hpExp := Block37376.hpExp450311, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime37376 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert37376 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert37376_original : CertSeq 37376 cert37376 := by intro i; fin_cases i <;> rfl

theorem cert37376_rawRoot (i : Fin 256) : rawEval (cert37376 i).p (cert37376 i).r = 0 := by
  exact cert_rawRoot (cert37376 i)

@[simp] theorem prime37376_absNorm (i : Fin 256) :
    (prime37376 i).asIdeal.absNorm = (cert37376 i).p := by
  simp [prime37376]

@[simp] theorem prime37376_inertiaDeg (i : Fin 256) :
    (prime37376 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime37376]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert37376_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert37376_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37376_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime37376_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
