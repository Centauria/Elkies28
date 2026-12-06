import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block32256
theorem hp380447 : Nat.Prime 380447 := by norm_num
theorem hc1380447 : (K28Cubic.c1 : ZMod 380447) ≠ 0 := by decide
theorem hpExp380447 : ¬ 380447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380453 : Nat.Prime 380453 := by norm_num
theorem hc1380453 : (K28Cubic.c1 : ZMod 380453) ≠ 0 := by decide
theorem hpExp380453 : ¬ 380453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380483 : Nat.Prime 380483 := by norm_num
theorem hc1380483 : (K28Cubic.c1 : ZMod 380483) ≠ 0 := by decide
theorem hpExp380483 : ¬ 380483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380503 : Nat.Prime 380503 := by norm_num
theorem hc1380503 : (K28Cubic.c1 : ZMod 380503) ≠ 0 := by decide
theorem hpExp380503 : ¬ 380503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380533 : Nat.Prime 380533 := by norm_num
theorem hc1380533 : (K28Cubic.c1 : ZMod 380533) ≠ 0 := by decide
theorem hpExp380533 : ¬ 380533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380591 : Nat.Prime 380591 := by norm_num
theorem hc1380591 : (K28Cubic.c1 : ZMod 380591) ≠ 0 := by decide
theorem hpExp380591 : ¬ 380591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380621 : Nat.Prime 380621 := by norm_num
theorem hc1380621 : (K28Cubic.c1 : ZMod 380621) ≠ 0 := by decide
theorem hpExp380621 : ¬ 380621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380623 : Nat.Prime 380623 := by norm_num
theorem hc1380623 : (K28Cubic.c1 : ZMod 380623) ≠ 0 := by decide
theorem hpExp380623 : ¬ 380623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380629 : Nat.Prime 380629 := by norm_num
theorem hc1380629 : (K28Cubic.c1 : ZMod 380629) ≠ 0 := by decide
theorem hpExp380629 : ¬ 380629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380641 : Nat.Prime 380641 := by norm_num
theorem hc1380641 : (K28Cubic.c1 : ZMod 380641) ≠ 0 := by decide
theorem hpExp380641 : ¬ 380641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380651 : Nat.Prime 380651 := by norm_num
theorem hc1380651 : (K28Cubic.c1 : ZMod 380651) ≠ 0 := by decide
theorem hpExp380651 : ¬ 380651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380657 : Nat.Prime 380657 := by norm_num
theorem hc1380657 : (K28Cubic.c1 : ZMod 380657) ≠ 0 := by decide
theorem hpExp380657 : ¬ 380657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380713 : Nat.Prime 380713 := by norm_num
theorem hc1380713 : (K28Cubic.c1 : ZMod 380713) ≠ 0 := by decide
theorem hpExp380713 : ¬ 380713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380729 : Nat.Prime 380729 := by norm_num
theorem hc1380729 : (K28Cubic.c1 : ZMod 380729) ≠ 0 := by decide
theorem hpExp380729 : ¬ 380729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380777 : Nat.Prime 380777 := by norm_num
theorem hc1380777 : (K28Cubic.c1 : ZMod 380777) ≠ 0 := by decide
theorem hpExp380777 : ¬ 380777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380797 : Nat.Prime 380797 := by norm_num
theorem hc1380797 : (K28Cubic.c1 : ZMod 380797) ≠ 0 := by decide
theorem hpExp380797 : ¬ 380797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380819 : Nat.Prime 380819 := by norm_num
theorem hc1380819 : (K28Cubic.c1 : ZMod 380819) ≠ 0 := by decide
theorem hpExp380819 : ¬ 380819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380837 : Nat.Prime 380837 := by norm_num
theorem hc1380837 : (K28Cubic.c1 : ZMod 380837) ≠ 0 := by decide
theorem hpExp380837 : ¬ 380837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380839 : Nat.Prime 380839 := by norm_num
theorem hc1380839 : (K28Cubic.c1 : ZMod 380839) ≠ 0 := by decide
theorem hpExp380839 : ¬ 380839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380843 : Nat.Prime 380843 := by norm_num
theorem hc1380843 : (K28Cubic.c1 : ZMod 380843) ≠ 0 := by decide
theorem hpExp380843 : ¬ 380843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380867 : Nat.Prime 380867 := by norm_num
theorem hc1380867 : (K28Cubic.c1 : ZMod 380867) ≠ 0 := by decide
theorem hpExp380867 : ¬ 380867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380879 : Nat.Prime 380879 := by norm_num
theorem hc1380879 : (K28Cubic.c1 : ZMod 380879) ≠ 0 := by decide
theorem hpExp380879 : ¬ 380879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380881 : Nat.Prime 380881 := by norm_num
theorem hc1380881 : (K28Cubic.c1 : ZMod 380881) ≠ 0 := by decide
theorem hpExp380881 : ¬ 380881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380909 : Nat.Prime 380909 := by norm_num
theorem hc1380909 : (K28Cubic.c1 : ZMod 380909) ≠ 0 := by decide
theorem hpExp380909 : ¬ 380909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380917 : Nat.Prime 380917 := by norm_num
theorem hc1380917 : (K28Cubic.c1 : ZMod 380917) ≠ 0 := by decide
theorem hpExp380917 : ¬ 380917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380951 : Nat.Prime 380951 := by norm_num
theorem hc1380951 : (K28Cubic.c1 : ZMod 380951) ≠ 0 := by decide
theorem hpExp380951 : ¬ 380951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380957 : Nat.Prime 380957 := by norm_num
theorem hc1380957 : (K28Cubic.c1 : ZMod 380957) ≠ 0 := by decide
theorem hpExp380957 : ¬ 380957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380971 : Nat.Prime 380971 := by norm_num
theorem hc1380971 : (K28Cubic.c1 : ZMod 380971) ≠ 0 := by decide
theorem hpExp380971 : ¬ 380971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380977 : Nat.Prime 380977 := by norm_num
theorem hc1380977 : (K28Cubic.c1 : ZMod 380977) ≠ 0 := by decide
theorem hpExp380977 : ¬ 380977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp380983 : Nat.Prime 380983 := by norm_num
theorem hc1380983 : (K28Cubic.c1 : ZMod 380983) ≠ 0 := by decide
theorem hpExp380983 : ¬ 380983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 380983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381001 : Nat.Prime 381001 := by norm_num
theorem hc1381001 : (K28Cubic.c1 : ZMod 381001) ≠ 0 := by decide
theorem hpExp381001 : ¬ 381001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381011 : Nat.Prime 381011 := by norm_num
theorem hc1381011 : (K28Cubic.c1 : ZMod 381011) ≠ 0 := by decide
theorem hpExp381011 : ¬ 381011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381019 : Nat.Prime 381019 := by norm_num
theorem hc1381019 : (K28Cubic.c1 : ZMod 381019) ≠ 0 := by decide
theorem hpExp381019 : ¬ 381019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381047 : Nat.Prime 381047 := by norm_num
theorem hc1381047 : (K28Cubic.c1 : ZMod 381047) ≠ 0 := by decide
theorem hpExp381047 : ¬ 381047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381077 : Nat.Prime 381077 := by norm_num
theorem hc1381077 : (K28Cubic.c1 : ZMod 381077) ≠ 0 := by decide
theorem hpExp381077 : ¬ 381077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381103 : Nat.Prime 381103 := by norm_num
theorem hc1381103 : (K28Cubic.c1 : ZMod 381103) ≠ 0 := by decide
theorem hpExp381103 : ¬ 381103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381167 : Nat.Prime 381167 := by norm_num
theorem hc1381167 : (K28Cubic.c1 : ZMod 381167) ≠ 0 := by decide
theorem hpExp381167 : ¬ 381167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381169 : Nat.Prime 381169 := by norm_num
theorem hc1381169 : (K28Cubic.c1 : ZMod 381169) ≠ 0 := by decide
theorem hpExp381169 : ¬ 381169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381233 : Nat.Prime 381233 := by norm_num
theorem hc1381233 : (K28Cubic.c1 : ZMod 381233) ≠ 0 := by decide
theorem hpExp381233 : ¬ 381233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381253 : Nat.Prime 381253 := by norm_num
theorem hc1381253 : (K28Cubic.c1 : ZMod 381253) ≠ 0 := by decide
theorem hpExp381253 : ¬ 381253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381287 : Nat.Prime 381287 := by norm_num
theorem hc1381287 : (K28Cubic.c1 : ZMod 381287) ≠ 0 := by decide
theorem hpExp381287 : ¬ 381287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381289 : Nat.Prime 381289 := by norm_num
theorem hc1381289 : (K28Cubic.c1 : ZMod 381289) ≠ 0 := by decide
theorem hpExp381289 : ¬ 381289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381301 : Nat.Prime 381301 := by norm_num
theorem hc1381301 : (K28Cubic.c1 : ZMod 381301) ≠ 0 := by decide
theorem hpExp381301 : ¬ 381301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381319 : Nat.Prime 381319 := by norm_num
theorem hc1381319 : (K28Cubic.c1 : ZMod 381319) ≠ 0 := by decide
theorem hpExp381319 : ¬ 381319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381343 : Nat.Prime 381343 := by norm_num
theorem hc1381343 : (K28Cubic.c1 : ZMod 381343) ≠ 0 := by decide
theorem hpExp381343 : ¬ 381343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381373 : Nat.Prime 381373 := by norm_num
theorem hc1381373 : (K28Cubic.c1 : ZMod 381373) ≠ 0 := by decide
theorem hpExp381373 : ¬ 381373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381377 : Nat.Prime 381377 := by norm_num
theorem hc1381377 : (K28Cubic.c1 : ZMod 381377) ≠ 0 := by decide
theorem hpExp381377 : ¬ 381377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381389 : Nat.Prime 381389 := by norm_num
theorem hc1381389 : (K28Cubic.c1 : ZMod 381389) ≠ 0 := by decide
theorem hpExp381389 : ¬ 381389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381439 : Nat.Prime 381439 := by norm_num
theorem hc1381439 : (K28Cubic.c1 : ZMod 381439) ≠ 0 := by decide
theorem hpExp381439 : ¬ 381439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381467 : Nat.Prime 381467 := by norm_num
theorem hc1381467 : (K28Cubic.c1 : ZMod 381467) ≠ 0 := by decide
theorem hpExp381467 : ¬ 381467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381481 : Nat.Prime 381481 := by norm_num
theorem hc1381481 : (K28Cubic.c1 : ZMod 381481) ≠ 0 := by decide
theorem hpExp381481 : ¬ 381481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381487 : Nat.Prime 381487 := by norm_num
theorem hc1381487 : (K28Cubic.c1 : ZMod 381487) ≠ 0 := by decide
theorem hpExp381487 : ¬ 381487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381509 : Nat.Prime 381509 := by norm_num
theorem hc1381509 : (K28Cubic.c1 : ZMod 381509) ≠ 0 := by decide
theorem hpExp381509 : ¬ 381509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381523 : Nat.Prime 381523 := by norm_num
theorem hc1381523 : (K28Cubic.c1 : ZMod 381523) ≠ 0 := by decide
theorem hpExp381523 : ¬ 381523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381527 : Nat.Prime 381527 := by norm_num
theorem hc1381527 : (K28Cubic.c1 : ZMod 381527) ≠ 0 := by decide
theorem hpExp381527 : ¬ 381527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381529 : Nat.Prime 381529 := by norm_num
theorem hc1381529 : (K28Cubic.c1 : ZMod 381529) ≠ 0 := by decide
theorem hpExp381529 : ¬ 381529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381533 : Nat.Prime 381533 := by norm_num
theorem hc1381533 : (K28Cubic.c1 : ZMod 381533) ≠ 0 := by decide
theorem hpExp381533 : ¬ 381533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381541 : Nat.Prime 381541 := by norm_num
theorem hc1381541 : (K28Cubic.c1 : ZMod 381541) ≠ 0 := by decide
theorem hpExp381541 : ¬ 381541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381569 : Nat.Prime 381569 := by norm_num
theorem hc1381569 : (K28Cubic.c1 : ZMod 381569) ≠ 0 := by decide
theorem hpExp381569 : ¬ 381569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381607 : Nat.Prime 381607 := by norm_num
theorem hc1381607 : (K28Cubic.c1 : ZMod 381607) ≠ 0 := by decide
theorem hpExp381607 : ¬ 381607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381629 : Nat.Prime 381629 := by norm_num
theorem hc1381629 : (K28Cubic.c1 : ZMod 381629) ≠ 0 := by decide
theorem hpExp381629 : ¬ 381629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381637 : Nat.Prime 381637 := by norm_num
theorem hc1381637 : (K28Cubic.c1 : ZMod 381637) ≠ 0 := by decide
theorem hpExp381637 : ¬ 381637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381659 : Nat.Prime 381659 := by norm_num
theorem hc1381659 : (K28Cubic.c1 : ZMod 381659) ≠ 0 := by decide
theorem hpExp381659 : ¬ 381659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381673 : Nat.Prime 381673 := by norm_num
theorem hc1381673 : (K28Cubic.c1 : ZMod 381673) ≠ 0 := by decide
theorem hpExp381673 : ¬ 381673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381697 : Nat.Prime 381697 := by norm_num
theorem hc1381697 : (K28Cubic.c1 : ZMod 381697) ≠ 0 := by decide
theorem hpExp381697 : ¬ 381697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381713 : Nat.Prime 381713 := by norm_num
theorem hc1381713 : (K28Cubic.c1 : ZMod 381713) ≠ 0 := by decide
theorem hpExp381713 : ¬ 381713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381737 : Nat.Prime 381737 := by norm_num
theorem hc1381737 : (K28Cubic.c1 : ZMod 381737) ≠ 0 := by decide
theorem hpExp381737 : ¬ 381737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381749 : Nat.Prime 381749 := by norm_num
theorem hc1381749 : (K28Cubic.c1 : ZMod 381749) ≠ 0 := by decide
theorem hpExp381749 : ¬ 381749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381757 : Nat.Prime 381757 := by norm_num
theorem hc1381757 : (K28Cubic.c1 : ZMod 381757) ≠ 0 := by decide
theorem hpExp381757 : ¬ 381757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381791 : Nat.Prime 381791 := by norm_num
theorem hc1381791 : (K28Cubic.c1 : ZMod 381791) ≠ 0 := by decide
theorem hpExp381791 : ¬ 381791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381793 : Nat.Prime 381793 := by norm_num
theorem hc1381793 : (K28Cubic.c1 : ZMod 381793) ≠ 0 := by decide
theorem hpExp381793 : ¬ 381793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381817 : Nat.Prime 381817 := by norm_num
theorem hc1381817 : (K28Cubic.c1 : ZMod 381817) ≠ 0 := by decide
theorem hpExp381817 : ¬ 381817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381841 : Nat.Prime 381841 := by norm_num
theorem hc1381841 : (K28Cubic.c1 : ZMod 381841) ≠ 0 := by decide
theorem hpExp381841 : ¬ 381841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381853 : Nat.Prime 381853 := by norm_num
theorem hc1381853 : (K28Cubic.c1 : ZMod 381853) ≠ 0 := by decide
theorem hpExp381853 : ¬ 381853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381859 : Nat.Prime 381859 := by norm_num
theorem hc1381859 : (K28Cubic.c1 : ZMod 381859) ≠ 0 := by decide
theorem hpExp381859 : ¬ 381859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381911 : Nat.Prime 381911 := by norm_num
theorem hc1381911 : (K28Cubic.c1 : ZMod 381911) ≠ 0 := by decide
theorem hpExp381911 : ¬ 381911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381937 : Nat.Prime 381937 := by norm_num
theorem hc1381937 : (K28Cubic.c1 : ZMod 381937) ≠ 0 := by decide
theorem hpExp381937 : ¬ 381937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381943 : Nat.Prime 381943 := by norm_num
theorem hc1381943 : (K28Cubic.c1 : ZMod 381943) ≠ 0 := by decide
theorem hpExp381943 : ¬ 381943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381949 : Nat.Prime 381949 := by norm_num
theorem hc1381949 : (K28Cubic.c1 : ZMod 381949) ≠ 0 := by decide
theorem hpExp381949 : ¬ 381949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381977 : Nat.Prime 381977 := by norm_num
theorem hc1381977 : (K28Cubic.c1 : ZMod 381977) ≠ 0 := by decide
theorem hpExp381977 : ¬ 381977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp381989 : Nat.Prime 381989 := by norm_num
theorem hc1381989 : (K28Cubic.c1 : ZMod 381989) ≠ 0 := by decide
theorem hpExp381989 : ¬ 381989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 381989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382001 : Nat.Prime 382001 := by norm_num
theorem hc1382001 : (K28Cubic.c1 : ZMod 382001) ≠ 0 := by decide
theorem hpExp382001 : ¬ 382001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382021 : Nat.Prime 382021 := by norm_num
theorem hc1382021 : (K28Cubic.c1 : ZMod 382021) ≠ 0 := by decide
theorem hpExp382021 : ¬ 382021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382037 : Nat.Prime 382037 := by norm_num
theorem hc1382037 : (K28Cubic.c1 : ZMod 382037) ≠ 0 := by decide
theorem hpExp382037 : ¬ 382037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382061 : Nat.Prime 382061 := by norm_num
theorem hc1382061 : (K28Cubic.c1 : ZMod 382061) ≠ 0 := by decide
theorem hpExp382061 : ¬ 382061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382069 : Nat.Prime 382069 := by norm_num
theorem hc1382069 : (K28Cubic.c1 : ZMod 382069) ≠ 0 := by decide
theorem hpExp382069 : ¬ 382069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382073 : Nat.Prime 382073 := by norm_num
theorem hc1382073 : (K28Cubic.c1 : ZMod 382073) ≠ 0 := by decide
theorem hpExp382073 : ¬ 382073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382087 : Nat.Prime 382087 := by norm_num
theorem hc1382087 : (K28Cubic.c1 : ZMod 382087) ≠ 0 := by decide
theorem hpExp382087 : ¬ 382087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382103 : Nat.Prime 382103 := by norm_num
theorem hc1382103 : (K28Cubic.c1 : ZMod 382103) ≠ 0 := by decide
theorem hpExp382103 : ¬ 382103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382163 : Nat.Prime 382163 := by norm_num
theorem hc1382163 : (K28Cubic.c1 : ZMod 382163) ≠ 0 := by decide
theorem hpExp382163 : ¬ 382163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382171 : Nat.Prime 382171 := by norm_num
theorem hc1382171 : (K28Cubic.c1 : ZMod 382171) ≠ 0 := by decide
theorem hpExp382171 : ¬ 382171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382229 : Nat.Prime 382229 := by norm_num
theorem hc1382229 : (K28Cubic.c1 : ZMod 382229) ≠ 0 := by decide
theorem hpExp382229 : ¬ 382229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382241 : Nat.Prime 382241 := by norm_num
theorem hc1382241 : (K28Cubic.c1 : ZMod 382241) ≠ 0 := by decide
theorem hpExp382241 : ¬ 382241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382253 : Nat.Prime 382253 := by norm_num
theorem hc1382253 : (K28Cubic.c1 : ZMod 382253) ≠ 0 := by decide
theorem hpExp382253 : ¬ 382253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382267 : Nat.Prime 382267 := by norm_num
theorem hc1382267 : (K28Cubic.c1 : ZMod 382267) ≠ 0 := by decide
theorem hpExp382267 : ¬ 382267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382271 : Nat.Prime 382271 := by norm_num
theorem hc1382271 : (K28Cubic.c1 : ZMod 382271) ≠ 0 := by decide
theorem hpExp382271 : ¬ 382271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382303 : Nat.Prime 382303 := by norm_num
theorem hc1382303 : (K28Cubic.c1 : ZMod 382303) ≠ 0 := by decide
theorem hpExp382303 : ¬ 382303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382331 : Nat.Prime 382331 := by norm_num
theorem hc1382331 : (K28Cubic.c1 : ZMod 382331) ≠ 0 := by decide
theorem hpExp382331 : ¬ 382331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382357 : Nat.Prime 382357 := by norm_num
theorem hc1382357 : (K28Cubic.c1 : ZMod 382357) ≠ 0 := by decide
theorem hpExp382357 : ¬ 382357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382363 : Nat.Prime 382363 := by norm_num
theorem hc1382363 : (K28Cubic.c1 : ZMod 382363) ≠ 0 := by decide
theorem hpExp382363 : ¬ 382363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382391 : Nat.Prime 382391 := by norm_num
theorem hc1382391 : (K28Cubic.c1 : ZMod 382391) ≠ 0 := by decide
theorem hpExp382391 : ¬ 382391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382427 : Nat.Prime 382427 := by norm_num
theorem hc1382427 : (K28Cubic.c1 : ZMod 382427) ≠ 0 := by decide
theorem hpExp382427 : ¬ 382427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382429 : Nat.Prime 382429 := by norm_num
theorem hc1382429 : (K28Cubic.c1 : ZMod 382429) ≠ 0 := by decide
theorem hpExp382429 : ¬ 382429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382457 : Nat.Prime 382457 := by norm_num
theorem hc1382457 : (K28Cubic.c1 : ZMod 382457) ≠ 0 := by decide
theorem hpExp382457 : ¬ 382457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382493 : Nat.Prime 382493 := by norm_num
theorem hc1382493 : (K28Cubic.c1 : ZMod 382493) ≠ 0 := by decide
theorem hpExp382493 : ¬ 382493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382507 : Nat.Prime 382507 := by norm_num
theorem hc1382507 : (K28Cubic.c1 : ZMod 382507) ≠ 0 := by decide
theorem hpExp382507 : ¬ 382507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382541 : Nat.Prime 382541 := by norm_num
theorem hc1382541 : (K28Cubic.c1 : ZMod 382541) ≠ 0 := by decide
theorem hpExp382541 : ¬ 382541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382549 : Nat.Prime 382549 := by norm_num
theorem hc1382549 : (K28Cubic.c1 : ZMod 382549) ≠ 0 := by decide
theorem hpExp382549 : ¬ 382549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382567 : Nat.Prime 382567 := by norm_num
theorem hc1382567 : (K28Cubic.c1 : ZMod 382567) ≠ 0 := by decide
theorem hpExp382567 : ¬ 382567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382579 : Nat.Prime 382579 := by norm_num
theorem hc1382579 : (K28Cubic.c1 : ZMod 382579) ≠ 0 := by decide
theorem hpExp382579 : ¬ 382579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382583 : Nat.Prime 382583 := by norm_num
theorem hc1382583 : (K28Cubic.c1 : ZMod 382583) ≠ 0 := by decide
theorem hpExp382583 : ¬ 382583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382601 : Nat.Prime 382601 := by norm_num
theorem hc1382601 : (K28Cubic.c1 : ZMod 382601) ≠ 0 := by decide
theorem hpExp382601 : ¬ 382601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382621 : Nat.Prime 382621 := by norm_num
theorem hc1382621 : (K28Cubic.c1 : ZMod 382621) ≠ 0 := by decide
theorem hpExp382621 : ¬ 382621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382631 : Nat.Prime 382631 := by norm_num
theorem hc1382631 : (K28Cubic.c1 : ZMod 382631) ≠ 0 := by decide
theorem hpExp382631 : ¬ 382631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382643 : Nat.Prime 382643 := by norm_num
theorem hc1382643 : (K28Cubic.c1 : ZMod 382643) ≠ 0 := by decide
theorem hpExp382643 : ¬ 382643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382661 : Nat.Prime 382661 := by norm_num
theorem hc1382661 : (K28Cubic.c1 : ZMod 382661) ≠ 0 := by decide
theorem hpExp382661 : ¬ 382661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382663 : Nat.Prime 382663 := by norm_num
theorem hc1382663 : (K28Cubic.c1 : ZMod 382663) ≠ 0 := by decide
theorem hpExp382663 : ¬ 382663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382703 : Nat.Prime 382703 := by norm_num
theorem hc1382703 : (K28Cubic.c1 : ZMod 382703) ≠ 0 := by decide
theorem hpExp382703 : ¬ 382703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382729 : Nat.Prime 382729 := by norm_num
theorem hc1382729 : (K28Cubic.c1 : ZMod 382729) ≠ 0 := by decide
theorem hpExp382729 : ¬ 382729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382747 : Nat.Prime 382747 := by norm_num
theorem hc1382747 : (K28Cubic.c1 : ZMod 382747) ≠ 0 := by decide
theorem hpExp382747 : ¬ 382747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382751 : Nat.Prime 382751 := by norm_num
theorem hc1382751 : (K28Cubic.c1 : ZMod 382751) ≠ 0 := by decide
theorem hpExp382751 : ¬ 382751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382763 : Nat.Prime 382763 := by norm_num
theorem hc1382763 : (K28Cubic.c1 : ZMod 382763) ≠ 0 := by decide
theorem hpExp382763 : ¬ 382763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382777 : Nat.Prime 382777 := by norm_num
theorem hc1382777 : (K28Cubic.c1 : ZMod 382777) ≠ 0 := by decide
theorem hpExp382777 : ¬ 382777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382801 : Nat.Prime 382801 := by norm_num
theorem hc1382801 : (K28Cubic.c1 : ZMod 382801) ≠ 0 := by decide
theorem hpExp382801 : ¬ 382801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382843 : Nat.Prime 382843 := by norm_num
theorem hc1382843 : (K28Cubic.c1 : ZMod 382843) ≠ 0 := by decide
theorem hpExp382843 : ¬ 382843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382847 : Nat.Prime 382847 := by norm_num
theorem hc1382847 : (K28Cubic.c1 : ZMod 382847) ≠ 0 := by decide
theorem hpExp382847 : ¬ 382847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382861 : Nat.Prime 382861 := by norm_num
theorem hc1382861 : (K28Cubic.c1 : ZMod 382861) ≠ 0 := by decide
theorem hpExp382861 : ¬ 382861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382871 : Nat.Prime 382871 := by norm_num
theorem hc1382871 : (K28Cubic.c1 : ZMod 382871) ≠ 0 := by decide
theorem hpExp382871 : ¬ 382871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382873 : Nat.Prime 382873 := by norm_num
theorem hc1382873 : (K28Cubic.c1 : ZMod 382873) ≠ 0 := by decide
theorem hpExp382873 : ¬ 382873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382919 : Nat.Prime 382919 := by norm_num
theorem hc1382919 : (K28Cubic.c1 : ZMod 382919) ≠ 0 := by decide
theorem hpExp382919 : ¬ 382919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382933 : Nat.Prime 382933 := by norm_num
theorem hc1382933 : (K28Cubic.c1 : ZMod 382933) ≠ 0 := by decide
theorem hpExp382933 : ¬ 382933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382961 : Nat.Prime 382961 := by norm_num
theorem hc1382961 : (K28Cubic.c1 : ZMod 382961) ≠ 0 := by decide
theorem hpExp382961 : ¬ 382961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp382979 : Nat.Prime 382979 := by norm_num
theorem hc1382979 : (K28Cubic.c1 : ZMod 382979) ≠ 0 := by decide
theorem hpExp382979 : ¬ 382979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 382979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383023 : Nat.Prime 383023 := by norm_num
theorem hc1383023 : (K28Cubic.c1 : ZMod 383023) ≠ 0 := by decide
theorem hpExp383023 : ¬ 383023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383069 : Nat.Prime 383069 := by norm_num
theorem hc1383069 : (K28Cubic.c1 : ZMod 383069) ≠ 0 := by decide
theorem hpExp383069 : ¬ 383069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383077 : Nat.Prime 383077 := by norm_num
theorem hc1383077 : (K28Cubic.c1 : ZMod 383077) ≠ 0 := by decide
theorem hpExp383077 : ¬ 383077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383081 : Nat.Prime 383081 := by norm_num
theorem hc1383081 : (K28Cubic.c1 : ZMod 383081) ≠ 0 := by decide
theorem hpExp383081 : ¬ 383081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383083 : Nat.Prime 383083 := by norm_num
theorem hc1383083 : (K28Cubic.c1 : ZMod 383083) ≠ 0 := by decide
theorem hpExp383083 : ¬ 383083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383099 : Nat.Prime 383099 := by norm_num
theorem hc1383099 : (K28Cubic.c1 : ZMod 383099) ≠ 0 := by decide
theorem hpExp383099 : ¬ 383099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383113 : Nat.Prime 383113 := by norm_num
theorem hc1383113 : (K28Cubic.c1 : ZMod 383113) ≠ 0 := by decide
theorem hpExp383113 : ¬ 383113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383153 : Nat.Prime 383153 := by norm_num
theorem hc1383153 : (K28Cubic.c1 : ZMod 383153) ≠ 0 := by decide
theorem hpExp383153 : ¬ 383153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383179 : Nat.Prime 383179 := by norm_num
theorem hc1383179 : (K28Cubic.c1 : ZMod 383179) ≠ 0 := by decide
theorem hpExp383179 : ¬ 383179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383261 : Nat.Prime 383261 := by norm_num
theorem hc1383261 : (K28Cubic.c1 : ZMod 383261) ≠ 0 := by decide
theorem hpExp383261 : ¬ 383261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383267 : Nat.Prime 383267 := by norm_num
theorem hc1383267 : (K28Cubic.c1 : ZMod 383267) ≠ 0 := by decide
theorem hpExp383267 : ¬ 383267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383281 : Nat.Prime 383281 := by norm_num
theorem hc1383281 : (K28Cubic.c1 : ZMod 383281) ≠ 0 := by decide
theorem hpExp383281 : ¬ 383281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383291 : Nat.Prime 383291 := by norm_num
theorem hc1383291 : (K28Cubic.c1 : ZMod 383291) ≠ 0 := by decide
theorem hpExp383291 : ¬ 383291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383303 : Nat.Prime 383303 := by norm_num
theorem hc1383303 : (K28Cubic.c1 : ZMod 383303) ≠ 0 := by decide
theorem hpExp383303 : ¬ 383303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383347 : Nat.Prime 383347 := by norm_num
theorem hc1383347 : (K28Cubic.c1 : ZMod 383347) ≠ 0 := by decide
theorem hpExp383347 : ¬ 383347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383371 : Nat.Prime 383371 := by norm_num
theorem hc1383371 : (K28Cubic.c1 : ZMod 383371) ≠ 0 := by decide
theorem hpExp383371 : ¬ 383371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383393 : Nat.Prime 383393 := by norm_num
theorem hc1383393 : (K28Cubic.c1 : ZMod 383393) ≠ 0 := by decide
theorem hpExp383393 : ¬ 383393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383399 : Nat.Prime 383399 := by norm_num
theorem hc1383399 : (K28Cubic.c1 : ZMod 383399) ≠ 0 := by decide
theorem hpExp383399 : ¬ 383399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383419 : Nat.Prime 383419 := by norm_num
theorem hc1383419 : (K28Cubic.c1 : ZMod 383419) ≠ 0 := by decide
theorem hpExp383419 : ¬ 383419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383429 : Nat.Prime 383429 := by norm_num
theorem hc1383429 : (K28Cubic.c1 : ZMod 383429) ≠ 0 := by decide
theorem hpExp383429 : ¬ 383429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383483 : Nat.Prime 383483 := by norm_num
theorem hc1383483 : (K28Cubic.c1 : ZMod 383483) ≠ 0 := by decide
theorem hpExp383483 : ¬ 383483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383489 : Nat.Prime 383489 := by norm_num
theorem hc1383489 : (K28Cubic.c1 : ZMod 383489) ≠ 0 := by decide
theorem hpExp383489 : ¬ 383489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383521 : Nat.Prime 383521 := by norm_num
theorem hc1383521 : (K28Cubic.c1 : ZMod 383521) ≠ 0 := by decide
theorem hpExp383521 : ¬ 383521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383527 : Nat.Prime 383527 := by norm_num
theorem hc1383527 : (K28Cubic.c1 : ZMod 383527) ≠ 0 := by decide
theorem hpExp383527 : ¬ 383527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383533 : Nat.Prime 383533 := by norm_num
theorem hc1383533 : (K28Cubic.c1 : ZMod 383533) ≠ 0 := by decide
theorem hpExp383533 : ¬ 383533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383573 : Nat.Prime 383573 := by norm_num
theorem hc1383573 : (K28Cubic.c1 : ZMod 383573) ≠ 0 := by decide
theorem hpExp383573 : ¬ 383573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383611 : Nat.Prime 383611 := by norm_num
theorem hc1383611 : (K28Cubic.c1 : ZMod 383611) ≠ 0 := by decide
theorem hpExp383611 : ¬ 383611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383623 : Nat.Prime 383623 := by norm_num
theorem hc1383623 : (K28Cubic.c1 : ZMod 383623) ≠ 0 := by decide
theorem hpExp383623 : ¬ 383623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383627 : Nat.Prime 383627 := by norm_num
theorem hc1383627 : (K28Cubic.c1 : ZMod 383627) ≠ 0 := by decide
theorem hpExp383627 : ¬ 383627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383633 : Nat.Prime 383633 := by norm_num
theorem hc1383633 : (K28Cubic.c1 : ZMod 383633) ≠ 0 := by decide
theorem hpExp383633 : ¬ 383633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383657 : Nat.Prime 383657 := by norm_num
theorem hc1383657 : (K28Cubic.c1 : ZMod 383657) ≠ 0 := by decide
theorem hpExp383657 : ¬ 383657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383659 : Nat.Prime 383659 := by norm_num
theorem hc1383659 : (K28Cubic.c1 : ZMod 383659) ≠ 0 := by decide
theorem hpExp383659 : ¬ 383659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383693 : Nat.Prime 383693 := by norm_num
theorem hc1383693 : (K28Cubic.c1 : ZMod 383693) ≠ 0 := by decide
theorem hpExp383693 : ¬ 383693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383729 : Nat.Prime 383729 := by norm_num
theorem hc1383729 : (K28Cubic.c1 : ZMod 383729) ≠ 0 := by decide
theorem hpExp383729 : ¬ 383729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383777 : Nat.Prime 383777 := by norm_num
theorem hc1383777 : (K28Cubic.c1 : ZMod 383777) ≠ 0 := by decide
theorem hpExp383777 : ¬ 383777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383791 : Nat.Prime 383791 := by norm_num
theorem hc1383791 : (K28Cubic.c1 : ZMod 383791) ≠ 0 := by decide
theorem hpExp383791 : ¬ 383791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383797 : Nat.Prime 383797 := by norm_num
theorem hc1383797 : (K28Cubic.c1 : ZMod 383797) ≠ 0 := by decide
theorem hpExp383797 : ¬ 383797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383807 : Nat.Prime 383807 := by norm_num
theorem hc1383807 : (K28Cubic.c1 : ZMod 383807) ≠ 0 := by decide
theorem hpExp383807 : ¬ 383807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp383833 : Nat.Prime 383833 := by norm_num
theorem hc1383833 : (K28Cubic.c1 : ZMod 383833) ≠ 0 := by decide
theorem hpExp383833 : ¬ 383833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block32256

/-- Raw-root certificates 32256 through 32511; original columns are stored explicitly. -/
def cert32256 : Fin 256 → RootCert := ![
  { original := ⟨32273, by norm_num⟩, p := 380447, hp := Block32256.hp380447, r := 256745, t := 232440, hrt := by decide, hc1 := Block32256.hc1380447, hpExp := Block32256.hpExp380447, ht := by decide },
  { original := ⟨32274, by norm_num⟩, p := 380453, hp := Block32256.hp380453, r := 224734, t := 268545, hrt := by decide, hc1 := Block32256.hc1380453, hpExp := Block32256.hpExp380453, ht := by decide },
  { original := ⟨32275, by norm_num⟩, p := 380483, hp := Block32256.hp380483, r := 200378, t := 241847, hrt := by decide, hc1 := Block32256.hc1380483, hpExp := Block32256.hpExp380483, ht := by decide },
  { original := ⟨32276, by norm_num⟩, p := 380503, hp := Block32256.hp380503, r := 955, t := 177087, hrt := by decide, hc1 := Block32256.hc1380503, hpExp := Block32256.hpExp380503, ht := by decide },
  { original := ⟨32277, by norm_num⟩, p := 380503, hp := Block32256.hp380503, r := 42303, t := 23056, hrt := by decide, hc1 := Block32256.hc1380503, hpExp := Block32256.hpExp380503, ht := by decide },
  { original := ⟨32278, by norm_num⟩, p := 380503, hp := Block32256.hp380503, r := 226939, t := 180360, hrt := by decide, hc1 := Block32256.hc1380503, hpExp := Block32256.hpExp380503, ht := by decide },
  { original := ⟨32279, by norm_num⟩, p := 380533, hp := Block32256.hp380533, r := 92069, t := 339309, hrt := by decide, hc1 := Block32256.hc1380533, hpExp := Block32256.hpExp380533, ht := by decide },
  { original := ⟨32280, by norm_num⟩, p := 380591, hp := Block32256.hp380591, r := 163421, t := 299030, hrt := by decide, hc1 := Block32256.hc1380591, hpExp := Block32256.hpExp380591, ht := by decide },
  { original := ⟨32281, by norm_num⟩, p := 380621, hp := Block32256.hp380621, r := 51537, t := 244390, hrt := by decide, hc1 := Block32256.hc1380621, hpExp := Block32256.hpExp380621, ht := by decide },
  { original := ⟨32282, by norm_num⟩, p := 380621, hp := Block32256.hp380621, r := 213459, t := 249046, hrt := by decide, hc1 := Block32256.hc1380621, hpExp := Block32256.hpExp380621, ht := by decide },
  { original := ⟨32283, by norm_num⟩, p := 380621, hp := Block32256.hp380621, r := 304755, t := 267806, hrt := by decide, hc1 := Block32256.hc1380621, hpExp := Block32256.hpExp380621, ht := by decide },
  { original := ⟨32284, by norm_num⟩, p := 380623, hp := Block32256.hp380623, r := 39714, t := 42822, hrt := by decide, hc1 := Block32256.hc1380623, hpExp := Block32256.hpExp380623, ht := by decide },
  { original := ⟨32285, by norm_num⟩, p := 380629, hp := Block32256.hp380629, r := 63633, t := 202586, hrt := by decide, hc1 := Block32256.hc1380629, hpExp := Block32256.hpExp380629, ht := by decide },
  { original := ⟨32286, by norm_num⟩, p := 380641, hp := Block32256.hp380641, r := 318086, t := 195648, hrt := by decide, hc1 := Block32256.hc1380641, hpExp := Block32256.hpExp380641, ht := by decide },
  { original := ⟨32287, by norm_num⟩, p := 380651, hp := Block32256.hp380651, r := 52944, t := 256255, hrt := by decide, hc1 := Block32256.hc1380651, hpExp := Block32256.hpExp380651, ht := by decide },
  { original := ⟨32288, by norm_num⟩, p := 380651, hp := Block32256.hp380651, r := 76316, t := 235762, hrt := by decide, hc1 := Block32256.hc1380651, hpExp := Block32256.hpExp380651, ht := by decide },
  { original := ⟨32289, by norm_num⟩, p := 380651, hp := Block32256.hp380651, r := 370496, t := 269285, hrt := by decide, hc1 := Block32256.hc1380651, hpExp := Block32256.hpExp380651, ht := by decide },
  { original := ⟨32290, by norm_num⟩, p := 380657, hp := Block32256.hp380657, r := 287000, t := 348459, hrt := by decide, hc1 := Block32256.hc1380657, hpExp := Block32256.hpExp380657, ht := by decide },
  { original := ⟨32291, by norm_num⟩, p := 380713, hp := Block32256.hp380713, r := 53967, t := 203489, hrt := by decide, hc1 := Block32256.hc1380713, hpExp := Block32256.hpExp380713, ht := by decide },
  { original := ⟨32292, by norm_num⟩, p := 380729, hp := Block32256.hp380729, r := 47749, t := 224144, hrt := by decide, hc1 := Block32256.hc1380729, hpExp := Block32256.hpExp380729, ht := by decide },
  { original := ⟨32293, by norm_num⟩, p := 380729, hp := Block32256.hp380729, r := 94831, t := 186994, hrt := by decide, hc1 := Block32256.hc1380729, hpExp := Block32256.hpExp380729, ht := by decide },
  { original := ⟨32294, by norm_num⟩, p := 380729, hp := Block32256.hp380729, r := 239443, t := 350320, hrt := by decide, hc1 := Block32256.hc1380729, hpExp := Block32256.hpExp380729, ht := by decide },
  { original := ⟨32295, by norm_num⟩, p := 380777, hp := Block32256.hp380777, r := 91515, t := 138236, hrt := by decide, hc1 := Block32256.hc1380777, hpExp := Block32256.hpExp380777, ht := by decide },
  { original := ⟨32296, by norm_num⟩, p := 380797, hp := Block32256.hp380797, r := 30398, t := 13433, hrt := by decide, hc1 := Block32256.hc1380797, hpExp := Block32256.hpExp380797, ht := by decide },
  { original := ⟨32297, by norm_num⟩, p := 380797, hp := Block32256.hp380797, r := 152961, t := 182486, hrt := by decide, hc1 := Block32256.hc1380797, hpExp := Block32256.hpExp380797, ht := by decide },
  { original := ⟨32298, by norm_num⟩, p := 380797, hp := Block32256.hp380797, r := 330566, t := 184878, hrt := by decide, hc1 := Block32256.hc1380797, hpExp := Block32256.hpExp380797, ht := by decide },
  { original := ⟨32299, by norm_num⟩, p := 380819, hp := Block32256.hp380819, r := 54074, t := 244782, hrt := by decide, hc1 := Block32256.hc1380819, hpExp := Block32256.hpExp380819, ht := by decide },
  { original := ⟨32300, by norm_num⟩, p := 380837, hp := Block32256.hp380837, r := 127887, t := 253650, hrt := by decide, hc1 := Block32256.hc1380837, hpExp := Block32256.hpExp380837, ht := by decide },
  { original := ⟨32301, by norm_num⟩, p := 380839, hp := Block32256.hp380839, r := 36459, t := 321583, hrt := by decide, hc1 := Block32256.hc1380839, hpExp := Block32256.hpExp380839, ht := by decide },
  { original := ⟨32302, by norm_num⟩, p := 380839, hp := Block32256.hp380839, r := 257909, t := 306078, hrt := by decide, hc1 := Block32256.hc1380839, hpExp := Block32256.hpExp380839, ht := by decide },
  { original := ⟨32303, by norm_num⟩, p := 380839, hp := Block32256.hp380839, r := 326927, t := 134017, hrt := by decide, hc1 := Block32256.hc1380839, hpExp := Block32256.hpExp380839, ht := by decide },
  { original := ⟨32304, by norm_num⟩, p := 380843, hp := Block32256.hp380843, r := 85771, t := 342986, hrt := by decide, hc1 := Block32256.hc1380843, hpExp := Block32256.hpExp380843, ht := by decide },
  { original := ⟨32305, by norm_num⟩, p := 380867, hp := Block32256.hp380867, r := 65, t := 166913, hrt := by decide, hc1 := Block32256.hc1380867, hpExp := Block32256.hpExp380867, ht := by decide },
  { original := ⟨32306, by norm_num⟩, p := 380867, hp := Block32256.hp380867, r := 181767, t := 341737, hrt := by decide, hc1 := Block32256.hc1380867, hpExp := Block32256.hpExp380867, ht := by decide },
  { original := ⟨32307, by norm_num⟩, p := 380867, hp := Block32256.hp380867, r := 377516, t := 253084, hrt := by decide, hc1 := Block32256.hc1380867, hpExp := Block32256.hpExp380867, ht := by decide },
  { original := ⟨32308, by norm_num⟩, p := 380879, hp := Block32256.hp380879, r := 364643, t := 212132, hrt := by decide, hc1 := Block32256.hc1380879, hpExp := Block32256.hpExp380879, ht := by decide },
  { original := ⟨32309, by norm_num⟩, p := 380881, hp := Block32256.hp380881, r := 341843, t := 222, hrt := by decide, hc1 := Block32256.hc1380881, hpExp := Block32256.hpExp380881, ht := by decide },
  { original := ⟨32310, by norm_num⟩, p := 380909, hp := Block32256.hp380909, r := 14565, t := 93229, hrt := by decide, hc1 := Block32256.hc1380909, hpExp := Block32256.hpExp380909, ht := by decide },
  { original := ⟨32311, by norm_num⟩, p := 380909, hp := Block32256.hp380909, r := 280690, t := 118606, hrt := by decide, hc1 := Block32256.hc1380909, hpExp := Block32256.hpExp380909, ht := by decide },
  { original := ⟨32312, by norm_num⟩, p := 380909, hp := Block32256.hp380909, r := 298925, t := 169074, hrt := by decide, hc1 := Block32256.hc1380909, hpExp := Block32256.hpExp380909, ht := by decide },
  { original := ⟨32313, by norm_num⟩, p := 380917, hp := Block32256.hp380917, r := 78560, t := 57213, hrt := by decide, hc1 := Block32256.hc1380917, hpExp := Block32256.hpExp380917, ht := by decide },
  { original := ⟨32314, by norm_num⟩, p := 380951, hp := Block32256.hp380951, r := 191302, t := 34631, hrt := by decide, hc1 := Block32256.hc1380951, hpExp := Block32256.hpExp380951, ht := by decide },
  { original := ⟨32315, by norm_num⟩, p := 380957, hp := Block32256.hp380957, r := 334436, t := 232513, hrt := by decide, hc1 := Block32256.hc1380957, hpExp := Block32256.hpExp380957, ht := by decide },
  { original := ⟨32316, by norm_num⟩, p := 380971, hp := Block32256.hp380971, r := 253768, t := 47212, hrt := by decide, hc1 := Block32256.hc1380971, hpExp := Block32256.hpExp380971, ht := by decide },
  { original := ⟨32317, by norm_num⟩, p := 380977, hp := Block32256.hp380977, r := 268516, t := 138253, hrt := by decide, hc1 := Block32256.hc1380977, hpExp := Block32256.hpExp380977, ht := by decide },
  { original := ⟨32318, by norm_num⟩, p := 380983, hp := Block32256.hp380983, r := 368464, t := 379833, hrt := by decide, hc1 := Block32256.hc1380983, hpExp := Block32256.hpExp380983, ht := by decide },
  { original := ⟨32319, by norm_num⟩, p := 381001, hp := Block32256.hp381001, r := 82674, t := 68266, hrt := by decide, hc1 := Block32256.hc1381001, hpExp := Block32256.hpExp381001, ht := by decide },
  { original := ⟨32320, by norm_num⟩, p := 381001, hp := Block32256.hp381001, r := 282141, t := 148208, hrt := by decide, hc1 := Block32256.hc1381001, hpExp := Block32256.hpExp381001, ht := by decide },
  { original := ⟨32321, by norm_num⟩, p := 381001, hp := Block32256.hp381001, r := 353290, t := 164527, hrt := by decide, hc1 := Block32256.hc1381001, hpExp := Block32256.hpExp381001, ht := by decide },
  { original := ⟨32322, by norm_num⟩, p := 381011, hp := Block32256.hp381011, r := 171625, t := 120639, hrt := by decide, hc1 := Block32256.hc1381011, hpExp := Block32256.hpExp381011, ht := by decide },
  { original := ⟨32323, by norm_num⟩, p := 381019, hp := Block32256.hp381019, r := 164440, t := 224910, hrt := by decide, hc1 := Block32256.hc1381019, hpExp := Block32256.hpExp381019, ht := by decide },
  { original := ⟨32324, by norm_num⟩, p := 381047, hp := Block32256.hp381047, r := 190114, t := 336311, hrt := by decide, hc1 := Block32256.hc1381047, hpExp := Block32256.hpExp381047, ht := by decide },
  { original := ⟨32325, by norm_num⟩, p := 381077, hp := Block32256.hp381077, r := 327621, t := 105847, hrt := by decide, hc1 := Block32256.hc1381077, hpExp := Block32256.hpExp381077, ht := by decide },
  { original := ⟨32326, by norm_num⟩, p := 381103, hp := Block32256.hp381103, r := 9190, t := 74831, hrt := by decide, hc1 := Block32256.hc1381103, hpExp := Block32256.hpExp381103, ht := by decide },
  { original := ⟨32327, by norm_num⟩, p := 381167, hp := Block32256.hp381167, r := 164095, t := 250681, hrt := by decide, hc1 := Block32256.hc1381167, hpExp := Block32256.hpExp381167, ht := by decide },
  { original := ⟨32328, by norm_num⟩, p := 381169, hp := Block32256.hp381169, r := 356848, t := 315740, hrt := by decide, hc1 := Block32256.hc1381169, hpExp := Block32256.hpExp381169, ht := by decide },
  { original := ⟨32329, by norm_num⟩, p := 381233, hp := Block32256.hp381233, r := 76144, t := 381027, hrt := by decide, hc1 := Block32256.hc1381233, hpExp := Block32256.hpExp381233, ht := by decide },
  { original := ⟨32330, by norm_num⟩, p := 381233, hp := Block32256.hp381233, r := 240477, t := 23259, hrt := by decide, hc1 := Block32256.hc1381233, hpExp := Block32256.hpExp381233, ht := by decide },
  { original := ⟨32331, by norm_num⟩, p := 381233, hp := Block32256.hp381233, r := 367916, t := 358180, hrt := by decide, hc1 := Block32256.hc1381233, hpExp := Block32256.hpExp381233, ht := by decide },
  { original := ⟨32332, by norm_num⟩, p := 381253, hp := Block32256.hp381253, r := 18386, t := 166480, hrt := by decide, hc1 := Block32256.hc1381253, hpExp := Block32256.hpExp381253, ht := by decide },
  { original := ⟨32333, by norm_num⟩, p := 381287, hp := Block32256.hp381287, r := 70611, t := 36849, hrt := by decide, hc1 := Block32256.hc1381287, hpExp := Block32256.hpExp381287, ht := by decide },
  { original := ⟨32334, by norm_num⟩, p := 381289, hp := Block32256.hp381289, r := 233426, t := 105508, hrt := by decide, hc1 := Block32256.hc1381289, hpExp := Block32256.hpExp381289, ht := by decide },
  { original := ⟨32335, by norm_num⟩, p := 381301, hp := Block32256.hp381301, r := 210141, t := 90053, hrt := by decide, hc1 := Block32256.hc1381301, hpExp := Block32256.hpExp381301, ht := by decide },
  { original := ⟨32336, by norm_num⟩, p := 381319, hp := Block32256.hp381319, r := 342006, t := 355616, hrt := by decide, hc1 := Block32256.hc1381319, hpExp := Block32256.hpExp381319, ht := by decide },
  { original := ⟨32337, by norm_num⟩, p := 381343, hp := Block32256.hp381343, r := 122460, t := 148942, hrt := by decide, hc1 := Block32256.hc1381343, hpExp := Block32256.hpExp381343, ht := by decide },
  { original := ⟨32338, by norm_num⟩, p := 381373, hp := Block32256.hp381373, r := 97179, t := 296130, hrt := by decide, hc1 := Block32256.hc1381373, hpExp := Block32256.hpExp381373, ht := by decide },
  { original := ⟨32339, by norm_num⟩, p := 381373, hp := Block32256.hp381373, r := 160614, t := 281772, hrt := by decide, hc1 := Block32256.hc1381373, hpExp := Block32256.hpExp381373, ht := by decide },
  { original := ⟨32340, by norm_num⟩, p := 381373, hp := Block32256.hp381373, r := 234571, t := 184844, hrt := by decide, hc1 := Block32256.hc1381373, hpExp := Block32256.hpExp381373, ht := by decide },
  { original := ⟨32341, by norm_num⟩, p := 381377, hp := Block32256.hp381377, r := 58838, t := 362580, hrt := by decide, hc1 := Block32256.hc1381377, hpExp := Block32256.hpExp381377, ht := by decide },
  { original := ⟨32342, by norm_num⟩, p := 381389, hp := Block32256.hp381389, r := 308015, t := 337920, hrt := by decide, hc1 := Block32256.hc1381389, hpExp := Block32256.hpExp381389, ht := by decide },
  { original := ⟨32343, by norm_num⟩, p := 381439, hp := Block32256.hp381439, r := 125092, t := 40200, hrt := by decide, hc1 := Block32256.hc1381439, hpExp := Block32256.hpExp381439, ht := by decide },
  { original := ⟨32344, by norm_num⟩, p := 381439, hp := Block32256.hp381439, r := 219394, t := 161720, hrt := by decide, hc1 := Block32256.hc1381439, hpExp := Block32256.hpExp381439, ht := by decide },
  { original := ⟨32345, by norm_num⟩, p := 381439, hp := Block32256.hp381439, r := 303072, t := 179519, hrt := by decide, hc1 := Block32256.hc1381439, hpExp := Block32256.hpExp381439, ht := by decide },
  { original := ⟨32346, by norm_num⟩, p := 381467, hp := Block32256.hp381467, r := 31076, t := 138760, hrt := by decide, hc1 := Block32256.hc1381467, hpExp := Block32256.hpExp381467, ht := by decide },
  { original := ⟨32347, by norm_num⟩, p := 381481, hp := Block32256.hp381481, r := 281153, t := 26248, hrt := by decide, hc1 := Block32256.hc1381481, hpExp := Block32256.hpExp381481, ht := by decide },
  { original := ⟨32348, by norm_num⟩, p := 381487, hp := Block32256.hp381487, r := 70162, t := 160644, hrt := by decide, hc1 := Block32256.hc1381487, hpExp := Block32256.hpExp381487, ht := by decide },
  { original := ⟨32349, by norm_num⟩, p := 381487, hp := Block32256.hp381487, r := 98753, t := 210402, hrt := by decide, hc1 := Block32256.hc1381487, hpExp := Block32256.hpExp381487, ht := by decide },
  { original := ⟨32350, by norm_num⟩, p := 381487, hp := Block32256.hp381487, r := 173372, t := 10441, hrt := by decide, hc1 := Block32256.hc1381487, hpExp := Block32256.hpExp381487, ht := by decide },
  { original := ⟨32351, by norm_num⟩, p := 381509, hp := Block32256.hp381509, r := 123614, t := 264730, hrt := by decide, hc1 := Block32256.hc1381509, hpExp := Block32256.hpExp381509, ht := by decide },
  { original := ⟨32352, by norm_num⟩, p := 381523, hp := Block32256.hp381523, r := 162656, t := 375668, hrt := by decide, hc1 := Block32256.hc1381523, hpExp := Block32256.hpExp381523, ht := by decide },
  { original := ⟨32353, by norm_num⟩, p := 381523, hp := Block32256.hp381523, r := 216640, t := 54014, hrt := by decide, hc1 := Block32256.hc1381523, hpExp := Block32256.hpExp381523, ht := by decide },
  { original := ⟨32354, by norm_num⟩, p := 381523, hp := Block32256.hp381523, r := 348776, t := 333364, hrt := by decide, hc1 := Block32256.hc1381523, hpExp := Block32256.hpExp381523, ht := by decide },
  { original := ⟨32355, by norm_num⟩, p := 381527, hp := Block32256.hp381527, r := 220772, t := 47261, hrt := by decide, hc1 := Block32256.hc1381527, hpExp := Block32256.hpExp381527, ht := by decide },
  { original := ⟨32356, by norm_num⟩, p := 381527, hp := Block32256.hp381527, r := 263288, t := 303203, hrt := by decide, hc1 := Block32256.hc1381527, hpExp := Block32256.hpExp381527, ht := by decide },
  { original := ⟨32357, by norm_num⟩, p := 381527, hp := Block32256.hp381527, r := 338209, t := 31063, hrt := by decide, hc1 := Block32256.hc1381527, hpExp := Block32256.hpExp381527, ht := by decide },
  { original := ⟨32358, by norm_num⟩, p := 381529, hp := Block32256.hp381529, r := 371450, t := 317435, hrt := by decide, hc1 := Block32256.hc1381529, hpExp := Block32256.hpExp381529, ht := by decide },
  { original := ⟨32359, by norm_num⟩, p := 381533, hp := Block32256.hp381533, r := 360183, t := 101080, hrt := by decide, hc1 := Block32256.hc1381533, hpExp := Block32256.hpExp381533, ht := by decide },
  { original := ⟨32360, by norm_num⟩, p := 381541, hp := Block32256.hp381541, r := 32745, t := 259799, hrt := by decide, hc1 := Block32256.hc1381541, hpExp := Block32256.hpExp381541, ht := by decide },
  { original := ⟨32361, by norm_num⟩, p := 381569, hp := Block32256.hp381569, r := 77082, t := 120682, hrt := by decide, hc1 := Block32256.hc1381569, hpExp := Block32256.hpExp381569, ht := by decide },
  { original := ⟨32362, by norm_num⟩, p := 381607, hp := Block32256.hp381607, r := 374055, t := 120899, hrt := by decide, hc1 := Block32256.hc1381607, hpExp := Block32256.hpExp381607, ht := by decide },
  { original := ⟨32363, by norm_num⟩, p := 381629, hp := Block32256.hp381629, r := 83557, t := 224296, hrt := by decide, hc1 := Block32256.hc1381629, hpExp := Block32256.hpExp381629, ht := by decide },
  { original := ⟨32364, by norm_num⟩, p := 381629, hp := Block32256.hp381629, r := 197828, t := 222969, hrt := by decide, hc1 := Block32256.hc1381629, hpExp := Block32256.hpExp381629, ht := by decide },
  { original := ⟨32365, by norm_num⟩, p := 381629, hp := Block32256.hp381629, r := 209868, t := 315993, hrt := by decide, hc1 := Block32256.hc1381629, hpExp := Block32256.hpExp381629, ht := by decide },
  { original := ⟨32366, by norm_num⟩, p := 381637, hp := Block32256.hp381637, r := 162694, t := 12243, hrt := by decide, hc1 := Block32256.hc1381637, hpExp := Block32256.hpExp381637, ht := by decide },
  { original := ⟨32367, by norm_num⟩, p := 381659, hp := Block32256.hp381659, r := 174155, t := 23301, hrt := by decide, hc1 := Block32256.hc1381659, hpExp := Block32256.hpExp381659, ht := by decide },
  { original := ⟨32368, by norm_num⟩, p := 381673, hp := Block32256.hp381673, r := 3508, t := 105077, hrt := by decide, hc1 := Block32256.hc1381673, hpExp := Block32256.hpExp381673, ht := by decide },
  { original := ⟨32369, by norm_num⟩, p := 381697, hp := Block32256.hp381697, r := 150592, t := 4147, hrt := by decide, hc1 := Block32256.hc1381697, hpExp := Block32256.hpExp381697, ht := by decide },
  { original := ⟨32370, by norm_num⟩, p := 381713, hp := Block32256.hp381713, r := 315655, t := 301088, hrt := by decide, hc1 := Block32256.hc1381713, hpExp := Block32256.hpExp381713, ht := by decide },
  { original := ⟨32371, by norm_num⟩, p := 381737, hp := Block32256.hp381737, r := 23952, t := 59786, hrt := by decide, hc1 := Block32256.hc1381737, hpExp := Block32256.hpExp381737, ht := by decide },
  { original := ⟨32372, by norm_num⟩, p := 381737, hp := Block32256.hp381737, r := 46448, t := 260449, hrt := by decide, hc1 := Block32256.hc1381737, hpExp := Block32256.hpExp381737, ht := by decide },
  { original := ⟨32373, by norm_num⟩, p := 381737, hp := Block32256.hp381737, r := 376307, t := 61502, hrt := by decide, hc1 := Block32256.hc1381737, hpExp := Block32256.hpExp381737, ht := by decide },
  { original := ⟨32374, by norm_num⟩, p := 381749, hp := Block32256.hp381749, r := 289160, t := 315493, hrt := by decide, hc1 := Block32256.hc1381749, hpExp := Block32256.hpExp381749, ht := by decide },
  { original := ⟨32375, by norm_num⟩, p := 381757, hp := Block32256.hp381757, r := 165196, t := 178924, hrt := by decide, hc1 := Block32256.hc1381757, hpExp := Block32256.hpExp381757, ht := by decide },
  { original := ⟨32376, by norm_num⟩, p := 381757, hp := Block32256.hp381757, r := 321329, t := 235642, hrt := by decide, hc1 := Block32256.hc1381757, hpExp := Block32256.hpExp381757, ht := by decide },
  { original := ⟨32377, by norm_num⟩, p := 381757, hp := Block32256.hp381757, r := 376094, t := 348948, hrt := by decide, hc1 := Block32256.hc1381757, hpExp := Block32256.hpExp381757, ht := by decide },
  { original := ⟨32378, by norm_num⟩, p := 381791, hp := Block32256.hp381791, r := 27750, t := 1195, hrt := by decide, hc1 := Block32256.hc1381791, hpExp := Block32256.hpExp381791, ht := by decide },
  { original := ⟨32379, by norm_num⟩, p := 381791, hp := Block32256.hp381791, r := 299725, t := 303667, hrt := by decide, hc1 := Block32256.hc1381791, hpExp := Block32256.hpExp381791, ht := by decide },
  { original := ⟨32380, by norm_num⟩, p := 381791, hp := Block32256.hp381791, r := 301696, t := 76929, hrt := by decide, hc1 := Block32256.hc1381791, hpExp := Block32256.hpExp381791, ht := by decide },
  { original := ⟨32381, by norm_num⟩, p := 381793, hp := Block32256.hp381793, r := 215276, t := 348960, hrt := by decide, hc1 := Block32256.hc1381793, hpExp := Block32256.hpExp381793, ht := by decide },
  { original := ⟨32382, by norm_num⟩, p := 381793, hp := Block32256.hp381793, r := 227187, t := 26674, hrt := by decide, hc1 := Block32256.hc1381793, hpExp := Block32256.hpExp381793, ht := by decide },
  { original := ⟨32383, by norm_num⟩, p := 381793, hp := Block32256.hp381793, r := 267819, t := 6159, hrt := by decide, hc1 := Block32256.hc1381793, hpExp := Block32256.hpExp381793, ht := by decide },
  { original := ⟨32384, by norm_num⟩, p := 381817, hp := Block32256.hp381817, r := 264080, t := 105275, hrt := by decide, hc1 := Block32256.hc1381817, hpExp := Block32256.hpExp381817, ht := by decide },
  { original := ⟨32385, by norm_num⟩, p := 381841, hp := Block32256.hp381841, r := 330440, t := 92232, hrt := by decide, hc1 := Block32256.hc1381841, hpExp := Block32256.hpExp381841, ht := by decide },
  { original := ⟨32386, by norm_num⟩, p := 381853, hp := Block32256.hp381853, r := 4118, t := 88213, hrt := by decide, hc1 := Block32256.hc1381853, hpExp := Block32256.hpExp381853, ht := by decide },
  { original := ⟨32387, by norm_num⟩, p := 381859, hp := Block32256.hp381859, r := 146562, t := 206521, hrt := by decide, hc1 := Block32256.hc1381859, hpExp := Block32256.hpExp381859, ht := by decide },
  { original := ⟨32388, by norm_num⟩, p := 381911, hp := Block32256.hp381911, r := 63822, t := 39933, hrt := by decide, hc1 := Block32256.hc1381911, hpExp := Block32256.hpExp381911, ht := by decide },
  { original := ⟨32389, by norm_num⟩, p := 381911, hp := Block32256.hp381911, r := 80395, t := 375805, hrt := by decide, hc1 := Block32256.hc1381911, hpExp := Block32256.hpExp381911, ht := by decide },
  { original := ⟨32390, by norm_num⟩, p := 381911, hp := Block32256.hp381911, r := 270168, t := 348084, hrt := by decide, hc1 := Block32256.hc1381911, hpExp := Block32256.hpExp381911, ht := by decide },
  { original := ⟨32391, by norm_num⟩, p := 381937, hp := Block32256.hp381937, r := 344429, t := 36713, hrt := by decide, hc1 := Block32256.hc1381937, hpExp := Block32256.hpExp381937, ht := by decide },
  { original := ⟨32392, by norm_num⟩, p := 381943, hp := Block32256.hp381943, r := 160345, t := 199864, hrt := by decide, hc1 := Block32256.hc1381943, hpExp := Block32256.hpExp381943, ht := by decide },
  { original := ⟨32393, by norm_num⟩, p := 381943, hp := Block32256.hp381943, r := 182898, t := 293908, hrt := by decide, hc1 := Block32256.hc1381943, hpExp := Block32256.hpExp381943, ht := by decide },
  { original := ⟨32394, by norm_num⟩, p := 381943, hp := Block32256.hp381943, r := 306545, t := 270114, hrt := by decide, hc1 := Block32256.hc1381943, hpExp := Block32256.hpExp381943, ht := by decide },
  { original := ⟨32395, by norm_num⟩, p := 381949, hp := Block32256.hp381949, r := 64201, t := 320821, hrt := by decide, hc1 := Block32256.hc1381949, hpExp := Block32256.hpExp381949, ht := by decide },
  { original := ⟨32396, by norm_num⟩, p := 381977, hp := Block32256.hp381977, r := 87220, t := 30511, hrt := by decide, hc1 := Block32256.hc1381977, hpExp := Block32256.hpExp381977, ht := by decide },
  { original := ⟨32397, by norm_num⟩, p := 381989, hp := Block32256.hp381989, r := 62258, t := 358338, hrt := by decide, hc1 := Block32256.hc1381989, hpExp := Block32256.hpExp381989, ht := by decide },
  { original := ⟨32398, by norm_num⟩, p := 382001, hp := Block32256.hp382001, r := 13396, t := 245922, hrt := by decide, hc1 := Block32256.hc1382001, hpExp := Block32256.hpExp382001, ht := by decide },
  { original := ⟨32399, by norm_num⟩, p := 382021, hp := Block32256.hp382021, r := 272889, t := 139812, hrt := by decide, hc1 := Block32256.hc1382021, hpExp := Block32256.hpExp382021, ht := by decide },
  { original := ⟨32400, by norm_num⟩, p := 382037, hp := Block32256.hp382037, r := 96761, t := 324389, hrt := by decide, hc1 := Block32256.hc1382037, hpExp := Block32256.hpExp382037, ht := by decide },
  { original := ⟨32401, by norm_num⟩, p := 382061, hp := Block32256.hp382061, r := 25724, t := 154228, hrt := by decide, hc1 := Block32256.hc1382061, hpExp := Block32256.hpExp382061, ht := by decide },
  { original := ⟨32402, by norm_num⟩, p := 382069, hp := Block32256.hp382069, r := 186703, t := 125846, hrt := by decide, hc1 := Block32256.hc1382069, hpExp := Block32256.hpExp382069, ht := by decide },
  { original := ⟨32403, by norm_num⟩, p := 382069, hp := Block32256.hp382069, r := 298527, t := 59831, hrt := by decide, hc1 := Block32256.hc1382069, hpExp := Block32256.hpExp382069, ht := by decide },
  { original := ⟨32404, by norm_num⟩, p := 382069, hp := Block32256.hp382069, r := 298714, t := 196392, hrt := by decide, hc1 := Block32256.hc1382069, hpExp := Block32256.hpExp382069, ht := by decide },
  { original := ⟨32405, by norm_num⟩, p := 382073, hp := Block32256.hp382073, r := 152030, t := 254482, hrt := by decide, hc1 := Block32256.hc1382073, hpExp := Block32256.hpExp382073, ht := by decide },
  { original := ⟨32406, by norm_num⟩, p := 382073, hp := Block32256.hp382073, r := 289162, t := 300479, hrt := by decide, hc1 := Block32256.hc1382073, hpExp := Block32256.hpExp382073, ht := by decide },
  { original := ⟨32407, by norm_num⟩, p := 382073, hp := Block32256.hp382073, r := 310270, t := 209185, hrt := by decide, hc1 := Block32256.hc1382073, hpExp := Block32256.hpExp382073, ht := by decide },
  { original := ⟨32408, by norm_num⟩, p := 382087, hp := Block32256.hp382087, r := 154634, t := 248949, hrt := by decide, hc1 := Block32256.hc1382087, hpExp := Block32256.hpExp382087, ht := by decide },
  { original := ⟨32409, by norm_num⟩, p := 382103, hp := Block32256.hp382103, r := 12350, t := 143809, hrt := by decide, hc1 := Block32256.hc1382103, hpExp := Block32256.hpExp382103, ht := by decide },
  { original := ⟨32410, by norm_num⟩, p := 382163, hp := Block32256.hp382163, r := 242154, t := 75286, hrt := by decide, hc1 := Block32256.hc1382163, hpExp := Block32256.hpExp382163, ht := by decide },
  { original := ⟨32411, by norm_num⟩, p := 382171, hp := Block32256.hp382171, r := 137038, t := 297970, hrt := by decide, hc1 := Block32256.hc1382171, hpExp := Block32256.hpExp382171, ht := by decide },
  { original := ⟨32412, by norm_num⟩, p := 382171, hp := Block32256.hp382171, r := 220848, t := 233683, hrt := by decide, hc1 := Block32256.hc1382171, hpExp := Block32256.hpExp382171, ht := by decide },
  { original := ⟨32413, by norm_num⟩, p := 382171, hp := Block32256.hp382171, r := 381089, t := 232689, hrt := by decide, hc1 := Block32256.hc1382171, hpExp := Block32256.hpExp382171, ht := by decide },
  { original := ⟨32414, by norm_num⟩, p := 382229, hp := Block32256.hp382229, r := 187019, t := 76431, hrt := by decide, hc1 := Block32256.hc1382229, hpExp := Block32256.hpExp382229, ht := by decide },
  { original := ⟨32415, by norm_num⟩, p := 382241, hp := Block32256.hp382241, r := 188814, t := 239983, hrt := by decide, hc1 := Block32256.hc1382241, hpExp := Block32256.hpExp382241, ht := by decide },
  { original := ⟨32416, by norm_num⟩, p := 382253, hp := Block32256.hp382253, r := 114766, t := 256601, hrt := by decide, hc1 := Block32256.hc1382253, hpExp := Block32256.hpExp382253, ht := by decide },
  { original := ⟨32417, by norm_num⟩, p := 382253, hp := Block32256.hp382253, r := 215037, t := 331435, hrt := by decide, hc1 := Block32256.hc1382253, hpExp := Block32256.hpExp382253, ht := by decide },
  { original := ⟨32418, by norm_num⟩, p := 382253, hp := Block32256.hp382253, r := 343377, t := 176470, hrt := by decide, hc1 := Block32256.hc1382253, hpExp := Block32256.hpExp382253, ht := by decide },
  { original := ⟨32419, by norm_num⟩, p := 382267, hp := Block32256.hp382267, r := 372023, t := 253994, hrt := by decide, hc1 := Block32256.hc1382267, hpExp := Block32256.hpExp382267, ht := by decide },
  { original := ⟨32420, by norm_num⟩, p := 382271, hp := Block32256.hp382271, r := 96807, t := 253446, hrt := by decide, hc1 := Block32256.hc1382271, hpExp := Block32256.hpExp382271, ht := by decide },
  { original := ⟨32421, by norm_num⟩, p := 382271, hp := Block32256.hp382271, r := 210541, t := 1385, hrt := by decide, hc1 := Block32256.hc1382271, hpExp := Block32256.hpExp382271, ht := by decide },
  { original := ⟨32422, by norm_num⟩, p := 382271, hp := Block32256.hp382271, r := 242113, t := 127440, hrt := by decide, hc1 := Block32256.hc1382271, hpExp := Block32256.hpExp382271, ht := by decide },
  { original := ⟨32423, by norm_num⟩, p := 382303, hp := Block32256.hp382303, r := 108038, t := 274084, hrt := by decide, hc1 := Block32256.hc1382303, hpExp := Block32256.hpExp382303, ht := by decide },
  { original := ⟨32424, by norm_num⟩, p := 382331, hp := Block32256.hp382331, r := 308956, t := 207837, hrt := by decide, hc1 := Block32256.hc1382331, hpExp := Block32256.hpExp382331, ht := by decide },
  { original := ⟨32425, by norm_num⟩, p := 382357, hp := Block32256.hp382357, r := 176022, t := 347092, hrt := by decide, hc1 := Block32256.hc1382357, hpExp := Block32256.hpExp382357, ht := by decide },
  { original := ⟨32426, by norm_num⟩, p := 382363, hp := Block32256.hp382363, r := 48615, t := 258503, hrt := by decide, hc1 := Block32256.hc1382363, hpExp := Block32256.hpExp382363, ht := by decide },
  { original := ⟨32427, by norm_num⟩, p := 382391, hp := Block32256.hp382391, r := 251413, t := 45138, hrt := by decide, hc1 := Block32256.hc1382391, hpExp := Block32256.hpExp382391, ht := by decide },
  { original := ⟨32428, by norm_num⟩, p := 382427, hp := Block32256.hp382427, r := 70571, t := 265123, hrt := by decide, hc1 := Block32256.hc1382427, hpExp := Block32256.hpExp382427, ht := by decide },
  { original := ⟨32429, by norm_num⟩, p := 382427, hp := Block32256.hp382427, r := 97802, t := 346262, hrt := by decide, hc1 := Block32256.hc1382427, hpExp := Block32256.hpExp382427, ht := by decide },
  { original := ⟨32430, by norm_num⟩, p := 382427, hp := Block32256.hp382427, r := 247452, t := 153469, hrt := by decide, hc1 := Block32256.hc1382427, hpExp := Block32256.hpExp382427, ht := by decide },
  { original := ⟨32431, by norm_num⟩, p := 382429, hp := Block32256.hp382429, r := 180233, t := 285340, hrt := by decide, hc1 := Block32256.hc1382429, hpExp := Block32256.hpExp382429, ht := by decide },
  { original := ⟨32432, by norm_num⟩, p := 382457, hp := Block32256.hp382457, r := 66768, t := 224896, hrt := by decide, hc1 := Block32256.hc1382457, hpExp := Block32256.hpExp382457, ht := by decide },
  { original := ⟨32433, by norm_num⟩, p := 382457, hp := Block32256.hp382457, r := 278120, t := 367482, hrt := by decide, hc1 := Block32256.hc1382457, hpExp := Block32256.hpExp382457, ht := by decide },
  { original := ⟨32434, by norm_num⟩, p := 382457, hp := Block32256.hp382457, r := 336711, t := 172536, hrt := by decide, hc1 := Block32256.hc1382457, hpExp := Block32256.hpExp382457, ht := by decide },
  { original := ⟨32435, by norm_num⟩, p := 382493, hp := Block32256.hp382493, r := 236621, t := 69382, hrt := by decide, hc1 := Block32256.hc1382493, hpExp := Block32256.hpExp382493, ht := by decide },
  { original := ⟨32436, by norm_num⟩, p := 382507, hp := Block32256.hp382507, r := 367480, t := 207878, hrt := by decide, hc1 := Block32256.hc1382507, hpExp := Block32256.hpExp382507, ht := by decide },
  { original := ⟨32437, by norm_num⟩, p := 382541, hp := Block32256.hp382541, r := 249422, t := 73723, hrt := by decide, hc1 := Block32256.hc1382541, hpExp := Block32256.hpExp382541, ht := by decide },
  { original := ⟨32438, by norm_num⟩, p := 382549, hp := Block32256.hp382549, r := 6655, t := 172643, hrt := by decide, hc1 := Block32256.hc1382549, hpExp := Block32256.hpExp382549, ht := by decide },
  { original := ⟨32439, by norm_num⟩, p := 382567, hp := Block32256.hp382567, r := 357147, t := 308543, hrt := by decide, hc1 := Block32256.hc1382567, hpExp := Block32256.hpExp382567, ht := by decide },
  { original := ⟨32440, by norm_num⟩, p := 382579, hp := Block32256.hp382579, r := 51628, t := 99209, hrt := by decide, hc1 := Block32256.hc1382579, hpExp := Block32256.hpExp382579, ht := by decide },
  { original := ⟨32441, by norm_num⟩, p := 382579, hp := Block32256.hp382579, r := 64804, t := 250449, hrt := by decide, hc1 := Block32256.hc1382579, hpExp := Block32256.hpExp382579, ht := by decide },
  { original := ⟨32442, by norm_num⟩, p := 382579, hp := Block32256.hp382579, r := 186277, t := 32921, hrt := by decide, hc1 := Block32256.hc1382579, hpExp := Block32256.hpExp382579, ht := by decide },
  { original := ⟨32443, by norm_num⟩, p := 382583, hp := Block32256.hp382583, r := 371386, t := 91194, hrt := by decide, hc1 := Block32256.hc1382583, hpExp := Block32256.hpExp382583, ht := by decide },
  { original := ⟨32444, by norm_num⟩, p := 382601, hp := Block32256.hp382601, r := 150779, t := 343027, hrt := by decide, hc1 := Block32256.hc1382601, hpExp := Block32256.hpExp382601, ht := by decide },
  { original := ⟨32445, by norm_num⟩, p := 382621, hp := Block32256.hp382621, r := 228820, t := 37351, hrt := by decide, hc1 := Block32256.hc1382621, hpExp := Block32256.hpExp382621, ht := by decide },
  { original := ⟨32446, by norm_num⟩, p := 382631, hp := Block32256.hp382631, r := 344085, t := 66902, hrt := by decide, hc1 := Block32256.hc1382631, hpExp := Block32256.hpExp382631, ht := by decide },
  { original := ⟨32447, by norm_num⟩, p := 382643, hp := Block32256.hp382643, r := 157327, t := 201206, hrt := by decide, hc1 := Block32256.hc1382643, hpExp := Block32256.hpExp382643, ht := by decide },
  { original := ⟨32448, by norm_num⟩, p := 382661, hp := Block32256.hp382661, r := 248329, t := 154808, hrt := by decide, hc1 := Block32256.hc1382661, hpExp := Block32256.hpExp382661, ht := by decide },
  { original := ⟨32449, by norm_num⟩, p := 382663, hp := Block32256.hp382663, r := 78365, t := 19015, hrt := by decide, hc1 := Block32256.hc1382663, hpExp := Block32256.hpExp382663, ht := by decide },
  { original := ⟨32450, by norm_num⟩, p := 382663, hp := Block32256.hp382663, r := 285443, t := 32578, hrt := by decide, hc1 := Block32256.hc1382663, hpExp := Block32256.hpExp382663, ht := by decide },
  { original := ⟨32451, by norm_num⟩, p := 382663, hp := Block32256.hp382663, r := 364156, t := 331070, hrt := by decide, hc1 := Block32256.hc1382663, hpExp := Block32256.hpExp382663, ht := by decide },
  { original := ⟨32452, by norm_num⟩, p := 382703, hp := Block32256.hp382703, r := 235215, t := 98034, hrt := by decide, hc1 := Block32256.hc1382703, hpExp := Block32256.hpExp382703, ht := by decide },
  { original := ⟨32453, by norm_num⟩, p := 382703, hp := Block32256.hp382703, r := 371716, t := 290824, hrt := by decide, hc1 := Block32256.hc1382703, hpExp := Block32256.hpExp382703, ht := by decide },
  { original := ⟨32454, by norm_num⟩, p := 382703, hp := Block32256.hp382703, r := 372168, t := 376548, hrt := by decide, hc1 := Block32256.hc1382703, hpExp := Block32256.hpExp382703, ht := by decide },
  { original := ⟨32455, by norm_num⟩, p := 382729, hp := Block32256.hp382729, r := 160714, t := 208150, hrt := by decide, hc1 := Block32256.hc1382729, hpExp := Block32256.hpExp382729, ht := by decide },
  { original := ⟨32456, by norm_num⟩, p := 382747, hp := Block32256.hp382747, r := 276448, t := 207896, hrt := by decide, hc1 := Block32256.hc1382747, hpExp := Block32256.hpExp382747, ht := by decide },
  { original := ⟨32457, by norm_num⟩, p := 382751, hp := Block32256.hp382751, r := 101063, t := 200854, hrt := by decide, hc1 := Block32256.hc1382751, hpExp := Block32256.hpExp382751, ht := by decide },
  { original := ⟨32458, by norm_num⟩, p := 382763, hp := Block32256.hp382763, r := 63542, t := 284465, hrt := by decide, hc1 := Block32256.hc1382763, hpExp := Block32256.hpExp382763, ht := by decide },
  { original := ⟨32459, by norm_num⟩, p := 382777, hp := Block32256.hp382777, r := 79982, t := 199318, hrt := by decide, hc1 := Block32256.hc1382777, hpExp := Block32256.hpExp382777, ht := by decide },
  { original := ⟨32460, by norm_num⟩, p := 382801, hp := Block32256.hp382801, r := 246531, t := 31130, hrt := by decide, hc1 := Block32256.hc1382801, hpExp := Block32256.hpExp382801, ht := by decide },
  { original := ⟨32461, by norm_num⟩, p := 382843, hp := Block32256.hp382843, r := 224742, t := 134882, hrt := by decide, hc1 := Block32256.hc1382843, hpExp := Block32256.hpExp382843, ht := by decide },
  { original := ⟨32462, by norm_num⟩, p := 382847, hp := Block32256.hp382847, r := 131207, t := 201571, hrt := by decide, hc1 := Block32256.hc1382847, hpExp := Block32256.hpExp382847, ht := by decide },
  { original := ⟨32463, by norm_num⟩, p := 382861, hp := Block32256.hp382861, r := 11871, t := 5081, hrt := by decide, hc1 := Block32256.hc1382861, hpExp := Block32256.hpExp382861, ht := by decide },
  { original := ⟨32464, by norm_num⟩, p := 382871, hp := Block32256.hp382871, r := 341130, t := 269752, hrt := by decide, hc1 := Block32256.hc1382871, hpExp := Block32256.hpExp382871, ht := by decide },
  { original := ⟨32465, by norm_num⟩, p := 382873, hp := Block32256.hp382873, r := 251732, t := 176096, hrt := by decide, hc1 := Block32256.hc1382873, hpExp := Block32256.hpExp382873, ht := by decide },
  { original := ⟨32466, by norm_num⟩, p := 382919, hp := Block32256.hp382919, r := 4972, t := 345354, hrt := by decide, hc1 := Block32256.hc1382919, hpExp := Block32256.hpExp382919, ht := by decide },
  { original := ⟨32467, by norm_num⟩, p := 382933, hp := Block32256.hp382933, r := 281315, t := 358132, hrt := by decide, hc1 := Block32256.hc1382933, hpExp := Block32256.hpExp382933, ht := by decide },
  { original := ⟨32468, by norm_num⟩, p := 382961, hp := Block32256.hp382961, r := 274309, t := 310121, hrt := by decide, hc1 := Block32256.hc1382961, hpExp := Block32256.hpExp382961, ht := by decide },
  { original := ⟨32469, by norm_num⟩, p := 382979, hp := Block32256.hp382979, r := 165728, t := 7970, hrt := by decide, hc1 := Block32256.hc1382979, hpExp := Block32256.hpExp382979, ht := by decide },
  { original := ⟨32470, by norm_num⟩, p := 383023, hp := Block32256.hp383023, r := 168910, t := 159859, hrt := by decide, hc1 := Block32256.hc1383023, hpExp := Block32256.hpExp383023, ht := by decide },
  { original := ⟨32471, by norm_num⟩, p := 383069, hp := Block32256.hp383069, r := 310279, t := 40648, hrt := by decide, hc1 := Block32256.hc1383069, hpExp := Block32256.hpExp383069, ht := by decide },
  { original := ⟨32472, by norm_num⟩, p := 383077, hp := Block32256.hp383077, r := 306843, t := 228581, hrt := by decide, hc1 := Block32256.hc1383077, hpExp := Block32256.hpExp383077, ht := by decide },
  { original := ⟨32473, by norm_num⟩, p := 383081, hp := Block32256.hp383081, r := 130894, t := 312873, hrt := by decide, hc1 := Block32256.hc1383081, hpExp := Block32256.hpExp383081, ht := by decide },
  { original := ⟨32474, by norm_num⟩, p := 383081, hp := Block32256.hp383081, r := 202068, t := 42569, hrt := by decide, hc1 := Block32256.hc1383081, hpExp := Block32256.hpExp383081, ht := by decide },
  { original := ⟨32475, by norm_num⟩, p := 383081, hp := Block32256.hp383081, r := 291197, t := 27639, hrt := by decide, hc1 := Block32256.hc1383081, hpExp := Block32256.hpExp383081, ht := by decide },
  { original := ⟨32476, by norm_num⟩, p := 383083, hp := Block32256.hp383083, r := 200400, t := 251575, hrt := by decide, hc1 := Block32256.hc1383083, hpExp := Block32256.hpExp383083, ht := by decide },
  { original := ⟨32477, by norm_num⟩, p := 383099, hp := Block32256.hp383099, r := 191126, t := 225369, hrt := by decide, hc1 := Block32256.hc1383099, hpExp := Block32256.hpExp383099, ht := by decide },
  { original := ⟨32478, by norm_num⟩, p := 383113, hp := Block32256.hp383113, r := 264581, t := 134614, hrt := by decide, hc1 := Block32256.hc1383113, hpExp := Block32256.hpExp383113, ht := by decide },
  { original := ⟨32479, by norm_num⟩, p := 383153, hp := Block32256.hp383153, r := 53747, t := 196649, hrt := by decide, hc1 := Block32256.hc1383153, hpExp := Block32256.hpExp383153, ht := by decide },
  { original := ⟨32480, by norm_num⟩, p := 383153, hp := Block32256.hp383153, r := 275069, t := 150151, hrt := by decide, hc1 := Block32256.hc1383153, hpExp := Block32256.hpExp383153, ht := by decide },
  { original := ⟨32481, by norm_num⟩, p := 383153, hp := Block32256.hp383153, r := 339553, t := 36353, hrt := by decide, hc1 := Block32256.hc1383153, hpExp := Block32256.hpExp383153, ht := by decide },
  { original := ⟨32482, by norm_num⟩, p := 383179, hp := Block32256.hp383179, r := 143212, t := 185681, hrt := by decide, hc1 := Block32256.hc1383179, hpExp := Block32256.hpExp383179, ht := by decide },
  { original := ⟨32483, by norm_num⟩, p := 383179, hp := Block32256.hp383179, r := 353636, t := 255549, hrt := by decide, hc1 := Block32256.hc1383179, hpExp := Block32256.hpExp383179, ht := by decide },
  { original := ⟨32484, by norm_num⟩, p := 383179, hp := Block32256.hp383179, r := 366039, t := 325128, hrt := by decide, hc1 := Block32256.hc1383179, hpExp := Block32256.hpExp383179, ht := by decide },
  { original := ⟨32485, by norm_num⟩, p := 383261, hp := Block32256.hp383261, r := 70543, t := 118492, hrt := by decide, hc1 := Block32256.hc1383261, hpExp := Block32256.hpExp383261, ht := by decide },
  { original := ⟨32486, by norm_num⟩, p := 383267, hp := Block32256.hp383267, r := 99406, t := 75075, hrt := by decide, hc1 := Block32256.hc1383267, hpExp := Block32256.hpExp383267, ht := by decide },
  { original := ⟨32487, by norm_num⟩, p := 383267, hp := Block32256.hp383267, r := 202757, t := 60917, hrt := by decide, hc1 := Block32256.hc1383267, hpExp := Block32256.hpExp383267, ht := by decide },
  { original := ⟨32488, by norm_num⟩, p := 383267, hp := Block32256.hp383267, r := 313343, t := 247275, hrt := by decide, hc1 := Block32256.hc1383267, hpExp := Block32256.hpExp383267, ht := by decide },
  { original := ⟨32489, by norm_num⟩, p := 383281, hp := Block32256.hp383281, r := 31633, t := 41107, hrt := by decide, hc1 := Block32256.hc1383281, hpExp := Block32256.hpExp383281, ht := by decide },
  { original := ⟨32490, by norm_num⟩, p := 383291, hp := Block32256.hp383291, r := 382940, t := 268802, hrt := by decide, hc1 := Block32256.hc1383291, hpExp := Block32256.hpExp383291, ht := by decide },
  { original := ⟨32491, by norm_num⟩, p := 383303, hp := Block32256.hp383303, r := 62289, t := 267418, hrt := by decide, hc1 := Block32256.hc1383303, hpExp := Block32256.hpExp383303, ht := by decide },
  { original := ⟨32492, by norm_num⟩, p := 383303, hp := Block32256.hp383303, r := 300565, t := 179820, hrt := by decide, hc1 := Block32256.hc1383303, hpExp := Block32256.hpExp383303, ht := by decide },
  { original := ⟨32493, by norm_num⟩, p := 383303, hp := Block32256.hp383303, r := 325067, t := 319368, hrt := by decide, hc1 := Block32256.hc1383303, hpExp := Block32256.hpExp383303, ht := by decide },
  { original := ⟨32494, by norm_num⟩, p := 383347, hp := Block32256.hp383347, r := 54828, t := 226099, hrt := by decide, hc1 := Block32256.hc1383347, hpExp := Block32256.hpExp383347, ht := by decide },
  { original := ⟨32495, by norm_num⟩, p := 383347, hp := Block32256.hp383347, r := 114502, t := 128977, hrt := by decide, hc1 := Block32256.hc1383347, hpExp := Block32256.hpExp383347, ht := by decide },
  { original := ⟨32496, by norm_num⟩, p := 383347, hp := Block32256.hp383347, r := 309039, t := 28271, hrt := by decide, hc1 := Block32256.hc1383347, hpExp := Block32256.hpExp383347, ht := by decide },
  { original := ⟨32497, by norm_num⟩, p := 383371, hp := Block32256.hp383371, r := 113367, t := 28875, hrt := by decide, hc1 := Block32256.hc1383371, hpExp := Block32256.hpExp383371, ht := by decide },
  { original := ⟨32498, by norm_num⟩, p := 383371, hp := Block32256.hp383371, r := 214607, t := 11978, hrt := by decide, hc1 := Block32256.hc1383371, hpExp := Block32256.hpExp383371, ht := by decide },
  { original := ⟨32499, by norm_num⟩, p := 383371, hp := Block32256.hp383371, r := 263082, t := 342518, hrt := by decide, hc1 := Block32256.hc1383371, hpExp := Block32256.hpExp383371, ht := by decide },
  { original := ⟨32500, by norm_num⟩, p := 383393, hp := Block32256.hp383393, r := 207491, t := 117956, hrt := by decide, hc1 := Block32256.hc1383393, hpExp := Block32256.hpExp383393, ht := by decide },
  { original := ⟨32501, by norm_num⟩, p := 383399, hp := Block32256.hp383399, r := 174009, t := 264886, hrt := by decide, hc1 := Block32256.hc1383399, hpExp := Block32256.hpExp383399, ht := by decide },
  { original := ⟨32502, by norm_num⟩, p := 383419, hp := Block32256.hp383419, r := 219952, t := 31527, hrt := by decide, hc1 := Block32256.hc1383419, hpExp := Block32256.hpExp383419, ht := by decide },
  { original := ⟨32503, by norm_num⟩, p := 383429, hp := Block32256.hp383429, r := 298662, t := 274490, hrt := by decide, hc1 := Block32256.hc1383429, hpExp := Block32256.hpExp383429, ht := by decide },
  { original := ⟨32504, by norm_num⟩, p := 383483, hp := Block32256.hp383483, r := 283010, t := 161366, hrt := by decide, hc1 := Block32256.hc1383483, hpExp := Block32256.hpExp383483, ht := by decide },
  { original := ⟨32505, by norm_num⟩, p := 383489, hp := Block32256.hp383489, r := 149581, t := 117615, hrt := by decide, hc1 := Block32256.hc1383489, hpExp := Block32256.hpExp383489, ht := by decide },
  { original := ⟨32506, by norm_num⟩, p := 383521, hp := Block32256.hp383521, r := 64804, t := 62213, hrt := by decide, hc1 := Block32256.hc1383521, hpExp := Block32256.hpExp383521, ht := by decide },
  { original := ⟨32507, by norm_num⟩, p := 383527, hp := Block32256.hp383527, r := 139550, t := 82713, hrt := by decide, hc1 := Block32256.hc1383527, hpExp := Block32256.hpExp383527, ht := by decide },
  { original := ⟨32508, by norm_num⟩, p := 383527, hp := Block32256.hp383527, r := 276337, t := 304856, hrt := by decide, hc1 := Block32256.hc1383527, hpExp := Block32256.hpExp383527, ht := by decide },
  { original := ⟨32509, by norm_num⟩, p := 383527, hp := Block32256.hp383527, r := 330065, t := 379485, hrt := by decide, hc1 := Block32256.hc1383527, hpExp := Block32256.hpExp383527, ht := by decide },
  { original := ⟨32510, by norm_num⟩, p := 383533, hp := Block32256.hp383533, r := 134080, t := 239563, hrt := by decide, hc1 := Block32256.hc1383533, hpExp := Block32256.hpExp383533, ht := by decide },
  { original := ⟨32511, by norm_num⟩, p := 383573, hp := Block32256.hp383573, r := 142795, t := 9390, hrt := by decide, hc1 := Block32256.hc1383573, hpExp := Block32256.hpExp383573, ht := by decide },
  { original := ⟨32512, by norm_num⟩, p := 383573, hp := Block32256.hp383573, r := 366097, t := 269201, hrt := by decide, hc1 := Block32256.hc1383573, hpExp := Block32256.hpExp383573, ht := by decide },
  { original := ⟨32513, by norm_num⟩, p := 383573, hp := Block32256.hp383573, r := 377658, t := 104982, hrt := by decide, hc1 := Block32256.hc1383573, hpExp := Block32256.hpExp383573, ht := by decide },
  { original := ⟨32514, by norm_num⟩, p := 383611, hp := Block32256.hp383611, r := 67952, t := 104596, hrt := by decide, hc1 := Block32256.hc1383611, hpExp := Block32256.hpExp383611, ht := by decide },
  { original := ⟨32515, by norm_num⟩, p := 383623, hp := Block32256.hp383623, r := 174317, t := 16760, hrt := by decide, hc1 := Block32256.hc1383623, hpExp := Block32256.hpExp383623, ht := by decide },
  { original := ⟨32516, by norm_num⟩, p := 383627, hp := Block32256.hp383627, r := 161680, t := 375267, hrt := by decide, hc1 := Block32256.hc1383627, hpExp := Block32256.hpExp383627, ht := by decide },
  { original := ⟨32517, by norm_num⟩, p := 383633, hp := Block32256.hp383633, r := 32822, t := 222967, hrt := by decide, hc1 := Block32256.hc1383633, hpExp := Block32256.hpExp383633, ht := by decide },
  { original := ⟨32518, by norm_num⟩, p := 383657, hp := Block32256.hp383657, r := 80808, t := 206507, hrt := by decide, hc1 := Block32256.hc1383657, hpExp := Block32256.hpExp383657, ht := by decide },
  { original := ⟨32519, by norm_num⟩, p := 383659, hp := Block32256.hp383659, r := 340321, t := 217521, hrt := by decide, hc1 := Block32256.hc1383659, hpExp := Block32256.hpExp383659, ht := by decide },
  { original := ⟨32520, by norm_num⟩, p := 383693, hp := Block32256.hp383693, r := 181068, t := 88274, hrt := by decide, hc1 := Block32256.hc1383693, hpExp := Block32256.hpExp383693, ht := by decide },
  { original := ⟨32521, by norm_num⟩, p := 383729, hp := Block32256.hp383729, r := 123776, t := 92804, hrt := by decide, hc1 := Block32256.hc1383729, hpExp := Block32256.hpExp383729, ht := by decide },
  { original := ⟨32522, by norm_num⟩, p := 383777, hp := Block32256.hp383777, r := 246875, t := 146037, hrt := by decide, hc1 := Block32256.hc1383777, hpExp := Block32256.hpExp383777, ht := by decide },
  { original := ⟨32523, by norm_num⟩, p := 383791, hp := Block32256.hp383791, r := 56909, t := 85911, hrt := by decide, hc1 := Block32256.hc1383791, hpExp := Block32256.hpExp383791, ht := by decide },
  { original := ⟨32524, by norm_num⟩, p := 383791, hp := Block32256.hp383791, r := 210520, t := 299025, hrt := by decide, hc1 := Block32256.hc1383791, hpExp := Block32256.hpExp383791, ht := by decide },
  { original := ⟨32525, by norm_num⟩, p := 383791, hp := Block32256.hp383791, r := 254681, t := 382646, hrt := by decide, hc1 := Block32256.hc1383791, hpExp := Block32256.hpExp383791, ht := by decide },
  { original := ⟨32526, by norm_num⟩, p := 383797, hp := Block32256.hp383797, r := 264243, t := 318871, hrt := by decide, hc1 := Block32256.hc1383797, hpExp := Block32256.hpExp383797, ht := by decide },
  { original := ⟨32527, by norm_num⟩, p := 383807, hp := Block32256.hp383807, r := 197431, t := 168429, hrt := by decide, hc1 := Block32256.hc1383807, hpExp := Block32256.hpExp383807, ht := by decide },
  { original := ⟨32528, by norm_num⟩, p := 383833, hp := Block32256.hp383833, r := 51250, t := 227868, hrt := by decide, hc1 := Block32256.hc1383833, hpExp := Block32256.hpExp383833, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime32256 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert32256 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert32256_original : CertSeq 32256 cert32256 := by intro i; fin_cases i <;> rfl

theorem cert32256_rawRoot (i : Fin 256) : rawEval (cert32256 i).p (cert32256 i).r = 0 := by
  exact cert_rawRoot (cert32256 i)

@[simp] theorem prime32256_absNorm (i : Fin 256) :
    (prime32256 i).asIdeal.absNorm = (cert32256 i).p := by
  simp [prime32256]

@[simp] theorem prime32256_inertiaDeg (i : Fin 256) :
    (prime32256 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime32256]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert32256_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert32256_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32256_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime32256_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
