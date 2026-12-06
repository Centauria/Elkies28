import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block62720
theorem hp786017 : Nat.Prime 786017 := by norm_num
theorem hc1786017 : (K28Cubic.c1 : ZMod 786017) ≠ 0 := by decide
theorem hpExp786017 : ¬ 786017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786031 : Nat.Prime 786031 := by norm_num
theorem hc1786031 : (K28Cubic.c1 : ZMod 786031) ≠ 0 := by decide
theorem hpExp786031 : ¬ 786031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786059 : Nat.Prime 786059 := by norm_num
theorem hc1786059 : (K28Cubic.c1 : ZMod 786059) ≠ 0 := by decide
theorem hpExp786059 : ¬ 786059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786061 : Nat.Prime 786061 := by norm_num
theorem hc1786061 : (K28Cubic.c1 : ZMod 786061) ≠ 0 := by decide
theorem hpExp786061 : ¬ 786061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786077 : Nat.Prime 786077 := by norm_num
theorem hc1786077 : (K28Cubic.c1 : ZMod 786077) ≠ 0 := by decide
theorem hpExp786077 : ¬ 786077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786109 : Nat.Prime 786109 := by norm_num
theorem hc1786109 : (K28Cubic.c1 : ZMod 786109) ≠ 0 := by decide
theorem hpExp786109 : ¬ 786109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786151 : Nat.Prime 786151 := by norm_num
theorem hc1786151 : (K28Cubic.c1 : ZMod 786151) ≠ 0 := by decide
theorem hpExp786151 : ¬ 786151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786167 : Nat.Prime 786167 := by norm_num
theorem hc1786167 : (K28Cubic.c1 : ZMod 786167) ≠ 0 := by decide
theorem hpExp786167 : ¬ 786167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786173 : Nat.Prime 786173 := by norm_num
theorem hc1786173 : (K28Cubic.c1 : ZMod 786173) ≠ 0 := by decide
theorem hpExp786173 : ¬ 786173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786197 : Nat.Prime 786197 := by norm_num
theorem hc1786197 : (K28Cubic.c1 : ZMod 786197) ≠ 0 := by decide
theorem hpExp786197 : ¬ 786197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786211 : Nat.Prime 786211 := by norm_num
theorem hc1786211 : (K28Cubic.c1 : ZMod 786211) ≠ 0 := by decide
theorem hpExp786211 : ¬ 786211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786223 : Nat.Prime 786223 := by norm_num
theorem hc1786223 : (K28Cubic.c1 : ZMod 786223) ≠ 0 := by decide
theorem hpExp786223 : ¬ 786223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786251 : Nat.Prime 786251 := by norm_num
theorem hc1786251 : (K28Cubic.c1 : ZMod 786251) ≠ 0 := by decide
theorem hpExp786251 : ¬ 786251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786307 : Nat.Prime 786307 := by norm_num
theorem hc1786307 : (K28Cubic.c1 : ZMod 786307) ≠ 0 := by decide
theorem hpExp786307 : ¬ 786307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786311 : Nat.Prime 786311 := by norm_num
theorem hc1786311 : (K28Cubic.c1 : ZMod 786311) ≠ 0 := by decide
theorem hpExp786311 : ¬ 786311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786329 : Nat.Prime 786329 := by norm_num
theorem hc1786329 : (K28Cubic.c1 : ZMod 786329) ≠ 0 := by decide
theorem hpExp786329 : ¬ 786329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786337 : Nat.Prime 786337 := by norm_num
theorem hc1786337 : (K28Cubic.c1 : ZMod 786337) ≠ 0 := by decide
theorem hpExp786337 : ¬ 786337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786371 : Nat.Prime 786371 := by norm_num
theorem hc1786371 : (K28Cubic.c1 : ZMod 786371) ≠ 0 := by decide
theorem hpExp786371 : ¬ 786371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786419 : Nat.Prime 786419 := by norm_num
theorem hc1786419 : (K28Cubic.c1 : ZMod 786419) ≠ 0 := by decide
theorem hpExp786419 : ¬ 786419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786431 : Nat.Prime 786431 := by norm_num
theorem hc1786431 : (K28Cubic.c1 : ZMod 786431) ≠ 0 := by decide
theorem hpExp786431 : ¬ 786431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786433 : Nat.Prime 786433 := by norm_num
theorem hc1786433 : (K28Cubic.c1 : ZMod 786433) ≠ 0 := by decide
theorem hpExp786433 : ¬ 786433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786469 : Nat.Prime 786469 := by norm_num
theorem hc1786469 : (K28Cubic.c1 : ZMod 786469) ≠ 0 := by decide
theorem hpExp786469 : ¬ 786469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786491 : Nat.Prime 786491 := by norm_num
theorem hc1786491 : (K28Cubic.c1 : ZMod 786491) ≠ 0 := by decide
theorem hpExp786491 : ¬ 786491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786551 : Nat.Prime 786551 := by norm_num
theorem hc1786551 : (K28Cubic.c1 : ZMod 786551) ≠ 0 := by decide
theorem hpExp786551 : ¬ 786551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786587 : Nat.Prime 786587 := by norm_num
theorem hc1786587 : (K28Cubic.c1 : ZMod 786587) ≠ 0 := by decide
theorem hpExp786587 : ¬ 786587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786613 : Nat.Prime 786613 := by norm_num
theorem hc1786613 : (K28Cubic.c1 : ZMod 786613) ≠ 0 := by decide
theorem hpExp786613 : ¬ 786613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786629 : Nat.Prime 786629 := by norm_num
theorem hc1786629 : (K28Cubic.c1 : ZMod 786629) ≠ 0 := by decide
theorem hpExp786629 : ¬ 786629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786659 : Nat.Prime 786659 := by norm_num
theorem hc1786659 : (K28Cubic.c1 : ZMod 786659) ≠ 0 := by decide
theorem hpExp786659 : ¬ 786659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786661 : Nat.Prime 786661 := by norm_num
theorem hc1786661 : (K28Cubic.c1 : ZMod 786661) ≠ 0 := by decide
theorem hpExp786661 : ¬ 786661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786673 : Nat.Prime 786673 := by norm_num
theorem hc1786673 : (K28Cubic.c1 : ZMod 786673) ≠ 0 := by decide
theorem hpExp786673 : ¬ 786673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786691 : Nat.Prime 786691 := by norm_num
theorem hc1786691 : (K28Cubic.c1 : ZMod 786691) ≠ 0 := by decide
theorem hpExp786691 : ¬ 786691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786697 : Nat.Prime 786697 := by norm_num
theorem hc1786697 : (K28Cubic.c1 : ZMod 786697) ≠ 0 := by decide
theorem hpExp786697 : ¬ 786697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786703 : Nat.Prime 786703 := by norm_num
theorem hc1786703 : (K28Cubic.c1 : ZMod 786703) ≠ 0 := by decide
theorem hpExp786703 : ¬ 786703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786707 : Nat.Prime 786707 := by norm_num
theorem hc1786707 : (K28Cubic.c1 : ZMod 786707) ≠ 0 := by decide
theorem hpExp786707 : ¬ 786707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786739 : Nat.Prime 786739 := by norm_num
theorem hc1786739 : (K28Cubic.c1 : ZMod 786739) ≠ 0 := by decide
theorem hpExp786739 : ¬ 786739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786803 : Nat.Prime 786803 := by norm_num
theorem hc1786803 : (K28Cubic.c1 : ZMod 786803) ≠ 0 := by decide
theorem hpExp786803 : ¬ 786803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786833 : Nat.Prime 786833 := by norm_num
theorem hc1786833 : (K28Cubic.c1 : ZMod 786833) ≠ 0 := by decide
theorem hpExp786833 : ¬ 786833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786859 : Nat.Prime 786859 := by norm_num
theorem hc1786859 : (K28Cubic.c1 : ZMod 786859) ≠ 0 := by decide
theorem hpExp786859 : ¬ 786859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786881 : Nat.Prime 786881 := by norm_num
theorem hc1786881 : (K28Cubic.c1 : ZMod 786881) ≠ 0 := by decide
theorem hpExp786881 : ¬ 786881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786887 : Nat.Prime 786887 := by norm_num
theorem hc1786887 : (K28Cubic.c1 : ZMod 786887) ≠ 0 := by decide
theorem hpExp786887 : ¬ 786887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786889 : Nat.Prime 786889 := by norm_num
theorem hc1786889 : (K28Cubic.c1 : ZMod 786889) ≠ 0 := by decide
theorem hpExp786889 : ¬ 786889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786901 : Nat.Prime 786901 := by norm_num
theorem hc1786901 : (K28Cubic.c1 : ZMod 786901) ≠ 0 := by decide
theorem hpExp786901 : ¬ 786901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786937 : Nat.Prime 786937 := by norm_num
theorem hc1786937 : (K28Cubic.c1 : ZMod 786937) ≠ 0 := by decide
theorem hpExp786937 : ¬ 786937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786941 : Nat.Prime 786941 := by norm_num
theorem hc1786941 : (K28Cubic.c1 : ZMod 786941) ≠ 0 := by decide
theorem hpExp786941 : ¬ 786941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786959 : Nat.Prime 786959 := by norm_num
theorem hc1786959 : (K28Cubic.c1 : ZMod 786959) ≠ 0 := by decide
theorem hpExp786959 : ¬ 786959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp786983 : Nat.Prime 786983 := by norm_num
theorem hc1786983 : (K28Cubic.c1 : ZMod 786983) ≠ 0 := by decide
theorem hpExp786983 : ¬ 786983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 786983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787057 : Nat.Prime 787057 := by norm_num
theorem hc1787057 : (K28Cubic.c1 : ZMod 787057) ≠ 0 := by decide
theorem hpExp787057 : ¬ 787057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787067 : Nat.Prime 787067 := by norm_num
theorem hc1787067 : (K28Cubic.c1 : ZMod 787067) ≠ 0 := by decide
theorem hpExp787067 : ¬ 787067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787069 : Nat.Prime 787069 := by norm_num
theorem hc1787069 : (K28Cubic.c1 : ZMod 787069) ≠ 0 := by decide
theorem hpExp787069 : ¬ 787069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787079 : Nat.Prime 787079 := by norm_num
theorem hc1787079 : (K28Cubic.c1 : ZMod 787079) ≠ 0 := by decide
theorem hpExp787079 : ¬ 787079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787091 : Nat.Prime 787091 := by norm_num
theorem hc1787091 : (K28Cubic.c1 : ZMod 787091) ≠ 0 := by decide
theorem hpExp787091 : ¬ 787091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787099 : Nat.Prime 787099 := by norm_num
theorem hc1787099 : (K28Cubic.c1 : ZMod 787099) ≠ 0 := by decide
theorem hpExp787099 : ¬ 787099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787123 : Nat.Prime 787123 := by norm_num
theorem hc1787123 : (K28Cubic.c1 : ZMod 787123) ≠ 0 := by decide
theorem hpExp787123 : ¬ 787123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787139 : Nat.Prime 787139 := by norm_num
theorem hc1787139 : (K28Cubic.c1 : ZMod 787139) ≠ 0 := by decide
theorem hpExp787139 : ¬ 787139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787181 : Nat.Prime 787181 := by norm_num
theorem hc1787181 : (K28Cubic.c1 : ZMod 787181) ≠ 0 := by decide
theorem hpExp787181 : ¬ 787181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787187 : Nat.Prime 787187 := by norm_num
theorem hc1787187 : (K28Cubic.c1 : ZMod 787187) ≠ 0 := by decide
theorem hpExp787187 : ¬ 787187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787207 : Nat.Prime 787207 := by norm_num
theorem hc1787207 : (K28Cubic.c1 : ZMod 787207) ≠ 0 := by decide
theorem hpExp787207 : ¬ 787207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787217 : Nat.Prime 787217 := by norm_num
theorem hc1787217 : (K28Cubic.c1 : ZMod 787217) ≠ 0 := by decide
theorem hpExp787217 : ¬ 787217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787243 : Nat.Prime 787243 := by norm_num
theorem hc1787243 : (K28Cubic.c1 : ZMod 787243) ≠ 0 := by decide
theorem hpExp787243 : ¬ 787243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787261 : Nat.Prime 787261 := by norm_num
theorem hc1787261 : (K28Cubic.c1 : ZMod 787261) ≠ 0 := by decide
theorem hpExp787261 : ¬ 787261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787277 : Nat.Prime 787277 := by norm_num
theorem hc1787277 : (K28Cubic.c1 : ZMod 787277) ≠ 0 := by decide
theorem hpExp787277 : ¬ 787277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787331 : Nat.Prime 787331 := by norm_num
theorem hc1787331 : (K28Cubic.c1 : ZMod 787331) ≠ 0 := by decide
theorem hpExp787331 : ¬ 787331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787333 : Nat.Prime 787333 := by norm_num
theorem hc1787333 : (K28Cubic.c1 : ZMod 787333) ≠ 0 := by decide
theorem hpExp787333 : ¬ 787333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787357 : Nat.Prime 787357 := by norm_num
theorem hc1787357 : (K28Cubic.c1 : ZMod 787357) ≠ 0 := by decide
theorem hpExp787357 : ¬ 787357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787427 : Nat.Prime 787427 := by norm_num
theorem hc1787427 : (K28Cubic.c1 : ZMod 787427) ≠ 0 := by decide
theorem hpExp787427 : ¬ 787427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787429 : Nat.Prime 787429 := by norm_num
theorem hc1787429 : (K28Cubic.c1 : ZMod 787429) ≠ 0 := by decide
theorem hpExp787429 : ¬ 787429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787439 : Nat.Prime 787439 := by norm_num
theorem hc1787439 : (K28Cubic.c1 : ZMod 787439) ≠ 0 := by decide
theorem hpExp787439 : ¬ 787439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787447 : Nat.Prime 787447 := by norm_num
theorem hc1787447 : (K28Cubic.c1 : ZMod 787447) ≠ 0 := by decide
theorem hpExp787447 : ¬ 787447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787483 : Nat.Prime 787483 := by norm_num
theorem hc1787483 : (K28Cubic.c1 : ZMod 787483) ≠ 0 := by decide
theorem hpExp787483 : ¬ 787483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787513 : Nat.Prime 787513 := by norm_num
theorem hc1787513 : (K28Cubic.c1 : ZMod 787513) ≠ 0 := by decide
theorem hpExp787513 : ¬ 787513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787541 : Nat.Prime 787541 := by norm_num
theorem hc1787541 : (K28Cubic.c1 : ZMod 787541) ≠ 0 := by decide
theorem hpExp787541 : ¬ 787541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787547 : Nat.Prime 787547 := by norm_num
theorem hc1787547 : (K28Cubic.c1 : ZMod 787547) ≠ 0 := by decide
theorem hpExp787547 : ¬ 787547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787573 : Nat.Prime 787573 := by norm_num
theorem hc1787573 : (K28Cubic.c1 : ZMod 787573) ≠ 0 := by decide
theorem hpExp787573 : ¬ 787573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787601 : Nat.Prime 787601 := by norm_num
theorem hc1787601 : (K28Cubic.c1 : ZMod 787601) ≠ 0 := by decide
theorem hpExp787601 : ¬ 787601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787621 : Nat.Prime 787621 := by norm_num
theorem hc1787621 : (K28Cubic.c1 : ZMod 787621) ≠ 0 := by decide
theorem hpExp787621 : ¬ 787621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787649 : Nat.Prime 787649 := by norm_num
theorem hc1787649 : (K28Cubic.c1 : ZMod 787649) ≠ 0 := by decide
theorem hpExp787649 : ¬ 787649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787667 : Nat.Prime 787667 := by norm_num
theorem hc1787667 : (K28Cubic.c1 : ZMod 787667) ≠ 0 := by decide
theorem hpExp787667 : ¬ 787667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787697 : Nat.Prime 787697 := by norm_num
theorem hc1787697 : (K28Cubic.c1 : ZMod 787697) ≠ 0 := by decide
theorem hpExp787697 : ¬ 787697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787711 : Nat.Prime 787711 := by norm_num
theorem hc1787711 : (K28Cubic.c1 : ZMod 787711) ≠ 0 := by decide
theorem hpExp787711 : ¬ 787711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787751 : Nat.Prime 787751 := by norm_num
theorem hc1787751 : (K28Cubic.c1 : ZMod 787751) ≠ 0 := by decide
theorem hpExp787751 : ¬ 787751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787769 : Nat.Prime 787769 := by norm_num
theorem hc1787769 : (K28Cubic.c1 : ZMod 787769) ≠ 0 := by decide
theorem hpExp787769 : ¬ 787769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787771 : Nat.Prime 787771 := by norm_num
theorem hc1787771 : (K28Cubic.c1 : ZMod 787771) ≠ 0 := by decide
theorem hpExp787771 : ¬ 787771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787783 : Nat.Prime 787783 := by norm_num
theorem hc1787783 : (K28Cubic.c1 : ZMod 787783) ≠ 0 := by decide
theorem hpExp787783 : ¬ 787783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787793 : Nat.Prime 787793 := by norm_num
theorem hc1787793 : (K28Cubic.c1 : ZMod 787793) ≠ 0 := by decide
theorem hpExp787793 : ¬ 787793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787807 : Nat.Prime 787807 := by norm_num
theorem hc1787807 : (K28Cubic.c1 : ZMod 787807) ≠ 0 := by decide
theorem hpExp787807 : ¬ 787807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787811 : Nat.Prime 787811 := by norm_num
theorem hc1787811 : (K28Cubic.c1 : ZMod 787811) ≠ 0 := by decide
theorem hpExp787811 : ¬ 787811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787837 : Nat.Prime 787837 := by norm_num
theorem hc1787837 : (K28Cubic.c1 : ZMod 787837) ≠ 0 := by decide
theorem hpExp787837 : ¬ 787837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787879 : Nat.Prime 787879 := by norm_num
theorem hc1787879 : (K28Cubic.c1 : ZMod 787879) ≠ 0 := by decide
theorem hpExp787879 : ¬ 787879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787907 : Nat.Prime 787907 := by norm_num
theorem hc1787907 : (K28Cubic.c1 : ZMod 787907) ≠ 0 := by decide
theorem hpExp787907 : ¬ 787907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787939 : Nat.Prime 787939 := by norm_num
theorem hc1787939 : (K28Cubic.c1 : ZMod 787939) ≠ 0 := by decide
theorem hpExp787939 : ¬ 787939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp787999 : Nat.Prime 787999 := by norm_num
theorem hc1787999 : (K28Cubic.c1 : ZMod 787999) ≠ 0 := by decide
theorem hpExp787999 : ¬ 787999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788023 : Nat.Prime 788023 := by norm_num
theorem hc1788023 : (K28Cubic.c1 : ZMod 788023) ≠ 0 := by decide
theorem hpExp788023 : ¬ 788023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788027 : Nat.Prime 788027 := by norm_num
theorem hc1788027 : (K28Cubic.c1 : ZMod 788027) ≠ 0 := by decide
theorem hpExp788027 : ¬ 788027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788041 : Nat.Prime 788041 := by norm_num
theorem hc1788041 : (K28Cubic.c1 : ZMod 788041) ≠ 0 := by decide
theorem hpExp788041 : ¬ 788041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788071 : Nat.Prime 788071 := by norm_num
theorem hc1788071 : (K28Cubic.c1 : ZMod 788071) ≠ 0 := by decide
theorem hpExp788071 : ¬ 788071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788087 : Nat.Prime 788087 := by norm_num
theorem hc1788087 : (K28Cubic.c1 : ZMod 788087) ≠ 0 := by decide
theorem hpExp788087 : ¬ 788087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788093 : Nat.Prime 788093 := by norm_num
theorem hc1788093 : (K28Cubic.c1 : ZMod 788093) ≠ 0 := by decide
theorem hpExp788093 : ¬ 788093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788107 : Nat.Prime 788107 := by norm_num
theorem hc1788107 : (K28Cubic.c1 : ZMod 788107) ≠ 0 := by decide
theorem hpExp788107 : ¬ 788107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788129 : Nat.Prime 788129 := by norm_num
theorem hc1788129 : (K28Cubic.c1 : ZMod 788129) ≠ 0 := by decide
theorem hpExp788129 : ¬ 788129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788159 : Nat.Prime 788159 := by norm_num
theorem hc1788159 : (K28Cubic.c1 : ZMod 788159) ≠ 0 := by decide
theorem hpExp788159 : ¬ 788159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788167 : Nat.Prime 788167 := by norm_num
theorem hc1788167 : (K28Cubic.c1 : ZMod 788167) ≠ 0 := by decide
theorem hpExp788167 : ¬ 788167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788173 : Nat.Prime 788173 := by norm_num
theorem hc1788173 : (K28Cubic.c1 : ZMod 788173) ≠ 0 := by decide
theorem hpExp788173 : ¬ 788173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788213 : Nat.Prime 788213 := by norm_num
theorem hc1788213 : (K28Cubic.c1 : ZMod 788213) ≠ 0 := by decide
theorem hpExp788213 : ¬ 788213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788261 : Nat.Prime 788261 := by norm_num
theorem hc1788261 : (K28Cubic.c1 : ZMod 788261) ≠ 0 := by decide
theorem hpExp788261 : ¬ 788261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788287 : Nat.Prime 788287 := by norm_num
theorem hc1788287 : (K28Cubic.c1 : ZMod 788287) ≠ 0 := by decide
theorem hpExp788287 : ¬ 788287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788309 : Nat.Prime 788309 := by norm_num
theorem hc1788309 : (K28Cubic.c1 : ZMod 788309) ≠ 0 := by decide
theorem hpExp788309 : ¬ 788309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788317 : Nat.Prime 788317 := by norm_num
theorem hc1788317 : (K28Cubic.c1 : ZMod 788317) ≠ 0 := by decide
theorem hpExp788317 : ¬ 788317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788321 : Nat.Prime 788321 := by norm_num
theorem hc1788321 : (K28Cubic.c1 : ZMod 788321) ≠ 0 := by decide
theorem hpExp788321 : ¬ 788321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788351 : Nat.Prime 788351 := by norm_num
theorem hc1788351 : (K28Cubic.c1 : ZMod 788351) ≠ 0 := by decide
theorem hpExp788351 : ¬ 788351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788353 : Nat.Prime 788353 := by norm_num
theorem hc1788353 : (K28Cubic.c1 : ZMod 788353) ≠ 0 := by decide
theorem hpExp788353 : ¬ 788353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788363 : Nat.Prime 788363 := by norm_num
theorem hc1788363 : (K28Cubic.c1 : ZMod 788363) ≠ 0 := by decide
theorem hpExp788363 : ¬ 788363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788369 : Nat.Prime 788369 := by norm_num
theorem hc1788369 : (K28Cubic.c1 : ZMod 788369) ≠ 0 := by decide
theorem hpExp788369 : ¬ 788369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788377 : Nat.Prime 788377 := by norm_num
theorem hc1788377 : (K28Cubic.c1 : ZMod 788377) ≠ 0 := by decide
theorem hpExp788377 : ¬ 788377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788383 : Nat.Prime 788383 := by norm_num
theorem hc1788383 : (K28Cubic.c1 : ZMod 788383) ≠ 0 := by decide
theorem hpExp788383 : ¬ 788383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788387 : Nat.Prime 788387 := by norm_num
theorem hc1788387 : (K28Cubic.c1 : ZMod 788387) ≠ 0 := by decide
theorem hpExp788387 : ¬ 788387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788399 : Nat.Prime 788399 := by norm_num
theorem hc1788399 : (K28Cubic.c1 : ZMod 788399) ≠ 0 := by decide
theorem hpExp788399 : ¬ 788399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788429 : Nat.Prime 788429 := by norm_num
theorem hc1788429 : (K28Cubic.c1 : ZMod 788429) ≠ 0 := by decide
theorem hpExp788429 : ¬ 788429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788449 : Nat.Prime 788449 := by norm_num
theorem hc1788449 : (K28Cubic.c1 : ZMod 788449) ≠ 0 := by decide
theorem hpExp788449 : ¬ 788449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788479 : Nat.Prime 788479 := by norm_num
theorem hc1788479 : (K28Cubic.c1 : ZMod 788479) ≠ 0 := by decide
theorem hpExp788479 : ¬ 788479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788497 : Nat.Prime 788497 := by norm_num
theorem hc1788497 : (K28Cubic.c1 : ZMod 788497) ≠ 0 := by decide
theorem hpExp788497 : ¬ 788497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788521 : Nat.Prime 788521 := by norm_num
theorem hc1788521 : (K28Cubic.c1 : ZMod 788521) ≠ 0 := by decide
theorem hpExp788521 : ¬ 788521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788527 : Nat.Prime 788527 := by norm_num
theorem hc1788527 : (K28Cubic.c1 : ZMod 788527) ≠ 0 := by decide
theorem hpExp788527 : ¬ 788527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788537 : Nat.Prime 788537 := by norm_num
theorem hc1788537 : (K28Cubic.c1 : ZMod 788537) ≠ 0 := by decide
theorem hpExp788537 : ¬ 788537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788549 : Nat.Prime 788549 := by norm_num
theorem hc1788549 : (K28Cubic.c1 : ZMod 788549) ≠ 0 := by decide
theorem hpExp788549 : ¬ 788549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788561 : Nat.Prime 788561 := by norm_num
theorem hc1788561 : (K28Cubic.c1 : ZMod 788561) ≠ 0 := by decide
theorem hpExp788561 : ¬ 788561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788569 : Nat.Prime 788569 := by norm_num
theorem hc1788569 : (K28Cubic.c1 : ZMod 788569) ≠ 0 := by decide
theorem hpExp788569 : ¬ 788569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788621 : Nat.Prime 788621 := by norm_num
theorem hc1788621 : (K28Cubic.c1 : ZMod 788621) ≠ 0 := by decide
theorem hpExp788621 : ¬ 788621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788651 : Nat.Prime 788651 := by norm_num
theorem hc1788651 : (K28Cubic.c1 : ZMod 788651) ≠ 0 := by decide
theorem hpExp788651 : ¬ 788651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788659 : Nat.Prime 788659 := by norm_num
theorem hc1788659 : (K28Cubic.c1 : ZMod 788659) ≠ 0 := by decide
theorem hpExp788659 : ¬ 788659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788677 : Nat.Prime 788677 := by norm_num
theorem hc1788677 : (K28Cubic.c1 : ZMod 788677) ≠ 0 := by decide
theorem hpExp788677 : ¬ 788677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788687 : Nat.Prime 788687 := by norm_num
theorem hc1788687 : (K28Cubic.c1 : ZMod 788687) ≠ 0 := by decide
theorem hpExp788687 : ¬ 788687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788701 : Nat.Prime 788701 := by norm_num
theorem hc1788701 : (K28Cubic.c1 : ZMod 788701) ≠ 0 := by decide
theorem hpExp788701 : ¬ 788701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788719 : Nat.Prime 788719 := by norm_num
theorem hc1788719 : (K28Cubic.c1 : ZMod 788719) ≠ 0 := by decide
theorem hpExp788719 : ¬ 788719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788761 : Nat.Prime 788761 := by norm_num
theorem hc1788761 : (K28Cubic.c1 : ZMod 788761) ≠ 0 := by decide
theorem hpExp788761 : ¬ 788761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788779 : Nat.Prime 788779 := by norm_num
theorem hc1788779 : (K28Cubic.c1 : ZMod 788779) ≠ 0 := by decide
theorem hpExp788779 : ¬ 788779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788813 : Nat.Prime 788813 := by norm_num
theorem hc1788813 : (K28Cubic.c1 : ZMod 788813) ≠ 0 := by decide
theorem hpExp788813 : ¬ 788813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788869 : Nat.Prime 788869 := by norm_num
theorem hc1788869 : (K28Cubic.c1 : ZMod 788869) ≠ 0 := by decide
theorem hpExp788869 : ¬ 788869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788873 : Nat.Prime 788873 := by norm_num
theorem hc1788873 : (K28Cubic.c1 : ZMod 788873) ≠ 0 := by decide
theorem hpExp788873 : ¬ 788873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788897 : Nat.Prime 788897 := by norm_num
theorem hc1788897 : (K28Cubic.c1 : ZMod 788897) ≠ 0 := by decide
theorem hpExp788897 : ¬ 788897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788903 : Nat.Prime 788903 := by norm_num
theorem hc1788903 : (K28Cubic.c1 : ZMod 788903) ≠ 0 := by decide
theorem hpExp788903 : ¬ 788903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788927 : Nat.Prime 788927 := by norm_num
theorem hc1788927 : (K28Cubic.c1 : ZMod 788927) ≠ 0 := by decide
theorem hpExp788927 : ¬ 788927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788933 : Nat.Prime 788933 := by norm_num
theorem hc1788933 : (K28Cubic.c1 : ZMod 788933) ≠ 0 := by decide
theorem hpExp788933 : ¬ 788933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788941 : Nat.Prime 788941 := by norm_num
theorem hc1788941 : (K28Cubic.c1 : ZMod 788941) ≠ 0 := by decide
theorem hpExp788941 : ¬ 788941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788947 : Nat.Prime 788947 := by norm_num
theorem hc1788947 : (K28Cubic.c1 : ZMod 788947) ≠ 0 := by decide
theorem hpExp788947 : ¬ 788947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788959 : Nat.Prime 788959 := by norm_num
theorem hc1788959 : (K28Cubic.c1 : ZMod 788959) ≠ 0 := by decide
theorem hpExp788959 : ¬ 788959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788971 : Nat.Prime 788971 := by norm_num
theorem hc1788971 : (K28Cubic.c1 : ZMod 788971) ≠ 0 := by decide
theorem hpExp788971 : ¬ 788971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788993 : Nat.Prime 788993 := by norm_num
theorem hc1788993 : (K28Cubic.c1 : ZMod 788993) ≠ 0 := by decide
theorem hpExp788993 : ¬ 788993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp788999 : Nat.Prime 788999 := by norm_num
theorem hc1788999 : (K28Cubic.c1 : ZMod 788999) ≠ 0 := by decide
theorem hpExp788999 : ¬ 788999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 788999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789001 : Nat.Prime 789001 := by norm_num
theorem hc1789001 : (K28Cubic.c1 : ZMod 789001) ≠ 0 := by decide
theorem hpExp789001 : ¬ 789001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789017 : Nat.Prime 789017 := by norm_num
theorem hc1789017 : (K28Cubic.c1 : ZMod 789017) ≠ 0 := by decide
theorem hpExp789017 : ¬ 789017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789029 : Nat.Prime 789029 := by norm_num
theorem hc1789029 : (K28Cubic.c1 : ZMod 789029) ≠ 0 := by decide
theorem hpExp789029 : ¬ 789029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789067 : Nat.Prime 789067 := by norm_num
theorem hc1789067 : (K28Cubic.c1 : ZMod 789067) ≠ 0 := by decide
theorem hpExp789067 : ¬ 789067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789077 : Nat.Prime 789077 := by norm_num
theorem hc1789077 : (K28Cubic.c1 : ZMod 789077) ≠ 0 := by decide
theorem hpExp789077 : ¬ 789077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789091 : Nat.Prime 789091 := by norm_num
theorem hc1789091 : (K28Cubic.c1 : ZMod 789091) ≠ 0 := by decide
theorem hpExp789091 : ¬ 789091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789097 : Nat.Prime 789097 := by norm_num
theorem hc1789097 : (K28Cubic.c1 : ZMod 789097) ≠ 0 := by decide
theorem hpExp789097 : ¬ 789097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789109 : Nat.Prime 789109 := by norm_num
theorem hc1789109 : (K28Cubic.c1 : ZMod 789109) ≠ 0 := by decide
theorem hpExp789109 : ¬ 789109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789137 : Nat.Prime 789137 := by norm_num
theorem hc1789137 : (K28Cubic.c1 : ZMod 789137) ≠ 0 := by decide
theorem hpExp789137 : ¬ 789137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789149 : Nat.Prime 789149 := by norm_num
theorem hc1789149 : (K28Cubic.c1 : ZMod 789149) ≠ 0 := by decide
theorem hpExp789149 : ¬ 789149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789181 : Nat.Prime 789181 := by norm_num
theorem hc1789181 : (K28Cubic.c1 : ZMod 789181) ≠ 0 := by decide
theorem hpExp789181 : ¬ 789181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789221 : Nat.Prime 789221 := by norm_num
theorem hc1789221 : (K28Cubic.c1 : ZMod 789221) ≠ 0 := by decide
theorem hpExp789221 : ¬ 789221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789227 : Nat.Prime 789227 := by norm_num
theorem hc1789227 : (K28Cubic.c1 : ZMod 789227) ≠ 0 := by decide
theorem hpExp789227 : ¬ 789227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789251 : Nat.Prime 789251 := by norm_num
theorem hc1789251 : (K28Cubic.c1 : ZMod 789251) ≠ 0 := by decide
theorem hpExp789251 : ¬ 789251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789311 : Nat.Prime 789311 := by norm_num
theorem hc1789311 : (K28Cubic.c1 : ZMod 789311) ≠ 0 := by decide
theorem hpExp789311 : ¬ 789311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789323 : Nat.Prime 789323 := by norm_num
theorem hc1789323 : (K28Cubic.c1 : ZMod 789323) ≠ 0 := by decide
theorem hpExp789323 : ¬ 789323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789331 : Nat.Prime 789331 := by norm_num
theorem hc1789331 : (K28Cubic.c1 : ZMod 789331) ≠ 0 := by decide
theorem hpExp789331 : ¬ 789331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789343 : Nat.Prime 789343 := by norm_num
theorem hc1789343 : (K28Cubic.c1 : ZMod 789343) ≠ 0 := by decide
theorem hpExp789343 : ¬ 789343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789367 : Nat.Prime 789367 := by norm_num
theorem hc1789367 : (K28Cubic.c1 : ZMod 789367) ≠ 0 := by decide
theorem hpExp789367 : ¬ 789367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789377 : Nat.Prime 789377 := by norm_num
theorem hc1789377 : (K28Cubic.c1 : ZMod 789377) ≠ 0 := by decide
theorem hpExp789377 : ¬ 789377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789389 : Nat.Prime 789389 := by norm_num
theorem hc1789389 : (K28Cubic.c1 : ZMod 789389) ≠ 0 := by decide
theorem hpExp789389 : ¬ 789389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789391 : Nat.Prime 789391 := by norm_num
theorem hc1789391 : (K28Cubic.c1 : ZMod 789391) ≠ 0 := by decide
theorem hpExp789391 : ¬ 789391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789419 : Nat.Prime 789419 := by norm_num
theorem hc1789419 : (K28Cubic.c1 : ZMod 789419) ≠ 0 := by decide
theorem hpExp789419 : ¬ 789419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789473 : Nat.Prime 789473 := by norm_num
theorem hc1789473 : (K28Cubic.c1 : ZMod 789473) ≠ 0 := by decide
theorem hpExp789473 : ¬ 789473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789493 : Nat.Prime 789493 := by norm_num
theorem hc1789493 : (K28Cubic.c1 : ZMod 789493) ≠ 0 := by decide
theorem hpExp789493 : ¬ 789493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789533 : Nat.Prime 789533 := by norm_num
theorem hc1789533 : (K28Cubic.c1 : ZMod 789533) ≠ 0 := by decide
theorem hpExp789533 : ¬ 789533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789557 : Nat.Prime 789557 := by norm_num
theorem hc1789557 : (K28Cubic.c1 : ZMod 789557) ≠ 0 := by decide
theorem hpExp789557 : ¬ 789557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789571 : Nat.Prime 789571 := by norm_num
theorem hc1789571 : (K28Cubic.c1 : ZMod 789571) ≠ 0 := by decide
theorem hpExp789571 : ¬ 789571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp789577 : Nat.Prime 789577 := by norm_num
theorem hc1789577 : (K28Cubic.c1 : ZMod 789577) ≠ 0 := by decide
theorem hpExp789577 : ¬ 789577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 789577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block62720

/-- Raw-root certificates 62720 through 62975; original columns are stored explicitly. -/
def cert62720 : Fin 256 → RootCert := ![
  { original := ⟨62737, by norm_num⟩, p := 786017, hp := Block62720.hp786017, r := 127807, t := 757155, hrt := by decide, hc1 := Block62720.hc1786017, hpExp := Block62720.hpExp786017, ht := by decide },
  { original := ⟨62738, by norm_num⟩, p := 786017, hp := Block62720.hp786017, r := 272039, t := 492420, hrt := by decide, hc1 := Block62720.hc1786017, hpExp := Block62720.hpExp786017, ht := by decide },
  { original := ⟨62739, by norm_num⟩, p := 786031, hp := Block62720.hp786031, r := 299350, t := 498884, hrt := by decide, hc1 := Block62720.hc1786031, hpExp := Block62720.hpExp786031, ht := by decide },
  { original := ⟨62740, by norm_num⟩, p := 786059, hp := Block62720.hp786059, r := 279068, t := 432242, hrt := by decide, hc1 := Block62720.hc1786059, hpExp := Block62720.hpExp786059, ht := by decide },
  { original := ⟨62741, by norm_num⟩, p := 786061, hp := Block62720.hp786061, r := 354858, t := 128610, hrt := by decide, hc1 := Block62720.hc1786061, hpExp := Block62720.hpExp786061, ht := by decide },
  { original := ⟨62742, by norm_num⟩, p := 786077, hp := Block62720.hp786077, r := 98000, t := 783477, hrt := by decide, hc1 := Block62720.hc1786077, hpExp := Block62720.hpExp786077, ht := by decide },
  { original := ⟨62743, by norm_num⟩, p := 786077, hp := Block62720.hp786077, r := 313923, t := 52207, hrt := by decide, hc1 := Block62720.hc1786077, hpExp := Block62720.hpExp786077, ht := by decide },
  { original := ⟨62744, by norm_num⟩, p := 786077, hp := Block62720.hp786077, r := 421999, t := 736470, hrt := by decide, hc1 := Block62720.hc1786077, hpExp := Block62720.hpExp786077, ht := by decide },
  { original := ⟨62745, by norm_num⟩, p := 786109, hp := Block62720.hp786109, r := 162563, t := 512525, hrt := by decide, hc1 := Block62720.hc1786109, hpExp := Block62720.hpExp786109, ht := by decide },
  { original := ⟨62746, by norm_num⟩, p := 786109, hp := Block62720.hp786109, r := 339518, t := 413949, hrt := by decide, hc1 := Block62720.hc1786109, hpExp := Block62720.hpExp786109, ht := by decide },
  { original := ⟨62747, by norm_num⟩, p := 786109, hp := Block62720.hp786109, r := 568577, t := 645744, hrt := by decide, hc1 := Block62720.hc1786109, hpExp := Block62720.hpExp786109, ht := by decide },
  { original := ⟨62748, by norm_num⟩, p := 786151, hp := Block62720.hp786151, r := 156155, t := 4560, hrt := by decide, hc1 := Block62720.hc1786151, hpExp := Block62720.hpExp786151, ht := by decide },
  { original := ⟨62749, by norm_num⟩, p := 786151, hp := Block62720.hp786151, r := 716461, t := 47410, hrt := by decide, hc1 := Block62720.hc1786151, hpExp := Block62720.hpExp786151, ht := by decide },
  { original := ⟨62750, by norm_num⟩, p := 786151, hp := Block62720.hp786151, r := 755903, t := 734181, hrt := by decide, hc1 := Block62720.hc1786151, hpExp := Block62720.hpExp786151, ht := by decide },
  { original := ⟨62751, by norm_num⟩, p := 786167, hp := Block62720.hp786167, r := 611521, t := 13320, hrt := by decide, hc1 := Block62720.hc1786167, hpExp := Block62720.hpExp786167, ht := by decide },
  { original := ⟨62752, by norm_num⟩, p := 786173, hp := Block62720.hp786173, r := 451855, t := 364027, hrt := by decide, hc1 := Block62720.hc1786173, hpExp := Block62720.hpExp786173, ht := by decide },
  { original := ⟨62753, by norm_num⟩, p := 786197, hp := Block62720.hp786197, r := 250447, t := 464930, hrt := by decide, hc1 := Block62720.hc1786197, hpExp := Block62720.hpExp786197, ht := by decide },
  { original := ⟨62754, by norm_num⟩, p := 786197, hp := Block62720.hp786197, r := 280933, t := 737973, hrt := by decide, hc1 := Block62720.hc1786197, hpExp := Block62720.hpExp786197, ht := by decide },
  { original := ⟨62755, by norm_num⟩, p := 786197, hp := Block62720.hp786197, r := 587434, t := 369491, hrt := by decide, hc1 := Block62720.hc1786197, hpExp := Block62720.hpExp786197, ht := by decide },
  { original := ⟨62756, by norm_num⟩, p := 786211, hp := Block62720.hp786211, r := 620286, t := 707311, hrt := by decide, hc1 := Block62720.hc1786211, hpExp := Block62720.hpExp786211, ht := by decide },
  { original := ⟨62757, by norm_num⟩, p := 786223, hp := Block62720.hp786223, r := 142495, t := 411779, hrt := by decide, hc1 := Block62720.hc1786223, hpExp := Block62720.hpExp786223, ht := by decide },
  { original := ⟨62758, by norm_num⟩, p := 786251, hp := Block62720.hp786251, r := 683335, t := 701532, hrt := by decide, hc1 := Block62720.hc1786251, hpExp := Block62720.hpExp786251, ht := by decide },
  { original := ⟨62759, by norm_num⟩, p := 786307, hp := Block62720.hp786307, r := 94282, t := 638063, hrt := by decide, hc1 := Block62720.hc1786307, hpExp := Block62720.hpExp786307, ht := by decide },
  { original := ⟨62760, by norm_num⟩, p := 786311, hp := Block62720.hp786311, r := 244288, t := 242255, hrt := by decide, hc1 := Block62720.hc1786311, hpExp := Block62720.hpExp786311, ht := by decide },
  { original := ⟨62761, by norm_num⟩, p := 786329, hp := Block62720.hp786329, r := 244422, t := 219483, hrt := by decide, hc1 := Block62720.hc1786329, hpExp := Block62720.hpExp786329, ht := by decide },
  { original := ⟨62762, by norm_num⟩, p := 786337, hp := Block62720.hp786337, r := 719711, t := 334665, hrt := by decide, hc1 := Block62720.hc1786337, hpExp := Block62720.hpExp786337, ht := by decide },
  { original := ⟨62763, by norm_num⟩, p := 786371, hp := Block62720.hp786371, r := 649427, t := 732779, hrt := by decide, hc1 := Block62720.hc1786371, hpExp := Block62720.hpExp786371, ht := by decide },
  { original := ⟨62764, by norm_num⟩, p := 786419, hp := Block62720.hp786419, r := 125033, t := 627827, hrt := by decide, hc1 := Block62720.hc1786419, hpExp := Block62720.hpExp786419, ht := by decide },
  { original := ⟨62765, by norm_num⟩, p := 786419, hp := Block62720.hp786419, r := 551133, t := 228956, hrt := by decide, hc1 := Block62720.hc1786419, hpExp := Block62720.hpExp786419, ht := by decide },
  { original := ⟨62766, by norm_num⟩, p := 786419, hp := Block62720.hp786419, r := 563287, t := 716055, hrt := by decide, hc1 := Block62720.hc1786419, hpExp := Block62720.hpExp786419, ht := by decide },
  { original := ⟨62767, by norm_num⟩, p := 786431, hp := Block62720.hp786431, r := 559230, t := 124257, hrt := by decide, hc1 := Block62720.hc1786431, hpExp := Block62720.hpExp786431, ht := by decide },
  { original := ⟨62768, by norm_num⟩, p := 786433, hp := Block62720.hp786433, r := 63358, t := 618160, hrt := by decide, hc1 := Block62720.hc1786433, hpExp := Block62720.hpExp786433, ht := by decide },
  { original := ⟨62769, by norm_num⟩, p := 786433, hp := Block62720.hp786433, r := 76828, t := 169931, hrt := by decide, hc1 := Block62720.hc1786433, hpExp := Block62720.hpExp786433, ht := by decide },
  { original := ⟨62770, by norm_num⟩, p := 786433, hp := Block62720.hp786433, r := 700170, t := 784775, hrt := by decide, hc1 := Block62720.hc1786433, hpExp := Block62720.hpExp786433, ht := by decide },
  { original := ⟨62771, by norm_num⟩, p := 786469, hp := Block62720.hp786469, r := 233991, t := 625346, hrt := by decide, hc1 := Block62720.hc1786469, hpExp := Block62720.hpExp786469, ht := by decide },
  { original := ⟨62772, by norm_num⟩, p := 786469, hp := Block62720.hp786469, r := 515921, t := 3384, hrt := by decide, hc1 := Block62720.hc1786469, hpExp := Block62720.hpExp786469, ht := by decide },
  { original := ⟨62773, by norm_num⟩, p := 786469, hp := Block62720.hp786469, r := 603464, t := 157739, hrt := by decide, hc1 := Block62720.hc1786469, hpExp := Block62720.hpExp786469, ht := by decide },
  { original := ⟨62774, by norm_num⟩, p := 786491, hp := Block62720.hp786491, r := 304079, t := 276733, hrt := by decide, hc1 := Block62720.hc1786491, hpExp := Block62720.hpExp786491, ht := by decide },
  { original := ⟨62775, by norm_num⟩, p := 786551, hp := Block62720.hp786551, r := 404581, t := 108356, hrt := by decide, hc1 := Block62720.hc1786551, hpExp := Block62720.hpExp786551, ht := by decide },
  { original := ⟨62776, by norm_num⟩, p := 786587, hp := Block62720.hp786587, r := 157236, t := 152260, hrt := by decide, hc1 := Block62720.hc1786587, hpExp := Block62720.hpExp786587, ht := by decide },
  { original := ⟨62777, by norm_num⟩, p := 786613, hp := Block62720.hp786613, r := 609770, t := 636152, hrt := by decide, hc1 := Block62720.hc1786613, hpExp := Block62720.hpExp786613, ht := by decide },
  { original := ⟨62778, by norm_num⟩, p := 786629, hp := Block62720.hp786629, r := 513592, t := 166644, hrt := by decide, hc1 := Block62720.hc1786629, hpExp := Block62720.hpExp786629, ht := by decide },
  { original := ⟨62779, by norm_num⟩, p := 786659, hp := Block62720.hp786659, r := 608032, t := 96142, hrt := by decide, hc1 := Block62720.hc1786659, hpExp := Block62720.hpExp786659, ht := by decide },
  { original := ⟨62780, by norm_num⟩, p := 786661, hp := Block62720.hp786661, r := 369096, t := 437084, hrt := by decide, hc1 := Block62720.hc1786661, hpExp := Block62720.hpExp786661, ht := by decide },
  { original := ⟨62781, by norm_num⟩, p := 786673, hp := Block62720.hp786673, r := 549537, t := 597086, hrt := by decide, hc1 := Block62720.hc1786673, hpExp := Block62720.hpExp786673, ht := by decide },
  { original := ⟨62782, by norm_num⟩, p := 786691, hp := Block62720.hp786691, r := 168670, t := 373014, hrt := by decide, hc1 := Block62720.hc1786691, hpExp := Block62720.hpExp786691, ht := by decide },
  { original := ⟨62783, by norm_num⟩, p := 786691, hp := Block62720.hp786691, r := 385502, t := 141761, hrt := by decide, hc1 := Block62720.hc1786691, hpExp := Block62720.hpExp786691, ht := by decide },
  { original := ⟨62784, by norm_num⟩, p := 786691, hp := Block62720.hp786691, r := 672694, t := 271916, hrt := by decide, hc1 := Block62720.hc1786691, hpExp := Block62720.hpExp786691, ht := by decide },
  { original := ⟨62785, by norm_num⟩, p := 786697, hp := Block62720.hp786697, r := 453299, t := 170052, hrt := by decide, hc1 := Block62720.hc1786697, hpExp := Block62720.hpExp786697, ht := by decide },
  { original := ⟨62786, by norm_num⟩, p := 786703, hp := Block62720.hp786703, r := 607884, t := 580487, hrt := by decide, hc1 := Block62720.hc1786703, hpExp := Block62720.hpExp786703, ht := by decide },
  { original := ⟨62787, by norm_num⟩, p := 786707, hp := Block62720.hp786707, r := 48782, t := 712725, hrt := by decide, hc1 := Block62720.hc1786707, hpExp := Block62720.hpExp786707, ht := by decide },
  { original := ⟨62788, by norm_num⟩, p := 786707, hp := Block62720.hp786707, r := 150306, t := 203206, hrt := by decide, hc1 := Block62720.hc1786707, hpExp := Block62720.hpExp786707, ht := by decide },
  { original := ⟨62789, by norm_num⟩, p := 786707, hp := Block62720.hp786707, r := 430502, t := 657483, hrt := by decide, hc1 := Block62720.hc1786707, hpExp := Block62720.hpExp786707, ht := by decide },
  { original := ⟨62790, by norm_num⟩, p := 786739, hp := Block62720.hp786739, r := 470492, t := 326174, hrt := by decide, hc1 := Block62720.hc1786739, hpExp := Block62720.hpExp786739, ht := by decide },
  { original := ⟨62791, by norm_num⟩, p := 786803, hp := Block62720.hp786803, r := 174293, t := 668270, hrt := by decide, hc1 := Block62720.hc1786803, hpExp := Block62720.hpExp786803, ht := by decide },
  { original := ⟨62792, by norm_num⟩, p := 786803, hp := Block62720.hp786803, r := 450743, t := 419902, hrt := by decide, hc1 := Block62720.hc1786803, hpExp := Block62720.hpExp786803, ht := by decide },
  { original := ⟨62793, by norm_num⟩, p := 786803, hp := Block62720.hp786803, r := 646971, t := 485434, hrt := by decide, hc1 := Block62720.hc1786803, hpExp := Block62720.hpExp786803, ht := by decide },
  { original := ⟨62794, by norm_num⟩, p := 786833, hp := Block62720.hp786833, r := 18678, t := 262431, hrt := by decide, hc1 := Block62720.hc1786833, hpExp := Block62720.hpExp786833, ht := by decide },
  { original := ⟨62795, by norm_num⟩, p := 786859, hp := Block62720.hp786859, r := 424172, t := 406680, hrt := by decide, hc1 := Block62720.hc1786859, hpExp := Block62720.hpExp786859, ht := by decide },
  { original := ⟨62796, by norm_num⟩, p := 786881, hp := Block62720.hp786881, r := 127697, t := 266435, hrt := by decide, hc1 := Block62720.hc1786881, hpExp := Block62720.hpExp786881, ht := by decide },
  { original := ⟨62797, by norm_num⟩, p := 786881, hp := Block62720.hp786881, r := 319433, t := 19157, hrt := by decide, hc1 := Block62720.hc1786881, hpExp := Block62720.hpExp786881, ht := by decide },
  { original := ⟨62798, by norm_num⟩, p := 786881, hp := Block62720.hp786881, r := 556915, t := 501289, hrt := by decide, hc1 := Block62720.hc1786881, hpExp := Block62720.hpExp786881, ht := by decide },
  { original := ⟨62799, by norm_num⟩, p := 786887, hp := Block62720.hp786887, r := 456127, t := 701144, hrt := by decide, hc1 := Block62720.hc1786887, hpExp := Block62720.hpExp786887, ht := by decide },
  { original := ⟨62800, by norm_num⟩, p := 786889, hp := Block62720.hp786889, r := 582842, t := 470330, hrt := by decide, hc1 := Block62720.hc1786889, hpExp := Block62720.hpExp786889, ht := by decide },
  { original := ⟨62801, by norm_num⟩, p := 786901, hp := Block62720.hp786901, r := 578554, t := 76717, hrt := by decide, hc1 := Block62720.hc1786901, hpExp := Block62720.hpExp786901, ht := by decide },
  { original := ⟨62802, by norm_num⟩, p := 786937, hp := Block62720.hp786937, r := 686099, t := 254857, hrt := by decide, hc1 := Block62720.hc1786937, hpExp := Block62720.hpExp786937, ht := by decide },
  { original := ⟨62803, by norm_num⟩, p := 786941, hp := Block62720.hp786941, r := 781950, t := 80223, hrt := by decide, hc1 := Block62720.hc1786941, hpExp := Block62720.hpExp786941, ht := by decide },
  { original := ⟨62804, by norm_num⟩, p := 786959, hp := Block62720.hp786959, r := 479197, t := 47573, hrt := by decide, hc1 := Block62720.hc1786959, hpExp := Block62720.hpExp786959, ht := by decide },
  { original := ⟨62805, by norm_num⟩, p := 786983, hp := Block62720.hp786983, r := 619777, t := 643389, hrt := by decide, hc1 := Block62720.hc1786983, hpExp := Block62720.hpExp786983, ht := by decide },
  { original := ⟨62806, by norm_num⟩, p := 787057, hp := Block62720.hp787057, r := 486553, t := 194359, hrt := by decide, hc1 := Block62720.hc1787057, hpExp := Block62720.hpExp787057, ht := by decide },
  { original := ⟨62807, by norm_num⟩, p := 787067, hp := Block62720.hp787067, r := 168653, t := 108049, hrt := by decide, hc1 := Block62720.hc1787067, hpExp := Block62720.hpExp787067, ht := by decide },
  { original := ⟨62808, by norm_num⟩, p := 787069, hp := Block62720.hp787069, r := 288713, t := 273274, hrt := by decide, hc1 := Block62720.hc1787069, hpExp := Block62720.hpExp787069, ht := by decide },
  { original := ⟨62809, by norm_num⟩, p := 787079, hp := Block62720.hp787079, r := 47627, t := 135514, hrt := by decide, hc1 := Block62720.hc1787079, hpExp := Block62720.hpExp787079, ht := by decide },
  { original := ⟨62810, by norm_num⟩, p := 787091, hp := Block62720.hp787091, r := 436243, t := 556512, hrt := by decide, hc1 := Block62720.hc1787091, hpExp := Block62720.hpExp787091, ht := by decide },
  { original := ⟨62811, by norm_num⟩, p := 787099, hp := Block62720.hp787099, r := 554987, t := 336935, hrt := by decide, hc1 := Block62720.hc1787099, hpExp := Block62720.hpExp787099, ht := by decide },
  { original := ⟨62812, by norm_num⟩, p := 787123, hp := Block62720.hp787123, r := 737793, t := 362511, hrt := by decide, hc1 := Block62720.hc1787123, hpExp := Block62720.hpExp787123, ht := by decide },
  { original := ⟨62813, by norm_num⟩, p := 787139, hp := Block62720.hp787139, r := 644700, t := 337979, hrt := by decide, hc1 := Block62720.hc1787139, hpExp := Block62720.hpExp787139, ht := by decide },
  { original := ⟨62814, by norm_num⟩, p := 787181, hp := Block62720.hp787181, r := 605320, t := 581186, hrt := by decide, hc1 := Block62720.hc1787181, hpExp := Block62720.hpExp787181, ht := by decide },
  { original := ⟨62815, by norm_num⟩, p := 787187, hp := Block62720.hp787187, r := 34404, t := 208527, hrt := by decide, hc1 := Block62720.hc1787187, hpExp := Block62720.hpExp787187, ht := by decide },
  { original := ⟨62816, by norm_num⟩, p := 787207, hp := Block62720.hp787207, r := 22684, t := 425107, hrt := by decide, hc1 := Block62720.hc1787207, hpExp := Block62720.hpExp787207, ht := by decide },
  { original := ⟨62817, by norm_num⟩, p := 787217, hp := Block62720.hp787217, r := 69138, t := 630971, hrt := by decide, hc1 := Block62720.hc1787217, hpExp := Block62720.hpExp787217, ht := by decide },
  { original := ⟨62818, by norm_num⟩, p := 787217, hp := Block62720.hp787217, r := 353735, t := 330829, hrt := by decide, hc1 := Block62720.hc1787217, hpExp := Block62720.hpExp787217, ht := by decide },
  { original := ⟨62819, by norm_num⟩, p := 787217, hp := Block62720.hp787217, r := 739483, t := 612634, hrt := by decide, hc1 := Block62720.hc1787217, hpExp := Block62720.hpExp787217, ht := by decide },
  { original := ⟨62820, by norm_num⟩, p := 787243, hp := Block62720.hp787243, r := 511230, t := 618966, hrt := by decide, hc1 := Block62720.hc1787243, hpExp := Block62720.hpExp787243, ht := by decide },
  { original := ⟨62821, by norm_num⟩, p := 787261, hp := Block62720.hp787261, r := 516624, t := 582904, hrt := by decide, hc1 := Block62720.hc1787261, hpExp := Block62720.hpExp787261, ht := by decide },
  { original := ⟨62822, by norm_num⟩, p := 787277, hp := Block62720.hp787277, r := 537550, t := 725198, hrt := by decide, hc1 := Block62720.hc1787277, hpExp := Block62720.hpExp787277, ht := by decide },
  { original := ⟨62823, by norm_num⟩, p := 787331, hp := Block62720.hp787331, r := 304229, t := 299458, hrt := by decide, hc1 := Block62720.hc1787331, hpExp := Block62720.hpExp787331, ht := by decide },
  { original := ⟨62824, by norm_num⟩, p := 787331, hp := Block62720.hp787331, r := 601701, t := 407168, hrt := by decide, hc1 := Block62720.hc1787331, hpExp := Block62720.hpExp787331, ht := by decide },
  { original := ⟨62825, by norm_num⟩, p := 787331, hp := Block62720.hp787331, r := 655871, t := 80705, hrt := by decide, hc1 := Block62720.hc1787331, hpExp := Block62720.hpExp787331, ht := by decide },
  { original := ⟨62826, by norm_num⟩, p := 787333, hp := Block62720.hp787333, r := 16546, t := 693586, hrt := by decide, hc1 := Block62720.hc1787333, hpExp := Block62720.hpExp787333, ht := by decide },
  { original := ⟨62827, by norm_num⟩, p := 787357, hp := Block62720.hp787357, r := 155233, t := 498194, hrt := by decide, hc1 := Block62720.hc1787357, hpExp := Block62720.hpExp787357, ht := by decide },
  { original := ⟨62828, by norm_num⟩, p := 787357, hp := Block62720.hp787357, r := 308423, t := 436355, hrt := by decide, hc1 := Block62720.hc1787357, hpExp := Block62720.hpExp787357, ht := by decide },
  { original := ⟨62829, by norm_num⟩, p := 787357, hp := Block62720.hp787357, r := 534464, t := 640165, hrt := by decide, hc1 := Block62720.hc1787357, hpExp := Block62720.hpExp787357, ht := by decide },
  { original := ⟨62830, by norm_num⟩, p := 787427, hp := Block62720.hp787427, r := 251238, t := 84079, hrt := by decide, hc1 := Block62720.hc1787427, hpExp := Block62720.hpExp787427, ht := by decide },
  { original := ⟨62831, by norm_num⟩, p := 787429, hp := Block62720.hp787429, r := 738562, t := 403801, hrt := by decide, hc1 := Block62720.hc1787429, hpExp := Block62720.hpExp787429, ht := by decide },
  { original := ⟨62832, by norm_num⟩, p := 787439, hp := Block62720.hp787439, r := 358444, t := 53065, hrt := by decide, hc1 := Block62720.hc1787439, hpExp := Block62720.hpExp787439, ht := by decide },
  { original := ⟨62833, by norm_num⟩, p := 787439, hp := Block62720.hp787439, r := 597694, t := 138008, hrt := by decide, hc1 := Block62720.hc1787439, hpExp := Block62720.hpExp787439, ht := by decide },
  { original := ⟨62834, by norm_num⟩, p := 787439, hp := Block62720.hp787439, r := 687210, t := 596366, hrt := by decide, hc1 := Block62720.hc1787439, hpExp := Block62720.hpExp787439, ht := by decide },
  { original := ⟨62835, by norm_num⟩, p := 787447, hp := Block62720.hp787447, r := 142939, t := 754070, hrt := by decide, hc1 := Block62720.hc1787447, hpExp := Block62720.hpExp787447, ht := by decide },
  { original := ⟨62836, by norm_num⟩, p := 787483, hp := Block62720.hp787483, r := 154516, t := 153301, hrt := by decide, hc1 := Block62720.hc1787483, hpExp := Block62720.hpExp787483, ht := by decide },
  { original := ⟨62837, by norm_num⟩, p := 787513, hp := Block62720.hp787513, r := 673266, t := 422273, hrt := by decide, hc1 := Block62720.hc1787513, hpExp := Block62720.hpExp787513, ht := by decide },
  { original := ⟨62838, by norm_num⟩, p := 787541, hp := Block62720.hp787541, r := 506831, t := 580361, hrt := by decide, hc1 := Block62720.hc1787541, hpExp := Block62720.hpExp787541, ht := by decide },
  { original := ⟨62839, by norm_num⟩, p := 787547, hp := Block62720.hp787547, r := 724234, t := 548300, hrt := by decide, hc1 := Block62720.hc1787547, hpExp := Block62720.hpExp787547, ht := by decide },
  { original := ⟨62840, by norm_num⟩, p := 787573, hp := Block62720.hp787573, r := 223799, t := 461895, hrt := by decide, hc1 := Block62720.hc1787573, hpExp := Block62720.hpExp787573, ht := by decide },
  { original := ⟨62841, by norm_num⟩, p := 787573, hp := Block62720.hp787573, r := 658028, t := 729853, hrt := by decide, hc1 := Block62720.hc1787573, hpExp := Block62720.hpExp787573, ht := by decide },
  { original := ⟨62842, by norm_num⟩, p := 787573, hp := Block62720.hp787573, r := 702829, t := 383398, hrt := by decide, hc1 := Block62720.hc1787573, hpExp := Block62720.hpExp787573, ht := by decide },
  { original := ⟨62843, by norm_num⟩, p := 787601, hp := Block62720.hp787601, r := 338644, t := 215210, hrt := by decide, hc1 := Block62720.hc1787601, hpExp := Block62720.hpExp787601, ht := by decide },
  { original := ⟨62844, by norm_num⟩, p := 787621, hp := Block62720.hp787621, r := 337349, t := 691609, hrt := by decide, hc1 := Block62720.hc1787621, hpExp := Block62720.hpExp787621, ht := by decide },
  { original := ⟨62845, by norm_num⟩, p := 787649, hp := Block62720.hp787649, r := 145432, t := 265571, hrt := by decide, hc1 := Block62720.hc1787649, hpExp := Block62720.hpExp787649, ht := by decide },
  { original := ⟨62846, by norm_num⟩, p := 787667, hp := Block62720.hp787667, r := 732957, t := 336220, hrt := by decide, hc1 := Block62720.hc1787667, hpExp := Block62720.hpExp787667, ht := by decide },
  { original := ⟨62847, by norm_num⟩, p := 787697, hp := Block62720.hp787697, r := 139786, t := 757629, hrt := by decide, hc1 := Block62720.hc1787697, hpExp := Block62720.hpExp787697, ht := by decide },
  { original := ⟨62848, by norm_num⟩, p := 787711, hp := Block62720.hp787711, r := 429819, t := 54153, hrt := by decide, hc1 := Block62720.hc1787711, hpExp := Block62720.hpExp787711, ht := by decide },
  { original := ⟨62849, by norm_num⟩, p := 787751, hp := Block62720.hp787751, r := 609320, t := 82788, hrt := by decide, hc1 := Block62720.hc1787751, hpExp := Block62720.hpExp787751, ht := by decide },
  { original := ⟨62850, by norm_num⟩, p := 787769, hp := Block62720.hp787769, r := 309129, t := 57254, hrt := by decide, hc1 := Block62720.hc1787769, hpExp := Block62720.hpExp787769, ht := by decide },
  { original := ⟨62851, by norm_num⟩, p := 787771, hp := Block62720.hp787771, r := 397031, t := 457119, hrt := by decide, hc1 := Block62720.hc1787771, hpExp := Block62720.hpExp787771, ht := by decide },
  { original := ⟨62852, by norm_num⟩, p := 787771, hp := Block62720.hp787771, r := 578716, t := 565954, hrt := by decide, hc1 := Block62720.hc1787771, hpExp := Block62720.hpExp787771, ht := by decide },
  { original := ⟨62853, by norm_num⟩, p := 787771, hp := Block62720.hp787771, r := 687723, t := 552469, hrt := by decide, hc1 := Block62720.hc1787771, hpExp := Block62720.hpExp787771, ht := by decide },
  { original := ⟨62854, by norm_num⟩, p := 787783, hp := Block62720.hp787783, r := 516954, t := 170020, hrt := by decide, hc1 := Block62720.hc1787783, hpExp := Block62720.hpExp787783, ht := by decide },
  { original := ⟨62855, by norm_num⟩, p := 787793, hp := Block62720.hp787793, r := 562485, t := 636962, hrt := by decide, hc1 := Block62720.hc1787793, hpExp := Block62720.hpExp787793, ht := by decide },
  { original := ⟨62856, by norm_num⟩, p := 787807, hp := Block62720.hp787807, r := 300615, t := 388979, hrt := by decide, hc1 := Block62720.hc1787807, hpExp := Block62720.hpExp787807, ht := by decide },
  { original := ⟨62857, by norm_num⟩, p := 787811, hp := Block62720.hp787811, r := 194471, t := 481209, hrt := by decide, hc1 := Block62720.hc1787811, hpExp := Block62720.hpExp787811, ht := by decide },
  { original := ⟨62858, by norm_num⟩, p := 787837, hp := Block62720.hp787837, r := 453998, t := 786579, hrt := by decide, hc1 := Block62720.hc1787837, hpExp := Block62720.hpExp787837, ht := by decide },
  { original := ⟨62859, by norm_num⟩, p := 787879, hp := Block62720.hp787879, r := 684139, t := 384071, hrt := by decide, hc1 := Block62720.hc1787879, hpExp := Block62720.hpExp787879, ht := by decide },
  { original := ⟨62860, by norm_num⟩, p := 787907, hp := Block62720.hp787907, r := 89137, t := 57363, hrt := by decide, hc1 := Block62720.hc1787907, hpExp := Block62720.hpExp787907, ht := by decide },
  { original := ⟨62861, by norm_num⟩, p := 787907, hp := Block62720.hp787907, r := 617457, t := 652161, hrt := by decide, hc1 := Block62720.hc1787907, hpExp := Block62720.hpExp787907, ht := by decide },
  { original := ⟨62862, by norm_num⟩, p := 787907, hp := Block62720.hp787907, r := 649277, t := 78383, hrt := by decide, hc1 := Block62720.hc1787907, hpExp := Block62720.hpExp787907, ht := by decide },
  { original := ⟨62863, by norm_num⟩, p := 787939, hp := Block62720.hp787939, r := 649298, t := 661318, hrt := by decide, hc1 := Block62720.hc1787939, hpExp := Block62720.hpExp787939, ht := by decide },
  { original := ⟨62864, by norm_num⟩, p := 787999, hp := Block62720.hp787999, r := 263311, t := 322059, hrt := by decide, hc1 := Block62720.hc1787999, hpExp := Block62720.hpExp787999, ht := by decide },
  { original := ⟨62865, by norm_num⟩, p := 788023, hp := Block62720.hp788023, r := 301650, t := 106561, hrt := by decide, hc1 := Block62720.hc1788023, hpExp := Block62720.hpExp788023, ht := by decide },
  { original := ⟨62866, by norm_num⟩, p := 788023, hp := Block62720.hp788023, r := 513628, t := 195151, hrt := by decide, hc1 := Block62720.hc1788023, hpExp := Block62720.hpExp788023, ht := by decide },
  { original := ⟨62867, by norm_num⟩, p := 788023, hp := Block62720.hp788023, r := 649030, t := 486311, hrt := by decide, hc1 := Block62720.hc1788023, hpExp := Block62720.hpExp788023, ht := by decide },
  { original := ⟨62868, by norm_num⟩, p := 788027, hp := Block62720.hp788027, r := 255562, t := 603226, hrt := by decide, hc1 := Block62720.hc1788027, hpExp := Block62720.hpExp788027, ht := by decide },
  { original := ⟨62869, by norm_num⟩, p := 788041, hp := Block62720.hp788041, r := 183872, t := 602566, hrt := by decide, hc1 := Block62720.hc1788041, hpExp := Block62720.hpExp788041, ht := by decide },
  { original := ⟨62870, by norm_num⟩, p := 788071, hp := Block62720.hp788071, r := 279793, t := 74482, hrt := by decide, hc1 := Block62720.hc1788071, hpExp := Block62720.hpExp788071, ht := by decide },
  { original := ⟨62871, by norm_num⟩, p := 788087, hp := Block62720.hp788087, r := 671668, t := 165192, hrt := by decide, hc1 := Block62720.hc1788087, hpExp := Block62720.hpExp788087, ht := by decide },
  { original := ⟨62872, by norm_num⟩, p := 788093, hp := Block62720.hp788093, r := 76318, t := 771268, hrt := by decide, hc1 := Block62720.hc1788093, hpExp := Block62720.hpExp788093, ht := by decide },
  { original := ⟨62873, by norm_num⟩, p := 788107, hp := Block62720.hp788107, r := 779986, t := 232308, hrt := by decide, hc1 := Block62720.hc1788107, hpExp := Block62720.hpExp788107, ht := by decide },
  { original := ⟨62874, by norm_num⟩, p := 788129, hp := Block62720.hp788129, r := 110828, t := 711146, hrt := by decide, hc1 := Block62720.hc1788129, hpExp := Block62720.hpExp788129, ht := by decide },
  { original := ⟨62875, by norm_num⟩, p := 788159, hp := Block62720.hp788159, r := 432403, t := 92039, hrt := by decide, hc1 := Block62720.hc1788159, hpExp := Block62720.hpExp788159, ht := by decide },
  { original := ⟨62876, by norm_num⟩, p := 788167, hp := Block62720.hp788167, r := 513514, t := 781160, hrt := by decide, hc1 := Block62720.hc1788167, hpExp := Block62720.hpExp788167, ht := by decide },
  { original := ⟨62877, by norm_num⟩, p := 788173, hp := Block62720.hp788173, r := 276759, t := 400466, hrt := by decide, hc1 := Block62720.hc1788173, hpExp := Block62720.hpExp788173, ht := by decide },
  { original := ⟨62878, by norm_num⟩, p := 788213, hp := Block62720.hp788213, r := 242133, t := 697697, hrt := by decide, hc1 := Block62720.hc1788213, hpExp := Block62720.hpExp788213, ht := by decide },
  { original := ⟨62879, by norm_num⟩, p := 788213, hp := Block62720.hp788213, r := 718327, t := 124908, hrt := by decide, hc1 := Block62720.hc1788213, hpExp := Block62720.hpExp788213, ht := by decide },
  { original := ⟨62880, by norm_num⟩, p := 788213, hp := Block62720.hp788213, r := 751081, t := 753821, hrt := by decide, hc1 := Block62720.hc1788213, hpExp := Block62720.hpExp788213, ht := by decide },
  { original := ⟨62881, by norm_num⟩, p := 788261, hp := Block62720.hp788261, r := 176497, t := 153575, hrt := by decide, hc1 := Block62720.hc1788261, hpExp := Block62720.hpExp788261, ht := by decide },
  { original := ⟨62882, by norm_num⟩, p := 788287, hp := Block62720.hp788287, r := 394544, t := 604816, hrt := by decide, hc1 := Block62720.hc1788287, hpExp := Block62720.hpExp788287, ht := by decide },
  { original := ⟨62883, by norm_num⟩, p := 788309, hp := Block62720.hp788309, r := 496431, t := 675827, hrt := by decide, hc1 := Block62720.hc1788309, hpExp := Block62720.hpExp788309, ht := by decide },
  { original := ⟨62884, by norm_num⟩, p := 788317, hp := Block62720.hp788317, r := 271878, t := 550536, hrt := by decide, hc1 := Block62720.hc1788317, hpExp := Block62720.hpExp788317, ht := by decide },
  { original := ⟨62885, by norm_num⟩, p := 788321, hp := Block62720.hp788321, r := 162582, t := 753770, hrt := by decide, hc1 := Block62720.hc1788321, hpExp := Block62720.hpExp788321, ht := by decide },
  { original := ⟨62886, by norm_num⟩, p := 788351, hp := Block62720.hp788351, r := 592424, t := 210378, hrt := by decide, hc1 := Block62720.hc1788351, hpExp := Block62720.hpExp788351, ht := by decide },
  { original := ⟨62887, by norm_num⟩, p := 788353, hp := Block62720.hp788353, r := 480267, t := 754463, hrt := by decide, hc1 := Block62720.hc1788353, hpExp := Block62720.hpExp788353, ht := by decide },
  { original := ⟨62888, by norm_num⟩, p := 788363, hp := Block62720.hp788363, r := 60414, t := 521782, hrt := by decide, hc1 := Block62720.hc1788363, hpExp := Block62720.hpExp788363, ht := by decide },
  { original := ⟨62889, by norm_num⟩, p := 788369, hp := Block62720.hp788369, r := 307135, t := 356581, hrt := by decide, hc1 := Block62720.hc1788369, hpExp := Block62720.hpExp788369, ht := by decide },
  { original := ⟨62890, by norm_num⟩, p := 788369, hp := Block62720.hp788369, r := 441390, t := 310370, hrt := by decide, hc1 := Block62720.hc1788369, hpExp := Block62720.hpExp788369, ht := by decide },
  { original := ⟨62891, by norm_num⟩, p := 788369, hp := Block62720.hp788369, r := 658558, t := 121418, hrt := by decide, hc1 := Block62720.hc1788369, hpExp := Block62720.hpExp788369, ht := by decide },
  { original := ⟨62892, by norm_num⟩, p := 788377, hp := Block62720.hp788377, r := 2248, t := 159444, hrt := by decide, hc1 := Block62720.hc1788377, hpExp := Block62720.hpExp788377, ht := by decide },
  { original := ⟨62893, by norm_num⟩, p := 788383, hp := Block62720.hp788383, r := 431512, t := 299875, hrt := by decide, hc1 := Block62720.hc1788383, hpExp := Block62720.hpExp788383, ht := by decide },
  { original := ⟨62894, by norm_num⟩, p := 788387, hp := Block62720.hp788387, r := 506639, t := 585461, hrt := by decide, hc1 := Block62720.hc1788387, hpExp := Block62720.hpExp788387, ht := by decide },
  { original := ⟨62895, by norm_num⟩, p := 788399, hp := Block62720.hp788399, r := 114182, t := 152898, hrt := by decide, hc1 := Block62720.hc1788399, hpExp := Block62720.hpExp788399, ht := by decide },
  { original := ⟨62896, by norm_num⟩, p := 788429, hp := Block62720.hp788429, r := 763422, t := 750908, hrt := by decide, hc1 := Block62720.hc1788429, hpExp := Block62720.hpExp788429, ht := by decide },
  { original := ⟨62897, by norm_num⟩, p := 788449, hp := Block62720.hp788449, r := 281748, t := 558396, hrt := by decide, hc1 := Block62720.hc1788449, hpExp := Block62720.hpExp788449, ht := by decide },
  { original := ⟨62898, by norm_num⟩, p := 788479, hp := Block62720.hp788479, r := 174500, t := 639148, hrt := by decide, hc1 := Block62720.hc1788479, hpExp := Block62720.hpExp788479, ht := by decide },
  { original := ⟨62899, by norm_num⟩, p := 788497, hp := Block62720.hp788497, r := 507694, t := 321848, hrt := by decide, hc1 := Block62720.hc1788497, hpExp := Block62720.hpExp788497, ht := by decide },
  { original := ⟨62900, by norm_num⟩, p := 788521, hp := Block62720.hp788521, r := 730644, t := 280368, hrt := by decide, hc1 := Block62720.hc1788521, hpExp := Block62720.hpExp788521, ht := by decide },
  { original := ⟨62901, by norm_num⟩, p := 788527, hp := Block62720.hp788527, r := 29531, t := 124682, hrt := by decide, hc1 := Block62720.hc1788527, hpExp := Block62720.hpExp788527, ht := by decide },
  { original := ⟨62902, by norm_num⟩, p := 788537, hp := Block62720.hp788537, r := 249772, t := 220811, hrt := by decide, hc1 := Block62720.hc1788537, hpExp := Block62720.hpExp788537, ht := by decide },
  { original := ⟨62903, by norm_num⟩, p := 788537, hp := Block62720.hp788537, r := 387649, t := 249462, hrt := by decide, hc1 := Block62720.hc1788537, hpExp := Block62720.hpExp788537, ht := by decide },
  { original := ⟨62904, by norm_num⟩, p := 788537, hp := Block62720.hp788537, r := 602711, t := 318264, hrt := by decide, hc1 := Block62720.hc1788537, hpExp := Block62720.hpExp788537, ht := by decide },
  { original := ⟨62905, by norm_num⟩, p := 788549, hp := Block62720.hp788549, r := 704395, t := 169732, hrt := by decide, hc1 := Block62720.hc1788549, hpExp := Block62720.hpExp788549, ht := by decide },
  { original := ⟨62906, by norm_num⟩, p := 788561, hp := Block62720.hp788561, r := 210209, t := 518140, hrt := by decide, hc1 := Block62720.hc1788561, hpExp := Block62720.hpExp788561, ht := by decide },
  { original := ⟨62907, by norm_num⟩, p := 788569, hp := Block62720.hp788569, r := 525605, t := 21129, hrt := by decide, hc1 := Block62720.hc1788569, hpExp := Block62720.hpExp788569, ht := by decide },
  { original := ⟨62908, by norm_num⟩, p := 788621, hp := Block62720.hp788621, r := 13188, t := 691523, hrt := by decide, hc1 := Block62720.hc1788621, hpExp := Block62720.hpExp788621, ht := by decide },
  { original := ⟨62909, by norm_num⟩, p := 788621, hp := Block62720.hp788621, r := 654293, t := 332137, hrt := by decide, hc1 := Block62720.hc1788621, hpExp := Block62720.hpExp788621, ht := by decide },
  { original := ⟨62910, by norm_num⟩, p := 788621, hp := Block62720.hp788621, r := 718207, t := 553582, hrt := by decide, hc1 := Block62720.hc1788621, hpExp := Block62720.hpExp788621, ht := by decide },
  { original := ⟨62911, by norm_num⟩, p := 788651, hp := Block62720.hp788651, r := 109111, t := 731775, hrt := by decide, hc1 := Block62720.hc1788651, hpExp := Block62720.hpExp788651, ht := by decide },
  { original := ⟨62912, by norm_num⟩, p := 788659, hp := Block62720.hp788659, r := 216480, t := 654022, hrt := by decide, hc1 := Block62720.hc1788659, hpExp := Block62720.hpExp788659, ht := by decide },
  { original := ⟨62913, by norm_num⟩, p := 788677, hp := Block62720.hp788677, r := 445165, t := 129760, hrt := by decide, hc1 := Block62720.hc1788677, hpExp := Block62720.hpExp788677, ht := by decide },
  { original := ⟨62914, by norm_num⟩, p := 788687, hp := Block62720.hp788687, r := 468732, t := 251806, hrt := by decide, hc1 := Block62720.hc1788687, hpExp := Block62720.hpExp788687, ht := by decide },
  { original := ⟨62915, by norm_num⟩, p := 788701, hp := Block62720.hp788701, r := 760285, t := 633415, hrt := by decide, hc1 := Block62720.hc1788701, hpExp := Block62720.hpExp788701, ht := by decide },
  { original := ⟨62916, by norm_num⟩, p := 788719, hp := Block62720.hp788719, r := 467067, t := 85953, hrt := by decide, hc1 := Block62720.hc1788719, hpExp := Block62720.hpExp788719, ht := by decide },
  { original := ⟨62917, by norm_num⟩, p := 788761, hp := Block62720.hp788761, r := 752848, t := 253334, hrt := by decide, hc1 := Block62720.hc1788761, hpExp := Block62720.hpExp788761, ht := by decide },
  { original := ⟨62918, by norm_num⟩, p := 788779, hp := Block62720.hp788779, r := 786079, t := 366686, hrt := by decide, hc1 := Block62720.hc1788779, hpExp := Block62720.hpExp788779, ht := by decide },
  { original := ⟨62919, by norm_num⟩, p := 788813, hp := Block62720.hp788813, r := 328539, t := 776010, hrt := by decide, hc1 := Block62720.hc1788813, hpExp := Block62720.hpExp788813, ht := by decide },
  { original := ⟨62920, by norm_num⟩, p := 788869, hp := Block62720.hp788869, r := 250592, t := 112796, hrt := by decide, hc1 := Block62720.hc1788869, hpExp := Block62720.hpExp788869, ht := by decide },
  { original := ⟨62921, by norm_num⟩, p := 788873, hp := Block62720.hp788873, r := 29506, t := 642925, hrt := by decide, hc1 := Block62720.hc1788873, hpExp := Block62720.hpExp788873, ht := by decide },
  { original := ⟨62922, by norm_num⟩, p := 788873, hp := Block62720.hp788873, r := 291154, t := 441288, hrt := by decide, hc1 := Block62720.hc1788873, hpExp := Block62720.hpExp788873, ht := by decide },
  { original := ⟨62923, by norm_num⟩, p := 788873, hp := Block62720.hp788873, r := 616609, t := 493533, hrt := by decide, hc1 := Block62720.hc1788873, hpExp := Block62720.hpExp788873, ht := by decide },
  { original := ⟨62924, by norm_num⟩, p := 788897, hp := Block62720.hp788897, r := 220231, t := 436036, hrt := by decide, hc1 := Block62720.hc1788897, hpExp := Block62720.hpExp788897, ht := by decide },
  { original := ⟨62925, by norm_num⟩, p := 788897, hp := Block62720.hp788897, r := 255111, t := 651584, hrt := by decide, hc1 := Block62720.hc1788897, hpExp := Block62720.hpExp788897, ht := by decide },
  { original := ⟨62926, by norm_num⟩, p := 788897, hp := Block62720.hp788897, r := 379577, t := 490174, hrt := by decide, hc1 := Block62720.hc1788897, hpExp := Block62720.hpExp788897, ht := by decide },
  { original := ⟨62927, by norm_num⟩, p := 788903, hp := Block62720.hp788903, r := 599118, t := 731942, hrt := by decide, hc1 := Block62720.hc1788903, hpExp := Block62720.hpExp788903, ht := by decide },
  { original := ⟨62928, by norm_num⟩, p := 788927, hp := Block62720.hp788927, r := 152032, t := 107899, hrt := by decide, hc1 := Block62720.hc1788927, hpExp := Block62720.hpExp788927, ht := by decide },
  { original := ⟨62929, by norm_num⟩, p := 788933, hp := Block62720.hp788933, r := 346160, t := 347352, hrt := by decide, hc1 := Block62720.hc1788933, hpExp := Block62720.hpExp788933, ht := by decide },
  { original := ⟨62930, by norm_num⟩, p := 788941, hp := Block62720.hp788941, r := 225497, t := 10404, hrt := by decide, hc1 := Block62720.hc1788941, hpExp := Block62720.hpExp788941, ht := by decide },
  { original := ⟨62931, by norm_num⟩, p := 788941, hp := Block62720.hp788941, r := 447113, t := 510052, hrt := by decide, hc1 := Block62720.hc1788941, hpExp := Block62720.hpExp788941, ht := by decide },
  { original := ⟨62932, by norm_num⟩, p := 788941, hp := Block62720.hp788941, r := 504309, t := 268485, hrt := by decide, hc1 := Block62720.hc1788941, hpExp := Block62720.hpExp788941, ht := by decide },
  { original := ⟨62933, by norm_num⟩, p := 788947, hp := Block62720.hp788947, r := 494650, t := 414776, hrt := by decide, hc1 := Block62720.hc1788947, hpExp := Block62720.hpExp788947, ht := by decide },
  { original := ⟨62934, by norm_num⟩, p := 788959, hp := Block62720.hp788959, r := 674595, t := 354710, hrt := by decide, hc1 := Block62720.hc1788959, hpExp := Block62720.hpExp788959, ht := by decide },
  { original := ⟨62935, by norm_num⟩, p := 788971, hp := Block62720.hp788971, r := 784964, t := 662623, hrt := by decide, hc1 := Block62720.hc1788971, hpExp := Block62720.hpExp788971, ht := by decide },
  { original := ⟨62936, by norm_num⟩, p := 788993, hp := Block62720.hp788993, r := 27027, t := 785420, hrt := by decide, hc1 := Block62720.hc1788993, hpExp := Block62720.hpExp788993, ht := by decide },
  { original := ⟨62937, by norm_num⟩, p := 788999, hp := Block62720.hp788999, r := 541160, t := 412548, hrt := by decide, hc1 := Block62720.hc1788999, hpExp := Block62720.hpExp788999, ht := by decide },
  { original := ⟨62938, by norm_num⟩, p := 789001, hp := Block62720.hp789001, r := 183682, t := 563369, hrt := by decide, hc1 := Block62720.hc1789001, hpExp := Block62720.hpExp789001, ht := by decide },
  { original := ⟨62939, by norm_num⟩, p := 789001, hp := Block62720.hp789001, r := 191799, t := 674324, hrt := by decide, hc1 := Block62720.hc1789001, hpExp := Block62720.hpExp789001, ht := by decide },
  { original := ⟨62940, by norm_num⟩, p := 789001, hp := Block62720.hp789001, r := 301264, t := 340309, hrt := by decide, hc1 := Block62720.hc1789001, hpExp := Block62720.hpExp789001, ht := by decide },
  { original := ⟨62941, by norm_num⟩, p := 789017, hp := Block62720.hp789017, r := 180773, t := 293787, hrt := by decide, hc1 := Block62720.hc1789017, hpExp := Block62720.hpExp789017, ht := by decide },
  { original := ⟨62942, by norm_num⟩, p := 789029, hp := Block62720.hp789029, r := 164083, t := 393116, hrt := by decide, hc1 := Block62720.hc1789029, hpExp := Block62720.hpExp789029, ht := by decide },
  { original := ⟨62943, by norm_num⟩, p := 789067, hp := Block62720.hp789067, r := 32743, t := 581900, hrt := by decide, hc1 := Block62720.hc1789067, hpExp := Block62720.hpExp789067, ht := by decide },
  { original := ⟨62944, by norm_num⟩, p := 789067, hp := Block62720.hp789067, r := 38482, t := 40387, hrt := by decide, hc1 := Block62720.hc1789067, hpExp := Block62720.hpExp789067, ht := by decide },
  { original := ⟨62945, by norm_num⟩, p := 789067, hp := Block62720.hp789067, r := 654197, t := 166780, hrt := by decide, hc1 := Block62720.hc1789067, hpExp := Block62720.hpExp789067, ht := by decide },
  { original := ⟨62946, by norm_num⟩, p := 789077, hp := Block62720.hp789077, r := 217066, t := 291838, hrt := by decide, hc1 := Block62720.hc1789077, hpExp := Block62720.hpExp789077, ht := by decide },
  { original := ⟨62947, by norm_num⟩, p := 789077, hp := Block62720.hp789077, r := 516615, t := 408870, hrt := by decide, hc1 := Block62720.hc1789077, hpExp := Block62720.hpExp789077, ht := by decide },
  { original := ⟨62948, by norm_num⟩, p := 789077, hp := Block62720.hp789077, r := 720671, t := 88369, hrt := by decide, hc1 := Block62720.hc1789077, hpExp := Block62720.hpExp789077, ht := by decide },
  { original := ⟨62949, by norm_num⟩, p := 789091, hp := Block62720.hp789091, r := 281764, t := 195571, hrt := by decide, hc1 := Block62720.hc1789091, hpExp := Block62720.hpExp789091, ht := by decide },
  { original := ⟨62950, by norm_num⟩, p := 789091, hp := Block62720.hp789091, r := 648151, t := 404923, hrt := by decide, hc1 := Block62720.hc1789091, hpExp := Block62720.hpExp789091, ht := by decide },
  { original := ⟨62951, by norm_num⟩, p := 789091, hp := Block62720.hp789091, r := 747939, t := 188597, hrt := by decide, hc1 := Block62720.hc1789091, hpExp := Block62720.hpExp789091, ht := by decide },
  { original := ⟨62952, by norm_num⟩, p := 789097, hp := Block62720.hp789097, r := 148502, t := 708915, hrt := by decide, hc1 := Block62720.hc1789097, hpExp := Block62720.hpExp789097, ht := by decide },
  { original := ⟨62953, by norm_num⟩, p := 789109, hp := Block62720.hp789109, r := 631864, t := 671197, hrt := by decide, hc1 := Block62720.hc1789109, hpExp := Block62720.hpExp789109, ht := by decide },
  { original := ⟨62954, by norm_num⟩, p := 789109, hp := Block62720.hp789109, r := 645662, t := 700876, hrt := by decide, hc1 := Block62720.hc1789109, hpExp := Block62720.hpExp789109, ht := by decide },
  { original := ⟨62955, by norm_num⟩, p := 789109, hp := Block62720.hp789109, r := 709616, t := 206145, hrt := by decide, hc1 := Block62720.hc1789109, hpExp := Block62720.hpExp789109, ht := by decide },
  { original := ⟨62956, by norm_num⟩, p := 789137, hp := Block62720.hp789137, r := 636104, t := 694263, hrt := by decide, hc1 := Block62720.hc1789137, hpExp := Block62720.hpExp789137, ht := by decide },
  { original := ⟨62957, by norm_num⟩, p := 789149, hp := Block62720.hp789149, r := 159290, t := 616447, hrt := by decide, hc1 := Block62720.hc1789149, hpExp := Block62720.hpExp789149, ht := by decide },
  { original := ⟨62958, by norm_num⟩, p := 789149, hp := Block62720.hp789149, r := 396033, t := 359503, hrt := by decide, hc1 := Block62720.hc1789149, hpExp := Block62720.hpExp789149, ht := by decide },
  { original := ⟨62959, by norm_num⟩, p := 789149, hp := Block62720.hp789149, r := 756289, t := 602348, hrt := by decide, hc1 := Block62720.hc1789149, hpExp := Block62720.hpExp789149, ht := by decide },
  { original := ⟨62960, by norm_num⟩, p := 789181, hp := Block62720.hp789181, r := 395113, t := 581141, hrt := by decide, hc1 := Block62720.hc1789181, hpExp := Block62720.hpExp789181, ht := by decide },
  { original := ⟨62961, by norm_num⟩, p := 789221, hp := Block62720.hp789221, r := 731668, t := 383518, hrt := by decide, hc1 := Block62720.hc1789221, hpExp := Block62720.hpExp789221, ht := by decide },
  { original := ⟨62962, by norm_num⟩, p := 789227, hp := Block62720.hp789227, r := 139566, t := 663972, hrt := by decide, hc1 := Block62720.hc1789227, hpExp := Block62720.hpExp789227, ht := by decide },
  { original := ⟨62963, by norm_num⟩, p := 789227, hp := Block62720.hp789227, r := 350397, t := 137201, hrt := by decide, hc1 := Block62720.hc1789227, hpExp := Block62720.hpExp789227, ht := by decide },
  { original := ⟨62964, by norm_num⟩, p := 789227, hp := Block62720.hp789227, r := 609212, t := 777281, hrt := by decide, hc1 := Block62720.hc1789227, hpExp := Block62720.hpExp789227, ht := by decide },
  { original := ⟨62965, by norm_num⟩, p := 789251, hp := Block62720.hp789251, r := 318253, t := 560383, hrt := by decide, hc1 := Block62720.hc1789251, hpExp := Block62720.hpExp789251, ht := by decide },
  { original := ⟨62966, by norm_num⟩, p := 789311, hp := Block62720.hp789311, r := 371526, t := 781287, hrt := by decide, hc1 := Block62720.hc1789311, hpExp := Block62720.hpExp789311, ht := by decide },
  { original := ⟨62967, by norm_num⟩, p := 789323, hp := Block62720.hp789323, r := 596349, t := 200995, hrt := by decide, hc1 := Block62720.hc1789323, hpExp := Block62720.hpExp789323, ht := by decide },
  { original := ⟨62968, by norm_num⟩, p := 789331, hp := Block62720.hp789331, r := 110013, t := 401140, hrt := by decide, hc1 := Block62720.hc1789331, hpExp := Block62720.hpExp789331, ht := by decide },
  { original := ⟨62969, by norm_num⟩, p := 789331, hp := Block62720.hp789331, r := 200224, t := 202484, hrt := by decide, hc1 := Block62720.hc1789331, hpExp := Block62720.hpExp789331, ht := by decide },
  { original := ⟨62970, by norm_num⟩, p := 789331, hp := Block62720.hp789331, r := 317980, t := 185707, hrt := by decide, hc1 := Block62720.hc1789331, hpExp := Block62720.hpExp789331, ht := by decide },
  { original := ⟨62971, by norm_num⟩, p := 789343, hp := Block62720.hp789343, r := 370613, t := 737326, hrt := by decide, hc1 := Block62720.hc1789343, hpExp := Block62720.hpExp789343, ht := by decide },
  { original := ⟨62972, by norm_num⟩, p := 789367, hp := Block62720.hp789367, r := 736178, t := 558071, hrt := by decide, hc1 := Block62720.hc1789367, hpExp := Block62720.hpExp789367, ht := by decide },
  { original := ⟨62973, by norm_num⟩, p := 789377, hp := Block62720.hp789377, r := 136233, t := 644641, hrt := by decide, hc1 := Block62720.hc1789377, hpExp := Block62720.hpExp789377, ht := by decide },
  { original := ⟨62974, by norm_num⟩, p := 789377, hp := Block62720.hp789377, r := 551893, t := 698305, hrt := by decide, hc1 := Block62720.hc1789377, hpExp := Block62720.hpExp789377, ht := by decide },
  { original := ⟨62975, by norm_num⟩, p := 789377, hp := Block62720.hp789377, r := 687402, t := 235808, hrt := by decide, hc1 := Block62720.hc1789377, hpExp := Block62720.hpExp789377, ht := by decide },
  { original := ⟨62976, by norm_num⟩, p := 789389, hp := Block62720.hp789389, r := 57993, t := 25060, hrt := by decide, hc1 := Block62720.hc1789389, hpExp := Block62720.hpExp789389, ht := by decide },
  { original := ⟨62977, by norm_num⟩, p := 789389, hp := Block62720.hp789389, r := 295179, t := 324857, hrt := by decide, hc1 := Block62720.hc1789389, hpExp := Block62720.hpExp789389, ht := by decide },
  { original := ⟨62978, by norm_num⟩, p := 789389, hp := Block62720.hp789389, r := 779384, t := 439472, hrt := by decide, hc1 := Block62720.hc1789389, hpExp := Block62720.hpExp789389, ht := by decide },
  { original := ⟨62979, by norm_num⟩, p := 789391, hp := Block62720.hp789391, r := 694011, t := 22314, hrt := by decide, hc1 := Block62720.hc1789391, hpExp := Block62720.hpExp789391, ht := by decide },
  { original := ⟨62980, by norm_num⟩, p := 789391, hp := Block62720.hp789391, r := 716568, t := 730041, hrt := by decide, hc1 := Block62720.hc1789391, hpExp := Block62720.hpExp789391, ht := by decide },
  { original := ⟨62981, by norm_num⟩, p := 789391, hp := Block62720.hp789391, r := 733617, t := 37036, hrt := by decide, hc1 := Block62720.hc1789391, hpExp := Block62720.hpExp789391, ht := by decide },
  { original := ⟨62982, by norm_num⟩, p := 789419, hp := Block62720.hp789419, r := 162047, t := 77257, hrt := by decide, hc1 := Block62720.hc1789419, hpExp := Block62720.hpExp789419, ht := by decide },
  { original := ⟨62983, by norm_num⟩, p := 789473, hp := Block62720.hp789473, r := 305001, t := 348017, hrt := by decide, hc1 := Block62720.hc1789473, hpExp := Block62720.hpExp789473, ht := by decide },
  { original := ⟨62984, by norm_num⟩, p := 789493, hp := Block62720.hp789493, r := 360023, t := 362769, hrt := by decide, hc1 := Block62720.hc1789493, hpExp := Block62720.hpExp789493, ht := by decide },
  { original := ⟨62985, by norm_num⟩, p := 789493, hp := Block62720.hp789493, r := 665459, t := 257878, hrt := by decide, hc1 := Block62720.hc1789493, hpExp := Block62720.hpExp789493, ht := by decide },
  { original := ⟨62986, by norm_num⟩, p := 789493, hp := Block62720.hp789493, r := 725947, t := 168846, hrt := by decide, hc1 := Block62720.hc1789493, hpExp := Block62720.hpExp789493, ht := by decide },
  { original := ⟨62987, by norm_num⟩, p := 789533, hp := Block62720.hp789533, r := 205207, t := 678643, hrt := by decide, hc1 := Block62720.hc1789533, hpExp := Block62720.hpExp789533, ht := by decide },
  { original := ⟨62988, by norm_num⟩, p := 789557, hp := Block62720.hp789557, r := 458, t := 689430, hrt := by decide, hc1 := Block62720.hc1789557, hpExp := Block62720.hpExp789557, ht := by decide },
  { original := ⟨62989, by norm_num⟩, p := 789557, hp := Block62720.hp789557, r := 122880, t := 176543, hrt := by decide, hc1 := Block62720.hc1789557, hpExp := Block62720.hpExp789557, ht := by decide },
  { original := ⟨62990, by norm_num⟩, p := 789557, hp := Block62720.hp789557, r := 420137, t := 713141, hrt := by decide, hc1 := Block62720.hc1789557, hpExp := Block62720.hpExp789557, ht := by decide },
  { original := ⟨62991, by norm_num⟩, p := 789571, hp := Block62720.hp789571, r := 306950, t := 137658, hrt := by decide, hc1 := Block62720.hc1789571, hpExp := Block62720.hpExp789571, ht := by decide },
  { original := ⟨62992, by norm_num⟩, p := 789577, hp := Block62720.hp789577, r := 640470, t := 605018, hrt := by decide, hc1 := Block62720.hc1789577, hpExp := Block62720.hpExp789577, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime62720 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert62720 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert62720_original : CertSeq 62720 cert62720 := by intro i; fin_cases i <;> rfl

theorem cert62720_rawRoot (i : Fin 256) : rawEval (cert62720 i).p (cert62720 i).r = 0 := by
  exact cert_rawRoot (cert62720 i)

@[simp] theorem prime62720_absNorm (i : Fin 256) :
    (prime62720 i).asIdeal.absNorm = (cert62720 i).p := by
  simp [prime62720]

@[simp] theorem prime62720_inertiaDeg (i : Fin 256) :
    (prime62720 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime62720]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert62720_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert62720_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62720_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime62720_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
