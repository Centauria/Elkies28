import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block29696
theorem hp346963 : Nat.Prime 346963 := by norm_num
theorem hc1346963 : (K28Cubic.c1 : ZMod 346963) ≠ 0 := by decide
theorem hpExp346963 : ¬ 346963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 346963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347051 : Nat.Prime 347051 := by norm_num
theorem hc1347051 : (K28Cubic.c1 : ZMod 347051) ≠ 0 := by decide
theorem hpExp347051 : ¬ 347051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347057 : Nat.Prime 347057 := by norm_num
theorem hc1347057 : (K28Cubic.c1 : ZMod 347057) ≠ 0 := by decide
theorem hpExp347057 : ¬ 347057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347063 : Nat.Prime 347063 := by norm_num
theorem hc1347063 : (K28Cubic.c1 : ZMod 347063) ≠ 0 := by decide
theorem hpExp347063 : ¬ 347063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347099 : Nat.Prime 347099 := by norm_num
theorem hc1347099 : (K28Cubic.c1 : ZMod 347099) ≠ 0 := by decide
theorem hpExp347099 : ¬ 347099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347131 : Nat.Prime 347131 := by norm_num
theorem hc1347131 : (K28Cubic.c1 : ZMod 347131) ≠ 0 := by decide
theorem hpExp347131 : ¬ 347131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347143 : Nat.Prime 347143 := by norm_num
theorem hc1347143 : (K28Cubic.c1 : ZMod 347143) ≠ 0 := by decide
theorem hpExp347143 : ¬ 347143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347161 : Nat.Prime 347161 := by norm_num
theorem hc1347161 : (K28Cubic.c1 : ZMod 347161) ≠ 0 := by decide
theorem hpExp347161 : ¬ 347161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347167 : Nat.Prime 347167 := by norm_num
theorem hc1347167 : (K28Cubic.c1 : ZMod 347167) ≠ 0 := by decide
theorem hpExp347167 : ¬ 347167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347173 : Nat.Prime 347173 := by norm_num
theorem hc1347173 : (K28Cubic.c1 : ZMod 347173) ≠ 0 := by decide
theorem hpExp347173 : ¬ 347173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347177 : Nat.Prime 347177 := by norm_num
theorem hc1347177 : (K28Cubic.c1 : ZMod 347177) ≠ 0 := by decide
theorem hpExp347177 : ¬ 347177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347183 : Nat.Prime 347183 := by norm_num
theorem hc1347183 : (K28Cubic.c1 : ZMod 347183) ≠ 0 := by decide
theorem hpExp347183 : ¬ 347183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347201 : Nat.Prime 347201 := by norm_num
theorem hc1347201 : (K28Cubic.c1 : ZMod 347201) ≠ 0 := by decide
theorem hpExp347201 : ¬ 347201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347209 : Nat.Prime 347209 := by norm_num
theorem hc1347209 : (K28Cubic.c1 : ZMod 347209) ≠ 0 := by decide
theorem hpExp347209 : ¬ 347209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347227 : Nat.Prime 347227 := by norm_num
theorem hc1347227 : (K28Cubic.c1 : ZMod 347227) ≠ 0 := by decide
theorem hpExp347227 : ¬ 347227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347239 : Nat.Prime 347239 := by norm_num
theorem hc1347239 : (K28Cubic.c1 : ZMod 347239) ≠ 0 := by decide
theorem hpExp347239 : ¬ 347239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347251 : Nat.Prime 347251 := by norm_num
theorem hc1347251 : (K28Cubic.c1 : ZMod 347251) ≠ 0 := by decide
theorem hpExp347251 : ¬ 347251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347257 : Nat.Prime 347257 := by norm_num
theorem hc1347257 : (K28Cubic.c1 : ZMod 347257) ≠ 0 := by decide
theorem hpExp347257 : ¬ 347257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347297 : Nat.Prime 347297 := by norm_num
theorem hc1347297 : (K28Cubic.c1 : ZMod 347297) ≠ 0 := by decide
theorem hpExp347297 : ¬ 347297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347299 : Nat.Prime 347299 := by norm_num
theorem hc1347299 : (K28Cubic.c1 : ZMod 347299) ≠ 0 := by decide
theorem hpExp347299 : ¬ 347299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347317 : Nat.Prime 347317 := by norm_num
theorem hc1347317 : (K28Cubic.c1 : ZMod 347317) ≠ 0 := by decide
theorem hpExp347317 : ¬ 347317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347329 : Nat.Prime 347329 := by norm_num
theorem hc1347329 : (K28Cubic.c1 : ZMod 347329) ≠ 0 := by decide
theorem hpExp347329 : ¬ 347329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347341 : Nat.Prime 347341 := by norm_num
theorem hc1347341 : (K28Cubic.c1 : ZMod 347341) ≠ 0 := by decide
theorem hpExp347341 : ¬ 347341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347359 : Nat.Prime 347359 := by norm_num
theorem hc1347359 : (K28Cubic.c1 : ZMod 347359) ≠ 0 := by decide
theorem hpExp347359 : ¬ 347359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347401 : Nat.Prime 347401 := by norm_num
theorem hc1347401 : (K28Cubic.c1 : ZMod 347401) ≠ 0 := by decide
theorem hpExp347401 : ¬ 347401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347411 : Nat.Prime 347411 := by norm_num
theorem hc1347411 : (K28Cubic.c1 : ZMod 347411) ≠ 0 := by decide
theorem hpExp347411 : ¬ 347411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347489 : Nat.Prime 347489 := by norm_num
theorem hc1347489 : (K28Cubic.c1 : ZMod 347489) ≠ 0 := by decide
theorem hpExp347489 : ¬ 347489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347509 : Nat.Prime 347509 := by norm_num
theorem hc1347509 : (K28Cubic.c1 : ZMod 347509) ≠ 0 := by decide
theorem hpExp347509 : ¬ 347509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347513 : Nat.Prime 347513 := by norm_num
theorem hc1347513 : (K28Cubic.c1 : ZMod 347513) ≠ 0 := by decide
theorem hpExp347513 : ¬ 347513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347519 : Nat.Prime 347519 := by norm_num
theorem hc1347519 : (K28Cubic.c1 : ZMod 347519) ≠ 0 := by decide
theorem hpExp347519 : ¬ 347519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347533 : Nat.Prime 347533 := by norm_num
theorem hc1347533 : (K28Cubic.c1 : ZMod 347533) ≠ 0 := by decide
theorem hpExp347533 : ¬ 347533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347539 : Nat.Prime 347539 := by norm_num
theorem hc1347539 : (K28Cubic.c1 : ZMod 347539) ≠ 0 := by decide
theorem hpExp347539 : ¬ 347539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347591 : Nat.Prime 347591 := by norm_num
theorem hc1347591 : (K28Cubic.c1 : ZMod 347591) ≠ 0 := by decide
theorem hpExp347591 : ¬ 347591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347629 : Nat.Prime 347629 := by norm_num
theorem hc1347629 : (K28Cubic.c1 : ZMod 347629) ≠ 0 := by decide
theorem hpExp347629 : ¬ 347629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347651 : Nat.Prime 347651 := by norm_num
theorem hc1347651 : (K28Cubic.c1 : ZMod 347651) ≠ 0 := by decide
theorem hpExp347651 : ¬ 347651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347707 : Nat.Prime 347707 := by norm_num
theorem hc1347707 : (K28Cubic.c1 : ZMod 347707) ≠ 0 := by decide
theorem hpExp347707 : ¬ 347707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347717 : Nat.Prime 347717 := by norm_num
theorem hc1347717 : (K28Cubic.c1 : ZMod 347717) ≠ 0 := by decide
theorem hpExp347717 : ¬ 347717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347729 : Nat.Prime 347729 := by norm_num
theorem hc1347729 : (K28Cubic.c1 : ZMod 347729) ≠ 0 := by decide
theorem hpExp347729 : ¬ 347729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347747 : Nat.Prime 347747 := by norm_num
theorem hc1347747 : (K28Cubic.c1 : ZMod 347747) ≠ 0 := by decide
theorem hpExp347747 : ¬ 347747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347771 : Nat.Prime 347771 := by norm_num
theorem hc1347771 : (K28Cubic.c1 : ZMod 347771) ≠ 0 := by decide
theorem hpExp347771 : ¬ 347771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347773 : Nat.Prime 347773 := by norm_num
theorem hc1347773 : (K28Cubic.c1 : ZMod 347773) ≠ 0 := by decide
theorem hpExp347773 : ¬ 347773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347779 : Nat.Prime 347779 := by norm_num
theorem hc1347779 : (K28Cubic.c1 : ZMod 347779) ≠ 0 := by decide
theorem hpExp347779 : ¬ 347779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347801 : Nat.Prime 347801 := by norm_num
theorem hc1347801 : (K28Cubic.c1 : ZMod 347801) ≠ 0 := by decide
theorem hpExp347801 : ¬ 347801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347821 : Nat.Prime 347821 := by norm_num
theorem hc1347821 : (K28Cubic.c1 : ZMod 347821) ≠ 0 := by decide
theorem hpExp347821 : ¬ 347821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347849 : Nat.Prime 347849 := by norm_num
theorem hc1347849 : (K28Cubic.c1 : ZMod 347849) ≠ 0 := by decide
theorem hpExp347849 : ¬ 347849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347873 : Nat.Prime 347873 := by norm_num
theorem hc1347873 : (K28Cubic.c1 : ZMod 347873) ≠ 0 := by decide
theorem hpExp347873 : ¬ 347873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347887 : Nat.Prime 347887 := by norm_num
theorem hc1347887 : (K28Cubic.c1 : ZMod 347887) ≠ 0 := by decide
theorem hpExp347887 : ¬ 347887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347891 : Nat.Prime 347891 := by norm_num
theorem hc1347891 : (K28Cubic.c1 : ZMod 347891) ≠ 0 := by decide
theorem hpExp347891 : ¬ 347891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347929 : Nat.Prime 347929 := by norm_num
theorem hc1347929 : (K28Cubic.c1 : ZMod 347929) ≠ 0 := by decide
theorem hpExp347929 : ¬ 347929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347933 : Nat.Prime 347933 := by norm_num
theorem hc1347933 : (K28Cubic.c1 : ZMod 347933) ≠ 0 := by decide
theorem hpExp347933 : ¬ 347933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347959 : Nat.Prime 347959 := by norm_num
theorem hc1347959 : (K28Cubic.c1 : ZMod 347959) ≠ 0 := by decide
theorem hpExp347959 : ¬ 347959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347969 : Nat.Prime 347969 := by norm_num
theorem hc1347969 : (K28Cubic.c1 : ZMod 347969) ≠ 0 := by decide
theorem hpExp347969 : ¬ 347969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347983 : Nat.Prime 347983 := by norm_num
theorem hc1347983 : (K28Cubic.c1 : ZMod 347983) ≠ 0 := by decide
theorem hpExp347983 : ¬ 347983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347987 : Nat.Prime 347987 := by norm_num
theorem hc1347987 : (K28Cubic.c1 : ZMod 347987) ≠ 0 := by decide
theorem hpExp347987 : ¬ 347987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347989 : Nat.Prime 347989 := by norm_num
theorem hc1347989 : (K28Cubic.c1 : ZMod 347989) ≠ 0 := by decide
theorem hpExp347989 : ¬ 347989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp347993 : Nat.Prime 347993 := by norm_num
theorem hc1347993 : (K28Cubic.c1 : ZMod 347993) ≠ 0 := by decide
theorem hpExp347993 : ¬ 347993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348011 : Nat.Prime 348011 := by norm_num
theorem hc1348011 : (K28Cubic.c1 : ZMod 348011) ≠ 0 := by decide
theorem hpExp348011 : ¬ 348011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348017 : Nat.Prime 348017 := by norm_num
theorem hc1348017 : (K28Cubic.c1 : ZMod 348017) ≠ 0 := by decide
theorem hpExp348017 : ¬ 348017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348031 : Nat.Prime 348031 := by norm_num
theorem hc1348031 : (K28Cubic.c1 : ZMod 348031) ≠ 0 := by decide
theorem hpExp348031 : ¬ 348031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348053 : Nat.Prime 348053 := by norm_num
theorem hc1348053 : (K28Cubic.c1 : ZMod 348053) ≠ 0 := by decide
theorem hpExp348053 : ¬ 348053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348077 : Nat.Prime 348077 := by norm_num
theorem hc1348077 : (K28Cubic.c1 : ZMod 348077) ≠ 0 := by decide
theorem hpExp348077 : ¬ 348077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348097 : Nat.Prime 348097 := by norm_num
theorem hc1348097 : (K28Cubic.c1 : ZMod 348097) ≠ 0 := by decide
theorem hpExp348097 : ¬ 348097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348149 : Nat.Prime 348149 := by norm_num
theorem hc1348149 : (K28Cubic.c1 : ZMod 348149) ≠ 0 := by decide
theorem hpExp348149 : ¬ 348149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348181 : Nat.Prime 348181 := by norm_num
theorem hc1348181 : (K28Cubic.c1 : ZMod 348181) ≠ 0 := by decide
theorem hpExp348181 : ¬ 348181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348191 : Nat.Prime 348191 := by norm_num
theorem hc1348191 : (K28Cubic.c1 : ZMod 348191) ≠ 0 := by decide
theorem hpExp348191 : ¬ 348191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348209 : Nat.Prime 348209 := by norm_num
theorem hc1348209 : (K28Cubic.c1 : ZMod 348209) ≠ 0 := by decide
theorem hpExp348209 : ¬ 348209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348221 : Nat.Prime 348221 := by norm_num
theorem hc1348221 : (K28Cubic.c1 : ZMod 348221) ≠ 0 := by decide
theorem hpExp348221 : ¬ 348221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348241 : Nat.Prime 348241 := by norm_num
theorem hc1348241 : (K28Cubic.c1 : ZMod 348241) ≠ 0 := by decide
theorem hpExp348241 : ¬ 348241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348247 : Nat.Prime 348247 := by norm_num
theorem hc1348247 : (K28Cubic.c1 : ZMod 348247) ≠ 0 := by decide
theorem hpExp348247 : ¬ 348247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348253 : Nat.Prime 348253 := by norm_num
theorem hc1348253 : (K28Cubic.c1 : ZMod 348253) ≠ 0 := by decide
theorem hpExp348253 : ¬ 348253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348259 : Nat.Prime 348259 := by norm_num
theorem hc1348259 : (K28Cubic.c1 : ZMod 348259) ≠ 0 := by decide
theorem hpExp348259 : ¬ 348259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348269 : Nat.Prime 348269 := by norm_num
theorem hc1348269 : (K28Cubic.c1 : ZMod 348269) ≠ 0 := by decide
theorem hpExp348269 : ¬ 348269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348287 : Nat.Prime 348287 := by norm_num
theorem hc1348287 : (K28Cubic.c1 : ZMod 348287) ≠ 0 := by decide
theorem hpExp348287 : ¬ 348287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348307 : Nat.Prime 348307 := by norm_num
theorem hc1348307 : (K28Cubic.c1 : ZMod 348307) ≠ 0 := by decide
theorem hpExp348307 : ¬ 348307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348353 : Nat.Prime 348353 := by norm_num
theorem hc1348353 : (K28Cubic.c1 : ZMod 348353) ≠ 0 := by decide
theorem hpExp348353 : ¬ 348353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348367 : Nat.Prime 348367 := by norm_num
theorem hc1348367 : (K28Cubic.c1 : ZMod 348367) ≠ 0 := by decide
theorem hpExp348367 : ¬ 348367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348389 : Nat.Prime 348389 := by norm_num
theorem hc1348389 : (K28Cubic.c1 : ZMod 348389) ≠ 0 := by decide
theorem hpExp348389 : ¬ 348389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348407 : Nat.Prime 348407 := by norm_num
theorem hc1348407 : (K28Cubic.c1 : ZMod 348407) ≠ 0 := by decide
theorem hpExp348407 : ¬ 348407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348421 : Nat.Prime 348421 := by norm_num
theorem hc1348421 : (K28Cubic.c1 : ZMod 348421) ≠ 0 := by decide
theorem hpExp348421 : ¬ 348421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348431 : Nat.Prime 348431 := by norm_num
theorem hc1348431 : (K28Cubic.c1 : ZMod 348431) ≠ 0 := by decide
theorem hpExp348431 : ¬ 348431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348433 : Nat.Prime 348433 := by norm_num
theorem hc1348433 : (K28Cubic.c1 : ZMod 348433) ≠ 0 := by decide
theorem hpExp348433 : ¬ 348433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348437 : Nat.Prime 348437 := by norm_num
theorem hc1348437 : (K28Cubic.c1 : ZMod 348437) ≠ 0 := by decide
theorem hpExp348437 : ¬ 348437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348457 : Nat.Prime 348457 := by norm_num
theorem hc1348457 : (K28Cubic.c1 : ZMod 348457) ≠ 0 := by decide
theorem hpExp348457 : ¬ 348457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348463 : Nat.Prime 348463 := by norm_num
theorem hc1348463 : (K28Cubic.c1 : ZMod 348463) ≠ 0 := by decide
theorem hpExp348463 : ¬ 348463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348527 : Nat.Prime 348527 := by norm_num
theorem hc1348527 : (K28Cubic.c1 : ZMod 348527) ≠ 0 := by decide
theorem hpExp348527 : ¬ 348527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348547 : Nat.Prime 348547 := by norm_num
theorem hc1348547 : (K28Cubic.c1 : ZMod 348547) ≠ 0 := by decide
theorem hpExp348547 : ¬ 348547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348553 : Nat.Prime 348553 := by norm_num
theorem hc1348553 : (K28Cubic.c1 : ZMod 348553) ≠ 0 := by decide
theorem hpExp348553 : ¬ 348553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348559 : Nat.Prime 348559 := by norm_num
theorem hc1348559 : (K28Cubic.c1 : ZMod 348559) ≠ 0 := by decide
theorem hpExp348559 : ¬ 348559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348571 : Nat.Prime 348571 := by norm_num
theorem hc1348571 : (K28Cubic.c1 : ZMod 348571) ≠ 0 := by decide
theorem hpExp348571 : ¬ 348571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348583 : Nat.Prime 348583 := by norm_num
theorem hc1348583 : (K28Cubic.c1 : ZMod 348583) ≠ 0 := by decide
theorem hpExp348583 : ¬ 348583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348617 : Nat.Prime 348617 := by norm_num
theorem hc1348617 : (K28Cubic.c1 : ZMod 348617) ≠ 0 := by decide
theorem hpExp348617 : ¬ 348617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348629 : Nat.Prime 348629 := by norm_num
theorem hc1348629 : (K28Cubic.c1 : ZMod 348629) ≠ 0 := by decide
theorem hpExp348629 : ¬ 348629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348637 : Nat.Prime 348637 := by norm_num
theorem hc1348637 : (K28Cubic.c1 : ZMod 348637) ≠ 0 := by decide
theorem hpExp348637 : ¬ 348637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348643 : Nat.Prime 348643 := by norm_num
theorem hc1348643 : (K28Cubic.c1 : ZMod 348643) ≠ 0 := by decide
theorem hpExp348643 : ¬ 348643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348671 : Nat.Prime 348671 := by norm_num
theorem hc1348671 : (K28Cubic.c1 : ZMod 348671) ≠ 0 := by decide
theorem hpExp348671 : ¬ 348671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348709 : Nat.Prime 348709 := by norm_num
theorem hc1348709 : (K28Cubic.c1 : ZMod 348709) ≠ 0 := by decide
theorem hpExp348709 : ¬ 348709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348731 : Nat.Prime 348731 := by norm_num
theorem hc1348731 : (K28Cubic.c1 : ZMod 348731) ≠ 0 := by decide
theorem hpExp348731 : ¬ 348731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348739 : Nat.Prime 348739 := by norm_num
theorem hc1348739 : (K28Cubic.c1 : ZMod 348739) ≠ 0 := by decide
theorem hpExp348739 : ¬ 348739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348763 : Nat.Prime 348763 := by norm_num
theorem hc1348763 : (K28Cubic.c1 : ZMod 348763) ≠ 0 := by decide
theorem hpExp348763 : ¬ 348763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348769 : Nat.Prime 348769 := by norm_num
theorem hc1348769 : (K28Cubic.c1 : ZMod 348769) ≠ 0 := by decide
theorem hpExp348769 : ¬ 348769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348779 : Nat.Prime 348779 := by norm_num
theorem hc1348779 : (K28Cubic.c1 : ZMod 348779) ≠ 0 := by decide
theorem hpExp348779 : ¬ 348779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348811 : Nat.Prime 348811 := by norm_num
theorem hc1348811 : (K28Cubic.c1 : ZMod 348811) ≠ 0 := by decide
theorem hpExp348811 : ¬ 348811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348827 : Nat.Prime 348827 := by norm_num
theorem hc1348827 : (K28Cubic.c1 : ZMod 348827) ≠ 0 := by decide
theorem hpExp348827 : ¬ 348827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348833 : Nat.Prime 348833 := by norm_num
theorem hc1348833 : (K28Cubic.c1 : ZMod 348833) ≠ 0 := by decide
theorem hpExp348833 : ¬ 348833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348839 : Nat.Prime 348839 := by norm_num
theorem hc1348839 : (K28Cubic.c1 : ZMod 348839) ≠ 0 := by decide
theorem hpExp348839 : ¬ 348839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348883 : Nat.Prime 348883 := by norm_num
theorem hc1348883 : (K28Cubic.c1 : ZMod 348883) ≠ 0 := by decide
theorem hpExp348883 : ¬ 348883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348911 : Nat.Prime 348911 := by norm_num
theorem hc1348911 : (K28Cubic.c1 : ZMod 348911) ≠ 0 := by decide
theorem hpExp348911 : ¬ 348911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348923 : Nat.Prime 348923 := by norm_num
theorem hc1348923 : (K28Cubic.c1 : ZMod 348923) ≠ 0 := by decide
theorem hpExp348923 : ¬ 348923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp348989 : Nat.Prime 348989 := by norm_num
theorem hc1348989 : (K28Cubic.c1 : ZMod 348989) ≠ 0 := by decide
theorem hpExp348989 : ¬ 348989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 348989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349007 : Nat.Prime 349007 := by norm_num
theorem hc1349007 : (K28Cubic.c1 : ZMod 349007) ≠ 0 := by decide
theorem hpExp349007 : ¬ 349007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349039 : Nat.Prime 349039 := by norm_num
theorem hc1349039 : (K28Cubic.c1 : ZMod 349039) ≠ 0 := by decide
theorem hpExp349039 : ¬ 349039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349051 : Nat.Prime 349051 := by norm_num
theorem hc1349051 : (K28Cubic.c1 : ZMod 349051) ≠ 0 := by decide
theorem hpExp349051 : ¬ 349051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349079 : Nat.Prime 349079 := by norm_num
theorem hc1349079 : (K28Cubic.c1 : ZMod 349079) ≠ 0 := by decide
theorem hpExp349079 : ¬ 349079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349081 : Nat.Prime 349081 := by norm_num
theorem hc1349081 : (K28Cubic.c1 : ZMod 349081) ≠ 0 := by decide
theorem hpExp349081 : ¬ 349081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349099 : Nat.Prime 349099 := by norm_num
theorem hc1349099 : (K28Cubic.c1 : ZMod 349099) ≠ 0 := by decide
theorem hpExp349099 : ¬ 349099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349121 : Nat.Prime 349121 := by norm_num
theorem hc1349121 : (K28Cubic.c1 : ZMod 349121) ≠ 0 := by decide
theorem hpExp349121 : ¬ 349121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349133 : Nat.Prime 349133 := by norm_num
theorem hc1349133 : (K28Cubic.c1 : ZMod 349133) ≠ 0 := by decide
theorem hpExp349133 : ¬ 349133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349171 : Nat.Prime 349171 := by norm_num
theorem hc1349171 : (K28Cubic.c1 : ZMod 349171) ≠ 0 := by decide
theorem hpExp349171 : ¬ 349171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349177 : Nat.Prime 349177 := by norm_num
theorem hc1349177 : (K28Cubic.c1 : ZMod 349177) ≠ 0 := by decide
theorem hpExp349177 : ¬ 349177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349183 : Nat.Prime 349183 := by norm_num
theorem hc1349183 : (K28Cubic.c1 : ZMod 349183) ≠ 0 := by decide
theorem hpExp349183 : ¬ 349183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349187 : Nat.Prime 349187 := by norm_num
theorem hc1349187 : (K28Cubic.c1 : ZMod 349187) ≠ 0 := by decide
theorem hpExp349187 : ¬ 349187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349199 : Nat.Prime 349199 := by norm_num
theorem hc1349199 : (K28Cubic.c1 : ZMod 349199) ≠ 0 := by decide
theorem hpExp349199 : ¬ 349199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349207 : Nat.Prime 349207 := by norm_num
theorem hc1349207 : (K28Cubic.c1 : ZMod 349207) ≠ 0 := by decide
theorem hpExp349207 : ¬ 349207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349211 : Nat.Prime 349211 := by norm_num
theorem hc1349211 : (K28Cubic.c1 : ZMod 349211) ≠ 0 := by decide
theorem hpExp349211 : ¬ 349211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349241 : Nat.Prime 349241 := by norm_num
theorem hc1349241 : (K28Cubic.c1 : ZMod 349241) ≠ 0 := by decide
theorem hpExp349241 : ¬ 349241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349291 : Nat.Prime 349291 := by norm_num
theorem hc1349291 : (K28Cubic.c1 : ZMod 349291) ≠ 0 := by decide
theorem hpExp349291 : ¬ 349291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349303 : Nat.Prime 349303 := by norm_num
theorem hc1349303 : (K28Cubic.c1 : ZMod 349303) ≠ 0 := by decide
theorem hpExp349303 : ¬ 349303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349313 : Nat.Prime 349313 := by norm_num
theorem hc1349313 : (K28Cubic.c1 : ZMod 349313) ≠ 0 := by decide
theorem hpExp349313 : ¬ 349313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349331 : Nat.Prime 349331 := by norm_num
theorem hc1349331 : (K28Cubic.c1 : ZMod 349331) ≠ 0 := by decide
theorem hpExp349331 : ¬ 349331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349337 : Nat.Prime 349337 := by norm_num
theorem hc1349337 : (K28Cubic.c1 : ZMod 349337) ≠ 0 := by decide
theorem hpExp349337 : ¬ 349337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349343 : Nat.Prime 349343 := by norm_num
theorem hc1349343 : (K28Cubic.c1 : ZMod 349343) ≠ 0 := by decide
theorem hpExp349343 : ¬ 349343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349357 : Nat.Prime 349357 := by norm_num
theorem hc1349357 : (K28Cubic.c1 : ZMod 349357) ≠ 0 := by decide
theorem hpExp349357 : ¬ 349357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349369 : Nat.Prime 349369 := by norm_num
theorem hc1349369 : (K28Cubic.c1 : ZMod 349369) ≠ 0 := by decide
theorem hpExp349369 : ¬ 349369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349373 : Nat.Prime 349373 := by norm_num
theorem hc1349373 : (K28Cubic.c1 : ZMod 349373) ≠ 0 := by decide
theorem hpExp349373 : ¬ 349373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349379 : Nat.Prime 349379 := by norm_num
theorem hc1349379 : (K28Cubic.c1 : ZMod 349379) ≠ 0 := by decide
theorem hpExp349379 : ¬ 349379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349381 : Nat.Prime 349381 := by norm_num
theorem hc1349381 : (K28Cubic.c1 : ZMod 349381) ≠ 0 := by decide
theorem hpExp349381 : ¬ 349381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349387 : Nat.Prime 349387 := by norm_num
theorem hc1349387 : (K28Cubic.c1 : ZMod 349387) ≠ 0 := by decide
theorem hpExp349387 : ¬ 349387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349409 : Nat.Prime 349409 := by norm_num
theorem hc1349409 : (K28Cubic.c1 : ZMod 349409) ≠ 0 := by decide
theorem hpExp349409 : ¬ 349409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349411 : Nat.Prime 349411 := by norm_num
theorem hc1349411 : (K28Cubic.c1 : ZMod 349411) ≠ 0 := by decide
theorem hpExp349411 : ¬ 349411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349471 : Nat.Prime 349471 := by norm_num
theorem hc1349471 : (K28Cubic.c1 : ZMod 349471) ≠ 0 := by decide
theorem hpExp349471 : ¬ 349471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349477 : Nat.Prime 349477 := by norm_num
theorem hc1349477 : (K28Cubic.c1 : ZMod 349477) ≠ 0 := by decide
theorem hpExp349477 : ¬ 349477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349483 : Nat.Prime 349483 := by norm_num
theorem hc1349483 : (K28Cubic.c1 : ZMod 349483) ≠ 0 := by decide
theorem hpExp349483 : ¬ 349483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349499 : Nat.Prime 349499 := by norm_num
theorem hc1349499 : (K28Cubic.c1 : ZMod 349499) ≠ 0 := by decide
theorem hpExp349499 : ¬ 349499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349507 : Nat.Prime 349507 := by norm_num
theorem hc1349507 : (K28Cubic.c1 : ZMod 349507) ≠ 0 := by decide
theorem hpExp349507 : ¬ 349507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349519 : Nat.Prime 349519 := by norm_num
theorem hc1349519 : (K28Cubic.c1 : ZMod 349519) ≠ 0 := by decide
theorem hpExp349519 : ¬ 349519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349529 : Nat.Prime 349529 := by norm_num
theorem hc1349529 : (K28Cubic.c1 : ZMod 349529) ≠ 0 := by decide
theorem hpExp349529 : ¬ 349529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349553 : Nat.Prime 349553 := by norm_num
theorem hc1349553 : (K28Cubic.c1 : ZMod 349553) ≠ 0 := by decide
theorem hpExp349553 : ¬ 349553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349579 : Nat.Prime 349579 := by norm_num
theorem hc1349579 : (K28Cubic.c1 : ZMod 349579) ≠ 0 := by decide
theorem hpExp349579 : ¬ 349579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349589 : Nat.Prime 349589 := by norm_num
theorem hc1349589 : (K28Cubic.c1 : ZMod 349589) ≠ 0 := by decide
theorem hpExp349589 : ¬ 349589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349603 : Nat.Prime 349603 := by norm_num
theorem hc1349603 : (K28Cubic.c1 : ZMod 349603) ≠ 0 := by decide
theorem hpExp349603 : ¬ 349603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349637 : Nat.Prime 349637 := by norm_num
theorem hc1349637 : (K28Cubic.c1 : ZMod 349637) ≠ 0 := by decide
theorem hpExp349637 : ¬ 349637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349663 : Nat.Prime 349663 := by norm_num
theorem hc1349663 : (K28Cubic.c1 : ZMod 349663) ≠ 0 := by decide
theorem hpExp349663 : ¬ 349663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349709 : Nat.Prime 349709 := by norm_num
theorem hc1349709 : (K28Cubic.c1 : ZMod 349709) ≠ 0 := by decide
theorem hpExp349709 : ¬ 349709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349717 : Nat.Prime 349717 := by norm_num
theorem hc1349717 : (K28Cubic.c1 : ZMod 349717) ≠ 0 := by decide
theorem hpExp349717 : ¬ 349717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349729 : Nat.Prime 349729 := by norm_num
theorem hc1349729 : (K28Cubic.c1 : ZMod 349729) ≠ 0 := by decide
theorem hpExp349729 : ¬ 349729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349759 : Nat.Prime 349759 := by norm_num
theorem hc1349759 : (K28Cubic.c1 : ZMod 349759) ≠ 0 := by decide
theorem hpExp349759 : ¬ 349759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349793 : Nat.Prime 349793 := by norm_num
theorem hc1349793 : (K28Cubic.c1 : ZMod 349793) ≠ 0 := by decide
theorem hpExp349793 : ¬ 349793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349801 : Nat.Prime 349801 := by norm_num
theorem hc1349801 : (K28Cubic.c1 : ZMod 349801) ≠ 0 := by decide
theorem hpExp349801 : ¬ 349801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349819 : Nat.Prime 349819 := by norm_num
theorem hc1349819 : (K28Cubic.c1 : ZMod 349819) ≠ 0 := by decide
theorem hpExp349819 : ¬ 349819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349829 : Nat.Prime 349829 := by norm_num
theorem hc1349829 : (K28Cubic.c1 : ZMod 349829) ≠ 0 := by decide
theorem hpExp349829 : ¬ 349829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349837 : Nat.Prime 349837 := by norm_num
theorem hc1349837 : (K28Cubic.c1 : ZMod 349837) ≠ 0 := by decide
theorem hpExp349837 : ¬ 349837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349841 : Nat.Prime 349841 := by norm_num
theorem hc1349841 : (K28Cubic.c1 : ZMod 349841) ≠ 0 := by decide
theorem hpExp349841 : ¬ 349841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349903 : Nat.Prime 349903 := by norm_num
theorem hc1349903 : (K28Cubic.c1 : ZMod 349903) ≠ 0 := by decide
theorem hpExp349903 : ¬ 349903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349913 : Nat.Prime 349913 := by norm_num
theorem hc1349913 : (K28Cubic.c1 : ZMod 349913) ≠ 0 := by decide
theorem hpExp349913 : ¬ 349913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349927 : Nat.Prime 349927 := by norm_num
theorem hc1349927 : (K28Cubic.c1 : ZMod 349927) ≠ 0 := by decide
theorem hpExp349927 : ¬ 349927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349931 : Nat.Prime 349931 := by norm_num
theorem hc1349931 : (K28Cubic.c1 : ZMod 349931) ≠ 0 := by decide
theorem hpExp349931 : ¬ 349931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349939 : Nat.Prime 349939 := by norm_num
theorem hc1349939 : (K28Cubic.c1 : ZMod 349939) ≠ 0 := by decide
theorem hpExp349939 : ¬ 349939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349963 : Nat.Prime 349963 := by norm_num
theorem hc1349963 : (K28Cubic.c1 : ZMod 349963) ≠ 0 := by decide
theorem hpExp349963 : ¬ 349963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349967 : Nat.Prime 349967 := by norm_num
theorem hc1349967 : (K28Cubic.c1 : ZMod 349967) ≠ 0 := by decide
theorem hpExp349967 : ¬ 349967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp349981 : Nat.Prime 349981 := by norm_num
theorem hc1349981 : (K28Cubic.c1 : ZMod 349981) ≠ 0 := by decide
theorem hpExp349981 : ¬ 349981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 349981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350029 : Nat.Prime 350029 := by norm_num
theorem hc1350029 : (K28Cubic.c1 : ZMod 350029) ≠ 0 := by decide
theorem hpExp350029 : ¬ 350029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350039 : Nat.Prime 350039 := by norm_num
theorem hc1350039 : (K28Cubic.c1 : ZMod 350039) ≠ 0 := by decide
theorem hpExp350039 : ¬ 350039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350087 : Nat.Prime 350087 := by norm_num
theorem hc1350087 : (K28Cubic.c1 : ZMod 350087) ≠ 0 := by decide
theorem hpExp350087 : ¬ 350087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350093 : Nat.Prime 350093 := by norm_num
theorem hc1350093 : (K28Cubic.c1 : ZMod 350093) ≠ 0 := by decide
theorem hpExp350093 : ¬ 350093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350111 : Nat.Prime 350111 := by norm_num
theorem hc1350111 : (K28Cubic.c1 : ZMod 350111) ≠ 0 := by decide
theorem hpExp350111 : ¬ 350111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350137 : Nat.Prime 350137 := by norm_num
theorem hc1350137 : (K28Cubic.c1 : ZMod 350137) ≠ 0 := by decide
theorem hpExp350137 : ¬ 350137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350213 : Nat.Prime 350213 := by norm_num
theorem hc1350213 : (K28Cubic.c1 : ZMod 350213) ≠ 0 := by decide
theorem hpExp350213 : ¬ 350213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350219 : Nat.Prime 350219 := by norm_num
theorem hc1350219 : (K28Cubic.c1 : ZMod 350219) ≠ 0 := by decide
theorem hpExp350219 : ¬ 350219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350237 : Nat.Prime 350237 := by norm_num
theorem hc1350237 : (K28Cubic.c1 : ZMod 350237) ≠ 0 := by decide
theorem hpExp350237 : ¬ 350237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350249 : Nat.Prime 350249 := by norm_num
theorem hc1350249 : (K28Cubic.c1 : ZMod 350249) ≠ 0 := by decide
theorem hpExp350249 : ¬ 350249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350257 : Nat.Prime 350257 := by norm_num
theorem hc1350257 : (K28Cubic.c1 : ZMod 350257) ≠ 0 := by decide
theorem hpExp350257 : ¬ 350257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350347 : Nat.Prime 350347 := by norm_num
theorem hc1350347 : (K28Cubic.c1 : ZMod 350347) ≠ 0 := by decide
theorem hpExp350347 : ¬ 350347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp350381 : Nat.Prime 350381 := by norm_num
theorem hc1350381 : (K28Cubic.c1 : ZMod 350381) ≠ 0 := by decide
theorem hpExp350381 : ¬ 350381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 350381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block29696

/-- Raw-root certificates 29696 through 29951; original columns are stored explicitly. -/
def cert29696 : Fin 256 → RootCert := ![
  { original := ⟨29713, by norm_num⟩, p := 346963, hp := Block29696.hp346963, r := 70051, t := 37229, hrt := by decide, hc1 := Block29696.hc1346963, hpExp := Block29696.hpExp346963, ht := by decide },
  { original := ⟨29714, by norm_num⟩, p := 346963, hp := Block29696.hp346963, r := 240113, t := 3404, hrt := by decide, hc1 := Block29696.hc1346963, hpExp := Block29696.hpExp346963, ht := by decide },
  { original := ⟨29715, by norm_num⟩, p := 347051, hp := Block29696.hp347051, r := 240367, t := 47833, hrt := by decide, hc1 := Block29696.hc1347051, hpExp := Block29696.hpExp347051, ht := by decide },
  { original := ⟨29716, by norm_num⟩, p := 347057, hp := Block29696.hp347057, r := 136731, t := 198048, hrt := by decide, hc1 := Block29696.hc1347057, hpExp := Block29696.hpExp347057, ht := by decide },
  { original := ⟨29717, by norm_num⟩, p := 347063, hp := Block29696.hp347063, r := 136702, t := 138512, hrt := by decide, hc1 := Block29696.hc1347063, hpExp := Block29696.hpExp347063, ht := by decide },
  { original := ⟨29718, by norm_num⟩, p := 347099, hp := Block29696.hp347099, r := 309196, t := 303088, hrt := by decide, hc1 := Block29696.hc1347099, hpExp := Block29696.hpExp347099, ht := by decide },
  { original := ⟨29719, by norm_num⟩, p := 347131, hp := Block29696.hp347131, r := 218844, t := 146911, hrt := by decide, hc1 := Block29696.hc1347131, hpExp := Block29696.hpExp347131, ht := by decide },
  { original := ⟨29720, by norm_num⟩, p := 347143, hp := Block29696.hp347143, r := 142766, t := 326872, hrt := by decide, hc1 := Block29696.hc1347143, hpExp := Block29696.hpExp347143, ht := by decide },
  { original := ⟨29721, by norm_num⟩, p := 347161, hp := Block29696.hp347161, r := 14021, t := 256416, hrt := by decide, hc1 := Block29696.hc1347161, hpExp := Block29696.hpExp347161, ht := by decide },
  { original := ⟨29722, by norm_num⟩, p := 347167, hp := Block29696.hp347167, r := 305183, t := 92012, hrt := by decide, hc1 := Block29696.hc1347167, hpExp := Block29696.hpExp347167, ht := by decide },
  { original := ⟨29723, by norm_num⟩, p := 347173, hp := Block29696.hp347173, r := 67624, t := 255138, hrt := by decide, hc1 := Block29696.hc1347173, hpExp := Block29696.hpExp347173, ht := by decide },
  { original := ⟨29724, by norm_num⟩, p := 347177, hp := Block29696.hp347177, r := 314739, t := 239127, hrt := by decide, hc1 := Block29696.hc1347177, hpExp := Block29696.hpExp347177, ht := by decide },
  { original := ⟨29725, by norm_num⟩, p := 347183, hp := Block29696.hp347183, r := 20704, t := 184673, hrt := by decide, hc1 := Block29696.hc1347183, hpExp := Block29696.hpExp347183, ht := by decide },
  { original := ⟨29726, by norm_num⟩, p := 347201, hp := Block29696.hp347201, r := 246917, t := 182182, hrt := by decide, hc1 := Block29696.hc1347201, hpExp := Block29696.hpExp347201, ht := by decide },
  { original := ⟨29727, by norm_num⟩, p := 347209, hp := Block29696.hp347209, r := 210844, t := 29086, hrt := by decide, hc1 := Block29696.hc1347209, hpExp := Block29696.hpExp347209, ht := by decide },
  { original := ⟨29728, by norm_num⟩, p := 347227, hp := Block29696.hp347227, r := 113987, t := 46051, hrt := by decide, hc1 := Block29696.hc1347227, hpExp := Block29696.hpExp347227, ht := by decide },
  { original := ⟨29729, by norm_num⟩, p := 347239, hp := Block29696.hp347239, r := 190216, t := 13845, hrt := by decide, hc1 := Block29696.hc1347239, hpExp := Block29696.hpExp347239, ht := by decide },
  { original := ⟨29730, by norm_num⟩, p := 347251, hp := Block29696.hp347251, r := 52486, t := 226761, hrt := by decide, hc1 := Block29696.hc1347251, hpExp := Block29696.hpExp347251, ht := by decide },
  { original := ⟨29731, by norm_num⟩, p := 347257, hp := Block29696.hp347257, r := 282703, t := 30756, hrt := by decide, hc1 := Block29696.hc1347257, hpExp := Block29696.hpExp347257, ht := by decide },
  { original := ⟨29732, by norm_num⟩, p := 347297, hp := Block29696.hp347297, r := 224814, t := 289698, hrt := by decide, hc1 := Block29696.hc1347297, hpExp := Block29696.hpExp347297, ht := by decide },
  { original := ⟨29733, by norm_num⟩, p := 347299, hp := Block29696.hp347299, r := 39490, t := 114751, hrt := by decide, hc1 := Block29696.hc1347299, hpExp := Block29696.hpExp347299, ht := by decide },
  { original := ⟨29734, by norm_num⟩, p := 347299, hp := Block29696.hp347299, r := 68556, t := 42732, hrt := by decide, hc1 := Block29696.hc1347299, hpExp := Block29696.hpExp347299, ht := by decide },
  { original := ⟨29735, by norm_num⟩, p := 347299, hp := Block29696.hp347299, r := 167989, t := 189816, hrt := by decide, hc1 := Block29696.hc1347299, hpExp := Block29696.hpExp347299, ht := by decide },
  { original := ⟨29736, by norm_num⟩, p := 347317, hp := Block29696.hp347317, r := 92506, t := 143006, hrt := by decide, hc1 := Block29696.hc1347317, hpExp := Block29696.hpExp347317, ht := by decide },
  { original := ⟨29737, by norm_num⟩, p := 347317, hp := Block29696.hp347317, r := 272998, t := 205512, hrt := by decide, hc1 := Block29696.hc1347317, hpExp := Block29696.hpExp347317, ht := by decide },
  { original := ⟨29738, by norm_num⟩, p := 347317, hp := Block29696.hp347317, r := 278679, t := 346116, hrt := by decide, hc1 := Block29696.hc1347317, hpExp := Block29696.hpExp347317, ht := by decide },
  { original := ⟨29739, by norm_num⟩, p := 347329, hp := Block29696.hp347329, r := 132518, t := 312107, hrt := by decide, hc1 := Block29696.hc1347329, hpExp := Block29696.hpExp347329, ht := by decide },
  { original := ⟨29740, by norm_num⟩, p := 347341, hp := Block29696.hp347341, r := 252116, t := 125462, hrt := by decide, hc1 := Block29696.hc1347341, hpExp := Block29696.hpExp347341, ht := by decide },
  { original := ⟨29741, by norm_num⟩, p := 347359, hp := Block29696.hp347359, r := 207578, t := 201980, hrt := by decide, hc1 := Block29696.hc1347359, hpExp := Block29696.hpExp347359, ht := by decide },
  { original := ⟨29742, by norm_num⟩, p := 347401, hp := Block29696.hp347401, r := 169076, t := 300673, hrt := by decide, hc1 := Block29696.hc1347401, hpExp := Block29696.hpExp347401, ht := by decide },
  { original := ⟨29743, by norm_num⟩, p := 347411, hp := Block29696.hp347411, r := 77248, t := 312910, hrt := by decide, hc1 := Block29696.hc1347411, hpExp := Block29696.hpExp347411, ht := by decide },
  { original := ⟨29744, by norm_num⟩, p := 347411, hp := Block29696.hp347411, r := 155929, t := 96194, hrt := by decide, hc1 := Block29696.hc1347411, hpExp := Block29696.hpExp347411, ht := by decide },
  { original := ⟨29745, by norm_num⟩, p := 347411, hp := Block29696.hp347411, r := 183638, t := 285718, hrt := by decide, hc1 := Block29696.hc1347411, hpExp := Block29696.hpExp347411, ht := by decide },
  { original := ⟨29746, by norm_num⟩, p := 347489, hp := Block29696.hp347489, r := 36184, t := 241426, hrt := by decide, hc1 := Block29696.hc1347489, hpExp := Block29696.hpExp347489, ht := by decide },
  { original := ⟨29747, by norm_num⟩, p := 347489, hp := Block29696.hp347489, r := 92385, t := 59833, hrt := by decide, hc1 := Block29696.hc1347489, hpExp := Block29696.hpExp347489, ht := by decide },
  { original := ⟨29748, by norm_num⟩, p := 347489, hp := Block29696.hp347489, r := 231809, t := 46230, hrt := by decide, hc1 := Block29696.hc1347489, hpExp := Block29696.hpExp347489, ht := by decide },
  { original := ⟨29749, by norm_num⟩, p := 347509, hp := Block29696.hp347509, r := 297333, t := 257018, hrt := by decide, hc1 := Block29696.hc1347509, hpExp := Block29696.hpExp347509, ht := by decide },
  { original := ⟨29750, by norm_num⟩, p := 347513, hp := Block29696.hp347513, r := 239794, t := 143642, hrt := by decide, hc1 := Block29696.hc1347513, hpExp := Block29696.hpExp347513, ht := by decide },
  { original := ⟨29751, by norm_num⟩, p := 347513, hp := Block29696.hp347513, r := 247384, t := 252168, hrt := by decide, hc1 := Block29696.hc1347513, hpExp := Block29696.hpExp347513, ht := by decide },
  { original := ⟨29752, by norm_num⟩, p := 347513, hp := Block29696.hp347513, r := 310554, t := 299216, hrt := by decide, hc1 := Block29696.hc1347513, hpExp := Block29696.hpExp347513, ht := by decide },
  { original := ⟨29753, by norm_num⟩, p := 347519, hp := Block29696.hp347519, r := 173151, t := 176978, hrt := by decide, hc1 := Block29696.hc1347519, hpExp := Block29696.hpExp347519, ht := by decide },
  { original := ⟨29754, by norm_num⟩, p := 347519, hp := Block29696.hp347519, r := 317912, t := 324703, hrt := by decide, hc1 := Block29696.hc1347519, hpExp := Block29696.hpExp347519, ht := by decide },
  { original := ⟨29755, by norm_num⟩, p := 347519, hp := Block29696.hp347519, r := 345462, t := 193357, hrt := by decide, hc1 := Block29696.hc1347519, hpExp := Block29696.hpExp347519, ht := by decide },
  { original := ⟨29756, by norm_num⟩, p := 347533, hp := Block29696.hp347533, r := 32742, t := 314326, hrt := by decide, hc1 := Block29696.hc1347533, hpExp := Block29696.hpExp347533, ht := by decide },
  { original := ⟨29757, by norm_num⟩, p := 347539, hp := Block29696.hp347539, r := 53664, t := 7993, hrt := by decide, hc1 := Block29696.hc1347539, hpExp := Block29696.hpExp347539, ht := by decide },
  { original := ⟨29758, by norm_num⟩, p := 347539, hp := Block29696.hp347539, r := 133254, t := 283231, hrt := by decide, hc1 := Block29696.hc1347539, hpExp := Block29696.hpExp347539, ht := by decide },
  { original := ⟨29759, by norm_num⟩, p := 347539, hp := Block29696.hp347539, r := 162331, t := 56315, hrt := by decide, hc1 := Block29696.hc1347539, hpExp := Block29696.hpExp347539, ht := by decide },
  { original := ⟨29760, by norm_num⟩, p := 347591, hp := Block29696.hp347591, r := 65876, t := 251526, hrt := by decide, hc1 := Block29696.hc1347591, hpExp := Block29696.hpExp347591, ht := by decide },
  { original := ⟨29761, by norm_num⟩, p := 347591, hp := Block29696.hp347591, r := 232290, t := 119804, hrt := by decide, hc1 := Block29696.hc1347591, hpExp := Block29696.hpExp347591, ht := by decide },
  { original := ⟨29762, by norm_num⟩, p := 347591, hp := Block29696.hp347591, r := 265194, t := 323852, hrt := by decide, hc1 := Block29696.hc1347591, hpExp := Block29696.hpExp347591, ht := by decide },
  { original := ⟨29763, by norm_num⟩, p := 347629, hp := Block29696.hp347629, r := 288830, t := 307107, hrt := by decide, hc1 := Block29696.hc1347629, hpExp := Block29696.hpExp347629, ht := by decide },
  { original := ⟨29764, by norm_num⟩, p := 347651, hp := Block29696.hp347651, r := 238073, t := 345396, hrt := by decide, hc1 := Block29696.hc1347651, hpExp := Block29696.hpExp347651, ht := by decide },
  { original := ⟨29765, by norm_num⟩, p := 347707, hp := Block29696.hp347707, r := 183517, t := 82473, hrt := by decide, hc1 := Block29696.hc1347707, hpExp := Block29696.hpExp347707, ht := by decide },
  { original := ⟨29766, by norm_num⟩, p := 347717, hp := Block29696.hp347717, r := 175014, t := 77238, hrt := by decide, hc1 := Block29696.hc1347717, hpExp := Block29696.hpExp347717, ht := by decide },
  { original := ⟨29767, by norm_num⟩, p := 347729, hp := Block29696.hp347729, r := 128707, t := 128875, hrt := by decide, hc1 := Block29696.hc1347729, hpExp := Block29696.hpExp347729, ht := by decide },
  { original := ⟨29768, by norm_num⟩, p := 347729, hp := Block29696.hp347729, r := 158554, t := 5361, hrt := by decide, hc1 := Block29696.hc1347729, hpExp := Block29696.hpExp347729, ht := by decide },
  { original := ⟨29769, by norm_num⟩, p := 347729, hp := Block29696.hp347729, r := 195556, t := 213493, hrt := by decide, hc1 := Block29696.hc1347729, hpExp := Block29696.hpExp347729, ht := by decide },
  { original := ⟨29770, by norm_num⟩, p := 347747, hp := Block29696.hp347747, r := 47719, t := 135427, hrt := by decide, hc1 := Block29696.hc1347747, hpExp := Block29696.hpExp347747, ht := by decide },
  { original := ⟨29771, by norm_num⟩, p := 347747, hp := Block29696.hp347747, r := 126457, t := 255572, hrt := by decide, hc1 := Block29696.hc1347747, hpExp := Block29696.hpExp347747, ht := by decide },
  { original := ⟨29772, by norm_num⟩, p := 347747, hp := Block29696.hp347747, r := 186806, t := 304495, hrt := by decide, hc1 := Block29696.hc1347747, hpExp := Block29696.hpExp347747, ht := by decide },
  { original := ⟨29773, by norm_num⟩, p := 347771, hp := Block29696.hp347771, r := 48920, t := 267020, hrt := by decide, hc1 := Block29696.hc1347771, hpExp := Block29696.hpExp347771, ht := by decide },
  { original := ⟨29774, by norm_num⟩, p := 347773, hp := Block29696.hp347773, r := 114364, t := 4875, hrt := by decide, hc1 := Block29696.hc1347773, hpExp := Block29696.hpExp347773, ht := by decide },
  { original := ⟨29775, by norm_num⟩, p := 347773, hp := Block29696.hp347773, r := 134777, t := 218944, hrt := by decide, hc1 := Block29696.hc1347773, hpExp := Block29696.hpExp347773, ht := by decide },
  { original := ⟨29776, by norm_num⟩, p := 347773, hp := Block29696.hp347773, r := 231187, t := 123954, hrt := by decide, hc1 := Block29696.hc1347773, hpExp := Block29696.hpExp347773, ht := by decide },
  { original := ⟨29777, by norm_num⟩, p := 347779, hp := Block29696.hp347779, r := 103978, t := 131574, hrt := by decide, hc1 := Block29696.hc1347779, hpExp := Block29696.hpExp347779, ht := by decide },
  { original := ⟨29778, by norm_num⟩, p := 347801, hp := Block29696.hp347801, r := 265679, t := 34963, hrt := by decide, hc1 := Block29696.hc1347801, hpExp := Block29696.hpExp347801, ht := by decide },
  { original := ⟨29779, by norm_num⟩, p := 347821, hp := Block29696.hp347821, r := 34899, t := 208707, hrt := by decide, hc1 := Block29696.hc1347821, hpExp := Block29696.hpExp347821, ht := by decide },
  { original := ⟨29780, by norm_num⟩, p := 347821, hp := Block29696.hp347821, r := 95473, t := 30738, hrt := by decide, hc1 := Block29696.hc1347821, hpExp := Block29696.hpExp347821, ht := by decide },
  { original := ⟨29781, by norm_num⟩, p := 347821, hp := Block29696.hp347821, r := 232521, t := 108376, hrt := by decide, hc1 := Block29696.hc1347821, hpExp := Block29696.hpExp347821, ht := by decide },
  { original := ⟨29782, by norm_num⟩, p := 347849, hp := Block29696.hp347849, r := 200976, t := 200267, hrt := by decide, hc1 := Block29696.hc1347849, hpExp := Block29696.hpExp347849, ht := by decide },
  { original := ⟨29783, by norm_num⟩, p := 347873, hp := Block29696.hp347873, r := 33764, t := 164685, hrt := by decide, hc1 := Block29696.hc1347873, hpExp := Block29696.hpExp347873, ht := by decide },
  { original := ⟨29784, by norm_num⟩, p := 347887, hp := Block29696.hp347887, r := 39616, t := 50449, hrt := by decide, hc1 := Block29696.hc1347887, hpExp := Block29696.hpExp347887, ht := by decide },
  { original := ⟨29785, by norm_num⟩, p := 347891, hp := Block29696.hp347891, r := 266432, t := 270898, hrt := by decide, hc1 := Block29696.hc1347891, hpExp := Block29696.hpExp347891, ht := by decide },
  { original := ⟨29786, by norm_num⟩, p := 347929, hp := Block29696.hp347929, r := 108818, t := 236436, hrt := by decide, hc1 := Block29696.hc1347929, hpExp := Block29696.hpExp347929, ht := by decide },
  { original := ⟨29787, by norm_num⟩, p := 347929, hp := Block29696.hp347929, r := 232669, t := 173256, hrt := by decide, hc1 := Block29696.hc1347929, hpExp := Block29696.hpExp347929, ht := by decide },
  { original := ⟨29788, by norm_num⟩, p := 347929, hp := Block29696.hp347929, r := 321319, t := 286166, hrt := by decide, hc1 := Block29696.hc1347929, hpExp := Block29696.hpExp347929, ht := by decide },
  { original := ⟨29789, by norm_num⟩, p := 347933, hp := Block29696.hp347933, r := 30008, t := 272283, hrt := by decide, hc1 := Block29696.hc1347933, hpExp := Block29696.hpExp347933, ht := by decide },
  { original := ⟨29790, by norm_num⟩, p := 347933, hp := Block29696.hp347933, r := 114793, t := 215831, hrt := by decide, hc1 := Block29696.hc1347933, hpExp := Block29696.hpExp347933, ht := by decide },
  { original := ⟨29791, by norm_num⟩, p := 347933, hp := Block29696.hp347933, r := 207229, t := 207752, hrt := by decide, hc1 := Block29696.hc1347933, hpExp := Block29696.hpExp347933, ht := by decide },
  { original := ⟨29792, by norm_num⟩, p := 347959, hp := Block29696.hp347959, r := 137882, t := 334372, hrt := by decide, hc1 := Block29696.hc1347959, hpExp := Block29696.hpExp347959, ht := by decide },
  { original := ⟨29793, by norm_num⟩, p := 347969, hp := Block29696.hp347969, r := 329417, t := 258154, hrt := by decide, hc1 := Block29696.hc1347969, hpExp := Block29696.hpExp347969, ht := by decide },
  { original := ⟨29794, by norm_num⟩, p := 347983, hp := Block29696.hp347983, r := 74697, t := 272356, hrt := by decide, hc1 := Block29696.hc1347983, hpExp := Block29696.hpExp347983, ht := by decide },
  { original := ⟨29795, by norm_num⟩, p := 347987, hp := Block29696.hp347987, r := 247413, t := 25209, hrt := by decide, hc1 := Block29696.hc1347987, hpExp := Block29696.hpExp347987, ht := by decide },
  { original := ⟨29796, by norm_num⟩, p := 347989, hp := Block29696.hp347989, r := 87498, t := 278926, hrt := by decide, hc1 := Block29696.hc1347989, hpExp := Block29696.hpExp347989, ht := by decide },
  { original := ⟨29797, by norm_num⟩, p := 347989, hp := Block29696.hp347989, r := 223219, t := 73460, hrt := by decide, hc1 := Block29696.hc1347989, hpExp := Block29696.hpExp347989, ht := by decide },
  { original := ⟨29798, by norm_num⟩, p := 347989, hp := Block29696.hp347989, r := 314623, t := 343592, hrt := by decide, hc1 := Block29696.hc1347989, hpExp := Block29696.hpExp347989, ht := by decide },
  { original := ⟨29799, by norm_num⟩, p := 347993, hp := Block29696.hp347993, r := 313370, t := 57864, hrt := by decide, hc1 := Block29696.hc1347993, hpExp := Block29696.hpExp347993, ht := by decide },
  { original := ⟨29800, by norm_num⟩, p := 348011, hp := Block29696.hp348011, r := 316782, t := 147643, hrt := by decide, hc1 := Block29696.hc1348011, hpExp := Block29696.hpExp348011, ht := by decide },
  { original := ⟨29801, by norm_num⟩, p := 348017, hp := Block29696.hp348017, r := 224038, t := 48265, hrt := by decide, hc1 := Block29696.hc1348017, hpExp := Block29696.hpExp348017, ht := by decide },
  { original := ⟨29802, by norm_num⟩, p := 348031, hp := Block29696.hp348031, r := 203878, t := 28457, hrt := by decide, hc1 := Block29696.hc1348031, hpExp := Block29696.hpExp348031, ht := by decide },
  { original := ⟨29803, by norm_num⟩, p := 348053, hp := Block29696.hp348053, r := 330836, t := 288668, hrt := by decide, hc1 := Block29696.hc1348053, hpExp := Block29696.hpExp348053, ht := by decide },
  { original := ⟨29804, by norm_num⟩, p := 348077, hp := Block29696.hp348077, r := 37136, t := 51997, hrt := by decide, hc1 := Block29696.hc1348077, hpExp := Block29696.hpExp348077, ht := by decide },
  { original := ⟨29805, by norm_num⟩, p := 348077, hp := Block29696.hp348077, r := 119607, t := 328749, hrt := by decide, hc1 := Block29696.hc1348077, hpExp := Block29696.hpExp348077, ht := by decide },
  { original := ⟨29806, by norm_num⟩, p := 348077, hp := Block29696.hp348077, r := 262683, t := 315408, hrt := by decide, hc1 := Block29696.hc1348077, hpExp := Block29696.hpExp348077, ht := by decide },
  { original := ⟨29807, by norm_num⟩, p := 348097, hp := Block29696.hp348097, r := 176504, t := 194511, hrt := by decide, hc1 := Block29696.hc1348097, hpExp := Block29696.hpExp348097, ht := by decide },
  { original := ⟨29808, by norm_num⟩, p := 348149, hp := Block29696.hp348149, r := 203941, t := 184450, hrt := by decide, hc1 := Block29696.hc1348149, hpExp := Block29696.hpExp348149, ht := by decide },
  { original := ⟨29809, by norm_num⟩, p := 348181, hp := Block29696.hp348181, r := 314991, t := 274747, hrt := by decide, hc1 := Block29696.hc1348181, hpExp := Block29696.hpExp348181, ht := by decide },
  { original := ⟨29810, by norm_num⟩, p := 348191, hp := Block29696.hp348191, r := 105058, t := 190635, hrt := by decide, hc1 := Block29696.hc1348191, hpExp := Block29696.hpExp348191, ht := by decide },
  { original := ⟨29811, by norm_num⟩, p := 348209, hp := Block29696.hp348209, r := 270132, t := 273137, hrt := by decide, hc1 := Block29696.hc1348209, hpExp := Block29696.hpExp348209, ht := by decide },
  { original := ⟨29812, by norm_num⟩, p := 348221, hp := Block29696.hp348221, r := 195230, t := 331106, hrt := by decide, hc1 := Block29696.hc1348221, hpExp := Block29696.hpExp348221, ht := by decide },
  { original := ⟨29813, by norm_num⟩, p := 348241, hp := Block29696.hp348241, r := 172647, t := 11993, hrt := by decide, hc1 := Block29696.hc1348241, hpExp := Block29696.hpExp348241, ht := by decide },
  { original := ⟨29814, by norm_num⟩, p := 348247, hp := Block29696.hp348247, r := 831, t := 346182, hrt := by decide, hc1 := Block29696.hc1348247, hpExp := Block29696.hpExp348247, ht := by decide },
  { original := ⟨29815, by norm_num⟩, p := 348253, hp := Block29696.hp348253, r := 264489, t := 107799, hrt := by decide, hc1 := Block29696.hc1348253, hpExp := Block29696.hpExp348253, ht := by decide },
  { original := ⟨29816, by norm_num⟩, p := 348259, hp := Block29696.hp348259, r := 229450, t := 49663, hrt := by decide, hc1 := Block29696.hc1348259, hpExp := Block29696.hpExp348259, ht := by decide },
  { original := ⟨29817, by norm_num⟩, p := 348259, hp := Block29696.hp348259, r := 251901, t := 175349, hrt := by decide, hc1 := Block29696.hc1348259, hpExp := Block29696.hpExp348259, ht := by decide },
  { original := ⟨29818, by norm_num⟩, p := 348259, hp := Block29696.hp348259, r := 302334, t := 123247, hrt := by decide, hc1 := Block29696.hc1348259, hpExp := Block29696.hpExp348259, ht := by decide },
  { original := ⟨29819, by norm_num⟩, p := 348269, hp := Block29696.hp348269, r := 333032, t := 212285, hrt := by decide, hc1 := Block29696.hc1348269, hpExp := Block29696.hpExp348269, ht := by decide },
  { original := ⟨29820, by norm_num⟩, p := 348287, hp := Block29696.hp348287, r := 22518, t := 91809, hrt := by decide, hc1 := Block29696.hc1348287, hpExp := Block29696.hpExp348287, ht := by decide },
  { original := ⟨29821, by norm_num⟩, p := 348307, hp := Block29696.hp348307, r := 237064, t := 220531, hrt := by decide, hc1 := Block29696.hc1348307, hpExp := Block29696.hpExp348307, ht := by decide },
  { original := ⟨29822, by norm_num⟩, p := 348353, hp := Block29696.hp348353, r := 323422, t := 63259, hrt := by decide, hc1 := Block29696.hc1348353, hpExp := Block29696.hpExp348353, ht := by decide },
  { original := ⟨29823, by norm_num⟩, p := 348367, hp := Block29696.hp348367, r := 242204, t := 288202, hrt := by decide, hc1 := Block29696.hc1348367, hpExp := Block29696.hpExp348367, ht := by decide },
  { original := ⟨29824, by norm_num⟩, p := 348389, hp := Block29696.hp348389, r := 17342, t := 18953, hrt := by decide, hc1 := Block29696.hc1348389, hpExp := Block29696.hpExp348389, ht := by decide },
  { original := ⟨29825, by norm_num⟩, p := 348407, hp := Block29696.hp348407, r := 229195, t := 162209, hrt := by decide, hc1 := Block29696.hc1348407, hpExp := Block29696.hpExp348407, ht := by decide },
  { original := ⟨29826, by norm_num⟩, p := 348421, hp := Block29696.hp348421, r := 83237, t := 301197, hrt := by decide, hc1 := Block29696.hc1348421, hpExp := Block29696.hpExp348421, ht := by decide },
  { original := ⟨29827, by norm_num⟩, p := 348431, hp := Block29696.hp348431, r := 59398, t := 89611, hrt := by decide, hc1 := Block29696.hc1348431, hpExp := Block29696.hpExp348431, ht := by decide },
  { original := ⟨29828, by norm_num⟩, p := 348431, hp := Block29696.hp348431, r := 233683, t := 120016, hrt := by decide, hc1 := Block29696.hc1348431, hpExp := Block29696.hpExp348431, ht := by decide },
  { original := ⟨29829, by norm_num⟩, p := 348431, hp := Block29696.hp348431, r := 338112, t := 138804, hrt := by decide, hc1 := Block29696.hc1348431, hpExp := Block29696.hpExp348431, ht := by decide },
  { original := ⟨29830, by norm_num⟩, p := 348433, hp := Block29696.hp348433, r := 90368, t := 202742, hrt := by decide, hc1 := Block29696.hc1348433, hpExp := Block29696.hpExp348433, ht := by decide },
  { original := ⟨29831, by norm_num⟩, p := 348433, hp := Block29696.hp348433, r := 281543, t := 272056, hrt := by decide, hc1 := Block29696.hc1348433, hpExp := Block29696.hpExp348433, ht := by decide },
  { original := ⟨29832, by norm_num⟩, p := 348433, hp := Block29696.hp348433, r := 321150, t := 222068, hrt := by decide, hc1 := Block29696.hc1348433, hpExp := Block29696.hpExp348433, ht := by decide },
  { original := ⟨29833, by norm_num⟩, p := 348437, hp := Block29696.hp348437, r := 278627, t := 197020, hrt := by decide, hc1 := Block29696.hc1348437, hpExp := Block29696.hpExp348437, ht := by decide },
  { original := ⟨29834, by norm_num⟩, p := 348457, hp := Block29696.hp348457, r := 258088, t := 81502, hrt := by decide, hc1 := Block29696.hc1348457, hpExp := Block29696.hpExp348457, ht := by decide },
  { original := ⟨29835, by norm_num⟩, p := 348463, hp := Block29696.hp348463, r := 12590, t := 345984, hrt := by decide, hc1 := Block29696.hc1348463, hpExp := Block29696.hpExp348463, ht := by decide },
  { original := ⟨29836, by norm_num⟩, p := 348463, hp := Block29696.hp348463, r := 111095, t := 104910, hrt := by decide, hc1 := Block29696.hc1348463, hpExp := Block29696.hpExp348463, ht := by decide },
  { original := ⟨29837, by norm_num⟩, p := 348463, hp := Block29696.hp348463, r := 186723, t := 246032, hrt := by decide, hc1 := Block29696.hc1348463, hpExp := Block29696.hpExp348463, ht := by decide },
  { original := ⟨29838, by norm_num⟩, p := 348527, hp := Block29696.hp348527, r := 309127, t := 249098, hrt := by decide, hc1 := Block29696.hc1348527, hpExp := Block29696.hpExp348527, ht := by decide },
  { original := ⟨29839, by norm_num⟩, p := 348547, hp := Block29696.hp348547, r := 29699, t := 211460, hrt := by decide, hc1 := Block29696.hc1348547, hpExp := Block29696.hpExp348547, ht := by decide },
  { original := ⟨29840, by norm_num⟩, p := 348553, hp := Block29696.hp348553, r := 267197, t := 256332, hrt := by decide, hc1 := Block29696.hc1348553, hpExp := Block29696.hpExp348553, ht := by decide },
  { original := ⟨29841, by norm_num⟩, p := 348559, hp := Block29696.hp348559, r := 125329, t := 95741, hrt := by decide, hc1 := Block29696.hc1348559, hpExp := Block29696.hpExp348559, ht := by decide },
  { original := ⟨29842, by norm_num⟩, p := 348571, hp := Block29696.hp348571, r := 201653, t := 182137, hrt := by decide, hc1 := Block29696.hc1348571, hpExp := Block29696.hpExp348571, ht := by decide },
  { original := ⟨29843, by norm_num⟩, p := 348583, hp := Block29696.hp348583, r := 319446, t := 232442, hrt := by decide, hc1 := Block29696.hc1348583, hpExp := Block29696.hpExp348583, ht := by decide },
  { original := ⟨29844, by norm_num⟩, p := 348617, hp := Block29696.hp348617, r := 77636, t := 102460, hrt := by decide, hc1 := Block29696.hc1348617, hpExp := Block29696.hpExp348617, ht := by decide },
  { original := ⟨29845, by norm_num⟩, p := 348629, hp := Block29696.hp348629, r := 293239, t := 37512, hrt := by decide, hc1 := Block29696.hc1348629, hpExp := Block29696.hpExp348629, ht := by decide },
  { original := ⟨29846, by norm_num⟩, p := 348637, hp := Block29696.hp348637, r := 312018, t := 151558, hrt := by decide, hc1 := Block29696.hc1348637, hpExp := Block29696.hpExp348637, ht := by decide },
  { original := ⟨29847, by norm_num⟩, p := 348643, hp := Block29696.hp348643, r := 316027, t := 172495, hrt := by decide, hc1 := Block29696.hc1348643, hpExp := Block29696.hpExp348643, ht := by decide },
  { original := ⟨29848, by norm_num⟩, p := 348671, hp := Block29696.hp348671, r := 94645, t := 141093, hrt := by decide, hc1 := Block29696.hc1348671, hpExp := Block29696.hpExp348671, ht := by decide },
  { original := ⟨29849, by norm_num⟩, p := 348709, hp := Block29696.hp348709, r := 55424, t := 347846, hrt := by decide, hc1 := Block29696.hc1348709, hpExp := Block29696.hpExp348709, ht := by decide },
  { original := ⟨29850, by norm_num⟩, p := 348731, hp := Block29696.hp348731, r := 345459, t := 340752, hrt := by decide, hc1 := Block29696.hc1348731, hpExp := Block29696.hpExp348731, ht := by decide },
  { original := ⟨29851, by norm_num⟩, p := 348739, hp := Block29696.hp348739, r := 36997, t := 89052, hrt := by decide, hc1 := Block29696.hc1348739, hpExp := Block29696.hpExp348739, ht := by decide },
  { original := ⟨29852, by norm_num⟩, p := 348763, hp := Block29696.hp348763, r := 111933, t := 94213, hrt := by decide, hc1 := Block29696.hc1348763, hpExp := Block29696.hpExp348763, ht := by decide },
  { original := ⟨29853, by norm_num⟩, p := 348769, hp := Block29696.hp348769, r := 77716, t := 277049, hrt := by decide, hc1 := Block29696.hc1348769, hpExp := Block29696.hpExp348769, ht := by decide },
  { original := ⟨29854, by norm_num⟩, p := 348779, hp := Block29696.hp348779, r := 158393, t := 118310, hrt := by decide, hc1 := Block29696.hc1348779, hpExp := Block29696.hpExp348779, ht := by decide },
  { original := ⟨29855, by norm_num⟩, p := 348811, hp := Block29696.hp348811, r := 52933, t := 210659, hrt := by decide, hc1 := Block29696.hc1348811, hpExp := Block29696.hpExp348811, ht := by decide },
  { original := ⟨29856, by norm_num⟩, p := 348827, hp := Block29696.hp348827, r := 40459, t := 64362, hrt := by decide, hc1 := Block29696.hc1348827, hpExp := Block29696.hpExp348827, ht := by decide },
  { original := ⟨29857, by norm_num⟩, p := 348833, hp := Block29696.hp348833, r := 306135, t := 64220, hrt := by decide, hc1 := Block29696.hc1348833, hpExp := Block29696.hpExp348833, ht := by decide },
  { original := ⟨29858, by norm_num⟩, p := 348839, hp := Block29696.hp348839, r := 88667, t := 227528, hrt := by decide, hc1 := Block29696.hc1348839, hpExp := Block29696.hpExp348839, ht := by decide },
  { original := ⟨29859, by norm_num⟩, p := 348883, hp := Block29696.hp348883, r := 169675, t := 54331, hrt := by decide, hc1 := Block29696.hc1348883, hpExp := Block29696.hpExp348883, ht := by decide },
  { original := ⟨29860, by norm_num⟩, p := 348883, hp := Block29696.hp348883, r := 232035, t := 198304, hrt := by decide, hc1 := Block29696.hc1348883, hpExp := Block29696.hpExp348883, ht := by decide },
  { original := ⟨29861, by norm_num⟩, p := 348883, hp := Block29696.hp348883, r := 313491, t := 96248, hrt := by decide, hc1 := Block29696.hc1348883, hpExp := Block29696.hpExp348883, ht := by decide },
  { original := ⟨29862, by norm_num⟩, p := 348911, hp := Block29696.hp348911, r := 62258, t := 279015, hrt := by decide, hc1 := Block29696.hc1348911, hpExp := Block29696.hpExp348911, ht := by decide },
  { original := ⟨29863, by norm_num⟩, p := 348923, hp := Block29696.hp348923, r := 25212, t := 331009, hrt := by decide, hc1 := Block29696.hc1348923, hpExp := Block29696.hpExp348923, ht := by decide },
  { original := ⟨29864, by norm_num⟩, p := 348989, hp := Block29696.hp348989, r := 161177, t := 280416, hrt := by decide, hc1 := Block29696.hc1348989, hpExp := Block29696.hpExp348989, ht := by decide },
  { original := ⟨29865, by norm_num⟩, p := 349007, hp := Block29696.hp349007, r := 155465, t := 339842, hrt := by decide, hc1 := Block29696.hc1349007, hpExp := Block29696.hpExp349007, ht := by decide },
  { original := ⟨29866, by norm_num⟩, p := 349007, hp := Block29696.hp349007, r := 182741, t := 311516, hrt := by decide, hc1 := Block29696.hc1349007, hpExp := Block29696.hpExp349007, ht := by decide },
  { original := ⟨29867, by norm_num⟩, p := 349007, hp := Block29696.hp349007, r := 243726, t := 46656, hrt := by decide, hc1 := Block29696.hc1349007, hpExp := Block29696.hpExp349007, ht := by decide },
  { original := ⟨29868, by norm_num⟩, p := 349039, hp := Block29696.hp349039, r := 134734, t := 169547, hrt := by decide, hc1 := Block29696.hc1349039, hpExp := Block29696.hpExp349039, ht := by decide },
  { original := ⟨29869, by norm_num⟩, p := 349051, hp := Block29696.hp349051, r := 311630, t := 321923, hrt := by decide, hc1 := Block29696.hc1349051, hpExp := Block29696.hpExp349051, ht := by decide },
  { original := ⟨29870, by norm_num⟩, p := 349079, hp := Block29696.hp349079, r := 111023, t := 132216, hrt := by decide, hc1 := Block29696.hc1349079, hpExp := Block29696.hpExp349079, ht := by decide },
  { original := ⟨29871, by norm_num⟩, p := 349081, hp := Block29696.hp349081, r := 98660, t := 332511, hrt := by decide, hc1 := Block29696.hc1349081, hpExp := Block29696.hpExp349081, ht := by decide },
  { original := ⟨29872, by norm_num⟩, p := 349081, hp := Block29696.hp349081, r := 177832, t := 31508, hrt := by decide, hc1 := Block29696.hc1349081, hpExp := Block29696.hpExp349081, ht := by decide },
  { original := ⟨29873, by norm_num⟩, p := 349081, hp := Block29696.hp349081, r := 277086, t := 334143, hrt := by decide, hc1 := Block29696.hc1349081, hpExp := Block29696.hpExp349081, ht := by decide },
  { original := ⟨29874, by norm_num⟩, p := 349099, hp := Block29696.hp349099, r := 191164, t := 150249, hrt := by decide, hc1 := Block29696.hc1349099, hpExp := Block29696.hpExp349099, ht := by decide },
  { original := ⟨29875, by norm_num⟩, p := 349121, hp := Block29696.hp349121, r := 279534, t := 280749, hrt := by decide, hc1 := Block29696.hc1349121, hpExp := Block29696.hpExp349121, ht := by decide },
  { original := ⟨29876, by norm_num⟩, p := 349133, hp := Block29696.hp349133, r := 166499, t := 71607, hrt := by decide, hc1 := Block29696.hc1349133, hpExp := Block29696.hpExp349133, ht := by decide },
  { original := ⟨29877, by norm_num⟩, p := 349171, hp := Block29696.hp349171, r := 237289, t := 85095, hrt := by decide, hc1 := Block29696.hc1349171, hpExp := Block29696.hpExp349171, ht := by decide },
  { original := ⟨29878, by norm_num⟩, p := 349177, hp := Block29696.hp349177, r := 131851, t := 287279, hrt := by decide, hc1 := Block29696.hc1349177, hpExp := Block29696.hpExp349177, ht := by decide },
  { original := ⟨29879, by norm_num⟩, p := 349183, hp := Block29696.hp349183, r := 124525, t := 292040, hrt := by decide, hc1 := Block29696.hc1349183, hpExp := Block29696.hpExp349183, ht := by decide },
  { original := ⟨29880, by norm_num⟩, p := 349187, hp := Block29696.hp349187, r := 120640, t := 343920, hrt := by decide, hc1 := Block29696.hc1349187, hpExp := Block29696.hpExp349187, ht := by decide },
  { original := ⟨29881, by norm_num⟩, p := 349187, hp := Block29696.hp349187, r := 128134, t := 210964, hrt := by decide, hc1 := Block29696.hc1349187, hpExp := Block29696.hpExp349187, ht := by decide },
  { original := ⟨29882, by norm_num⟩, p := 349187, hp := Block29696.hp349187, r := 240846, t := 143490, hrt := by decide, hc1 := Block29696.hc1349187, hpExp := Block29696.hpExp349187, ht := by decide },
  { original := ⟨29883, by norm_num⟩, p := 349199, hp := Block29696.hp349199, r := 278677, t := 197322, hrt := by decide, hc1 := Block29696.hc1349199, hpExp := Block29696.hpExp349199, ht := by decide },
  { original := ⟨29884, by norm_num⟩, p := 349207, hp := Block29696.hp349207, r := 9781, t := 193107, hrt := by decide, hc1 := Block29696.hc1349207, hpExp := Block29696.hpExp349207, ht := by decide },
  { original := ⟨29885, by norm_num⟩, p := 349207, hp := Block29696.hp349207, r := 57479, t := 110873, hrt := by decide, hc1 := Block29696.hc1349207, hpExp := Block29696.hpExp349207, ht := by decide },
  { original := ⟨29886, by norm_num⟩, p := 349207, hp := Block29696.hp349207, r := 249814, t := 45227, hrt := by decide, hc1 := Block29696.hc1349207, hpExp := Block29696.hpExp349207, ht := by decide },
  { original := ⟨29887, by norm_num⟩, p := 349211, hp := Block29696.hp349211, r := 8184, t := 146071, hrt := by decide, hc1 := Block29696.hc1349211, hpExp := Block29696.hpExp349211, ht := by decide },
  { original := ⟨29888, by norm_num⟩, p := 349241, hp := Block29696.hp349241, r := 121794, t := 34198, hrt := by decide, hc1 := Block29696.hc1349241, hpExp := Block29696.hpExp349241, ht := by decide },
  { original := ⟨29889, by norm_num⟩, p := 349291, hp := Block29696.hp349291, r := 26537, t := 319192, hrt := by decide, hc1 := Block29696.hc1349291, hpExp := Block29696.hpExp349291, ht := by decide },
  { original := ⟨29890, by norm_num⟩, p := 349291, hp := Block29696.hp349291, r := 27068, t := 7575, hrt := by decide, hc1 := Block29696.hc1349291, hpExp := Block29696.hpExp349291, ht := by decide },
  { original := ⟨29891, by norm_num⟩, p := 349291, hp := Block29696.hp349291, r := 226957, t := 22524, hrt := by decide, hc1 := Block29696.hc1349291, hpExp := Block29696.hpExp349291, ht := by decide },
  { original := ⟨29892, by norm_num⟩, p := 349303, hp := Block29696.hp349303, r := 127359, t := 52951, hrt := by decide, hc1 := Block29696.hc1349303, hpExp := Block29696.hpExp349303, ht := by decide },
  { original := ⟨29893, by norm_num⟩, p := 349313, hp := Block29696.hp349313, r := 297221, t := 140019, hrt := by decide, hc1 := Block29696.hc1349313, hpExp := Block29696.hpExp349313, ht := by decide },
  { original := ⟨29894, by norm_num⟩, p := 349331, hp := Block29696.hp349331, r := 273920, t := 207652, hrt := by decide, hc1 := Block29696.hc1349331, hpExp := Block29696.hpExp349331, ht := by decide },
  { original := ⟨29895, by norm_num⟩, p := 349337, hp := Block29696.hp349337, r := 33796, t := 147957, hrt := by decide, hc1 := Block29696.hc1349337, hpExp := Block29696.hpExp349337, ht := by decide },
  { original := ⟨29896, by norm_num⟩, p := 349343, hp := Block29696.hp349343, r := 75265, t := 28059, hrt := by decide, hc1 := Block29696.hc1349343, hpExp := Block29696.hpExp349343, ht := by decide },
  { original := ⟨29897, by norm_num⟩, p := 349343, hp := Block29696.hp349343, r := 143211, t := 326085, hrt := by decide, hc1 := Block29696.hc1349343, hpExp := Block29696.hpExp349343, ht := by decide },
  { original := ⟨29898, by norm_num⟩, p := 349343, hp := Block29696.hp349343, r := 202540, t := 344542, hrt := by decide, hc1 := Block29696.hc1349343, hpExp := Block29696.hpExp349343, ht := by decide },
  { original := ⟨29899, by norm_num⟩, p := 349357, hp := Block29696.hp349357, r := 286654, t := 259336, hrt := by decide, hc1 := Block29696.hc1349357, hpExp := Block29696.hpExp349357, ht := by decide },
  { original := ⟨29900, by norm_num⟩, p := 349369, hp := Block29696.hp349369, r := 316260, t := 177301, hrt := by decide, hc1 := Block29696.hc1349369, hpExp := Block29696.hpExp349369, ht := by decide },
  { original := ⟨29901, by norm_num⟩, p := 349373, hp := Block29696.hp349373, r := 7455, t := 57189, hrt := by decide, hc1 := Block29696.hc1349373, hpExp := Block29696.hpExp349373, ht := by decide },
  { original := ⟨29902, by norm_num⟩, p := 349379, hp := Block29696.hp349379, r := 213015, t := 168612, hrt := by decide, hc1 := Block29696.hc1349379, hpExp := Block29696.hpExp349379, ht := by decide },
  { original := ⟨29903, by norm_num⟩, p := 349381, hp := Block29696.hp349381, r := 238708, t := 84605, hrt := by decide, hc1 := Block29696.hc1349381, hpExp := Block29696.hpExp349381, ht := by decide },
  { original := ⟨29904, by norm_num⟩, p := 349387, hp := Block29696.hp349387, r := 25339, t := 293528, hrt := by decide, hc1 := Block29696.hc1349387, hpExp := Block29696.hpExp349387, ht := by decide },
  { original := ⟨29905, by norm_num⟩, p := 349409, hp := Block29696.hp349409, r := 147322, t := 248708, hrt := by decide, hc1 := Block29696.hc1349409, hpExp := Block29696.hpExp349409, ht := by decide },
  { original := ⟨29906, by norm_num⟩, p := 349409, hp := Block29696.hp349409, r := 323036, t := 34321, hrt := by decide, hc1 := Block29696.hc1349409, hpExp := Block29696.hpExp349409, ht := by decide },
  { original := ⟨29907, by norm_num⟩, p := 349409, hp := Block29696.hp349409, r := 337647, t := 66380, hrt := by decide, hc1 := Block29696.hc1349409, hpExp := Block29696.hpExp349409, ht := by decide },
  { original := ⟨29908, by norm_num⟩, p := 349411, hp := Block29696.hp349411, r := 80475, t := 185448, hrt := by decide, hc1 := Block29696.hc1349411, hpExp := Block29696.hpExp349411, ht := by decide },
  { original := ⟨29909, by norm_num⟩, p := 349471, hp := Block29696.hp349471, r := 205909, t := 260289, hrt := by decide, hc1 := Block29696.hc1349471, hpExp := Block29696.hpExp349471, ht := by decide },
  { original := ⟨29910, by norm_num⟩, p := 349471, hp := Block29696.hp349471, r := 214043, t := 139691, hrt := by decide, hc1 := Block29696.hc1349471, hpExp := Block29696.hpExp349471, ht := by decide },
  { original := ⟨29911, by norm_num⟩, p := 349471, hp := Block29696.hp349471, r := 255102, t := 298962, hrt := by decide, hc1 := Block29696.hc1349471, hpExp := Block29696.hpExp349471, ht := by decide },
  { original := ⟨29912, by norm_num⟩, p := 349477, hp := Block29696.hp349477, r := 126990, t := 105233, hrt := by decide, hc1 := Block29696.hc1349477, hpExp := Block29696.hpExp349477, ht := by decide },
  { original := ⟨29913, by norm_num⟩, p := 349477, hp := Block29696.hp349477, r := 239315, t := 94084, hrt := by decide, hc1 := Block29696.hc1349477, hpExp := Block29696.hpExp349477, ht := by decide },
  { original := ⟨29914, by norm_num⟩, p := 349477, hp := Block29696.hp349477, r := 335788, t := 150160, hrt := by decide, hc1 := Block29696.hc1349477, hpExp := Block29696.hpExp349477, ht := by decide },
  { original := ⟨29915, by norm_num⟩, p := 349483, hp := Block29696.hp349483, r := 9584, t := 297951, hrt := by decide, hc1 := Block29696.hc1349483, hpExp := Block29696.hpExp349483, ht := by decide },
  { original := ⟨29916, by norm_num⟩, p := 349499, hp := Block29696.hp349499, r := 4351, t := 85531, hrt := by decide, hc1 := Block29696.hc1349499, hpExp := Block29696.hpExp349499, ht := by decide },
  { original := ⟨29917, by norm_num⟩, p := 349507, hp := Block29696.hp349507, r := 37762, t := 6717, hrt := by decide, hc1 := Block29696.hc1349507, hpExp := Block29696.hpExp349507, ht := by decide },
  { original := ⟨29918, by norm_num⟩, p := 349519, hp := Block29696.hp349519, r := 173308, t := 9425, hrt := by decide, hc1 := Block29696.hc1349519, hpExp := Block29696.hpExp349519, ht := by decide },
  { original := ⟨29919, by norm_num⟩, p := 349529, hp := Block29696.hp349529, r := 240050, t := 214772, hrt := by decide, hc1 := Block29696.hc1349529, hpExp := Block29696.hpExp349529, ht := by decide },
  { original := ⟨29920, by norm_num⟩, p := 349553, hp := Block29696.hp349553, r := 234031, t := 154814, hrt := by decide, hc1 := Block29696.hc1349553, hpExp := Block29696.hpExp349553, ht := by decide },
  { original := ⟨29921, by norm_num⟩, p := 349579, hp := Block29696.hp349579, r := 110493, t := 253370, hrt := by decide, hc1 := Block29696.hc1349579, hpExp := Block29696.hpExp349579, ht := by decide },
  { original := ⟨29922, by norm_num⟩, p := 349589, hp := Block29696.hp349589, r := 223384, t := 30290, hrt := by decide, hc1 := Block29696.hc1349589, hpExp := Block29696.hpExp349589, ht := by decide },
  { original := ⟨29923, by norm_num⟩, p := 349603, hp := Block29696.hp349603, r := 214010, t := 332397, hrt := by decide, hc1 := Block29696.hc1349603, hpExp := Block29696.hpExp349603, ht := by decide },
  { original := ⟨29924, by norm_num⟩, p := 349637, hp := Block29696.hp349637, r := 69061, t := 201160, hrt := by decide, hc1 := Block29696.hc1349637, hpExp := Block29696.hpExp349637, ht := by decide },
  { original := ⟨29925, by norm_num⟩, p := 349663, hp := Block29696.hp349663, r := 88263, t := 13877, hrt := by decide, hc1 := Block29696.hc1349663, hpExp := Block29696.hpExp349663, ht := by decide },
  { original := ⟨29926, by norm_num⟩, p := 349709, hp := Block29696.hp349709, r := 241242, t := 30374, hrt := by decide, hc1 := Block29696.hc1349709, hpExp := Block29696.hpExp349709, ht := by decide },
  { original := ⟨29927, by norm_num⟩, p := 349717, hp := Block29696.hp349717, r := 205739, t := 73871, hrt := by decide, hc1 := Block29696.hc1349717, hpExp := Block29696.hpExp349717, ht := by decide },
  { original := ⟨29928, by norm_num⟩, p := 349729, hp := Block29696.hp349729, r := 151676, t := 915, hrt := by decide, hc1 := Block29696.hc1349729, hpExp := Block29696.hpExp349729, ht := by decide },
  { original := ⟨29929, by norm_num⟩, p := 349759, hp := Block29696.hp349759, r := 234741, t := 256931, hrt := by decide, hc1 := Block29696.hc1349759, hpExp := Block29696.hpExp349759, ht := by decide },
  { original := ⟨29930, by norm_num⟩, p := 349793, hp := Block29696.hp349793, r := 114601, t := 285350, hrt := by decide, hc1 := Block29696.hc1349793, hpExp := Block29696.hpExp349793, ht := by decide },
  { original := ⟨29931, by norm_num⟩, p := 349801, hp := Block29696.hp349801, r := 59991, t := 8240, hrt := by decide, hc1 := Block29696.hc1349801, hpExp := Block29696.hpExp349801, ht := by decide },
  { original := ⟨29932, by norm_num⟩, p := 349801, hp := Block29696.hp349801, r := 82673, t := 201536, hrt := by decide, hc1 := Block29696.hc1349801, hpExp := Block29696.hpExp349801, ht := by decide },
  { original := ⟨29933, by norm_num⟩, p := 349801, hp := Block29696.hp349801, r := 188418, t := 140025, hrt := by decide, hc1 := Block29696.hc1349801, hpExp := Block29696.hpExp349801, ht := by decide },
  { original := ⟨29934, by norm_num⟩, p := 349819, hp := Block29696.hp349819, r := 4914, t := 247700, hrt := by decide, hc1 := Block29696.hc1349819, hpExp := Block29696.hpExp349819, ht := by decide },
  { original := ⟨29935, by norm_num⟩, p := 349829, hp := Block29696.hp349829, r := 333458, t := 207814, hrt := by decide, hc1 := Block29696.hc1349829, hpExp := Block29696.hpExp349829, ht := by decide },
  { original := ⟨29936, by norm_num⟩, p := 349837, hp := Block29696.hp349837, r := 224775, t := 291358, hrt := by decide, hc1 := Block29696.hc1349837, hpExp := Block29696.hpExp349837, ht := by decide },
  { original := ⟨29937, by norm_num⟩, p := 349841, hp := Block29696.hp349841, r := 172174, t := 50507, hrt := by decide, hc1 := Block29696.hc1349841, hpExp := Block29696.hpExp349841, ht := by decide },
  { original := ⟨29938, by norm_num⟩, p := 349841, hp := Block29696.hp349841, r := 173500, t := 22916, hrt := by decide, hc1 := Block29696.hc1349841, hpExp := Block29696.hpExp349841, ht := by decide },
  { original := ⟨29939, by norm_num⟩, p := 349841, hp := Block29696.hp349841, r := 196883, t := 276418, hrt := by decide, hc1 := Block29696.hc1349841, hpExp := Block29696.hpExp349841, ht := by decide },
  { original := ⟨29940, by norm_num⟩, p := 349903, hp := Block29696.hp349903, r := 5353, t := 71447, hrt := by decide, hc1 := Block29696.hc1349903, hpExp := Block29696.hpExp349903, ht := by decide },
  { original := ⟨29941, by norm_num⟩, p := 349903, hp := Block29696.hp349903, r := 42264, t := 16692, hrt := by decide, hc1 := Block29696.hc1349903, hpExp := Block29696.hpExp349903, ht := by decide },
  { original := ⟨29942, by norm_num⟩, p := 349903, hp := Block29696.hp349903, r := 150654, t := 261764, hrt := by decide, hc1 := Block29696.hc1349903, hpExp := Block29696.hpExp349903, ht := by decide },
  { original := ⟨29943, by norm_num⟩, p := 349913, hp := Block29696.hp349913, r := 38487, t := 5972, hrt := by decide, hc1 := Block29696.hc1349913, hpExp := Block29696.hpExp349913, ht := by decide },
  { original := ⟨29944, by norm_num⟩, p := 349927, hp := Block29696.hp349927, r := 240127, t := 41392, hrt := by decide, hc1 := Block29696.hc1349927, hpExp := Block29696.hpExp349927, ht := by decide },
  { original := ⟨29945, by norm_num⟩, p := 349931, hp := Block29696.hp349931, r := 203757, t := 111777, hrt := by decide, hc1 := Block29696.hc1349931, hpExp := Block29696.hpExp349931, ht := by decide },
  { original := ⟨29946, by norm_num⟩, p := 349939, hp := Block29696.hp349939, r := 218375, t := 173206, hrt := by decide, hc1 := Block29696.hc1349939, hpExp := Block29696.hpExp349939, ht := by decide },
  { original := ⟨29947, by norm_num⟩, p := 349963, hp := Block29696.hp349963, r := 127392, t := 110078, hrt := by decide, hc1 := Block29696.hc1349963, hpExp := Block29696.hpExp349963, ht := by decide },
  { original := ⟨29948, by norm_num⟩, p := 349967, hp := Block29696.hp349967, r := 55871, t := 38535, hrt := by decide, hc1 := Block29696.hc1349967, hpExp := Block29696.hpExp349967, ht := by decide },
  { original := ⟨29949, by norm_num⟩, p := 349981, hp := Block29696.hp349981, r := 24630, t := 257947, hrt := by decide, hc1 := Block29696.hc1349981, hpExp := Block29696.hpExp349981, ht := by decide },
  { original := ⟨29950, by norm_num⟩, p := 349981, hp := Block29696.hp349981, r := 239689, t := 289791, hrt := by decide, hc1 := Block29696.hc1349981, hpExp := Block29696.hpExp349981, ht := by decide },
  { original := ⟨29951, by norm_num⟩, p := 349981, hp := Block29696.hp349981, r := 333897, t := 152224, hrt := by decide, hc1 := Block29696.hc1349981, hpExp := Block29696.hpExp349981, ht := by decide },
  { original := ⟨29952, by norm_num⟩, p := 350029, hp := Block29696.hp350029, r := 277004, t := 180345, hrt := by decide, hc1 := Block29696.hc1350029, hpExp := Block29696.hpExp350029, ht := by decide },
  { original := ⟨29953, by norm_num⟩, p := 350039, hp := Block29696.hp350039, r := 302275, t := 264435, hrt := by decide, hc1 := Block29696.hc1350039, hpExp := Block29696.hpExp350039, ht := by decide },
  { original := ⟨29954, by norm_num⟩, p := 350087, hp := Block29696.hp350087, r := 260994, t := 24989, hrt := by decide, hc1 := Block29696.hc1350087, hpExp := Block29696.hpExp350087, ht := by decide },
  { original := ⟨29955, by norm_num⟩, p := 350093, hp := Block29696.hp350093, r := 285005, t := 282988, hrt := by decide, hc1 := Block29696.hc1350093, hpExp := Block29696.hpExp350093, ht := by decide },
  { original := ⟨29956, by norm_num⟩, p := 350111, hp := Block29696.hp350111, r := 333273, t := 347318, hrt := by decide, hc1 := Block29696.hc1350111, hpExp := Block29696.hpExp350111, ht := by decide },
  { original := ⟨29957, by norm_num⟩, p := 350137, hp := Block29696.hp350137, r := 143493, t := 104281, hrt := by decide, hc1 := Block29696.hc1350137, hpExp := Block29696.hpExp350137, ht := by decide },
  { original := ⟨29958, by norm_num⟩, p := 350137, hp := Block29696.hp350137, r := 206011, t := 215551, hrt := by decide, hc1 := Block29696.hc1350137, hpExp := Block29696.hpExp350137, ht := by decide },
  { original := ⟨29959, by norm_num⟩, p := 350137, hp := Block29696.hp350137, r := 271991, t := 30305, hrt := by decide, hc1 := Block29696.hc1350137, hpExp := Block29696.hpExp350137, ht := by decide },
  { original := ⟨29960, by norm_num⟩, p := 350213, hp := Block29696.hp350213, r := 157142, t := 312084, hrt := by decide, hc1 := Block29696.hc1350213, hpExp := Block29696.hpExp350213, ht := by decide },
  { original := ⟨29961, by norm_num⟩, p := 350219, hp := Block29696.hp350219, r := 53747, t := 176080, hrt := by decide, hc1 := Block29696.hc1350219, hpExp := Block29696.hpExp350219, ht := by decide },
  { original := ⟨29962, by norm_num⟩, p := 350237, hp := Block29696.hp350237, r := 234687, t := 216592, hrt := by decide, hc1 := Block29696.hc1350237, hpExp := Block29696.hpExp350237, ht := by decide },
  { original := ⟨29963, by norm_num⟩, p := 350249, hp := Block29696.hp350249, r := 88095, t := 163620, hrt := by decide, hc1 := Block29696.hc1350249, hpExp := Block29696.hpExp350249, ht := by decide },
  { original := ⟨29964, by norm_num⟩, p := 350249, hp := Block29696.hp350249, r := 205991, t := 212312, hrt := by decide, hc1 := Block29696.hc1350249, hpExp := Block29696.hpExp350249, ht := by decide },
  { original := ⟨29965, by norm_num⟩, p := 350249, hp := Block29696.hp350249, r := 229796, t := 324566, hrt := by decide, hc1 := Block29696.hc1350249, hpExp := Block29696.hpExp350249, ht := by decide },
  { original := ⟨29966, by norm_num⟩, p := 350257, hp := Block29696.hp350257, r := 90559, t := 100622, hrt := by decide, hc1 := Block29696.hc1350257, hpExp := Block29696.hpExp350257, ht := by decide },
  { original := ⟨29967, by norm_num⟩, p := 350347, hp := Block29696.hp350347, r := 92554, t := 221612, hrt := by decide, hc1 := Block29696.hc1350347, hpExp := Block29696.hpExp350347, ht := by decide },
  { original := ⟨29968, by norm_num⟩, p := 350381, hp := Block29696.hp350381, r := 188018, t := 100731, hrt := by decide, hc1 := Block29696.hc1350381, hpExp := Block29696.hpExp350381, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime29696 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert29696 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert29696_original : CertSeq 29696 cert29696 := by intro i; fin_cases i <;> rfl

theorem cert29696_rawRoot (i : Fin 256) : rawEval (cert29696 i).p (cert29696 i).r = 0 := by
  exact cert_rawRoot (cert29696 i)

@[simp] theorem prime29696_absNorm (i : Fin 256) :
    (prime29696 i).asIdeal.absNorm = (cert29696 i).p := by
  simp [prime29696]

@[simp] theorem prime29696_inertiaDeg (i : Fin 256) :
    (prime29696 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime29696]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert29696_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert29696_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29696_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime29696_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
