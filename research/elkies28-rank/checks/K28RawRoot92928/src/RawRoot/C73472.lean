import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block73472
theorem hp931757 : Nat.Prime 931757 := by norm_num
theorem hc1931757 : (K28Cubic.c1 : ZMod 931757) ≠ 0 := by decide
theorem hpExp931757 : ¬ 931757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931789 : Nat.Prime 931789 := by norm_num
theorem hc1931789 : (K28Cubic.c1 : ZMod 931789) ≠ 0 := by decide
theorem hpExp931789 : ¬ 931789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931811 : Nat.Prime 931811 := by norm_num
theorem hc1931811 : (K28Cubic.c1 : ZMod 931811) ≠ 0 := by decide
theorem hpExp931811 : ¬ 931811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931849 : Nat.Prime 931849 := by norm_num
theorem hc1931849 : (K28Cubic.c1 : ZMod 931849) ≠ 0 := by decide
theorem hpExp931849 : ¬ 931849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931859 : Nat.Prime 931859 := by norm_num
theorem hc1931859 : (K28Cubic.c1 : ZMod 931859) ≠ 0 := by decide
theorem hpExp931859 : ¬ 931859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931873 : Nat.Prime 931873 := by norm_num
theorem hc1931873 : (K28Cubic.c1 : ZMod 931873) ≠ 0 := by decide
theorem hpExp931873 : ¬ 931873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931877 : Nat.Prime 931877 := by norm_num
theorem hc1931877 : (K28Cubic.c1 : ZMod 931877) ≠ 0 := by decide
theorem hpExp931877 : ¬ 931877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931883 : Nat.Prime 931883 := by norm_num
theorem hc1931883 : (K28Cubic.c1 : ZMod 931883) ≠ 0 := by decide
theorem hpExp931883 : ¬ 931883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931907 : Nat.Prime 931907 := by norm_num
theorem hc1931907 : (K28Cubic.c1 : ZMod 931907) ≠ 0 := by decide
theorem hpExp931907 : ¬ 931907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931913 : Nat.Prime 931913 := by norm_num
theorem hc1931913 : (K28Cubic.c1 : ZMod 931913) ≠ 0 := by decide
theorem hpExp931913 : ¬ 931913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931921 : Nat.Prime 931921 := by norm_num
theorem hc1931921 : (K28Cubic.c1 : ZMod 931921) ≠ 0 := by decide
theorem hpExp931921 : ¬ 931921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931933 : Nat.Prime 931933 := by norm_num
theorem hc1931933 : (K28Cubic.c1 : ZMod 931933) ≠ 0 := by decide
theorem hpExp931933 : ¬ 931933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931943 : Nat.Prime 931943 := by norm_num
theorem hc1931943 : (K28Cubic.c1 : ZMod 931943) ≠ 0 := by decide
theorem hpExp931943 : ¬ 931943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931949 : Nat.Prime 931949 := by norm_num
theorem hc1931949 : (K28Cubic.c1 : ZMod 931949) ≠ 0 := by decide
theorem hpExp931949 : ¬ 931949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931967 : Nat.Prime 931967 := by norm_num
theorem hc1931967 : (K28Cubic.c1 : ZMod 931967) ≠ 0 := by decide
theorem hpExp931967 : ¬ 931967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931981 : Nat.Prime 931981 := by norm_num
theorem hc1931981 : (K28Cubic.c1 : ZMod 931981) ≠ 0 := by decide
theorem hpExp931981 : ¬ 931981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932003 : Nat.Prime 932003 := by norm_num
theorem hc1932003 : (K28Cubic.c1 : ZMod 932003) ≠ 0 := by decide
theorem hpExp932003 : ¬ 932003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932021 : Nat.Prime 932021 := by norm_num
theorem hc1932021 : (K28Cubic.c1 : ZMod 932021) ≠ 0 := by decide
theorem hpExp932021 : ¬ 932021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932039 : Nat.Prime 932039 := by norm_num
theorem hc1932039 : (K28Cubic.c1 : ZMod 932039) ≠ 0 := by decide
theorem hpExp932039 : ¬ 932039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932051 : Nat.Prime 932051 := by norm_num
theorem hc1932051 : (K28Cubic.c1 : ZMod 932051) ≠ 0 := by decide
theorem hpExp932051 : ¬ 932051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932081 : Nat.Prime 932081 := by norm_num
theorem hc1932081 : (K28Cubic.c1 : ZMod 932081) ≠ 0 := by decide
theorem hpExp932081 : ¬ 932081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932117 : Nat.Prime 932117 := by norm_num
theorem hc1932117 : (K28Cubic.c1 : ZMod 932117) ≠ 0 := by decide
theorem hpExp932117 : ¬ 932117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932131 : Nat.Prime 932131 := by norm_num
theorem hc1932131 : (K28Cubic.c1 : ZMod 932131) ≠ 0 := by decide
theorem hpExp932131 : ¬ 932131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932149 : Nat.Prime 932149 := by norm_num
theorem hc1932149 : (K28Cubic.c1 : ZMod 932149) ≠ 0 := by decide
theorem hpExp932149 : ¬ 932149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932153 : Nat.Prime 932153 := by norm_num
theorem hc1932153 : (K28Cubic.c1 : ZMod 932153) ≠ 0 := by decide
theorem hpExp932153 : ¬ 932153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932177 : Nat.Prime 932177 := by norm_num
theorem hc1932177 : (K28Cubic.c1 : ZMod 932177) ≠ 0 := by decide
theorem hpExp932177 : ¬ 932177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932203 : Nat.Prime 932203 := by norm_num
theorem hc1932203 : (K28Cubic.c1 : ZMod 932203) ≠ 0 := by decide
theorem hpExp932203 : ¬ 932203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932207 : Nat.Prime 932207 := by norm_num
theorem hc1932207 : (K28Cubic.c1 : ZMod 932207) ≠ 0 := by decide
theorem hpExp932207 : ¬ 932207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932209 : Nat.Prime 932209 := by norm_num
theorem hc1932209 : (K28Cubic.c1 : ZMod 932209) ≠ 0 := by decide
theorem hpExp932209 : ¬ 932209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932221 : Nat.Prime 932221 := by norm_num
theorem hc1932221 : (K28Cubic.c1 : ZMod 932221) ≠ 0 := by decide
theorem hpExp932221 : ¬ 932221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932227 : Nat.Prime 932227 := by norm_num
theorem hc1932227 : (K28Cubic.c1 : ZMod 932227) ≠ 0 := by decide
theorem hpExp932227 : ¬ 932227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932231 : Nat.Prime 932231 := by norm_num
theorem hc1932231 : (K28Cubic.c1 : ZMod 932231) ≠ 0 := by decide
theorem hpExp932231 : ¬ 932231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932303 : Nat.Prime 932303 := by norm_num
theorem hc1932303 : (K28Cubic.c1 : ZMod 932303) ≠ 0 := by decide
theorem hpExp932303 : ¬ 932303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932317 : Nat.Prime 932317 := by norm_num
theorem hc1932317 : (K28Cubic.c1 : ZMod 932317) ≠ 0 := by decide
theorem hpExp932317 : ¬ 932317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932353 : Nat.Prime 932353 := by norm_num
theorem hc1932353 : (K28Cubic.c1 : ZMod 932353) ≠ 0 := by decide
theorem hpExp932353 : ¬ 932353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932413 : Nat.Prime 932413 := by norm_num
theorem hc1932413 : (K28Cubic.c1 : ZMod 932413) ≠ 0 := by decide
theorem hpExp932413 : ¬ 932413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932417 : Nat.Prime 932417 := by norm_num
theorem hc1932417 : (K28Cubic.c1 : ZMod 932417) ≠ 0 := by decide
theorem hpExp932417 : ¬ 932417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932431 : Nat.Prime 932431 := by norm_num
theorem hc1932431 : (K28Cubic.c1 : ZMod 932431) ≠ 0 := by decide
theorem hpExp932431 : ¬ 932431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932471 : Nat.Prime 932471 := by norm_num
theorem hc1932471 : (K28Cubic.c1 : ZMod 932471) ≠ 0 := by decide
theorem hpExp932471 : ¬ 932471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932483 : Nat.Prime 932483 := by norm_num
theorem hc1932483 : (K28Cubic.c1 : ZMod 932483) ≠ 0 := by decide
theorem hpExp932483 : ¬ 932483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932513 : Nat.Prime 932513 := by norm_num
theorem hc1932513 : (K28Cubic.c1 : ZMod 932513) ≠ 0 := by decide
theorem hpExp932513 : ¬ 932513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932521 : Nat.Prime 932521 := by norm_num
theorem hc1932521 : (K28Cubic.c1 : ZMod 932521) ≠ 0 := by decide
theorem hpExp932521 : ¬ 932521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932537 : Nat.Prime 932537 := by norm_num
theorem hc1932537 : (K28Cubic.c1 : ZMod 932537) ≠ 0 := by decide
theorem hpExp932537 : ¬ 932537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932557 : Nat.Prime 932557 := by norm_num
theorem hc1932557 : (K28Cubic.c1 : ZMod 932557) ≠ 0 := by decide
theorem hpExp932557 : ¬ 932557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932579 : Nat.Prime 932579 := by norm_num
theorem hc1932579 : (K28Cubic.c1 : ZMod 932579) ≠ 0 := by decide
theorem hpExp932579 : ¬ 932579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932587 : Nat.Prime 932587 := by norm_num
theorem hc1932587 : (K28Cubic.c1 : ZMod 932587) ≠ 0 := by decide
theorem hpExp932587 : ¬ 932587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932593 : Nat.Prime 932593 := by norm_num
theorem hc1932593 : (K28Cubic.c1 : ZMod 932593) ≠ 0 := by decide
theorem hpExp932593 : ¬ 932593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932597 : Nat.Prime 932597 := by norm_num
theorem hc1932597 : (K28Cubic.c1 : ZMod 932597) ≠ 0 := by decide
theorem hpExp932597 : ¬ 932597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932609 : Nat.Prime 932609 := by norm_num
theorem hc1932609 : (K28Cubic.c1 : ZMod 932609) ≠ 0 := by decide
theorem hpExp932609 : ¬ 932609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932647 : Nat.Prime 932647 := by norm_num
theorem hc1932647 : (K28Cubic.c1 : ZMod 932647) ≠ 0 := by decide
theorem hpExp932647 : ¬ 932647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932651 : Nat.Prime 932651 := by norm_num
theorem hc1932651 : (K28Cubic.c1 : ZMod 932651) ≠ 0 := by decide
theorem hpExp932651 : ¬ 932651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932681 : Nat.Prime 932681 := by norm_num
theorem hc1932681 : (K28Cubic.c1 : ZMod 932681) ≠ 0 := by decide
theorem hpExp932681 : ¬ 932681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932683 : Nat.Prime 932683 := by norm_num
theorem hc1932683 : (K28Cubic.c1 : ZMod 932683) ≠ 0 := by decide
theorem hpExp932683 : ¬ 932683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932761 : Nat.Prime 932761 := by norm_num
theorem hc1932761 : (K28Cubic.c1 : ZMod 932761) ≠ 0 := by decide
theorem hpExp932761 : ¬ 932761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932779 : Nat.Prime 932779 := by norm_num
theorem hc1932779 : (K28Cubic.c1 : ZMod 932779) ≠ 0 := by decide
theorem hpExp932779 : ¬ 932779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932783 : Nat.Prime 932783 := by norm_num
theorem hc1932783 : (K28Cubic.c1 : ZMod 932783) ≠ 0 := by decide
theorem hpExp932783 : ¬ 932783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932819 : Nat.Prime 932819 := by norm_num
theorem hc1932819 : (K28Cubic.c1 : ZMod 932819) ≠ 0 := by decide
theorem hpExp932819 : ¬ 932819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932839 : Nat.Prime 932839 := by norm_num
theorem hc1932839 : (K28Cubic.c1 : ZMod 932839) ≠ 0 := by decide
theorem hpExp932839 : ¬ 932839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932879 : Nat.Prime 932879 := by norm_num
theorem hc1932879 : (K28Cubic.c1 : ZMod 932879) ≠ 0 := by decide
theorem hpExp932879 : ¬ 932879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932923 : Nat.Prime 932923 := by norm_num
theorem hc1932923 : (K28Cubic.c1 : ZMod 932923) ≠ 0 := by decide
theorem hpExp932923 : ¬ 932923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932927 : Nat.Prime 932927 := by norm_num
theorem hc1932927 : (K28Cubic.c1 : ZMod 932927) ≠ 0 := by decide
theorem hpExp932927 : ¬ 932927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932941 : Nat.Prime 932941 := by norm_num
theorem hc1932941 : (K28Cubic.c1 : ZMod 932941) ≠ 0 := by decide
theorem hpExp932941 : ¬ 932941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932947 : Nat.Prime 932947 := by norm_num
theorem hc1932947 : (K28Cubic.c1 : ZMod 932947) ≠ 0 := by decide
theorem hpExp932947 : ¬ 932947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932951 : Nat.Prime 932951 := by norm_num
theorem hc1932951 : (K28Cubic.c1 : ZMod 932951) ≠ 0 := by decide
theorem hpExp932951 : ¬ 932951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932963 : Nat.Prime 932963 := by norm_num
theorem hc1932963 : (K28Cubic.c1 : ZMod 932963) ≠ 0 := by decide
theorem hpExp932963 : ¬ 932963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932969 : Nat.Prime 932969 := by norm_num
theorem hc1932969 : (K28Cubic.c1 : ZMod 932969) ≠ 0 := by decide
theorem hpExp932969 : ¬ 932969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp932999 : Nat.Prime 932999 := by norm_num
theorem hc1932999 : (K28Cubic.c1 : ZMod 932999) ≠ 0 := by decide
theorem hpExp932999 : ¬ 932999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 932999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933019 : Nat.Prime 933019 := by norm_num
theorem hc1933019 : (K28Cubic.c1 : ZMod 933019) ≠ 0 := by decide
theorem hpExp933019 : ¬ 933019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933059 : Nat.Prime 933059 := by norm_num
theorem hc1933059 : (K28Cubic.c1 : ZMod 933059) ≠ 0 := by decide
theorem hpExp933059 : ¬ 933059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933061 : Nat.Prime 933061 := by norm_num
theorem hc1933061 : (K28Cubic.c1 : ZMod 933061) ≠ 0 := by decide
theorem hpExp933061 : ¬ 933061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933067 : Nat.Prime 933067 := by norm_num
theorem hc1933067 : (K28Cubic.c1 : ZMod 933067) ≠ 0 := by decide
theorem hpExp933067 : ¬ 933067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933073 : Nat.Prime 933073 := by norm_num
theorem hc1933073 : (K28Cubic.c1 : ZMod 933073) ≠ 0 := by decide
theorem hpExp933073 : ¬ 933073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933151 : Nat.Prime 933151 := by norm_num
theorem hc1933151 : (K28Cubic.c1 : ZMod 933151) ≠ 0 := by decide
theorem hpExp933151 : ¬ 933151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933157 : Nat.Prime 933157 := by norm_num
theorem hc1933157 : (K28Cubic.c1 : ZMod 933157) ≠ 0 := by decide
theorem hpExp933157 : ¬ 933157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933173 : Nat.Prime 933173 := by norm_num
theorem hc1933173 : (K28Cubic.c1 : ZMod 933173) ≠ 0 := by decide
theorem hpExp933173 : ¬ 933173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933199 : Nat.Prime 933199 := by norm_num
theorem hc1933199 : (K28Cubic.c1 : ZMod 933199) ≠ 0 := by decide
theorem hpExp933199 : ¬ 933199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933209 : Nat.Prime 933209 := by norm_num
theorem hc1933209 : (K28Cubic.c1 : ZMod 933209) ≠ 0 := by decide
theorem hpExp933209 : ¬ 933209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933217 : Nat.Prime 933217 := by norm_num
theorem hc1933217 : (K28Cubic.c1 : ZMod 933217) ≠ 0 := by decide
theorem hpExp933217 : ¬ 933217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933221 : Nat.Prime 933221 := by norm_num
theorem hc1933221 : (K28Cubic.c1 : ZMod 933221) ≠ 0 := by decide
theorem hpExp933221 : ¬ 933221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933241 : Nat.Prime 933241 := by norm_num
theorem hc1933241 : (K28Cubic.c1 : ZMod 933241) ≠ 0 := by decide
theorem hpExp933241 : ¬ 933241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933263 : Nat.Prime 933263 := by norm_num
theorem hc1933263 : (K28Cubic.c1 : ZMod 933263) ≠ 0 := by decide
theorem hpExp933263 : ¬ 933263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933269 : Nat.Prime 933269 := by norm_num
theorem hc1933269 : (K28Cubic.c1 : ZMod 933269) ≠ 0 := by decide
theorem hpExp933269 : ¬ 933269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933301 : Nat.Prime 933301 := by norm_num
theorem hc1933301 : (K28Cubic.c1 : ZMod 933301) ≠ 0 := by decide
theorem hpExp933301 : ¬ 933301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933313 : Nat.Prime 933313 := by norm_num
theorem hc1933313 : (K28Cubic.c1 : ZMod 933313) ≠ 0 := by decide
theorem hpExp933313 : ¬ 933313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933319 : Nat.Prime 933319 := by norm_num
theorem hc1933319 : (K28Cubic.c1 : ZMod 933319) ≠ 0 := by decide
theorem hpExp933319 : ¬ 933319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933329 : Nat.Prime 933329 := by norm_num
theorem hc1933329 : (K28Cubic.c1 : ZMod 933329) ≠ 0 := by decide
theorem hpExp933329 : ¬ 933329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933389 : Nat.Prime 933389 := by norm_num
theorem hc1933389 : (K28Cubic.c1 : ZMod 933389) ≠ 0 := by decide
theorem hpExp933389 : ¬ 933389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933403 : Nat.Prime 933403 := by norm_num
theorem hc1933403 : (K28Cubic.c1 : ZMod 933403) ≠ 0 := by decide
theorem hpExp933403 : ¬ 933403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933407 : Nat.Prime 933407 := by norm_num
theorem hc1933407 : (K28Cubic.c1 : ZMod 933407) ≠ 0 := by decide
theorem hpExp933407 : ¬ 933407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933421 : Nat.Prime 933421 := by norm_num
theorem hc1933421 : (K28Cubic.c1 : ZMod 933421) ≠ 0 := by decide
theorem hpExp933421 : ¬ 933421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933463 : Nat.Prime 933463 := by norm_num
theorem hc1933463 : (K28Cubic.c1 : ZMod 933463) ≠ 0 := by decide
theorem hpExp933463 : ¬ 933463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933479 : Nat.Prime 933479 := by norm_num
theorem hc1933479 : (K28Cubic.c1 : ZMod 933479) ≠ 0 := by decide
theorem hpExp933479 : ¬ 933479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933523 : Nat.Prime 933523 := by norm_num
theorem hc1933523 : (K28Cubic.c1 : ZMod 933523) ≠ 0 := by decide
theorem hpExp933523 : ¬ 933523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933551 : Nat.Prime 933551 := by norm_num
theorem hc1933551 : (K28Cubic.c1 : ZMod 933551) ≠ 0 := by decide
theorem hpExp933551 : ¬ 933551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933553 : Nat.Prime 933553 := by norm_num
theorem hc1933553 : (K28Cubic.c1 : ZMod 933553) ≠ 0 := by decide
theorem hpExp933553 : ¬ 933553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933563 : Nat.Prime 933563 := by norm_num
theorem hc1933563 : (K28Cubic.c1 : ZMod 933563) ≠ 0 := by decide
theorem hpExp933563 : ¬ 933563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933601 : Nat.Prime 933601 := by norm_num
theorem hc1933601 : (K28Cubic.c1 : ZMod 933601) ≠ 0 := by decide
theorem hpExp933601 : ¬ 933601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933607 : Nat.Prime 933607 := by norm_num
theorem hc1933607 : (K28Cubic.c1 : ZMod 933607) ≠ 0 := by decide
theorem hpExp933607 : ¬ 933607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933613 : Nat.Prime 933613 := by norm_num
theorem hc1933613 : (K28Cubic.c1 : ZMod 933613) ≠ 0 := by decide
theorem hpExp933613 : ¬ 933613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933649 : Nat.Prime 933649 := by norm_num
theorem hc1933649 : (K28Cubic.c1 : ZMod 933649) ≠ 0 := by decide
theorem hpExp933649 : ¬ 933649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933671 : Nat.Prime 933671 := by norm_num
theorem hc1933671 : (K28Cubic.c1 : ZMod 933671) ≠ 0 := by decide
theorem hpExp933671 : ¬ 933671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933677 : Nat.Prime 933677 := by norm_num
theorem hc1933677 : (K28Cubic.c1 : ZMod 933677) ≠ 0 := by decide
theorem hpExp933677 : ¬ 933677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933703 : Nat.Prime 933703 := by norm_num
theorem hc1933703 : (K28Cubic.c1 : ZMod 933703) ≠ 0 := by decide
theorem hpExp933703 : ¬ 933703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933739 : Nat.Prime 933739 := by norm_num
theorem hc1933739 : (K28Cubic.c1 : ZMod 933739) ≠ 0 := by decide
theorem hpExp933739 : ¬ 933739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933787 : Nat.Prime 933787 := by norm_num
theorem hc1933787 : (K28Cubic.c1 : ZMod 933787) ≠ 0 := by decide
theorem hpExp933787 : ¬ 933787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933797 : Nat.Prime 933797 := by norm_num
theorem hc1933797 : (K28Cubic.c1 : ZMod 933797) ≠ 0 := by decide
theorem hpExp933797 : ¬ 933797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933809 : Nat.Prime 933809 := by norm_num
theorem hc1933809 : (K28Cubic.c1 : ZMod 933809) ≠ 0 := by decide
theorem hpExp933809 : ¬ 933809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933811 : Nat.Prime 933811 := by norm_num
theorem hc1933811 : (K28Cubic.c1 : ZMod 933811) ≠ 0 := by decide
theorem hpExp933811 : ¬ 933811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933817 : Nat.Prime 933817 := by norm_num
theorem hc1933817 : (K28Cubic.c1 : ZMod 933817) ≠ 0 := by decide
theorem hpExp933817 : ¬ 933817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933839 : Nat.Prime 933839 := by norm_num
theorem hc1933839 : (K28Cubic.c1 : ZMod 933839) ≠ 0 := by decide
theorem hpExp933839 : ¬ 933839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933847 : Nat.Prime 933847 := by norm_num
theorem hc1933847 : (K28Cubic.c1 : ZMod 933847) ≠ 0 := by decide
theorem hpExp933847 : ¬ 933847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933853 : Nat.Prime 933853 := by norm_num
theorem hc1933853 : (K28Cubic.c1 : ZMod 933853) ≠ 0 := by decide
theorem hpExp933853 : ¬ 933853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933893 : Nat.Prime 933893 := by norm_num
theorem hc1933893 : (K28Cubic.c1 : ZMod 933893) ≠ 0 := by decide
theorem hpExp933893 : ¬ 933893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933923 : Nat.Prime 933923 := by norm_num
theorem hc1933923 : (K28Cubic.c1 : ZMod 933923) ≠ 0 := by decide
theorem hpExp933923 : ¬ 933923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933931 : Nat.Prime 933931 := by norm_num
theorem hc1933931 : (K28Cubic.c1 : ZMod 933931) ≠ 0 := by decide
theorem hpExp933931 : ¬ 933931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933943 : Nat.Prime 933943 := by norm_num
theorem hc1933943 : (K28Cubic.c1 : ZMod 933943) ≠ 0 := by decide
theorem hpExp933943 : ¬ 933943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933953 : Nat.Prime 933953 := by norm_num
theorem hc1933953 : (K28Cubic.c1 : ZMod 933953) ≠ 0 := by decide
theorem hpExp933953 : ¬ 933953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933973 : Nat.Prime 933973 := by norm_num
theorem hc1933973 : (K28Cubic.c1 : ZMod 933973) ≠ 0 := by decide
theorem hpExp933973 : ¬ 933973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp933979 : Nat.Prime 933979 := by norm_num
theorem hc1933979 : (K28Cubic.c1 : ZMod 933979) ≠ 0 := by decide
theorem hpExp933979 : ¬ 933979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 933979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934001 : Nat.Prime 934001 := by norm_num
theorem hc1934001 : (K28Cubic.c1 : ZMod 934001) ≠ 0 := by decide
theorem hpExp934001 : ¬ 934001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934009 : Nat.Prime 934009 := by norm_num
theorem hc1934009 : (K28Cubic.c1 : ZMod 934009) ≠ 0 := by decide
theorem hpExp934009 : ¬ 934009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934033 : Nat.Prime 934033 := by norm_num
theorem hc1934033 : (K28Cubic.c1 : ZMod 934033) ≠ 0 := by decide
theorem hpExp934033 : ¬ 934033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934039 : Nat.Prime 934039 := by norm_num
theorem hc1934039 : (K28Cubic.c1 : ZMod 934039) ≠ 0 := by decide
theorem hpExp934039 : ¬ 934039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934051 : Nat.Prime 934051 := by norm_num
theorem hc1934051 : (K28Cubic.c1 : ZMod 934051) ≠ 0 := by decide
theorem hpExp934051 : ¬ 934051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934057 : Nat.Prime 934057 := by norm_num
theorem hc1934057 : (K28Cubic.c1 : ZMod 934057) ≠ 0 := by decide
theorem hpExp934057 : ¬ 934057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934067 : Nat.Prime 934067 := by norm_num
theorem hc1934067 : (K28Cubic.c1 : ZMod 934067) ≠ 0 := by decide
theorem hpExp934067 : ¬ 934067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934079 : Nat.Prime 934079 := by norm_num
theorem hc1934079 : (K28Cubic.c1 : ZMod 934079) ≠ 0 := by decide
theorem hpExp934079 : ¬ 934079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934117 : Nat.Prime 934117 := by norm_num
theorem hc1934117 : (K28Cubic.c1 : ZMod 934117) ≠ 0 := by decide
theorem hpExp934117 : ¬ 934117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934121 : Nat.Prime 934121 := by norm_num
theorem hc1934121 : (K28Cubic.c1 : ZMod 934121) ≠ 0 := by decide
theorem hpExp934121 : ¬ 934121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934127 : Nat.Prime 934127 := by norm_num
theorem hc1934127 : (K28Cubic.c1 : ZMod 934127) ≠ 0 := by decide
theorem hpExp934127 : ¬ 934127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934187 : Nat.Prime 934187 := by norm_num
theorem hc1934187 : (K28Cubic.c1 : ZMod 934187) ≠ 0 := by decide
theorem hpExp934187 : ¬ 934187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934223 : Nat.Prime 934223 := by norm_num
theorem hc1934223 : (K28Cubic.c1 : ZMod 934223) ≠ 0 := by decide
theorem hpExp934223 : ¬ 934223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934259 : Nat.Prime 934259 := by norm_num
theorem hc1934259 : (K28Cubic.c1 : ZMod 934259) ≠ 0 := by decide
theorem hpExp934259 : ¬ 934259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934277 : Nat.Prime 934277 := by norm_num
theorem hc1934277 : (K28Cubic.c1 : ZMod 934277) ≠ 0 := by decide
theorem hpExp934277 : ¬ 934277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934301 : Nat.Prime 934301 := by norm_num
theorem hc1934301 : (K28Cubic.c1 : ZMod 934301) ≠ 0 := by decide
theorem hpExp934301 : ¬ 934301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934319 : Nat.Prime 934319 := by norm_num
theorem hc1934319 : (K28Cubic.c1 : ZMod 934319) ≠ 0 := by decide
theorem hpExp934319 : ¬ 934319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934343 : Nat.Prime 934343 := by norm_num
theorem hc1934343 : (K28Cubic.c1 : ZMod 934343) ≠ 0 := by decide
theorem hpExp934343 : ¬ 934343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934399 : Nat.Prime 934399 := by norm_num
theorem hc1934399 : (K28Cubic.c1 : ZMod 934399) ≠ 0 := by decide
theorem hpExp934399 : ¬ 934399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934403 : Nat.Prime 934403 := by norm_num
theorem hc1934403 : (K28Cubic.c1 : ZMod 934403) ≠ 0 := by decide
theorem hpExp934403 : ¬ 934403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934429 : Nat.Prime 934429 := by norm_num
theorem hc1934429 : (K28Cubic.c1 : ZMod 934429) ≠ 0 := by decide
theorem hpExp934429 : ¬ 934429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934469 : Nat.Prime 934469 := by norm_num
theorem hc1934469 : (K28Cubic.c1 : ZMod 934469) ≠ 0 := by decide
theorem hpExp934469 : ¬ 934469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934481 : Nat.Prime 934481 := by norm_num
theorem hc1934481 : (K28Cubic.c1 : ZMod 934481) ≠ 0 := by decide
theorem hpExp934481 : ¬ 934481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934487 : Nat.Prime 934487 := by norm_num
theorem hc1934487 : (K28Cubic.c1 : ZMod 934487) ≠ 0 := by decide
theorem hpExp934487 : ¬ 934487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934499 : Nat.Prime 934499 := by norm_num
theorem hc1934499 : (K28Cubic.c1 : ZMod 934499) ≠ 0 := by decide
theorem hpExp934499 : ¬ 934499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934517 : Nat.Prime 934517 := by norm_num
theorem hc1934517 : (K28Cubic.c1 : ZMod 934517) ≠ 0 := by decide
theorem hpExp934517 : ¬ 934517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934523 : Nat.Prime 934523 := by norm_num
theorem hc1934523 : (K28Cubic.c1 : ZMod 934523) ≠ 0 := by decide
theorem hpExp934523 : ¬ 934523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934537 : Nat.Prime 934537 := by norm_num
theorem hc1934537 : (K28Cubic.c1 : ZMod 934537) ≠ 0 := by decide
theorem hpExp934537 : ¬ 934537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934543 : Nat.Prime 934543 := by norm_num
theorem hc1934543 : (K28Cubic.c1 : ZMod 934543) ≠ 0 := by decide
theorem hpExp934543 : ¬ 934543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934547 : Nat.Prime 934547 := by norm_num
theorem hc1934547 : (K28Cubic.c1 : ZMod 934547) ≠ 0 := by decide
theorem hpExp934547 : ¬ 934547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934561 : Nat.Prime 934561 := by norm_num
theorem hc1934561 : (K28Cubic.c1 : ZMod 934561) ≠ 0 := by decide
theorem hpExp934561 : ¬ 934561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934597 : Nat.Prime 934597 := by norm_num
theorem hc1934597 : (K28Cubic.c1 : ZMod 934597) ≠ 0 := by decide
theorem hpExp934597 : ¬ 934597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934603 : Nat.Prime 934603 := by norm_num
theorem hc1934603 : (K28Cubic.c1 : ZMod 934603) ≠ 0 := by decide
theorem hpExp934603 : ¬ 934603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934613 : Nat.Prime 934613 := by norm_num
theorem hc1934613 : (K28Cubic.c1 : ZMod 934613) ≠ 0 := by decide
theorem hpExp934613 : ¬ 934613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934639 : Nat.Prime 934639 := by norm_num
theorem hc1934639 : (K28Cubic.c1 : ZMod 934639) ≠ 0 := by decide
theorem hpExp934639 : ¬ 934639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934669 : Nat.Prime 934669 := by norm_num
theorem hc1934669 : (K28Cubic.c1 : ZMod 934669) ≠ 0 := by decide
theorem hpExp934669 : ¬ 934669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934721 : Nat.Prime 934721 := by norm_num
theorem hc1934721 : (K28Cubic.c1 : ZMod 934721) ≠ 0 := by decide
theorem hpExp934721 : ¬ 934721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934723 : Nat.Prime 934723 := by norm_num
theorem hc1934723 : (K28Cubic.c1 : ZMod 934723) ≠ 0 := by decide
theorem hpExp934723 : ¬ 934723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934733 : Nat.Prime 934733 := by norm_num
theorem hc1934733 : (K28Cubic.c1 : ZMod 934733) ≠ 0 := by decide
theorem hpExp934733 : ¬ 934733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934753 : Nat.Prime 934753 := by norm_num
theorem hc1934753 : (K28Cubic.c1 : ZMod 934753) ≠ 0 := by decide
theorem hpExp934753 : ¬ 934753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934763 : Nat.Prime 934763 := by norm_num
theorem hc1934763 : (K28Cubic.c1 : ZMod 934763) ≠ 0 := by decide
theorem hpExp934763 : ¬ 934763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934799 : Nat.Prime 934799 := by norm_num
theorem hc1934799 : (K28Cubic.c1 : ZMod 934799) ≠ 0 := by decide
theorem hpExp934799 : ¬ 934799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934811 : Nat.Prime 934811 := by norm_num
theorem hc1934811 : (K28Cubic.c1 : ZMod 934811) ≠ 0 := by decide
theorem hpExp934811 : ¬ 934811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934831 : Nat.Prime 934831 := by norm_num
theorem hc1934831 : (K28Cubic.c1 : ZMod 934831) ≠ 0 := by decide
theorem hpExp934831 : ¬ 934831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934861 : Nat.Prime 934861 := by norm_num
theorem hc1934861 : (K28Cubic.c1 : ZMod 934861) ≠ 0 := by decide
theorem hpExp934861 : ¬ 934861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934883 : Nat.Prime 934883 := by norm_num
theorem hc1934883 : (K28Cubic.c1 : ZMod 934883) ≠ 0 := by decide
theorem hpExp934883 : ¬ 934883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934889 : Nat.Prime 934889 := by norm_num
theorem hc1934889 : (K28Cubic.c1 : ZMod 934889) ≠ 0 := by decide
theorem hpExp934889 : ¬ 934889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934891 : Nat.Prime 934891 := by norm_num
theorem hc1934891 : (K28Cubic.c1 : ZMod 934891) ≠ 0 := by decide
theorem hpExp934891 : ¬ 934891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp934897 : Nat.Prime 934897 := by norm_num
theorem hc1934897 : (K28Cubic.c1 : ZMod 934897) ≠ 0 := by decide
theorem hpExp934897 : ¬ 934897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 934897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block73472

/-- Raw-root certificates 73472 through 73727; original columns are stored explicitly. -/
def cert73472 : Fin 256 → RootCert := ![
  { original := ⟨73489, by norm_num⟩, p := 931757, hp := Block73472.hp931757, r := 825318, t := 406197, hrt := by decide, hc1 := Block73472.hc1931757, hpExp := Block73472.hpExp931757, ht := by decide },
  { original := ⟨73490, by norm_num⟩, p := 931789, hp := Block73472.hp931789, r := 772475, t := 15864, hrt := by decide, hc1 := Block73472.hc1931789, hpExp := Block73472.hpExp931789, ht := by decide },
  { original := ⟨73491, by norm_num⟩, p := 931811, hp := Block73472.hp931811, r := 501462, t := 730607, hrt := by decide, hc1 := Block73472.hc1931811, hpExp := Block73472.hpExp931811, ht := by decide },
  { original := ⟨73492, by norm_num⟩, p := 931849, hp := Block73472.hp931849, r := 567892, t := 250919, hrt := by decide, hc1 := Block73472.hc1931849, hpExp := Block73472.hpExp931849, ht := by decide },
  { original := ⟨73493, by norm_num⟩, p := 931849, hp := Block73472.hp931849, r := 786571, t := 285054, hrt := by decide, hc1 := Block73472.hc1931849, hpExp := Block73472.hpExp931849, ht := by decide },
  { original := ⟨73494, by norm_num⟩, p := 931849, hp := Block73472.hp931849, r := 850992, t := 395876, hrt := by decide, hc1 := Block73472.hc1931849, hpExp := Block73472.hpExp931849, ht := by decide },
  { original := ⟨73495, by norm_num⟩, p := 931859, hp := Block73472.hp931859, r := 107857, t := 8279, hrt := by decide, hc1 := Block73472.hc1931859, hpExp := Block73472.hpExp931859, ht := by decide },
  { original := ⟨73496, by norm_num⟩, p := 931859, hp := Block73472.hp931859, r := 228509, t := 828842, hrt := by decide, hc1 := Block73472.hc1931859, hpExp := Block73472.hpExp931859, ht := by decide },
  { original := ⟨73497, by norm_num⟩, p := 931859, hp := Block73472.hp931859, r := 863835, t := 94738, hrt := by decide, hc1 := Block73472.hc1931859, hpExp := Block73472.hpExp931859, ht := by decide },
  { original := ⟨73498, by norm_num⟩, p := 931873, hp := Block73472.hp931873, r := 137853, t := 449695, hrt := by decide, hc1 := Block73472.hc1931873, hpExp := Block73472.hpExp931873, ht := by decide },
  { original := ⟨73499, by norm_num⟩, p := 931873, hp := Block73472.hp931873, r := 206194, t := 270121, hrt := by decide, hc1 := Block73472.hc1931873, hpExp := Block73472.hpExp931873, ht := by decide },
  { original := ⟨73500, by norm_num⟩, p := 931873, hp := Block73472.hp931873, r := 671068, t := 212057, hrt := by decide, hc1 := Block73472.hc1931873, hpExp := Block73472.hpExp931873, ht := by decide },
  { original := ⟨73501, by norm_num⟩, p := 931877, hp := Block73472.hp931877, r := 404124, t := 804479, hrt := by decide, hc1 := Block73472.hc1931877, hpExp := Block73472.hpExp931877, ht := by decide },
  { original := ⟨73502, by norm_num⟩, p := 931883, hp := Block73472.hp931883, r := 29043, t := 525251, hrt := by decide, hc1 := Block73472.hc1931883, hpExp := Block73472.hpExp931883, ht := by decide },
  { original := ⟨73503, by norm_num⟩, p := 931883, hp := Block73472.hp931883, r := 401515, t := 564375, hrt := by decide, hc1 := Block73472.hc1931883, hpExp := Block73472.hpExp931883, ht := by decide },
  { original := ⟨73504, by norm_num⟩, p := 931883, hp := Block73472.hp931883, r := 844512, t := 774140, hrt := by decide, hc1 := Block73472.hc1931883, hpExp := Block73472.hpExp931883, ht := by decide },
  { original := ⟨73505, by norm_num⟩, p := 931907, hp := Block73472.hp931907, r := 773690, t := 416827, hrt := by decide, hc1 := Block73472.hc1931907, hpExp := Block73472.hpExp931907, ht := by decide },
  { original := ⟨73506, by norm_num⟩, p := 931913, hp := Block73472.hp931913, r := 613634, t := 11953, hrt := by decide, hc1 := Block73472.hc1931913, hpExp := Block73472.hpExp931913, ht := by decide },
  { original := ⟨73507, by norm_num⟩, p := 931921, hp := Block73472.hp931921, r := 441750, t := 692182, hrt := by decide, hc1 := Block73472.hc1931921, hpExp := Block73472.hpExp931921, ht := by decide },
  { original := ⟨73508, by norm_num⟩, p := 931933, hp := Block73472.hp931933, r := 375135, t := 618865, hrt := by decide, hc1 := Block73472.hc1931933, hpExp := Block73472.hpExp931933, ht := by decide },
  { original := ⟨73509, by norm_num⟩, p := 931943, hp := Block73472.hp931943, r := 483075, t := 869476, hrt := by decide, hc1 := Block73472.hc1931943, hpExp := Block73472.hpExp931943, ht := by decide },
  { original := ⟨73510, by norm_num⟩, p := 931949, hp := Block73472.hp931949, r := 29185, t := 253222, hrt := by decide, hc1 := Block73472.hc1931949, hpExp := Block73472.hpExp931949, ht := by decide },
  { original := ⟨73511, by norm_num⟩, p := 931949, hp := Block73472.hp931949, r := 147286, t := 22175, hrt := by decide, hc1 := Block73472.hc1931949, hpExp := Block73472.hpExp931949, ht := by decide },
  { original := ⟨73512, by norm_num⟩, p := 931949, hp := Block73472.hp931949, r := 845564, t := 656552, hrt := by decide, hc1 := Block73472.hc1931949, hpExp := Block73472.hpExp931949, ht := by decide },
  { original := ⟨73513, by norm_num⟩, p := 931967, hp := Block73472.hp931967, r := 670633, t := 32101, hrt := by decide, hc1 := Block73472.hc1931967, hpExp := Block73472.hpExp931967, ht := by decide },
  { original := ⟨73514, by norm_num⟩, p := 931981, hp := Block73472.hp931981, r := 837851, t := 209937, hrt := by decide, hc1 := Block73472.hc1931981, hpExp := Block73472.hpExp931981, ht := by decide },
  { original := ⟨73515, by norm_num⟩, p := 932003, hp := Block73472.hp932003, r := 740013, t := 751612, hrt := by decide, hc1 := Block73472.hc1932003, hpExp := Block73472.hpExp932003, ht := by decide },
  { original := ⟨73516, by norm_num⟩, p := 932021, hp := Block73472.hp932021, r := 121037, t := 665312, hrt := by decide, hc1 := Block73472.hc1932021, hpExp := Block73472.hpExp932021, ht := by decide },
  { original := ⟨73517, by norm_num⟩, p := 932039, hp := Block73472.hp932039, r := 266216, t := 387252, hrt := by decide, hc1 := Block73472.hc1932039, hpExp := Block73472.hpExp932039, ht := by decide },
  { original := ⟨73518, by norm_num⟩, p := 932039, hp := Block73472.hp932039, r := 303054, t := 254570, hrt := by decide, hc1 := Block73472.hc1932039, hpExp := Block73472.hpExp932039, ht := by decide },
  { original := ⟨73519, by norm_num⟩, p := 932039, hp := Block73472.hp932039, r := 508419, t := 290217, hrt := by decide, hc1 := Block73472.hc1932039, hpExp := Block73472.hpExp932039, ht := by decide },
  { original := ⟨73520, by norm_num⟩, p := 932051, hp := Block73472.hp932051, r := 578847, t := 269651, hrt := by decide, hc1 := Block73472.hc1932051, hpExp := Block73472.hpExp932051, ht := by decide },
  { original := ⟨73521, by norm_num⟩, p := 932081, hp := Block73472.hp932081, r := 687966, t := 569066, hrt := by decide, hc1 := Block73472.hc1932081, hpExp := Block73472.hpExp932081, ht := by decide },
  { original := ⟨73522, by norm_num⟩, p := 932117, hp := Block73472.hp932117, r := 165749, t := 562880, hrt := by decide, hc1 := Block73472.hc1932117, hpExp := Block73472.hpExp932117, ht := by decide },
  { original := ⟨73523, by norm_num⟩, p := 932131, hp := Block73472.hp932131, r := 920742, t := 788747, hrt := by decide, hc1 := Block73472.hc1932131, hpExp := Block73472.hpExp932131, ht := by decide },
  { original := ⟨73524, by norm_num⟩, p := 932149, hp := Block73472.hp932149, r := 750698, t := 816258, hrt := by decide, hc1 := Block73472.hc1932149, hpExp := Block73472.hpExp932149, ht := by decide },
  { original := ⟨73525, by norm_num⟩, p := 932153, hp := Block73472.hp932153, r := 799558, t := 599804, hrt := by decide, hc1 := Block73472.hc1932153, hpExp := Block73472.hpExp932153, ht := by decide },
  { original := ⟨73526, by norm_num⟩, p := 932177, hp := Block73472.hp932177, r := 495409, t := 685198, hrt := by decide, hc1 := Block73472.hc1932177, hpExp := Block73472.hpExp932177, ht := by decide },
  { original := ⟨73527, by norm_num⟩, p := 932203, hp := Block73472.hp932203, r := 275475, t := 32499, hrt := by decide, hc1 := Block73472.hc1932203, hpExp := Block73472.hpExp932203, ht := by decide },
  { original := ⟨73528, by norm_num⟩, p := 932203, hp := Block73472.hp932203, r := 355680, t := 107769, hrt := by decide, hc1 := Block73472.hc1932203, hpExp := Block73472.hpExp932203, ht := by decide },
  { original := ⟨73529, by norm_num⟩, p := 932203, hp := Block73472.hp932203, r := 525901, t := 791935, hrt := by decide, hc1 := Block73472.hc1932203, hpExp := Block73472.hpExp932203, ht := by decide },
  { original := ⟨73530, by norm_num⟩, p := 932207, hp := Block73472.hp932207, r := 764616, t := 210551, hrt := by decide, hc1 := Block73472.hc1932207, hpExp := Block73472.hpExp932207, ht := by decide },
  { original := ⟨73531, by norm_num⟩, p := 932209, hp := Block73472.hp932209, r := 114084, t := 828243, hrt := by decide, hc1 := Block73472.hc1932209, hpExp := Block73472.hpExp932209, ht := by decide },
  { original := ⟨73532, by norm_num⟩, p := 932209, hp := Block73472.hp932209, r := 349867, t := 308044, hrt := by decide, hc1 := Block73472.hc1932209, hpExp := Block73472.hpExp932209, ht := by decide },
  { original := ⟨73533, by norm_num⟩, p := 932209, hp := Block73472.hp932209, r := 682475, t := 728131, hrt := by decide, hc1 := Block73472.hc1932209, hpExp := Block73472.hpExp932209, ht := by decide },
  { original := ⟨73534, by norm_num⟩, p := 932221, hp := Block73472.hp932221, r := 326491, t := 62991, hrt := by decide, hc1 := Block73472.hc1932221, hpExp := Block73472.hpExp932221, ht := by decide },
  { original := ⟨73535, by norm_num⟩, p := 932227, hp := Block73472.hp932227, r := 836402, t := 475142, hrt := by decide, hc1 := Block73472.hc1932227, hpExp := Block73472.hpExp932227, ht := by decide },
  { original := ⟨73536, by norm_num⟩, p := 932231, hp := Block73472.hp932231, r := 278517, t := 702216, hrt := by decide, hc1 := Block73472.hc1932231, hpExp := Block73472.hpExp932231, ht := by decide },
  { original := ⟨73537, by norm_num⟩, p := 932303, hp := Block73472.hp932303, r := 739796, t := 368221, hrt := by decide, hc1 := Block73472.hc1932303, hpExp := Block73472.hpExp932303, ht := by decide },
  { original := ⟨73538, by norm_num⟩, p := 932317, hp := Block73472.hp932317, r := 27325, t := 830548, hrt := by decide, hc1 := Block73472.hc1932317, hpExp := Block73472.hpExp932317, ht := by decide },
  { original := ⟨73539, by norm_num⟩, p := 932317, hp := Block73472.hp932317, r := 244458, t := 267171, hrt := by decide, hc1 := Block73472.hc1932317, hpExp := Block73472.hpExp932317, ht := by decide },
  { original := ⟨73540, by norm_num⟩, p := 932317, hp := Block73472.hp932317, r := 281586, t := 766915, hrt := by decide, hc1 := Block73472.hc1932317, hpExp := Block73472.hpExp932317, ht := by decide },
  { original := ⟨73541, by norm_num⟩, p := 932353, hp := Block73472.hp932353, r := 159986, t := 508869, hrt := by decide, hc1 := Block73472.hc1932353, hpExp := Block73472.hpExp932353, ht := by decide },
  { original := ⟨73542, by norm_num⟩, p := 932353, hp := Block73472.hp932353, r := 467307, t := 213775, hrt := by decide, hc1 := Block73472.hc1932353, hpExp := Block73472.hpExp932353, ht := by decide },
  { original := ⟨73543, by norm_num⟩, p := 932353, hp := Block73472.hp932353, r := 595249, t := 209709, hrt := by decide, hc1 := Block73472.hc1932353, hpExp := Block73472.hpExp932353, ht := by decide },
  { original := ⟨73544, by norm_num⟩, p := 932413, hp := Block73472.hp932413, r := 623510, t := 190857, hrt := by decide, hc1 := Block73472.hc1932413, hpExp := Block73472.hpExp932413, ht := by decide },
  { original := ⟨73545, by norm_num⟩, p := 932417, hp := Block73472.hp932417, r := 88215, t := 384792, hrt := by decide, hc1 := Block73472.hc1932417, hpExp := Block73472.hpExp932417, ht := by decide },
  { original := ⟨73546, by norm_num⟩, p := 932431, hp := Block73472.hp932431, r := 347473, t := 516276, hrt := by decide, hc1 := Block73472.hc1932431, hpExp := Block73472.hpExp932431, ht := by decide },
  { original := ⟨73547, by norm_num⟩, p := 932471, hp := Block73472.hp932471, r := 181802, t := 263370, hrt := by decide, hc1 := Block73472.hc1932471, hpExp := Block73472.hpExp932471, ht := by decide },
  { original := ⟨73548, by norm_num⟩, p := 932471, hp := Block73472.hp932471, r := 862713, t := 309607, hrt := by decide, hc1 := Block73472.hc1932471, hpExp := Block73472.hpExp932471, ht := by decide },
  { original := ⟨73549, by norm_num⟩, p := 932471, hp := Block73472.hp932471, r := 876358, t := 359494, hrt := by decide, hc1 := Block73472.hc1932471, hpExp := Block73472.hpExp932471, ht := by decide },
  { original := ⟨73550, by norm_num⟩, p := 932483, hp := Block73472.hp932483, r := 728158, t := 848772, hrt := by decide, hc1 := Block73472.hc1932483, hpExp := Block73472.hpExp932483, ht := by decide },
  { original := ⟨73551, by norm_num⟩, p := 932513, hp := Block73472.hp932513, r := 122571, t := 830167, hrt := by decide, hc1 := Block73472.hc1932513, hpExp := Block73472.hpExp932513, ht := by decide },
  { original := ⟨73552, by norm_num⟩, p := 932513, hp := Block73472.hp932513, r := 565166, t := 388090, hrt := by decide, hc1 := Block73472.hc1932513, hpExp := Block73472.hpExp932513, ht := by decide },
  { original := ⟨73553, by norm_num⟩, p := 932513, hp := Block73472.hp932513, r := 762232, t := 646769, hrt := by decide, hc1 := Block73472.hc1932513, hpExp := Block73472.hpExp932513, ht := by decide },
  { original := ⟨73554, by norm_num⟩, p := 932521, hp := Block73472.hp932521, r := 264554, t := 872074, hrt := by decide, hc1 := Block73472.hc1932521, hpExp := Block73472.hpExp932521, ht := by decide },
  { original := ⟨73555, by norm_num⟩, p := 932521, hp := Block73472.hp932521, r := 369551, t := 185273, hrt := by decide, hc1 := Block73472.hc1932521, hpExp := Block73472.hpExp932521, ht := by decide },
  { original := ⟨73556, by norm_num⟩, p := 932521, hp := Block73472.hp932521, r := 695271, t := 807695, hrt := by decide, hc1 := Block73472.hc1932521, hpExp := Block73472.hpExp932521, ht := by decide },
  { original := ⟨73557, by norm_num⟩, p := 932537, hp := Block73472.hp932537, r := 754878, t := 141006, hrt := by decide, hc1 := Block73472.hc1932537, hpExp := Block73472.hpExp932537, ht := by decide },
  { original := ⟨73558, by norm_num⟩, p := 932557, hp := Block73472.hp932557, r := 207205, t := 605516, hrt := by decide, hc1 := Block73472.hc1932557, hpExp := Block73472.hpExp932557, ht := by decide },
  { original := ⟨73559, by norm_num⟩, p := 932579, hp := Block73472.hp932579, r := 903109, t := 551547, hrt := by decide, hc1 := Block73472.hc1932579, hpExp := Block73472.hpExp932579, ht := by decide },
  { original := ⟨73560, by norm_num⟩, p := 932587, hp := Block73472.hp932587, r := 764518, t := 818654, hrt := by decide, hc1 := Block73472.hc1932587, hpExp := Block73472.hpExp932587, ht := by decide },
  { original := ⟨73561, by norm_num⟩, p := 932593, hp := Block73472.hp932593, r := 89507, t := 44508, hrt := by decide, hc1 := Block73472.hc1932593, hpExp := Block73472.hpExp932593, ht := by decide },
  { original := ⟨73562, by norm_num⟩, p := 932597, hp := Block73472.hp932597, r := 343210, t := 105606, hrt := by decide, hc1 := Block73472.hc1932597, hpExp := Block73472.hpExp932597, ht := by decide },
  { original := ⟨73563, by norm_num⟩, p := 932609, hp := Block73472.hp932609, r := 658591, t := 274162, hrt := by decide, hc1 := Block73472.hc1932609, hpExp := Block73472.hpExp932609, ht := by decide },
  { original := ⟨73564, by norm_num⟩, p := 932609, hp := Block73472.hp932609, r := 723544, t := 537775, hrt := by decide, hc1 := Block73472.hc1932609, hpExp := Block73472.hpExp932609, ht := by decide },
  { original := ⟨73565, by norm_num⟩, p := 932609, hp := Block73472.hp932609, r := 766016, t := 120672, hrt := by decide, hc1 := Block73472.hc1932609, hpExp := Block73472.hpExp932609, ht := by decide },
  { original := ⟨73566, by norm_num⟩, p := 932647, hp := Block73472.hp932647, r := 561657, t := 586399, hrt := by decide, hc1 := Block73472.hc1932647, hpExp := Block73472.hpExp932647, ht := by decide },
  { original := ⟨73567, by norm_num⟩, p := 932651, hp := Block73472.hp932651, r := 637318, t := 328557, hrt := by decide, hc1 := Block73472.hc1932651, hpExp := Block73472.hpExp932651, ht := by decide },
  { original := ⟨73568, by norm_num⟩, p := 932681, hp := Block73472.hp932681, r := 133333, t := 625319, hrt := by decide, hc1 := Block73472.hc1932681, hpExp := Block73472.hpExp932681, ht := by decide },
  { original := ⟨73569, by norm_num⟩, p := 932683, hp := Block73472.hp932683, r := 678928, t := 885143, hrt := by decide, hc1 := Block73472.hc1932683, hpExp := Block73472.hpExp932683, ht := by decide },
  { original := ⟨73570, by norm_num⟩, p := 932761, hp := Block73472.hp932761, r := 407683, t := 222840, hrt := by decide, hc1 := Block73472.hc1932761, hpExp := Block73472.hpExp932761, ht := by decide },
  { original := ⟨73571, by norm_num⟩, p := 932779, hp := Block73472.hp932779, r := 52810, t := 179795, hrt := by decide, hc1 := Block73472.hc1932779, hpExp := Block73472.hpExp932779, ht := by decide },
  { original := ⟨73572, by norm_num⟩, p := 932779, hp := Block73472.hp932779, r := 255494, t := 241868, hrt := by decide, hc1 := Block73472.hc1932779, hpExp := Block73472.hpExp932779, ht := by decide },
  { original := ⟨73573, by norm_num⟩, p := 932779, hp := Block73472.hp932779, r := 304558, t := 511116, hrt := by decide, hc1 := Block73472.hc1932779, hpExp := Block73472.hpExp932779, ht := by decide },
  { original := ⟨73574, by norm_num⟩, p := 932783, hp := Block73472.hp932783, r := 291885, t := 52863, hrt := by decide, hc1 := Block73472.hc1932783, hpExp := Block73472.hpExp932783, ht := by decide },
  { original := ⟨73575, by norm_num⟩, p := 932819, hp := Block73472.hp932819, r := 229599, t := 793550, hrt := by decide, hc1 := Block73472.hc1932819, hpExp := Block73472.hpExp932819, ht := by decide },
  { original := ⟨73576, by norm_num⟩, p := 932819, hp := Block73472.hp932819, r := 491791, t := 659237, hrt := by decide, hc1 := Block73472.hc1932819, hpExp := Block73472.hpExp932819, ht := by decide },
  { original := ⟨73577, by norm_num⟩, p := 932819, hp := Block73472.hp932819, r := 926874, t := 412851, hrt := by decide, hc1 := Block73472.hc1932819, hpExp := Block73472.hpExp932819, ht := by decide },
  { original := ⟨73578, by norm_num⟩, p := 932839, hp := Block73472.hp932839, r := 738951, t := 196534, hrt := by decide, hc1 := Block73472.hc1932839, hpExp := Block73472.hpExp932839, ht := by decide },
  { original := ⟨73579, by norm_num⟩, p := 932879, hp := Block73472.hp932879, r := 546302, t := 2292, hrt := by decide, hc1 := Block73472.hc1932879, hpExp := Block73472.hpExp932879, ht := by decide },
  { original := ⟨73580, by norm_num⟩, p := 932923, hp := Block73472.hp932923, r := 211531, t := 639849, hrt := by decide, hc1 := Block73472.hc1932923, hpExp := Block73472.hpExp932923, ht := by decide },
  { original := ⟨73581, by norm_num⟩, p := 932923, hp := Block73472.hp932923, r := 734215, t := 237018, hrt := by decide, hc1 := Block73472.hc1932923, hpExp := Block73472.hpExp932923, ht := by decide },
  { original := ⟨73582, by norm_num⟩, p := 932923, hp := Block73472.hp932923, r := 900277, t := 56056, hrt := by decide, hc1 := Block73472.hc1932923, hpExp := Block73472.hpExp932923, ht := by decide },
  { original := ⟨73583, by norm_num⟩, p := 932927, hp := Block73472.hp932927, r := 551992, t := 292950, hrt := by decide, hc1 := Block73472.hc1932927, hpExp := Block73472.hpExp932927, ht := by decide },
  { original := ⟨73584, by norm_num⟩, p := 932941, hp := Block73472.hp932941, r := 76645, t := 569943, hrt := by decide, hc1 := Block73472.hc1932941, hpExp := Block73472.hpExp932941, ht := by decide },
  { original := ⟨73585, by norm_num⟩, p := 932947, hp := Block73472.hp932947, r := 811938, t := 700727, hrt := by decide, hc1 := Block73472.hc1932947, hpExp := Block73472.hpExp932947, ht := by decide },
  { original := ⟨73586, by norm_num⟩, p := 932951, hp := Block73472.hp932951, r := 785398, t := 440977, hrt := by decide, hc1 := Block73472.hc1932951, hpExp := Block73472.hpExp932951, ht := by decide },
  { original := ⟨73587, by norm_num⟩, p := 932963, hp := Block73472.hp932963, r := 75097, t := 454267, hrt := by decide, hc1 := Block73472.hc1932963, hpExp := Block73472.hpExp932963, ht := by decide },
  { original := ⟨73588, by norm_num⟩, p := 932969, hp := Block73472.hp932969, r := 94285, t := 884143, hrt := by decide, hc1 := Block73472.hc1932969, hpExp := Block73472.hpExp932969, ht := by decide },
  { original := ⟨73589, by norm_num⟩, p := 932999, hp := Block73472.hp932999, r := 241578, t := 604359, hrt := by decide, hc1 := Block73472.hc1932999, hpExp := Block73472.hpExp932999, ht := by decide },
  { original := ⟨73590, by norm_num⟩, p := 933019, hp := Block73472.hp933019, r := 536833, t := 765449, hrt := by decide, hc1 := Block73472.hc1933019, hpExp := Block73472.hpExp933019, ht := by decide },
  { original := ⟨73591, by norm_num⟩, p := 933059, hp := Block73472.hp933059, r := 332813, t := 186933, hrt := by decide, hc1 := Block73472.hc1933059, hpExp := Block73472.hpExp933059, ht := by decide },
  { original := ⟨73592, by norm_num⟩, p := 933059, hp := Block73472.hp933059, r := 368429, t := 234353, hrt := by decide, hc1 := Block73472.hc1933059, hpExp := Block73472.hpExp933059, ht := by decide },
  { original := ⟨73593, by norm_num⟩, p := 933059, hp := Block73472.hp933059, r := 419774, t := 511773, hrt := by decide, hc1 := Block73472.hc1933059, hpExp := Block73472.hpExp933059, ht := by decide },
  { original := ⟨73594, by norm_num⟩, p := 933061, hp := Block73472.hp933061, r := 509647, t := 837210, hrt := by decide, hc1 := Block73472.hc1933061, hpExp := Block73472.hpExp933061, ht := by decide },
  { original := ⟨73595, by norm_num⟩, p := 933067, hp := Block73472.hp933067, r := 833394, t := 831322, hrt := by decide, hc1 := Block73472.hc1933067, hpExp := Block73472.hpExp933067, ht := by decide },
  { original := ⟨73596, by norm_num⟩, p := 933073, hp := Block73472.hp933073, r := 731705, t := 27305, hrt := by decide, hc1 := Block73472.hc1933073, hpExp := Block73472.hpExp933073, ht := by decide },
  { original := ⟨73597, by norm_num⟩, p := 933151, hp := Block73472.hp933151, r := 234518, t := 923737, hrt := by decide, hc1 := Block73472.hc1933151, hpExp := Block73472.hpExp933151, ht := by decide },
  { original := ⟨73598, by norm_num⟩, p := 933157, hp := Block73472.hp933157, r := 376629, t := 789264, hrt := by decide, hc1 := Block73472.hc1933157, hpExp := Block73472.hpExp933157, ht := by decide },
  { original := ⟨73599, by norm_num⟩, p := 933157, hp := Block73472.hp933157, r := 848620, t := 619971, hrt := by decide, hc1 := Block73472.hc1933157, hpExp := Block73472.hpExp933157, ht := by decide },
  { original := ⟨73600, by norm_num⟩, p := 933157, hp := Block73472.hp933157, r := 896778, t := 457079, hrt := by decide, hc1 := Block73472.hc1933157, hpExp := Block73472.hpExp933157, ht := by decide },
  { original := ⟨73601, by norm_num⟩, p := 933173, hp := Block73472.hp933173, r := 115267, t := 334245, hrt := by decide, hc1 := Block73472.hc1933173, hpExp := Block73472.hpExp933173, ht := by decide },
  { original := ⟨73602, by norm_num⟩, p := 933199, hp := Block73472.hp933199, r := 147251, t := 652148, hrt := by decide, hc1 := Block73472.hc1933199, hpExp := Block73472.hpExp933199, ht := by decide },
  { original := ⟨73603, by norm_num⟩, p := 933209, hp := Block73472.hp933209, r := 117539, t := 896387, hrt := by decide, hc1 := Block73472.hc1933209, hpExp := Block73472.hpExp933209, ht := by decide },
  { original := ⟨73604, by norm_num⟩, p := 933209, hp := Block73472.hp933209, r := 197257, t := 923218, hrt := by decide, hc1 := Block73472.hc1933209, hpExp := Block73472.hpExp933209, ht := by decide },
  { original := ⟨73605, by norm_num⟩, p := 933209, hp := Block73472.hp933209, r := 782009, t := 46813, hrt := by decide, hc1 := Block73472.hc1933209, hpExp := Block73472.hpExp933209, ht := by decide },
  { original := ⟨73606, by norm_num⟩, p := 933217, hp := Block73472.hp933217, r := 76906, t := 546294, hrt := by decide, hc1 := Block73472.hc1933217, hpExp := Block73472.hpExp933217, ht := by decide },
  { original := ⟨73607, by norm_num⟩, p := 933217, hp := Block73472.hp933217, r := 613041, t := 349791, hrt := by decide, hc1 := Block73472.hc1933217, hpExp := Block73472.hpExp933217, ht := by decide },
  { original := ⟨73608, by norm_num⟩, p := 933217, hp := Block73472.hp933217, r := 763366, t := 37132, hrt := by decide, hc1 := Block73472.hc1933217, hpExp := Block73472.hpExp933217, ht := by decide },
  { original := ⟨73609, by norm_num⟩, p := 933221, hp := Block73472.hp933221, r := 197018, t := 435847, hrt := by decide, hc1 := Block73472.hc1933221, hpExp := Block73472.hpExp933221, ht := by decide },
  { original := ⟨73610, by norm_num⟩, p := 933221, hp := Block73472.hp933221, r := 471778, t := 430829, hrt := by decide, hc1 := Block73472.hc1933221, hpExp := Block73472.hpExp933221, ht := by decide },
  { original := ⟨73611, by norm_num⟩, p := 933221, hp := Block73472.hp933221, r := 663130, t := 66545, hrt := by decide, hc1 := Block73472.hc1933221, hpExp := Block73472.hpExp933221, ht := by decide },
  { original := ⟨73612, by norm_num⟩, p := 933241, hp := Block73472.hp933241, r := 16058, t := 300777, hrt := by decide, hc1 := Block73472.hc1933241, hpExp := Block73472.hpExp933241, ht := by decide },
  { original := ⟨73613, by norm_num⟩, p := 933263, hp := Block73472.hp933263, r := 214126, t := 235428, hrt := by decide, hc1 := Block73472.hc1933263, hpExp := Block73472.hpExp933263, ht := by decide },
  { original := ⟨73614, by norm_num⟩, p := 933263, hp := Block73472.hp933263, r := 376131, t := 139608, hrt := by decide, hc1 := Block73472.hc1933263, hpExp := Block73472.hpExp933263, ht := by decide },
  { original := ⟨73615, by norm_num⟩, p := 933263, hp := Block73472.hp933263, r := 557261, t := 558227, hrt := by decide, hc1 := Block73472.hc1933263, hpExp := Block73472.hpExp933263, ht := by decide },
  { original := ⟨73616, by norm_num⟩, p := 933269, hp := Block73472.hp933269, r := 256860, t := 365870, hrt := by decide, hc1 := Block73472.hc1933269, hpExp := Block73472.hpExp933269, ht := by decide },
  { original := ⟨73617, by norm_num⟩, p := 933301, hp := Block73472.hp933301, r := 799981, t := 386429, hrt := by decide, hc1 := Block73472.hc1933301, hpExp := Block73472.hpExp933301, ht := by decide },
  { original := ⟨73618, by norm_num⟩, p := 933313, hp := Block73472.hp933313, r := 11931, t := 699209, hrt := by decide, hc1 := Block73472.hc1933313, hpExp := Block73472.hpExp933313, ht := by decide },
  { original := ⟨73619, by norm_num⟩, p := 933313, hp := Block73472.hp933313, r := 480401, t := 97365, hrt := by decide, hc1 := Block73472.hc1933313, hpExp := Block73472.hpExp933313, ht := by decide },
  { original := ⟨73620, by norm_num⟩, p := 933313, hp := Block73472.hp933313, r := 610169, t := 136739, hrt := by decide, hc1 := Block73472.hc1933313, hpExp := Block73472.hpExp933313, ht := by decide },
  { original := ⟨73621, by norm_num⟩, p := 933319, hp := Block73472.hp933319, r := 265649, t := 917959, hrt := by decide, hc1 := Block73472.hc1933319, hpExp := Block73472.hpExp933319, ht := by decide },
  { original := ⟨73622, by norm_num⟩, p := 933329, hp := Block73472.hp933329, r := 44485, t := 138565, hrt := by decide, hc1 := Block73472.hc1933329, hpExp := Block73472.hpExp933329, ht := by decide },
  { original := ⟨73623, by norm_num⟩, p := 933389, hp := Block73472.hp933389, r := 266475, t := 752038, hrt := by decide, hc1 := Block73472.hc1933389, hpExp := Block73472.hpExp933389, ht := by decide },
  { original := ⟨73624, by norm_num⟩, p := 933389, hp := Block73472.hp933389, r := 356866, t := 828441, hrt := by decide, hc1 := Block73472.hc1933389, hpExp := Block73472.hpExp933389, ht := by decide },
  { original := ⟨73625, by norm_num⟩, p := 933389, hp := Block73472.hp933389, r := 862135, t := 286299, hrt := by decide, hc1 := Block73472.hc1933389, hpExp := Block73472.hpExp933389, ht := by decide },
  { original := ⟨73626, by norm_num⟩, p := 933403, hp := Block73472.hp933403, r := 136516, t := 18367, hrt := by decide, hc1 := Block73472.hc1933403, hpExp := Block73472.hpExp933403, ht := by decide },
  { original := ⟨73627, by norm_num⟩, p := 933407, hp := Block73472.hp933407, r := 889594, t := 439204, hrt := by decide, hc1 := Block73472.hc1933407, hpExp := Block73472.hpExp933407, ht := by decide },
  { original := ⟨73628, by norm_num⟩, p := 933421, hp := Block73472.hp933421, r := 2949, t := 51361, hrt := by decide, hc1 := Block73472.hc1933421, hpExp := Block73472.hpExp933421, ht := by decide },
  { original := ⟨73629, by norm_num⟩, p := 933463, hp := Block73472.hp933463, r := 140685, t := 144763, hrt := by decide, hc1 := Block73472.hc1933463, hpExp := Block73472.hpExp933463, ht := by decide },
  { original := ⟨73630, by norm_num⟩, p := 933463, hp := Block73472.hp933463, r := 712990, t := 400935, hrt := by decide, hc1 := Block73472.hc1933463, hpExp := Block73472.hpExp933463, ht := by decide },
  { original := ⟨73631, by norm_num⟩, p := 933463, hp := Block73472.hp933463, r := 758289, t := 387765, hrt := by decide, hc1 := Block73472.hc1933463, hpExp := Block73472.hpExp933463, ht := by decide },
  { original := ⟨73632, by norm_num⟩, p := 933479, hp := Block73472.hp933479, r := 329091, t := 430107, hrt := by decide, hc1 := Block73472.hc1933479, hpExp := Block73472.hpExp933479, ht := by decide },
  { original := ⟨73633, by norm_num⟩, p := 933523, hp := Block73472.hp933523, r := 567393, t := 797921, hrt := by decide, hc1 := Block73472.hc1933523, hpExp := Block73472.hpExp933523, ht := by decide },
  { original := ⟨73634, by norm_num⟩, p := 933551, hp := Block73472.hp933551, r := 348671, t := 518994, hrt := by decide, hc1 := Block73472.hc1933551, hpExp := Block73472.hpExp933551, ht := by decide },
  { original := ⟨73635, by norm_num⟩, p := 933553, hp := Block73472.hp933553, r := 385113, t := 402784, hrt := by decide, hc1 := Block73472.hc1933553, hpExp := Block73472.hpExp933553, ht := by decide },
  { original := ⟨73636, by norm_num⟩, p := 933563, hp := Block73472.hp933563, r := 883035, t := 353535, hrt := by decide, hc1 := Block73472.hc1933563, hpExp := Block73472.hpExp933563, ht := by decide },
  { original := ⟨73637, by norm_num⟩, p := 933601, hp := Block73472.hp933601, r := 378630, t := 813936, hrt := by decide, hc1 := Block73472.hc1933601, hpExp := Block73472.hpExp933601, ht := by decide },
  { original := ⟨73638, by norm_num⟩, p := 933601, hp := Block73472.hp933601, r := 458526, t := 628700, hrt := by decide, hc1 := Block73472.hc1933601, hpExp := Block73472.hpExp933601, ht := by decide },
  { original := ⟨73639, by norm_num⟩, p := 933601, hp := Block73472.hp933601, r := 707593, t := 424566, hrt := by decide, hc1 := Block73472.hc1933601, hpExp := Block73472.hpExp933601, ht := by decide },
  { original := ⟨73640, by norm_num⟩, p := 933607, hp := Block73472.hp933607, r := 73380, t := 438203, hrt := by decide, hc1 := Block73472.hc1933607, hpExp := Block73472.hpExp933607, ht := by decide },
  { original := ⟨73641, by norm_num⟩, p := 933607, hp := Block73472.hp933607, r := 371952, t := 642237, hrt := by decide, hc1 := Block73472.hc1933607, hpExp := Block73472.hpExp933607, ht := by decide },
  { original := ⟨73642, by norm_num⟩, p := 933607, hp := Block73472.hp933607, r := 821398, t := 786774, hrt := by decide, hc1 := Block73472.hc1933607, hpExp := Block73472.hpExp933607, ht := by decide },
  { original := ⟨73643, by norm_num⟩, p := 933613, hp := Block73472.hp933613, r := 176541, t := 355961, hrt := by decide, hc1 := Block73472.hc1933613, hpExp := Block73472.hpExp933613, ht := by decide },
  { original := ⟨73644, by norm_num⟩, p := 933649, hp := Block73472.hp933649, r := 490853, t := 684519, hrt := by decide, hc1 := Block73472.hc1933649, hpExp := Block73472.hpExp933649, ht := by decide },
  { original := ⟨73645, by norm_num⟩, p := 933671, hp := Block73472.hp933671, r := 413376, t := 922230, hrt := by decide, hc1 := Block73472.hc1933671, hpExp := Block73472.hpExp933671, ht := by decide },
  { original := ⟨73646, by norm_num⟩, p := 933677, hp := Block73472.hp933677, r := 12759, t := 332687, hrt := by decide, hc1 := Block73472.hc1933677, hpExp := Block73472.hpExp933677, ht := by decide },
  { original := ⟨73647, by norm_num⟩, p := 933677, hp := Block73472.hp933677, r := 122357, t := 92241, hrt := by decide, hc1 := Block73472.hc1933677, hpExp := Block73472.hpExp933677, ht := by decide },
  { original := ⟨73648, by norm_num⟩, p := 933677, hp := Block73472.hp933677, r := 166698, t := 508749, hrt := by decide, hc1 := Block73472.hc1933677, hpExp := Block73472.hpExp933677, ht := by decide },
  { original := ⟨73649, by norm_num⟩, p := 933703, hp := Block73472.hp933703, r := 227187, t := 266659, hrt := by decide, hc1 := Block73472.hc1933703, hpExp := Block73472.hpExp933703, ht := by decide },
  { original := ⟨73650, by norm_num⟩, p := 933703, hp := Block73472.hp933703, r := 590854, t := 857259, hrt := by decide, hc1 := Block73472.hc1933703, hpExp := Block73472.hpExp933703, ht := by decide },
  { original := ⟨73651, by norm_num⟩, p := 933703, hp := Block73472.hp933703, r := 758760, t := 743488, hrt := by decide, hc1 := Block73472.hc1933703, hpExp := Block73472.hpExp933703, ht := by decide },
  { original := ⟨73652, by norm_num⟩, p := 933739, hp := Block73472.hp933739, r := 294457, t := 14877, hrt := by decide, hc1 := Block73472.hc1933739, hpExp := Block73472.hpExp933739, ht := by decide },
  { original := ⟨73653, by norm_num⟩, p := 933787, hp := Block73472.hp933787, r := 85806, t := 276931, hrt := by decide, hc1 := Block73472.hc1933787, hpExp := Block73472.hpExp933787, ht := by decide },
  { original := ⟨73654, by norm_num⟩, p := 933787, hp := Block73472.hp933787, r := 104824, t := 117400, hrt := by decide, hc1 := Block73472.hc1933787, hpExp := Block73472.hpExp933787, ht := by decide },
  { original := ⟨73655, by norm_num⟩, p := 933787, hp := Block73472.hp933787, r := 336968, t := 539456, hrt := by decide, hc1 := Block73472.hc1933787, hpExp := Block73472.hpExp933787, ht := by decide },
  { original := ⟨73656, by norm_num⟩, p := 933797, hp := Block73472.hp933797, r := 429858, t := 482454, hrt := by decide, hc1 := Block73472.hc1933797, hpExp := Block73472.hpExp933797, ht := by decide },
  { original := ⟨73657, by norm_num⟩, p := 933809, hp := Block73472.hp933809, r := 579360, t := 911841, hrt := by decide, hc1 := Block73472.hc1933809, hpExp := Block73472.hpExp933809, ht := by decide },
  { original := ⟨73658, by norm_num⟩, p := 933811, hp := Block73472.hp933811, r := 513586, t := 878644, hrt := by decide, hc1 := Block73472.hc1933811, hpExp := Block73472.hpExp933811, ht := by decide },
  { original := ⟨73659, by norm_num⟩, p := 933817, hp := Block73472.hp933817, r := 196614, t := 143357, hrt := by decide, hc1 := Block73472.hc1933817, hpExp := Block73472.hpExp933817, ht := by decide },
  { original := ⟨73660, by norm_num⟩, p := 933839, hp := Block73472.hp933839, r := 127229, t := 662795, hrt := by decide, hc1 := Block73472.hc1933839, hpExp := Block73472.hpExp933839, ht := by decide },
  { original := ⟨73661, by norm_num⟩, p := 933847, hp := Block73472.hp933847, r := 622041, t := 577333, hrt := by decide, hc1 := Block73472.hc1933847, hpExp := Block73472.hpExp933847, ht := by decide },
  { original := ⟨73662, by norm_num⟩, p := 933853, hp := Block73472.hp933853, r := 645833, t := 6500, hrt := by decide, hc1 := Block73472.hc1933853, hpExp := Block73472.hpExp933853, ht := by decide },
  { original := ⟨73663, by norm_num⟩, p := 933893, hp := Block73472.hp933893, r := 757952, t := 806607, hrt := by decide, hc1 := Block73472.hc1933893, hpExp := Block73472.hpExp933893, ht := by decide },
  { original := ⟨73664, by norm_num⟩, p := 933923, hp := Block73472.hp933923, r := 280676, t := 811125, hrt := by decide, hc1 := Block73472.hc1933923, hpExp := Block73472.hpExp933923, ht := by decide },
  { original := ⟨73665, by norm_num⟩, p := 933923, hp := Block73472.hp933923, r := 637057, t := 460661, hrt := by decide, hc1 := Block73472.hc1933923, hpExp := Block73472.hpExp933923, ht := by decide },
  { original := ⟨73666, by norm_num⟩, p := 933923, hp := Block73472.hp933923, r := 816147, t := 596060, hrt := by decide, hc1 := Block73472.hc1933923, hpExp := Block73472.hpExp933923, ht := by decide },
  { original := ⟨73667, by norm_num⟩, p := 933931, hp := Block73472.hp933931, r := 437129, t := 730548, hrt := by decide, hc1 := Block73472.hc1933931, hpExp := Block73472.hpExp933931, ht := by decide },
  { original := ⟨73668, by norm_num⟩, p := 933931, hp := Block73472.hp933931, r := 907095, t := 454089, hrt := by decide, hc1 := Block73472.hc1933931, hpExp := Block73472.hpExp933931, ht := by decide },
  { original := ⟨73669, by norm_num⟩, p := 933931, hp := Block73472.hp933931, r := 932289, t := 683225, hrt := by decide, hc1 := Block73472.hc1933931, hpExp := Block73472.hpExp933931, ht := by decide },
  { original := ⟨73670, by norm_num⟩, p := 933943, hp := Block73472.hp933943, r := 823194, t := 19613, hrt := by decide, hc1 := Block73472.hc1933943, hpExp := Block73472.hpExp933943, ht := by decide },
  { original := ⟨73671, by norm_num⟩, p := 933953, hp := Block73472.hp933953, r := 460553, t := 610592, hrt := by decide, hc1 := Block73472.hc1933953, hpExp := Block73472.hpExp933953, ht := by decide },
  { original := ⟨73672, by norm_num⟩, p := 933973, hp := Block73472.hp933973, r := 532343, t := 833609, hrt := by decide, hc1 := Block73472.hc1933973, hpExp := Block73472.hpExp933973, ht := by decide },
  { original := ⟨73673, by norm_num⟩, p := 933979, hp := Block73472.hp933979, r := 3921, t := 467589, hrt := by decide, hc1 := Block73472.hc1933979, hpExp := Block73472.hpExp933979, ht := by decide },
  { original := ⟨73674, by norm_num⟩, p := 934001, hp := Block73472.hp934001, r := 498648, t := 21510, hrt := by decide, hc1 := Block73472.hc1934001, hpExp := Block73472.hpExp934001, ht := by decide },
  { original := ⟨73675, by norm_num⟩, p := 934009, hp := Block73472.hp934009, r := 339465, t := 558572, hrt := by decide, hc1 := Block73472.hc1934009, hpExp := Block73472.hpExp934009, ht := by decide },
  { original := ⟨73676, by norm_num⟩, p := 934033, hp := Block73472.hp934033, r := 350263, t := 545994, hrt := by decide, hc1 := Block73472.hc1934033, hpExp := Block73472.hpExp934033, ht := by decide },
  { original := ⟨73677, by norm_num⟩, p := 934039, hp := Block73472.hp934039, r := 851016, t := 446762, hrt := by decide, hc1 := Block73472.hc1934039, hpExp := Block73472.hpExp934039, ht := by decide },
  { original := ⟨73678, by norm_num⟩, p := 934051, hp := Block73472.hp934051, r := 832738, t := 635085, hrt := by decide, hc1 := Block73472.hc1934051, hpExp := Block73472.hpExp934051, ht := by decide },
  { original := ⟨73679, by norm_num⟩, p := 934057, hp := Block73472.hp934057, r := 816986, t := 689142, hrt := by decide, hc1 := Block73472.hc1934057, hpExp := Block73472.hpExp934057, ht := by decide },
  { original := ⟨73680, by norm_num⟩, p := 934067, hp := Block73472.hp934067, r := 878787, t := 838559, hrt := by decide, hc1 := Block73472.hc1934067, hpExp := Block73472.hpExp934067, ht := by decide },
  { original := ⟨73681, by norm_num⟩, p := 934079, hp := Block73472.hp934079, r := 639185, t := 259598, hrt := by decide, hc1 := Block73472.hc1934079, hpExp := Block73472.hpExp934079, ht := by decide },
  { original := ⟨73682, by norm_num⟩, p := 934117, hp := Block73472.hp934117, r := 241017, t := 118277, hrt := by decide, hc1 := Block73472.hc1934117, hpExp := Block73472.hpExp934117, ht := by decide },
  { original := ⟨73683, by norm_num⟩, p := 934121, hp := Block73472.hp934121, r := 595782, t := 534372, hrt := by decide, hc1 := Block73472.hc1934121, hpExp := Block73472.hpExp934121, ht := by decide },
  { original := ⟨73684, by norm_num⟩, p := 934127, hp := Block73472.hp934127, r := 179192, t := 888368, hrt := by decide, hc1 := Block73472.hc1934127, hpExp := Block73472.hpExp934127, ht := by decide },
  { original := ⟨73685, by norm_num⟩, p := 934127, hp := Block73472.hp934127, r := 215862, t := 721148, hrt := by decide, hc1 := Block73472.hc1934127, hpExp := Block73472.hpExp934127, ht := by decide },
  { original := ⟨73686, by norm_num⟩, p := 934127, hp := Block73472.hp934127, r := 405527, t := 258738, hrt := by decide, hc1 := Block73472.hc1934127, hpExp := Block73472.hpExp934127, ht := by decide },
  { original := ⟨73687, by norm_num⟩, p := 934187, hp := Block73472.hp934187, r := 206170, t := 925054, hrt := by decide, hc1 := Block73472.hc1934187, hpExp := Block73472.hpExp934187, ht := by decide },
  { original := ⟨73688, by norm_num⟩, p := 934187, hp := Block73472.hp934187, r := 374345, t := 203921, hrt := by decide, hc1 := Block73472.hc1934187, hpExp := Block73472.hpExp934187, ht := by decide },
  { original := ⟨73689, by norm_num⟩, p := 934187, hp := Block73472.hp934187, r := 780540, t := 739399, hrt := by decide, hc1 := Block73472.hc1934187, hpExp := Block73472.hpExp934187, ht := by decide },
  { original := ⟨73690, by norm_num⟩, p := 934223, hp := Block73472.hp934223, r := 914369, t := 74824, hrt := by decide, hc1 := Block73472.hc1934223, hpExp := Block73472.hpExp934223, ht := by decide },
  { original := ⟨73691, by norm_num⟩, p := 934259, hp := Block73472.hp934259, r := 612120, t := 292705, hrt := by decide, hc1 := Block73472.hc1934259, hpExp := Block73472.hpExp934259, ht := by decide },
  { original := ⟨73692, by norm_num⟩, p := 934277, hp := Block73472.hp934277, r := 35706, t := 219199, hrt := by decide, hc1 := Block73472.hc1934277, hpExp := Block73472.hpExp934277, ht := by decide },
  { original := ⟨73693, by norm_num⟩, p := 934301, hp := Block73472.hp934301, r := 766594, t := 161554, hrt := by decide, hc1 := Block73472.hc1934301, hpExp := Block73472.hpExp934301, ht := by decide },
  { original := ⟨73694, by norm_num⟩, p := 934319, hp := Block73472.hp934319, r := 619676, t := 24066, hrt := by decide, hc1 := Block73472.hc1934319, hpExp := Block73472.hpExp934319, ht := by decide },
  { original := ⟨73695, by norm_num⟩, p := 934343, hp := Block73472.hp934343, r := 701385, t := 875941, hrt := by decide, hc1 := Block73472.hc1934343, hpExp := Block73472.hpExp934343, ht := by decide },
  { original := ⟨73696, by norm_num⟩, p := 934399, hp := Block73472.hp934399, r := 706867, t := 801987, hrt := by decide, hc1 := Block73472.hc1934399, hpExp := Block73472.hpExp934399, ht := by decide },
  { original := ⟨73697, by norm_num⟩, p := 934403, hp := Block73472.hp934403, r := 185834, t := 746266, hrt := by decide, hc1 := Block73472.hc1934403, hpExp := Block73472.hpExp934403, ht := by decide },
  { original := ⟨73698, by norm_num⟩, p := 934403, hp := Block73472.hp934403, r := 562040, t := 676027, hrt := by decide, hc1 := Block73472.hc1934403, hpExp := Block73472.hpExp934403, ht := by decide },
  { original := ⟨73699, by norm_num⟩, p := 934403, hp := Block73472.hp934403, r := 697734, t := 446513, hrt := by decide, hc1 := Block73472.hc1934403, hpExp := Block73472.hpExp934403, ht := by decide },
  { original := ⟨73700, by norm_num⟩, p := 934429, hp := Block73472.hp934429, r := 666713, t := 59137, hrt := by decide, hc1 := Block73472.hc1934429, hpExp := Block73472.hpExp934429, ht := by decide },
  { original := ⟨73701, by norm_num⟩, p := 934469, hp := Block73472.hp934469, r := 150975, t := 600480, hrt := by decide, hc1 := Block73472.hc1934469, hpExp := Block73472.hpExp934469, ht := by decide },
  { original := ⟨73702, by norm_num⟩, p := 934481, hp := Block73472.hp934481, r := 421647, t := 300867, hrt := by decide, hc1 := Block73472.hc1934481, hpExp := Block73472.hpExp934481, ht := by decide },
  { original := ⟨73703, by norm_num⟩, p := 934487, hp := Block73472.hp934487, r := 239771, t := 670239, hrt := by decide, hc1 := Block73472.hc1934487, hpExp := Block73472.hpExp934487, ht := by decide },
  { original := ⟨73704, by norm_num⟩, p := 934487, hp := Block73472.hp934487, r := 698684, t := 278980, hrt := by decide, hc1 := Block73472.hc1934487, hpExp := Block73472.hpExp934487, ht := by decide },
  { original := ⟨73705, by norm_num⟩, p := 934487, hp := Block73472.hp934487, r := 815135, t := 919755, hrt := by decide, hc1 := Block73472.hc1934487, hpExp := Block73472.hpExp934487, ht := by decide },
  { original := ⟨73706, by norm_num⟩, p := 934499, hp := Block73472.hp934499, r := 568318, t := 870852, hrt := by decide, hc1 := Block73472.hc1934499, hpExp := Block73472.hpExp934499, ht := by decide },
  { original := ⟨73707, by norm_num⟩, p := 934517, hp := Block73472.hp934517, r := 212044, t := 830268, hrt := by decide, hc1 := Block73472.hc1934517, hpExp := Block73472.hpExp934517, ht := by decide },
  { original := ⟨73708, by norm_num⟩, p := 934523, hp := Block73472.hp934523, r := 524043, t := 435970, hrt := by decide, hc1 := Block73472.hc1934523, hpExp := Block73472.hpExp934523, ht := by decide },
  { original := ⟨73709, by norm_num⟩, p := 934537, hp := Block73472.hp934537, r := 283063, t := 681122, hrt := by decide, hc1 := Block73472.hc1934537, hpExp := Block73472.hpExp934537, ht := by decide },
  { original := ⟨73710, by norm_num⟩, p := 934543, hp := Block73472.hp934543, r := 643363, t := 681388, hrt := by decide, hc1 := Block73472.hc1934543, hpExp := Block73472.hpExp934543, ht := by decide },
  { original := ⟨73711, by norm_num⟩, p := 934547, hp := Block73472.hp934547, r := 600578, t := 420165, hrt := by decide, hc1 := Block73472.hc1934547, hpExp := Block73472.hpExp934547, ht := by decide },
  { original := ⟨73712, by norm_num⟩, p := 934561, hp := Block73472.hp934561, r := 444356, t := 104698, hrt := by decide, hc1 := Block73472.hc1934561, hpExp := Block73472.hpExp934561, ht := by decide },
  { original := ⟨73713, by norm_num⟩, p := 934561, hp := Block73472.hp934561, r := 470393, t := 597105, hrt := by decide, hc1 := Block73472.hc1934561, hpExp := Block73472.hpExp934561, ht := by decide },
  { original := ⟨73714, by norm_num⟩, p := 934561, hp := Block73472.hp934561, r := 884690, t := 232758, hrt := by decide, hc1 := Block73472.hc1934561, hpExp := Block73472.hpExp934561, ht := by decide },
  { original := ⟨73715, by norm_num⟩, p := 934597, hp := Block73472.hp934597, r := 663343, t := 546895, hrt := by decide, hc1 := Block73472.hc1934597, hpExp := Block73472.hpExp934597, ht := by decide },
  { original := ⟨73716, by norm_num⟩, p := 934603, hp := Block73472.hp934603, r := 587583, t := 859215, hrt := by decide, hc1 := Block73472.hc1934603, hpExp := Block73472.hpExp934603, ht := by decide },
  { original := ⟨73717, by norm_num⟩, p := 934613, hp := Block73472.hp934613, r := 759717, t := 357031, hrt := by decide, hc1 := Block73472.hc1934613, hpExp := Block73472.hpExp934613, ht := by decide },
  { original := ⟨73718, by norm_num⟩, p := 934639, hp := Block73472.hp934639, r := 141948, t := 911847, hrt := by decide, hc1 := Block73472.hc1934639, hpExp := Block73472.hpExp934639, ht := by decide },
  { original := ⟨73719, by norm_num⟩, p := 934639, hp := Block73472.hp934639, r := 301210, t := 529085, hrt := by decide, hc1 := Block73472.hc1934639, hpExp := Block73472.hpExp934639, ht := by decide },
  { original := ⟨73720, by norm_num⟩, p := 934639, hp := Block73472.hp934639, r := 779388, t := 428346, hrt := by decide, hc1 := Block73472.hc1934639, hpExp := Block73472.hpExp934639, ht := by decide },
  { original := ⟨73721, by norm_num⟩, p := 934669, hp := Block73472.hp934669, r := 409024, t := 759805, hrt := by decide, hc1 := Block73472.hc1934669, hpExp := Block73472.hpExp934669, ht := by decide },
  { original := ⟨73722, by norm_num⟩, p := 934721, hp := Block73472.hp934721, r := 5473, t := 285084, hrt := by decide, hc1 := Block73472.hc1934721, hpExp := Block73472.hpExp934721, ht := by decide },
  { original := ⟨73723, by norm_num⟩, p := 934721, hp := Block73472.hp934721, r := 17469, t := 11287, hrt := by decide, hc1 := Block73472.hc1934721, hpExp := Block73472.hpExp934721, ht := by decide },
  { original := ⟨73724, by norm_num⟩, p := 934721, hp := Block73472.hp934721, r := 670683, t := 638350, hrt := by decide, hc1 := Block73472.hc1934721, hpExp := Block73472.hpExp934721, ht := by decide },
  { original := ⟨73725, by norm_num⟩, p := 934723, hp := Block73472.hp934723, r := 239635, t := 416423, hrt := by decide, hc1 := Block73472.hc1934723, hpExp := Block73472.hpExp934723, ht := by decide },
  { original := ⟨73726, by norm_num⟩, p := 934723, hp := Block73472.hp934723, r := 339906, t := 508094, hrt := by decide, hc1 := Block73472.hc1934723, hpExp := Block73472.hpExp934723, ht := by decide },
  { original := ⟨73727, by norm_num⟩, p := 934723, hp := Block73472.hp934723, r := 784920, t := 10206, hrt := by decide, hc1 := Block73472.hc1934723, hpExp := Block73472.hpExp934723, ht := by decide },
  { original := ⟨73728, by norm_num⟩, p := 934733, hp := Block73472.hp934733, r := 894983, t := 621659, hrt := by decide, hc1 := Block73472.hc1934733, hpExp := Block73472.hpExp934733, ht := by decide },
  { original := ⟨73729, by norm_num⟩, p := 934753, hp := Block73472.hp934753, r := 705276, t := 717619, hrt := by decide, hc1 := Block73472.hc1934753, hpExp := Block73472.hpExp934753, ht := by decide },
  { original := ⟨73730, by norm_num⟩, p := 934763, hp := Block73472.hp934763, r := 386477, t := 203948, hrt := by decide, hc1 := Block73472.hc1934763, hpExp := Block73472.hpExp934763, ht := by decide },
  { original := ⟨73731, by norm_num⟩, p := 934799, hp := Block73472.hp934799, r := 678130, t := 672399, hrt := by decide, hc1 := Block73472.hc1934799, hpExp := Block73472.hpExp934799, ht := by decide },
  { original := ⟨73732, by norm_num⟩, p := 934811, hp := Block73472.hp934811, r := 190805, t := 744009, hrt := by decide, hc1 := Block73472.hc1934811, hpExp := Block73472.hpExp934811, ht := by decide },
  { original := ⟨73733, by norm_num⟩, p := 934811, hp := Block73472.hp934811, r := 642956, t := 274710, hrt := by decide, hc1 := Block73472.hc1934811, hpExp := Block73472.hpExp934811, ht := by decide },
  { original := ⟨73734, by norm_num⟩, p := 934811, hp := Block73472.hp934811, r := 719219, t := 850903, hrt := by decide, hc1 := Block73472.hc1934811, hpExp := Block73472.hpExp934811, ht := by decide },
  { original := ⟨73735, by norm_num⟩, p := 934831, hp := Block73472.hp934831, r := 323062, t := 164117, hrt := by decide, hc1 := Block73472.hc1934831, hpExp := Block73472.hpExp934831, ht := by decide },
  { original := ⟨73736, by norm_num⟩, p := 934861, hp := Block73472.hp934861, r := 211926, t := 861015, hrt := by decide, hc1 := Block73472.hc1934861, hpExp := Block73472.hpExp934861, ht := by decide },
  { original := ⟨73737, by norm_num⟩, p := 934861, hp := Block73472.hp934861, r := 337327, t := 564570, hrt := by decide, hc1 := Block73472.hc1934861, hpExp := Block73472.hpExp934861, ht := by decide },
  { original := ⟨73738, by norm_num⟩, p := 934861, hp := Block73472.hp934861, r := 339603, t := 444137, hrt := by decide, hc1 := Block73472.hc1934861, hpExp := Block73472.hpExp934861, ht := by decide },
  { original := ⟨73739, by norm_num⟩, p := 934883, hp := Block73472.hp934883, r := 95292, t := 583577, hrt := by decide, hc1 := Block73472.hc1934883, hpExp := Block73472.hpExp934883, ht := by decide },
  { original := ⟨73740, by norm_num⟩, p := 934883, hp := Block73472.hp934883, r := 225055, t := 385701, hrt := by decide, hc1 := Block73472.hc1934883, hpExp := Block73472.hpExp934883, ht := by decide },
  { original := ⟨73741, by norm_num⟩, p := 934883, hp := Block73472.hp934883, r := 885486, t := 900488, hrt := by decide, hc1 := Block73472.hc1934883, hpExp := Block73472.hpExp934883, ht := by decide },
  { original := ⟨73742, by norm_num⟩, p := 934889, hp := Block73472.hp934889, r := 501660, t := 492451, hrt := by decide, hc1 := Block73472.hc1934889, hpExp := Block73472.hpExp934889, ht := by decide },
  { original := ⟨73743, by norm_num⟩, p := 934891, hp := Block73472.hp934891, r := 690228, t := 402140, hrt := by decide, hc1 := Block73472.hc1934891, hpExp := Block73472.hpExp934891, ht := by decide },
  { original := ⟨73744, by norm_num⟩, p := 934897, hp := Block73472.hp934897, r := 377848, t := 450924, hrt := by decide, hc1 := Block73472.hc1934897, hpExp := Block73472.hpExp934897, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime73472 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert73472 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert73472_original : CertSeq 73472 cert73472 := by intro i; fin_cases i <;> rfl

theorem cert73472_rawRoot (i : Fin 256) : rawEval (cert73472 i).p (cert73472 i).r = 0 := by
  exact cert_rawRoot (cert73472 i)

@[simp] theorem prime73472_absNorm (i : Fin 256) :
    (prime73472 i).asIdeal.absNorm = (cert73472 i).p := by
  simp [prime73472]

@[simp] theorem prime73472_inertiaDeg (i : Fin 256) :
    (prime73472 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime73472]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert73472_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert73472_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73472_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73472_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
