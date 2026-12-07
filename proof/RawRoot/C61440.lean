import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block61440
theorem hp769781 : Nat.Prime 769781 := by norm_num
theorem hc1769781 : (K28Cubic.c1 : ZMod 769781) ≠ 0 := by decide
theorem hpExp769781 : ¬ 769781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769789 : Nat.Prime 769789 := by norm_num
theorem hc1769789 : (K28Cubic.c1 : ZMod 769789) ≠ 0 := by decide
theorem hpExp769789 : ¬ 769789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769799 : Nat.Prime 769799 := by norm_num
theorem hc1769799 : (K28Cubic.c1 : ZMod 769799) ≠ 0 := by decide
theorem hpExp769799 : ¬ 769799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769837 : Nat.Prime 769837 := by norm_num
theorem hc1769837 : (K28Cubic.c1 : ZMod 769837) ≠ 0 := by decide
theorem hpExp769837 : ¬ 769837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769871 : Nat.Prime 769871 := by norm_num
theorem hc1769871 : (K28Cubic.c1 : ZMod 769871) ≠ 0 := by decide
theorem hpExp769871 : ¬ 769871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769903 : Nat.Prime 769903 := by norm_num
theorem hc1769903 : (K28Cubic.c1 : ZMod 769903) ≠ 0 := by decide
theorem hpExp769903 : ¬ 769903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769927 : Nat.Prime 769927 := by norm_num
theorem hc1769927 : (K28Cubic.c1 : ZMod 769927) ≠ 0 := by decide
theorem hpExp769927 : ¬ 769927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769943 : Nat.Prime 769943 := by norm_num
theorem hc1769943 : (K28Cubic.c1 : ZMod 769943) ≠ 0 := by decide
theorem hpExp769943 : ¬ 769943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769961 : Nat.Prime 769961 := by norm_num
theorem hc1769961 : (K28Cubic.c1 : ZMod 769961) ≠ 0 := by decide
theorem hpExp769961 : ¬ 769961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769963 : Nat.Prime 769963 := by norm_num
theorem hc1769963 : (K28Cubic.c1 : ZMod 769963) ≠ 0 := by decide
theorem hpExp769963 : ¬ 769963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769987 : Nat.Prime 769987 := by norm_num
theorem hc1769987 : (K28Cubic.c1 : ZMod 769987) ≠ 0 := by decide
theorem hpExp769987 : ¬ 769987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769997 : Nat.Prime 769997 := by norm_num
theorem hc1769997 : (K28Cubic.c1 : ZMod 769997) ≠ 0 := by decide
theorem hpExp769997 : ¬ 769997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp769999 : Nat.Prime 769999 := by norm_num
theorem hc1769999 : (K28Cubic.c1 : ZMod 769999) ≠ 0 := by decide
theorem hpExp769999 : ¬ 769999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770027 : Nat.Prime 770027 := by norm_num
theorem hc1770027 : (K28Cubic.c1 : ZMod 770027) ≠ 0 := by decide
theorem hpExp770027 : ¬ 770027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770039 : Nat.Prime 770039 := by norm_num
theorem hc1770039 : (K28Cubic.c1 : ZMod 770039) ≠ 0 := by decide
theorem hpExp770039 : ¬ 770039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770041 : Nat.Prime 770041 := by norm_num
theorem hc1770041 : (K28Cubic.c1 : ZMod 770041) ≠ 0 := by decide
theorem hpExp770041 : ¬ 770041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770047 : Nat.Prime 770047 := by norm_num
theorem hc1770047 : (K28Cubic.c1 : ZMod 770047) ≠ 0 := by decide
theorem hpExp770047 : ¬ 770047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770059 : Nat.Prime 770059 := by norm_num
theorem hc1770059 : (K28Cubic.c1 : ZMod 770059) ≠ 0 := by decide
theorem hpExp770059 : ¬ 770059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770101 : Nat.Prime 770101 := by norm_num
theorem hc1770101 : (K28Cubic.c1 : ZMod 770101) ≠ 0 := by decide
theorem hpExp770101 : ¬ 770101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770111 : Nat.Prime 770111 := by norm_num
theorem hc1770111 : (K28Cubic.c1 : ZMod 770111) ≠ 0 := by decide
theorem hpExp770111 : ¬ 770111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770113 : Nat.Prime 770113 := by norm_num
theorem hc1770113 : (K28Cubic.c1 : ZMod 770113) ≠ 0 := by decide
theorem hpExp770113 : ¬ 770113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770123 : Nat.Prime 770123 := by norm_num
theorem hc1770123 : (K28Cubic.c1 : ZMod 770123) ≠ 0 := by decide
theorem hpExp770123 : ¬ 770123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770129 : Nat.Prime 770129 := by norm_num
theorem hc1770129 : (K28Cubic.c1 : ZMod 770129) ≠ 0 := by decide
theorem hpExp770129 : ¬ 770129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770167 : Nat.Prime 770167 := by norm_num
theorem hc1770167 : (K28Cubic.c1 : ZMod 770167) ≠ 0 := by decide
theorem hpExp770167 : ¬ 770167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770177 : Nat.Prime 770177 := by norm_num
theorem hc1770177 : (K28Cubic.c1 : ZMod 770177) ≠ 0 := by decide
theorem hpExp770177 : ¬ 770177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770179 : Nat.Prime 770179 := by norm_num
theorem hc1770179 : (K28Cubic.c1 : ZMod 770179) ≠ 0 := by decide
theorem hpExp770179 : ¬ 770179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770183 : Nat.Prime 770183 := by norm_num
theorem hc1770183 : (K28Cubic.c1 : ZMod 770183) ≠ 0 := by decide
theorem hpExp770183 : ¬ 770183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770191 : Nat.Prime 770191 := by norm_num
theorem hc1770191 : (K28Cubic.c1 : ZMod 770191) ≠ 0 := by decide
theorem hpExp770191 : ¬ 770191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770227 : Nat.Prime 770227 := by norm_num
theorem hc1770227 : (K28Cubic.c1 : ZMod 770227) ≠ 0 := by decide
theorem hpExp770227 : ¬ 770227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770233 : Nat.Prime 770233 := by norm_num
theorem hc1770233 : (K28Cubic.c1 : ZMod 770233) ≠ 0 := by decide
theorem hpExp770233 : ¬ 770233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770239 : Nat.Prime 770239 := by norm_num
theorem hc1770239 : (K28Cubic.c1 : ZMod 770239) ≠ 0 := by decide
theorem hpExp770239 : ¬ 770239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770281 : Nat.Prime 770281 := by norm_num
theorem hc1770281 : (K28Cubic.c1 : ZMod 770281) ≠ 0 := by decide
theorem hpExp770281 : ¬ 770281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770291 : Nat.Prime 770291 := by norm_num
theorem hc1770291 : (K28Cubic.c1 : ZMod 770291) ≠ 0 := by decide
theorem hpExp770291 : ¬ 770291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770309 : Nat.Prime 770309 := by norm_num
theorem hc1770309 : (K28Cubic.c1 : ZMod 770309) ≠ 0 := by decide
theorem hpExp770309 : ¬ 770309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770311 : Nat.Prime 770311 := by norm_num
theorem hc1770311 : (K28Cubic.c1 : ZMod 770311) ≠ 0 := by decide
theorem hpExp770311 : ¬ 770311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770359 : Nat.Prime 770359 := by norm_num
theorem hc1770359 : (K28Cubic.c1 : ZMod 770359) ≠ 0 := by decide
theorem hpExp770359 : ¬ 770359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770387 : Nat.Prime 770387 := by norm_num
theorem hc1770387 : (K28Cubic.c1 : ZMod 770387) ≠ 0 := by decide
theorem hpExp770387 : ¬ 770387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770401 : Nat.Prime 770401 := by norm_num
theorem hc1770401 : (K28Cubic.c1 : ZMod 770401) ≠ 0 := by decide
theorem hpExp770401 : ¬ 770401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770417 : Nat.Prime 770417 := by norm_num
theorem hc1770417 : (K28Cubic.c1 : ZMod 770417) ≠ 0 := by decide
theorem hpExp770417 : ¬ 770417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770437 : Nat.Prime 770437 := by norm_num
theorem hc1770437 : (K28Cubic.c1 : ZMod 770437) ≠ 0 := by decide
theorem hpExp770437 : ¬ 770437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770447 : Nat.Prime 770447 := by norm_num
theorem hc1770447 : (K28Cubic.c1 : ZMod 770447) ≠ 0 := by decide
theorem hpExp770447 : ¬ 770447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770449 : Nat.Prime 770449 := by norm_num
theorem hc1770449 : (K28Cubic.c1 : ZMod 770449) ≠ 0 := by decide
theorem hpExp770449 : ¬ 770449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770459 : Nat.Prime 770459 := by norm_num
theorem hc1770459 : (K28Cubic.c1 : ZMod 770459) ≠ 0 := by decide
theorem hpExp770459 : ¬ 770459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770503 : Nat.Prime 770503 := by norm_num
theorem hc1770503 : (K28Cubic.c1 : ZMod 770503) ≠ 0 := by decide
theorem hpExp770503 : ¬ 770503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770519 : Nat.Prime 770519 := by norm_num
theorem hc1770519 : (K28Cubic.c1 : ZMod 770519) ≠ 0 := by decide
theorem hpExp770519 : ¬ 770519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770527 : Nat.Prime 770527 := by norm_num
theorem hc1770527 : (K28Cubic.c1 : ZMod 770527) ≠ 0 := by decide
theorem hpExp770527 : ¬ 770527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770557 : Nat.Prime 770557 := by norm_num
theorem hc1770557 : (K28Cubic.c1 : ZMod 770557) ≠ 0 := by decide
theorem hpExp770557 : ¬ 770557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770579 : Nat.Prime 770579 := by norm_num
theorem hc1770579 : (K28Cubic.c1 : ZMod 770579) ≠ 0 := by decide
theorem hpExp770579 : ¬ 770579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770587 : Nat.Prime 770587 := by norm_num
theorem hc1770587 : (K28Cubic.c1 : ZMod 770587) ≠ 0 := by decide
theorem hpExp770587 : ¬ 770587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770591 : Nat.Prime 770591 := by norm_num
theorem hc1770591 : (K28Cubic.c1 : ZMod 770591) ≠ 0 := by decide
theorem hpExp770591 : ¬ 770591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770611 : Nat.Prime 770611 := by norm_num
theorem hc1770611 : (K28Cubic.c1 : ZMod 770611) ≠ 0 := by decide
theorem hpExp770611 : ¬ 770611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770657 : Nat.Prime 770657 := by norm_num
theorem hc1770657 : (K28Cubic.c1 : ZMod 770657) ≠ 0 := by decide
theorem hpExp770657 : ¬ 770657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770663 : Nat.Prime 770663 := by norm_num
theorem hc1770663 : (K28Cubic.c1 : ZMod 770663) ≠ 0 := by decide
theorem hpExp770663 : ¬ 770663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770669 : Nat.Prime 770669 := by norm_num
theorem hc1770669 : (K28Cubic.c1 : ZMod 770669) ≠ 0 := by decide
theorem hpExp770669 : ¬ 770669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770741 : Nat.Prime 770741 := by norm_num
theorem hc1770741 : (K28Cubic.c1 : ZMod 770741) ≠ 0 := by decide
theorem hpExp770741 : ¬ 770741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770761 : Nat.Prime 770761 := by norm_num
theorem hc1770761 : (K28Cubic.c1 : ZMod 770761) ≠ 0 := by decide
theorem hpExp770761 : ¬ 770761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770767 : Nat.Prime 770767 := by norm_num
theorem hc1770767 : (K28Cubic.c1 : ZMod 770767) ≠ 0 := by decide
theorem hpExp770767 : ¬ 770767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770771 : Nat.Prime 770771 := by norm_num
theorem hc1770771 : (K28Cubic.c1 : ZMod 770771) ≠ 0 := by decide
theorem hpExp770771 : ¬ 770771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770801 : Nat.Prime 770801 := by norm_num
theorem hc1770801 : (K28Cubic.c1 : ZMod 770801) ≠ 0 := by decide
theorem hpExp770801 : ¬ 770801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770813 : Nat.Prime 770813 := by norm_num
theorem hc1770813 : (K28Cubic.c1 : ZMod 770813) ≠ 0 := by decide
theorem hpExp770813 : ¬ 770813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770839 : Nat.Prime 770839 := by norm_num
theorem hc1770839 : (K28Cubic.c1 : ZMod 770839) ≠ 0 := by decide
theorem hpExp770839 : ¬ 770839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770843 : Nat.Prime 770843 := by norm_num
theorem hc1770843 : (K28Cubic.c1 : ZMod 770843) ≠ 0 := by decide
theorem hpExp770843 : ¬ 770843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770867 : Nat.Prime 770867 := by norm_num
theorem hc1770867 : (K28Cubic.c1 : ZMod 770867) ≠ 0 := by decide
theorem hpExp770867 : ¬ 770867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770873 : Nat.Prime 770873 := by norm_num
theorem hc1770873 : (K28Cubic.c1 : ZMod 770873) ≠ 0 := by decide
theorem hpExp770873 : ¬ 770873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770881 : Nat.Prime 770881 := by norm_num
theorem hc1770881 : (K28Cubic.c1 : ZMod 770881) ≠ 0 := by decide
theorem hpExp770881 : ¬ 770881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770897 : Nat.Prime 770897 := by norm_num
theorem hc1770897 : (K28Cubic.c1 : ZMod 770897) ≠ 0 := by decide
theorem hpExp770897 : ¬ 770897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770909 : Nat.Prime 770909 := by norm_num
theorem hc1770909 : (K28Cubic.c1 : ZMod 770909) ≠ 0 := by decide
theorem hpExp770909 : ¬ 770909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770951 : Nat.Prime 770951 := by norm_num
theorem hc1770951 : (K28Cubic.c1 : ZMod 770951) ≠ 0 := by decide
theorem hpExp770951 : ¬ 770951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770971 : Nat.Prime 770971 := by norm_num
theorem hc1770971 : (K28Cubic.c1 : ZMod 770971) ≠ 0 := by decide
theorem hpExp770971 : ¬ 770971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770981 : Nat.Prime 770981 := by norm_num
theorem hc1770981 : (K28Cubic.c1 : ZMod 770981) ≠ 0 := by decide
theorem hpExp770981 : ¬ 770981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp770993 : Nat.Prime 770993 := by norm_num
theorem hc1770993 : (K28Cubic.c1 : ZMod 770993) ≠ 0 := by decide
theorem hpExp770993 : ¬ 770993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 770993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771013 : Nat.Prime 771013 := by norm_num
theorem hc1771013 : (K28Cubic.c1 : ZMod 771013) ≠ 0 := by decide
theorem hpExp771013 : ¬ 771013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771049 : Nat.Prime 771049 := by norm_num
theorem hc1771049 : (K28Cubic.c1 : ZMod 771049) ≠ 0 := by decide
theorem hpExp771049 : ¬ 771049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771109 : Nat.Prime 771109 := by norm_num
theorem hc1771109 : (K28Cubic.c1 : ZMod 771109) ≠ 0 := by decide
theorem hpExp771109 : ¬ 771109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771143 : Nat.Prime 771143 := by norm_num
theorem hc1771143 : (K28Cubic.c1 : ZMod 771143) ≠ 0 := by decide
theorem hpExp771143 : ¬ 771143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771163 : Nat.Prime 771163 := by norm_num
theorem hc1771163 : (K28Cubic.c1 : ZMod 771163) ≠ 0 := by decide
theorem hpExp771163 : ¬ 771163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771179 : Nat.Prime 771179 := by norm_num
theorem hc1771179 : (K28Cubic.c1 : ZMod 771179) ≠ 0 := by decide
theorem hpExp771179 : ¬ 771179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771181 : Nat.Prime 771181 := by norm_num
theorem hc1771181 : (K28Cubic.c1 : ZMod 771181) ≠ 0 := by decide
theorem hpExp771181 : ¬ 771181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771209 : Nat.Prime 771209 := by norm_num
theorem hc1771209 : (K28Cubic.c1 : ZMod 771209) ≠ 0 := by decide
theorem hpExp771209 : ¬ 771209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771227 : Nat.Prime 771227 := by norm_num
theorem hc1771227 : (K28Cubic.c1 : ZMod 771227) ≠ 0 := by decide
theorem hpExp771227 : ¬ 771227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771233 : Nat.Prime 771233 := by norm_num
theorem hc1771233 : (K28Cubic.c1 : ZMod 771233) ≠ 0 := by decide
theorem hpExp771233 : ¬ 771233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771269 : Nat.Prime 771269 := by norm_num
theorem hc1771269 : (K28Cubic.c1 : ZMod 771269) ≠ 0 := by decide
theorem hpExp771269 : ¬ 771269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771289 : Nat.Prime 771289 := by norm_num
theorem hc1771289 : (K28Cubic.c1 : ZMod 771289) ≠ 0 := by decide
theorem hpExp771289 : ¬ 771289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771293 : Nat.Prime 771293 := by norm_num
theorem hc1771293 : (K28Cubic.c1 : ZMod 771293) ≠ 0 := by decide
theorem hpExp771293 : ¬ 771293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771301 : Nat.Prime 771301 := by norm_num
theorem hc1771301 : (K28Cubic.c1 : ZMod 771301) ≠ 0 := by decide
theorem hpExp771301 : ¬ 771301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771401 : Nat.Prime 771401 := by norm_num
theorem hc1771401 : (K28Cubic.c1 : ZMod 771401) ≠ 0 := by decide
theorem hpExp771401 : ¬ 771401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771403 : Nat.Prime 771403 := by norm_num
theorem hc1771403 : (K28Cubic.c1 : ZMod 771403) ≠ 0 := by decide
theorem hpExp771403 : ¬ 771403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771431 : Nat.Prime 771431 := by norm_num
theorem hc1771431 : (K28Cubic.c1 : ZMod 771431) ≠ 0 := by decide
theorem hpExp771431 : ¬ 771431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771439 : Nat.Prime 771439 := by norm_num
theorem hc1771439 : (K28Cubic.c1 : ZMod 771439) ≠ 0 := by decide
theorem hpExp771439 : ¬ 771439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771473 : Nat.Prime 771473 := by norm_num
theorem hc1771473 : (K28Cubic.c1 : ZMod 771473) ≠ 0 := by decide
theorem hpExp771473 : ¬ 771473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771481 : Nat.Prime 771481 := by norm_num
theorem hc1771481 : (K28Cubic.c1 : ZMod 771481) ≠ 0 := by decide
theorem hpExp771481 : ¬ 771481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771503 : Nat.Prime 771503 := by norm_num
theorem hc1771503 : (K28Cubic.c1 : ZMod 771503) ≠ 0 := by decide
theorem hpExp771503 : ¬ 771503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771527 : Nat.Prime 771527 := by norm_num
theorem hc1771527 : (K28Cubic.c1 : ZMod 771527) ≠ 0 := by decide
theorem hpExp771527 : ¬ 771527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771553 : Nat.Prime 771553 := by norm_num
theorem hc1771553 : (K28Cubic.c1 : ZMod 771553) ≠ 0 := by decide
theorem hpExp771553 : ¬ 771553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771569 : Nat.Prime 771569 := by norm_num
theorem hc1771569 : (K28Cubic.c1 : ZMod 771569) ≠ 0 := by decide
theorem hpExp771569 : ¬ 771569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771583 : Nat.Prime 771583 := by norm_num
theorem hc1771583 : (K28Cubic.c1 : ZMod 771583) ≠ 0 := by decide
theorem hpExp771583 : ¬ 771583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771619 : Nat.Prime 771619 := by norm_num
theorem hc1771619 : (K28Cubic.c1 : ZMod 771619) ≠ 0 := by decide
theorem hpExp771619 : ¬ 771619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771623 : Nat.Prime 771623 := by norm_num
theorem hc1771623 : (K28Cubic.c1 : ZMod 771623) ≠ 0 := by decide
theorem hpExp771623 : ¬ 771623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771629 : Nat.Prime 771629 := by norm_num
theorem hc1771629 : (K28Cubic.c1 : ZMod 771629) ≠ 0 := by decide
theorem hpExp771629 : ¬ 771629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771637 : Nat.Prime 771637 := by norm_num
theorem hc1771637 : (K28Cubic.c1 : ZMod 771637) ≠ 0 := by decide
theorem hpExp771637 : ¬ 771637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771643 : Nat.Prime 771643 := by norm_num
theorem hc1771643 : (K28Cubic.c1 : ZMod 771643) ≠ 0 := by decide
theorem hpExp771643 : ¬ 771643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771653 : Nat.Prime 771653 := by norm_num
theorem hc1771653 : (K28Cubic.c1 : ZMod 771653) ≠ 0 := by decide
theorem hpExp771653 : ¬ 771653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771679 : Nat.Prime 771679 := by norm_num
theorem hc1771679 : (K28Cubic.c1 : ZMod 771679) ≠ 0 := by decide
theorem hpExp771679 : ¬ 771679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771691 : Nat.Prime 771691 := by norm_num
theorem hc1771691 : (K28Cubic.c1 : ZMod 771691) ≠ 0 := by decide
theorem hpExp771691 : ¬ 771691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771703 : Nat.Prime 771703 := by norm_num
theorem hc1771703 : (K28Cubic.c1 : ZMod 771703) ≠ 0 := by decide
theorem hpExp771703 : ¬ 771703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771739 : Nat.Prime 771739 := by norm_num
theorem hc1771739 : (K28Cubic.c1 : ZMod 771739) ≠ 0 := by decide
theorem hpExp771739 : ¬ 771739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771769 : Nat.Prime 771769 := by norm_num
theorem hc1771769 : (K28Cubic.c1 : ZMod 771769) ≠ 0 := by decide
theorem hpExp771769 : ¬ 771769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771781 : Nat.Prime 771781 := by norm_num
theorem hc1771781 : (K28Cubic.c1 : ZMod 771781) ≠ 0 := by decide
theorem hpExp771781 : ¬ 771781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771853 : Nat.Prime 771853 := by norm_num
theorem hc1771853 : (K28Cubic.c1 : ZMod 771853) ≠ 0 := by decide
theorem hpExp771853 : ¬ 771853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771877 : Nat.Prime 771877 := by norm_num
theorem hc1771877 : (K28Cubic.c1 : ZMod 771877) ≠ 0 := by decide
theorem hpExp771877 : ¬ 771877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771887 : Nat.Prime 771887 := by norm_num
theorem hc1771887 : (K28Cubic.c1 : ZMod 771887) ≠ 0 := by decide
theorem hpExp771887 : ¬ 771887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771899 : Nat.Prime 771899 := by norm_num
theorem hc1771899 : (K28Cubic.c1 : ZMod 771899) ≠ 0 := by decide
theorem hpExp771899 : ¬ 771899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771937 : Nat.Prime 771937 := by norm_num
theorem hc1771937 : (K28Cubic.c1 : ZMod 771937) ≠ 0 := by decide
theorem hpExp771937 : ¬ 771937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771961 : Nat.Prime 771961 := by norm_num
theorem hc1771961 : (K28Cubic.c1 : ZMod 771961) ≠ 0 := by decide
theorem hpExp771961 : ¬ 771961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771971 : Nat.Prime 771971 := by norm_num
theorem hc1771971 : (K28Cubic.c1 : ZMod 771971) ≠ 0 := by decide
theorem hpExp771971 : ¬ 771971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp771997 : Nat.Prime 771997 := by norm_num
theorem hc1771997 : (K28Cubic.c1 : ZMod 771997) ≠ 0 := by decide
theorem hpExp771997 : ¬ 771997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 771997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772001 : Nat.Prime 772001 := by norm_num
theorem hc1772001 : (K28Cubic.c1 : ZMod 772001) ≠ 0 := by decide
theorem hpExp772001 : ¬ 772001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772003 : Nat.Prime 772003 := by norm_num
theorem hc1772003 : (K28Cubic.c1 : ZMod 772003) ≠ 0 := by decide
theorem hpExp772003 : ¬ 772003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772061 : Nat.Prime 772061 := by norm_num
theorem hc1772061 : (K28Cubic.c1 : ZMod 772061) ≠ 0 := by decide
theorem hpExp772061 : ¬ 772061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772081 : Nat.Prime 772081 := by norm_num
theorem hc1772081 : (K28Cubic.c1 : ZMod 772081) ≠ 0 := by decide
theorem hpExp772081 : ¬ 772081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772091 : Nat.Prime 772091 := by norm_num
theorem hc1772091 : (K28Cubic.c1 : ZMod 772091) ≠ 0 := by decide
theorem hpExp772091 : ¬ 772091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772139 : Nat.Prime 772139 := by norm_num
theorem hc1772139 : (K28Cubic.c1 : ZMod 772139) ≠ 0 := by decide
theorem hpExp772139 : ¬ 772139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772159 : Nat.Prime 772159 := by norm_num
theorem hc1772159 : (K28Cubic.c1 : ZMod 772159) ≠ 0 := by decide
theorem hpExp772159 : ¬ 772159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772169 : Nat.Prime 772169 := by norm_num
theorem hc1772169 : (K28Cubic.c1 : ZMod 772169) ≠ 0 := by decide
theorem hpExp772169 : ¬ 772169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772181 : Nat.Prime 772181 := by norm_num
theorem hc1772181 : (K28Cubic.c1 : ZMod 772181) ≠ 0 := by decide
theorem hpExp772181 : ¬ 772181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772229 : Nat.Prime 772229 := by norm_num
theorem hc1772229 : (K28Cubic.c1 : ZMod 772229) ≠ 0 := by decide
theorem hpExp772229 : ¬ 772229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772231 : Nat.Prime 772231 := by norm_num
theorem hc1772231 : (K28Cubic.c1 : ZMod 772231) ≠ 0 := by decide
theorem hpExp772231 : ¬ 772231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772279 : Nat.Prime 772279 := by norm_num
theorem hc1772279 : (K28Cubic.c1 : ZMod 772279) ≠ 0 := by decide
theorem hpExp772279 : ¬ 772279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772297 : Nat.Prime 772297 := by norm_num
theorem hc1772297 : (K28Cubic.c1 : ZMod 772297) ≠ 0 := by decide
theorem hpExp772297 : ¬ 772297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772333 : Nat.Prime 772333 := by norm_num
theorem hc1772333 : (K28Cubic.c1 : ZMod 772333) ≠ 0 := by decide
theorem hpExp772333 : ¬ 772333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772349 : Nat.Prime 772349 := by norm_num
theorem hc1772349 : (K28Cubic.c1 : ZMod 772349) ≠ 0 := by decide
theorem hpExp772349 : ¬ 772349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772381 : Nat.Prime 772381 := by norm_num
theorem hc1772381 : (K28Cubic.c1 : ZMod 772381) ≠ 0 := by decide
theorem hpExp772381 : ¬ 772381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772391 : Nat.Prime 772391 := by norm_num
theorem hc1772391 : (K28Cubic.c1 : ZMod 772391) ≠ 0 := by decide
theorem hpExp772391 : ¬ 772391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772393 : Nat.Prime 772393 := by norm_num
theorem hc1772393 : (K28Cubic.c1 : ZMod 772393) ≠ 0 := by decide
theorem hpExp772393 : ¬ 772393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772403 : Nat.Prime 772403 := by norm_num
theorem hc1772403 : (K28Cubic.c1 : ZMod 772403) ≠ 0 := by decide
theorem hpExp772403 : ¬ 772403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772441 : Nat.Prime 772441 := by norm_num
theorem hc1772441 : (K28Cubic.c1 : ZMod 772441) ≠ 0 := by decide
theorem hpExp772441 : ¬ 772441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772451 : Nat.Prime 772451 := by norm_num
theorem hc1772451 : (K28Cubic.c1 : ZMod 772451) ≠ 0 := by decide
theorem hpExp772451 : ¬ 772451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772459 : Nat.Prime 772459 := by norm_num
theorem hc1772459 : (K28Cubic.c1 : ZMod 772459) ≠ 0 := by decide
theorem hpExp772459 : ¬ 772459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772493 : Nat.Prime 772493 := by norm_num
theorem hc1772493 : (K28Cubic.c1 : ZMod 772493) ≠ 0 := by decide
theorem hpExp772493 : ¬ 772493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772517 : Nat.Prime 772517 := by norm_num
theorem hc1772517 : (K28Cubic.c1 : ZMod 772517) ≠ 0 := by decide
theorem hpExp772517 : ¬ 772517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772567 : Nat.Prime 772567 := by norm_num
theorem hc1772567 : (K28Cubic.c1 : ZMod 772567) ≠ 0 := by decide
theorem hpExp772567 : ¬ 772567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772573 : Nat.Prime 772573 := by norm_num
theorem hc1772573 : (K28Cubic.c1 : ZMod 772573) ≠ 0 := by decide
theorem hpExp772573 : ¬ 772573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772591 : Nat.Prime 772591 := by norm_num
theorem hc1772591 : (K28Cubic.c1 : ZMod 772591) ≠ 0 := by decide
theorem hpExp772591 : ¬ 772591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772619 : Nat.Prime 772619 := by norm_num
theorem hc1772619 : (K28Cubic.c1 : ZMod 772619) ≠ 0 := by decide
theorem hpExp772619 : ¬ 772619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772631 : Nat.Prime 772631 := by norm_num
theorem hc1772631 : (K28Cubic.c1 : ZMod 772631) ≠ 0 := by decide
theorem hpExp772631 : ¬ 772631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772649 : Nat.Prime 772649 := by norm_num
theorem hc1772649 : (K28Cubic.c1 : ZMod 772649) ≠ 0 := by decide
theorem hpExp772649 : ¬ 772649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772657 : Nat.Prime 772657 := by norm_num
theorem hc1772657 : (K28Cubic.c1 : ZMod 772657) ≠ 0 := by decide
theorem hpExp772657 : ¬ 772657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772661 : Nat.Prime 772661 := by norm_num
theorem hc1772661 : (K28Cubic.c1 : ZMod 772661) ≠ 0 := by decide
theorem hpExp772661 : ¬ 772661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772663 : Nat.Prime 772663 := by norm_num
theorem hc1772663 : (K28Cubic.c1 : ZMod 772663) ≠ 0 := by decide
theorem hpExp772663 : ¬ 772663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772669 : Nat.Prime 772669 := by norm_num
theorem hc1772669 : (K28Cubic.c1 : ZMod 772669) ≠ 0 := by decide
theorem hpExp772669 : ¬ 772669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772697 : Nat.Prime 772697 := by norm_num
theorem hc1772697 : (K28Cubic.c1 : ZMod 772697) ≠ 0 := by decide
theorem hpExp772697 : ¬ 772697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772703 : Nat.Prime 772703 := by norm_num
theorem hc1772703 : (K28Cubic.c1 : ZMod 772703) ≠ 0 := by decide
theorem hpExp772703 : ¬ 772703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772721 : Nat.Prime 772721 := by norm_num
theorem hc1772721 : (K28Cubic.c1 : ZMod 772721) ≠ 0 := by decide
theorem hpExp772721 : ¬ 772721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772757 : Nat.Prime 772757 := by norm_num
theorem hc1772757 : (K28Cubic.c1 : ZMod 772757) ≠ 0 := by decide
theorem hpExp772757 : ¬ 772757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772771 : Nat.Prime 772771 := by norm_num
theorem hc1772771 : (K28Cubic.c1 : ZMod 772771) ≠ 0 := by decide
theorem hpExp772771 : ¬ 772771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772789 : Nat.Prime 772789 := by norm_num
theorem hc1772789 : (K28Cubic.c1 : ZMod 772789) ≠ 0 := by decide
theorem hpExp772789 : ¬ 772789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772847 : Nat.Prime 772847 := by norm_num
theorem hc1772847 : (K28Cubic.c1 : ZMod 772847) ≠ 0 := by decide
theorem hpExp772847 : ¬ 772847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772853 : Nat.Prime 772853 := by norm_num
theorem hc1772853 : (K28Cubic.c1 : ZMod 772853) ≠ 0 := by decide
theorem hpExp772853 : ¬ 772853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772867 : Nat.Prime 772867 := by norm_num
theorem hc1772867 : (K28Cubic.c1 : ZMod 772867) ≠ 0 := by decide
theorem hpExp772867 : ¬ 772867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772903 : Nat.Prime 772903 := by norm_num
theorem hc1772903 : (K28Cubic.c1 : ZMod 772903) ≠ 0 := by decide
theorem hpExp772903 : ¬ 772903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772907 : Nat.Prime 772907 := by norm_num
theorem hc1772907 : (K28Cubic.c1 : ZMod 772907) ≠ 0 := by decide
theorem hpExp772907 : ¬ 772907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772909 : Nat.Prime 772909 := by norm_num
theorem hc1772909 : (K28Cubic.c1 : ZMod 772909) ≠ 0 := by decide
theorem hpExp772909 : ¬ 772909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772913 : Nat.Prime 772913 := by norm_num
theorem hc1772913 : (K28Cubic.c1 : ZMod 772913) ≠ 0 := by decide
theorem hpExp772913 : ¬ 772913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772949 : Nat.Prime 772949 := by norm_num
theorem hc1772949 : (K28Cubic.c1 : ZMod 772949) ≠ 0 := by decide
theorem hpExp772949 : ¬ 772949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772963 : Nat.Prime 772963 := by norm_num
theorem hc1772963 : (K28Cubic.c1 : ZMod 772963) ≠ 0 := by decide
theorem hpExp772963 : ¬ 772963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp772987 : Nat.Prime 772987 := by norm_num
theorem hc1772987 : (K28Cubic.c1 : ZMod 772987) ≠ 0 := by decide
theorem hpExp772987 : ¬ 772987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 772987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773023 : Nat.Prime 773023 := by norm_num
theorem hc1773023 : (K28Cubic.c1 : ZMod 773023) ≠ 0 := by decide
theorem hpExp773023 : ¬ 773023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773027 : Nat.Prime 773027 := by norm_num
theorem hc1773027 : (K28Cubic.c1 : ZMod 773027) ≠ 0 := by decide
theorem hpExp773027 : ¬ 773027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773039 : Nat.Prime 773039 := by norm_num
theorem hc1773039 : (K28Cubic.c1 : ZMod 773039) ≠ 0 := by decide
theorem hpExp773039 : ¬ 773039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773057 : Nat.Prime 773057 := by norm_num
theorem hc1773057 : (K28Cubic.c1 : ZMod 773057) ≠ 0 := by decide
theorem hpExp773057 : ¬ 773057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773063 : Nat.Prime 773063 := by norm_num
theorem hc1773063 : (K28Cubic.c1 : ZMod 773063) ≠ 0 := by decide
theorem hpExp773063 : ¬ 773063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp773081 : Nat.Prime 773081 := by norm_num
theorem hc1773081 : (K28Cubic.c1 : ZMod 773081) ≠ 0 := by decide
theorem hpExp773081 : ¬ 773081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block61440

/-- Raw-root certificates 61440 through 61695; original columns are stored explicitly. -/
def cert61440 : Fin 256 → RootCert := ![
  { original := ⟨61457, by norm_num⟩, p := 769781, hp := Block61440.hp769781, r := 44023, t := 509217, hrt := by decide, hc1 := Block61440.hc1769781, hpExp := Block61440.hpExp769781, ht := by decide },
  { original := ⟨61458, by norm_num⟩, p := 769789, hp := Block61440.hp769789, r := 242319, t := 451308, hrt := by decide, hc1 := Block61440.hc1769789, hpExp := Block61440.hpExp769789, ht := by decide },
  { original := ⟨61459, by norm_num⟩, p := 769799, hp := Block61440.hp769799, r := 154967, t := 402377, hrt := by decide, hc1 := Block61440.hc1769799, hpExp := Block61440.hpExp769799, ht := by decide },
  { original := ⟨61460, by norm_num⟩, p := 769837, hp := Block61440.hp769837, r := 79394, t := 383390, hrt := by decide, hc1 := Block61440.hc1769837, hpExp := Block61440.hpExp769837, ht := by decide },
  { original := ⟨61461, by norm_num⟩, p := 769837, hp := Block61440.hp769837, r := 448934, t := 351392, hrt := by decide, hc1 := Block61440.hc1769837, hpExp := Block61440.hpExp769837, ht := by decide },
  { original := ⟨61462, by norm_num⟩, p := 769837, hp := Block61440.hp769837, r := 591008, t := 35055, hrt := by decide, hc1 := Block61440.hc1769837, hpExp := Block61440.hpExp769837, ht := by decide },
  { original := ⟨61463, by norm_num⟩, p := 769871, hp := Block61440.hp769871, r := 374636, t := 742255, hrt := by decide, hc1 := Block61440.hc1769871, hpExp := Block61440.hpExp769871, ht := by decide },
  { original := ⟨61464, by norm_num⟩, p := 769871, hp := Block61440.hp769871, r := 502343, t := 576585, hrt := by decide, hc1 := Block61440.hc1769871, hpExp := Block61440.hpExp769871, ht := by decide },
  { original := ⟨61465, by norm_num⟩, p := 769871, hp := Block61440.hp769871, r := 741014, t := 220902, hrt := by decide, hc1 := Block61440.hc1769871, hpExp := Block61440.hpExp769871, ht := by decide },
  { original := ⟨61466, by norm_num⟩, p := 769903, hp := Block61440.hp769903, r := 408036, t := 74329, hrt := by decide, hc1 := Block61440.hc1769903, hpExp := Block61440.hpExp769903, ht := by decide },
  { original := ⟨61467, by norm_num⟩, p := 769927, hp := Block61440.hp769927, r := 755809, t := 673512, hrt := by decide, hc1 := Block61440.hc1769927, hpExp := Block61440.hpExp769927, ht := by decide },
  { original := ⟨61468, by norm_num⟩, p := 769943, hp := Block61440.hp769943, r := 700753, t := 487672, hrt := by decide, hc1 := Block61440.hc1769943, hpExp := Block61440.hpExp769943, ht := by decide },
  { original := ⟨61469, by norm_num⟩, p := 769961, hp := Block61440.hp769961, r := 667316, t := 623838, hrt := by decide, hc1 := Block61440.hc1769961, hpExp := Block61440.hpExp769961, ht := by decide },
  { original := ⟨61470, by norm_num⟩, p := 769963, hp := Block61440.hp769963, r := 174049, t := 87795, hrt := by decide, hc1 := Block61440.hc1769963, hpExp := Block61440.hpExp769963, ht := by decide },
  { original := ⟨61471, by norm_num⟩, p := 769987, hp := Block61440.hp769987, r := 188277, t := 655179, hrt := by decide, hc1 := Block61440.hc1769987, hpExp := Block61440.hpExp769987, ht := by decide },
  { original := ⟨61472, by norm_num⟩, p := 769997, hp := Block61440.hp769997, r := 393772, t := 256300, hrt := by decide, hc1 := Block61440.hc1769997, hpExp := Block61440.hpExp769997, ht := by decide },
  { original := ⟨61473, by norm_num⟩, p := 769997, hp := Block61440.hp769997, r := 662315, t := 74875, hrt := by decide, hc1 := Block61440.hc1769997, hpExp := Block61440.hpExp769997, ht := by decide },
  { original := ⟨61474, by norm_num⟩, p := 769997, hp := Block61440.hp769997, r := 674786, t := 438822, hrt := by decide, hc1 := Block61440.hc1769997, hpExp := Block61440.hpExp769997, ht := by decide },
  { original := ⟨61475, by norm_num⟩, p := 769999, hp := Block61440.hp769999, r := 474249, t := 569973, hrt := by decide, hc1 := Block61440.hc1769999, hpExp := Block61440.hpExp769999, ht := by decide },
  { original := ⟨61476, by norm_num⟩, p := 770027, hp := Block61440.hp770027, r := 34593, t := 228848, hrt := by decide, hc1 := Block61440.hc1770027, hpExp := Block61440.hpExp770027, ht := by decide },
  { original := ⟨61477, by norm_num⟩, p := 770027, hp := Block61440.hp770027, r := 410666, t := 414104, hrt := by decide, hc1 := Block61440.hc1770027, hpExp := Block61440.hpExp770027, ht := by decide },
  { original := ⟨61478, by norm_num⟩, p := 770027, hp := Block61440.hp770027, r := 715662, t := 127075, hrt := by decide, hc1 := Block61440.hc1770027, hpExp := Block61440.hpExp770027, ht := by decide },
  { original := ⟨61479, by norm_num⟩, p := 770039, hp := Block61440.hp770039, r := 548607, t := 620391, hrt := by decide, hc1 := Block61440.hc1770039, hpExp := Block61440.hpExp770039, ht := by decide },
  { original := ⟨61480, by norm_num⟩, p := 770041, hp := Block61440.hp770041, r := 31201, t := 470895, hrt := by decide, hc1 := Block61440.hc1770041, hpExp := Block61440.hpExp770041, ht := by decide },
  { original := ⟨61481, by norm_num⟩, p := 770047, hp := Block61440.hp770047, r := 613039, t := 719961, hrt := by decide, hc1 := Block61440.hc1770047, hpExp := Block61440.hpExp770047, ht := by decide },
  { original := ⟨61482, by norm_num⟩, p := 770059, hp := Block61440.hp770059, r := 31556, t := 613940, hrt := by decide, hc1 := Block61440.hc1770059, hpExp := Block61440.hpExp770059, ht := by decide },
  { original := ⟨61483, by norm_num⟩, p := 770101, hp := Block61440.hp770101, r := 19709, t := 293187, hrt := by decide, hc1 := Block61440.hc1770101, hpExp := Block61440.hpExp770101, ht := by decide },
  { original := ⟨61484, by norm_num⟩, p := 770111, hp := Block61440.hp770111, r := 81067, t := 707371, hrt := by decide, hc1 := Block61440.hc1770111, hpExp := Block61440.hpExp770111, ht := by decide },
  { original := ⟨61485, by norm_num⟩, p := 770111, hp := Block61440.hp770111, r := 180573, t := 536489, hrt := by decide, hc1 := Block61440.hc1770111, hpExp := Block61440.hpExp770111, ht := by decide },
  { original := ⟨61486, by norm_num⟩, p := 770111, hp := Block61440.hp770111, r := 430364, t := 296362, hrt := by decide, hc1 := Block61440.hc1770111, hpExp := Block61440.hpExp770111, ht := by decide },
  { original := ⟨61487, by norm_num⟩, p := 770113, hp := Block61440.hp770113, r := 68536, t := 562960, hrt := by decide, hc1 := Block61440.hc1770113, hpExp := Block61440.hpExp770113, ht := by decide },
  { original := ⟨61488, by norm_num⟩, p := 770123, hp := Block61440.hp770123, r := 16786, t := 416529, hrt := by decide, hc1 := Block61440.hc1770123, hpExp := Block61440.hpExp770123, ht := by decide },
  { original := ⟨61489, by norm_num⟩, p := 770129, hp := Block61440.hp770129, r := 508213, t := 450432, hrt := by decide, hc1 := Block61440.hc1770129, hpExp := Block61440.hpExp770129, ht := by decide },
  { original := ⟨61490, by norm_num⟩, p := 770167, hp := Block61440.hp770167, r := 680743, t := 421601, hrt := by decide, hc1 := Block61440.hc1770167, hpExp := Block61440.hpExp770167, ht := by decide },
  { original := ⟨61491, by norm_num⟩, p := 770177, hp := Block61440.hp770177, r := 227314, t := 125831, hrt := by decide, hc1 := Block61440.hc1770177, hpExp := Block61440.hpExp770177, ht := by decide },
  { original := ⟨61492, by norm_num⟩, p := 770177, hp := Block61440.hp770177, r := 412419, t := 447804, hrt := by decide, hc1 := Block61440.hc1770177, hpExp := Block61440.hpExp770177, ht := by decide },
  { original := ⟨61493, by norm_num⟩, p := 770177, hp := Block61440.hp770177, r := 625734, t := 196542, hrt := by decide, hc1 := Block61440.hc1770177, hpExp := Block61440.hpExp770177, ht := by decide },
  { original := ⟨61494, by norm_num⟩, p := 770179, hp := Block61440.hp770179, r := 116510, t := 527011, hrt := by decide, hc1 := Block61440.hc1770179, hpExp := Block61440.hpExp770179, ht := by decide },
  { original := ⟨61495, by norm_num⟩, p := 770183, hp := Block61440.hp770183, r := 108688, t := 550145, hrt := by decide, hc1 := Block61440.hc1770183, hpExp := Block61440.hpExp770183, ht := by decide },
  { original := ⟨61496, by norm_num⟩, p := 770191, hp := Block61440.hp770191, r := 124982, t := 624200, hrt := by decide, hc1 := Block61440.hc1770191, hpExp := Block61440.hpExp770191, ht := by decide },
  { original := ⟨61497, by norm_num⟩, p := 770191, hp := Block61440.hp770191, r := 129135, t := 731259, hrt := by decide, hc1 := Block61440.hc1770191, hpExp := Block61440.hpExp770191, ht := by decide },
  { original := ⟨61498, by norm_num⟩, p := 770191, hp := Block61440.hp770191, r := 230313, t := 184923, hrt := by decide, hc1 := Block61440.hc1770191, hpExp := Block61440.hpExp770191, ht := by decide },
  { original := ⟨61499, by norm_num⟩, p := 770227, hp := Block61440.hp770227, r := 18412, t := 312391, hrt := by decide, hc1 := Block61440.hc1770227, hpExp := Block61440.hpExp770227, ht := by decide },
  { original := ⟨61500, by norm_num⟩, p := 770233, hp := Block61440.hp770233, r := 475220, t := 721702, hrt := by decide, hc1 := Block61440.hc1770233, hpExp := Block61440.hpExp770233, ht := by decide },
  { original := ⟨61501, by norm_num⟩, p := 770239, hp := Block61440.hp770239, r := 34210, t := 643216, hrt := by decide, hc1 := Block61440.hc1770239, hpExp := Block61440.hpExp770239, ht := by decide },
  { original := ⟨61502, by norm_num⟩, p := 770239, hp := Block61440.hp770239, r := 613498, t := 584520, hrt := by decide, hc1 := Block61440.hc1770239, hpExp := Block61440.hpExp770239, ht := by decide },
  { original := ⟨61503, by norm_num⟩, p := 770239, hp := Block61440.hp770239, r := 640073, t := 312742, hrt := by decide, hc1 := Block61440.hc1770239, hpExp := Block61440.hpExp770239, ht := by decide },
  { original := ⟨61504, by norm_num⟩, p := 770281, hp := Block61440.hp770281, r := 658737, t := 382612, hrt := by decide, hc1 := Block61440.hc1770281, hpExp := Block61440.hpExp770281, ht := by decide },
  { original := ⟨61505, by norm_num⟩, p := 770291, hp := Block61440.hp770291, r := 589067, t := 464164, hrt := by decide, hc1 := Block61440.hc1770291, hpExp := Block61440.hpExp770291, ht := by decide },
  { original := ⟨61506, by norm_num⟩, p := 770291, hp := Block61440.hp770291, r := 669444, t := 118728, hrt := by decide, hc1 := Block61440.hc1770291, hpExp := Block61440.hpExp770291, ht := by decide },
  { original := ⟨61507, by norm_num⟩, p := 770291, hp := Block61440.hp770291, r := 752770, t := 187399, hrt := by decide, hc1 := Block61440.hc1770291, hpExp := Block61440.hpExp770291, ht := by decide },
  { original := ⟨61508, by norm_num⟩, p := 770309, hp := Block61440.hp770309, r := 575759, t := 547490, hrt := by decide, hc1 := Block61440.hc1770309, hpExp := Block61440.hpExp770309, ht := by decide },
  { original := ⟨61509, by norm_num⟩, p := 770311, hp := Block61440.hp770311, r := 241124, t := 562507, hrt := by decide, hc1 := Block61440.hc1770311, hpExp := Block61440.hpExp770311, ht := by decide },
  { original := ⟨61510, by norm_num⟩, p := 770359, hp := Block61440.hp770359, r := 27375, t := 22266, hrt := by decide, hc1 := Block61440.hc1770359, hpExp := Block61440.hpExp770359, ht := by decide },
  { original := ⟨61511, by norm_num⟩, p := 770359, hp := Block61440.hp770359, r := 299988, t := 595449, hrt := by decide, hc1 := Block61440.hc1770359, hpExp := Block61440.hpExp770359, ht := by decide },
  { original := ⟨61512, by norm_num⟩, p := 770359, hp := Block61440.hp770359, r := 337385, t := 152644, hrt := by decide, hc1 := Block61440.hc1770359, hpExp := Block61440.hpExp770359, ht := by decide },
  { original := ⟨61513, by norm_num⟩, p := 770387, hp := Block61440.hp770387, r := 300091, t := 703718, hrt := by decide, hc1 := Block61440.hc1770387, hpExp := Block61440.hpExp770387, ht := by decide },
  { original := ⟨61514, by norm_num⟩, p := 770387, hp := Block61440.hp770387, r := 312810, t := 374450, hrt := by decide, hc1 := Block61440.hc1770387, hpExp := Block61440.hpExp770387, ht := by decide },
  { original := ⟨61515, by norm_num⟩, p := 770387, hp := Block61440.hp770387, r := 606883, t := 462606, hrt := by decide, hc1 := Block61440.hc1770387, hpExp := Block61440.hpExp770387, ht := by decide },
  { original := ⟨61516, by norm_num⟩, p := 770401, hp := Block61440.hp770401, r := 482432, t := 339424, hrt := by decide, hc1 := Block61440.hc1770401, hpExp := Block61440.hpExp770401, ht := by decide },
  { original := ⟨61517, by norm_num⟩, p := 770417, hp := Block61440.hp770417, r := 153723, t := 215514, hrt := by decide, hc1 := Block61440.hc1770417, hpExp := Block61440.hpExp770417, ht := by decide },
  { original := ⟨61518, by norm_num⟩, p := 770437, hp := Block61440.hp770437, r := 9209, t := 497863, hrt := by decide, hc1 := Block61440.hc1770437, hpExp := Block61440.hpExp770437, ht := by decide },
  { original := ⟨61519, by norm_num⟩, p := 770447, hp := Block61440.hp770447, r := 446285, t := 625100, hrt := by decide, hc1 := Block61440.hc1770447, hpExp := Block61440.hpExp770447, ht := by decide },
  { original := ⟨61520, by norm_num⟩, p := 770447, hp := Block61440.hp770447, r := 450441, t := 432714, hrt := by decide, hc1 := Block61440.hc1770447, hpExp := Block61440.hpExp770447, ht := by decide },
  { original := ⟨61521, by norm_num⟩, p := 770447, hp := Block61440.hp770447, r := 749705, t := 483080, hrt := by decide, hc1 := Block61440.hc1770447, hpExp := Block61440.hpExp770447, ht := by decide },
  { original := ⟨61522, by norm_num⟩, p := 770449, hp := Block61440.hp770449, r := 438620, t := 101910, hrt := by decide, hc1 := Block61440.hc1770449, hpExp := Block61440.hpExp770449, ht := by decide },
  { original := ⟨61523, by norm_num⟩, p := 770459, hp := Block61440.hp770459, r := 178351, t := 763852, hrt := by decide, hc1 := Block61440.hc1770459, hpExp := Block61440.hpExp770459, ht := by decide },
  { original := ⟨61524, by norm_num⟩, p := 770503, hp := Block61440.hp770503, r := 248194, t := 495173, hrt := by decide, hc1 := Block61440.hc1770503, hpExp := Block61440.hpExp770503, ht := by decide },
  { original := ⟨61525, by norm_num⟩, p := 770503, hp := Block61440.hp770503, r := 432290, t := 753901, hrt := by decide, hc1 := Block61440.hc1770503, hpExp := Block61440.hpExp770503, ht := by decide },
  { original := ⟨61526, by norm_num⟩, p := 770503, hp := Block61440.hp770503, r := 754508, t := 291932, hrt := by decide, hc1 := Block61440.hc1770503, hpExp := Block61440.hpExp770503, ht := by decide },
  { original := ⟨61527, by norm_num⟩, p := 770519, hp := Block61440.hp770519, r := 170974, t := 645316, hrt := by decide, hc1 := Block61440.hc1770519, hpExp := Block61440.hpExp770519, ht := by decide },
  { original := ⟨61528, by norm_num⟩, p := 770527, hp := Block61440.hp770527, r := 412098, t := 610126, hrt := by decide, hc1 := Block61440.hc1770527, hpExp := Block61440.hpExp770527, ht := by decide },
  { original := ⟨61529, by norm_num⟩, p := 770557, hp := Block61440.hp770557, r := 50095, t := 131896, hrt := by decide, hc1 := Block61440.hc1770557, hpExp := Block61440.hpExp770557, ht := by decide },
  { original := ⟨61530, by norm_num⟩, p := 770557, hp := Block61440.hp770557, r := 246080, t := 96064, hrt := by decide, hc1 := Block61440.hc1770557, hpExp := Block61440.hpExp770557, ht := by decide },
  { original := ⟨61531, by norm_num⟩, p := 770557, hp := Block61440.hp770557, r := 722386, t := 542597, hrt := by decide, hc1 := Block61440.hc1770557, hpExp := Block61440.hpExp770557, ht := by decide },
  { original := ⟨61532, by norm_num⟩, p := 770579, hp := Block61440.hp770579, r := 55309, t := 237496, hrt := by decide, hc1 := Block61440.hc1770579, hpExp := Block61440.hpExp770579, ht := by decide },
  { original := ⟨61533, by norm_num⟩, p := 770579, hp := Block61440.hp770579, r := 604383, t := 454165, hrt := by decide, hc1 := Block61440.hc1770579, hpExp := Block61440.hpExp770579, ht := by decide },
  { original := ⟨61534, by norm_num⟩, p := 770579, hp := Block61440.hp770579, r := 653017, t := 78918, hrt := by decide, hc1 := Block61440.hc1770579, hpExp := Block61440.hpExp770579, ht := by decide },
  { original := ⟨61535, by norm_num⟩, p := 770587, hp := Block61440.hp770587, r := 556032, t := 411388, hrt := by decide, hc1 := Block61440.hc1770587, hpExp := Block61440.hpExp770587, ht := by decide },
  { original := ⟨61536, by norm_num⟩, p := 770591, hp := Block61440.hp770591, r := 269409, t := 16619, hrt := by decide, hc1 := Block61440.hc1770591, hpExp := Block61440.hpExp770591, ht := by decide },
  { original := ⟨61537, by norm_num⟩, p := 770591, hp := Block61440.hp770591, r := 327016, t := 486041, hrt := by decide, hc1 := Block61440.hc1770591, hpExp := Block61440.hpExp770591, ht := by decide },
  { original := ⟨61538, by norm_num⟩, p := 770591, hp := Block61440.hp770591, r := 460602, t := 267931, hrt := by decide, hc1 := Block61440.hc1770591, hpExp := Block61440.hpExp770591, ht := by decide },
  { original := ⟨61539, by norm_num⟩, p := 770611, hp := Block61440.hp770611, r := 462580, t := 622690, hrt := by decide, hc1 := Block61440.hc1770611, hpExp := Block61440.hpExp770611, ht := by decide },
  { original := ⟨61540, by norm_num⟩, p := 770657, hp := Block61440.hp770657, r := 575228, t := 463763, hrt := by decide, hc1 := Block61440.hc1770657, hpExp := Block61440.hpExp770657, ht := by decide },
  { original := ⟨61541, by norm_num⟩, p := 770663, hp := Block61440.hp770663, r := 28042, t := 678018, hrt := by decide, hc1 := Block61440.hc1770663, hpExp := Block61440.hpExp770663, ht := by decide },
  { original := ⟨61542, by norm_num⟩, p := 770669, hp := Block61440.hp770669, r := 312268, t := 596855, hrt := by decide, hc1 := Block61440.hc1770669, hpExp := Block61440.hpExp770669, ht := by decide },
  { original := ⟨61543, by norm_num⟩, p := 770741, hp := Block61440.hp770741, r := 9512, t := 557699, hrt := by decide, hc1 := Block61440.hc1770741, hpExp := Block61440.hpExp770741, ht := by decide },
  { original := ⟨61544, by norm_num⟩, p := 770761, hp := Block61440.hp770761, r := 490289, t := 530543, hrt := by decide, hc1 := Block61440.hc1770761, hpExp := Block61440.hpExp770761, ht := by decide },
  { original := ⟨61545, by norm_num⟩, p := 770767, hp := Block61440.hp770767, r := 152504, t := 85264, hrt := by decide, hc1 := Block61440.hc1770767, hpExp := Block61440.hpExp770767, ht := by decide },
  { original := ⟨61546, by norm_num⟩, p := 770771, hp := Block61440.hp770771, r := 559672, t := 748251, hrt := by decide, hc1 := Block61440.hc1770771, hpExp := Block61440.hpExp770771, ht := by decide },
  { original := ⟨61547, by norm_num⟩, p := 770801, hp := Block61440.hp770801, r := 553212, t := 465748, hrt := by decide, hc1 := Block61440.hc1770801, hpExp := Block61440.hpExp770801, ht := by decide },
  { original := ⟨61548, by norm_num⟩, p := 770813, hp := Block61440.hp770813, r := 194584, t := 547183, hrt := by decide, hc1 := Block61440.hc1770813, hpExp := Block61440.hpExp770813, ht := by decide },
  { original := ⟨61549, by norm_num⟩, p := 770839, hp := Block61440.hp770839, r := 672267, t := 401212, hrt := by decide, hc1 := Block61440.hc1770839, hpExp := Block61440.hpExp770839, ht := by decide },
  { original := ⟨61550, by norm_num⟩, p := 770843, hp := Block61440.hp770843, r := 270045, t := 467883, hrt := by decide, hc1 := Block61440.hc1770843, hpExp := Block61440.hpExp770843, ht := by decide },
  { original := ⟨61551, by norm_num⟩, p := 770867, hp := Block61440.hp770867, r := 592590, t := 576826, hrt := by decide, hc1 := Block61440.hc1770867, hpExp := Block61440.hpExp770867, ht := by decide },
  { original := ⟨61552, by norm_num⟩, p := 770867, hp := Block61440.hp770867, r := 625141, t := 605350, hrt := by decide, hc1 := Block61440.hc1770867, hpExp := Block61440.hpExp770867, ht := by decide },
  { original := ⟨61553, by norm_num⟩, p := 770867, hp := Block61440.hp770867, r := 691760, t := 359558, hrt := by decide, hc1 := Block61440.hc1770867, hpExp := Block61440.hpExp770867, ht := by decide },
  { original := ⟨61554, by norm_num⟩, p := 770873, hp := Block61440.hp770873, r := 170064, t := 16674, hrt := by decide, hc1 := Block61440.hc1770873, hpExp := Block61440.hpExp770873, ht := by decide },
  { original := ⟨61555, by norm_num⟩, p := 770881, hp := Block61440.hp770881, r := 639459, t := 329119, hrt := by decide, hc1 := Block61440.hc1770881, hpExp := Block61440.hpExp770881, ht := by decide },
  { original := ⟨61556, by norm_num⟩, p := 770897, hp := Block61440.hp770897, r := 444626, t := 206935, hrt := by decide, hc1 := Block61440.hc1770897, hpExp := Block61440.hpExp770897, ht := by decide },
  { original := ⟨61557, by norm_num⟩, p := 770909, hp := Block61440.hp770909, r := 321565, t := 415145, hrt := by decide, hc1 := Block61440.hc1770909, hpExp := Block61440.hpExp770909, ht := by decide },
  { original := ⟨61558, by norm_num⟩, p := 770951, hp := Block61440.hp770951, r := 293958, t := 745147, hrt := by decide, hc1 := Block61440.hc1770951, hpExp := Block61440.hpExp770951, ht := by decide },
  { original := ⟨61559, by norm_num⟩, p := 770971, hp := Block61440.hp770971, r := 129567, t := 80408, hrt := by decide, hc1 := Block61440.hc1770971, hpExp := Block61440.hpExp770971, ht := by decide },
  { original := ⟨61560, by norm_num⟩, p := 770981, hp := Block61440.hp770981, r := 544900, t := 681342, hrt := by decide, hc1 := Block61440.hc1770981, hpExp := Block61440.hpExp770981, ht := by decide },
  { original := ⟨61561, by norm_num⟩, p := 770993, hp := Block61440.hp770993, r := 365593, t := 722084, hrt := by decide, hc1 := Block61440.hc1770993, hpExp := Block61440.hpExp770993, ht := by decide },
  { original := ⟨61562, by norm_num⟩, p := 771013, hp := Block61440.hp771013, r := 293135, t := 297450, hrt := by decide, hc1 := Block61440.hc1771013, hpExp := Block61440.hpExp771013, ht := by decide },
  { original := ⟨61563, by norm_num⟩, p := 771049, hp := Block61440.hp771049, r := 451843, t := 292247, hrt := by decide, hc1 := Block61440.hc1771049, hpExp := Block61440.hpExp771049, ht := by decide },
  { original := ⟨61564, by norm_num⟩, p := 771109, hp := Block61440.hp771109, r := 733638, t := 451244, hrt := by decide, hc1 := Block61440.hc1771109, hpExp := Block61440.hpExp771109, ht := by decide },
  { original := ⟨61565, by norm_num⟩, p := 771143, hp := Block61440.hp771143, r := 98066, t := 185168, hrt := by decide, hc1 := Block61440.hc1771143, hpExp := Block61440.hpExp771143, ht := by decide },
  { original := ⟨61566, by norm_num⟩, p := 771163, hp := Block61440.hp771163, r := 221772, t := 609898, hrt := by decide, hc1 := Block61440.hc1771163, hpExp := Block61440.hpExp771163, ht := by decide },
  { original := ⟨61567, by norm_num⟩, p := 771179, hp := Block61440.hp771179, r := 434009, t := 121414, hrt := by decide, hc1 := Block61440.hc1771179, hpExp := Block61440.hpExp771179, ht := by decide },
  { original := ⟨61568, by norm_num⟩, p := 771181, hp := Block61440.hp771181, r := 557985, t := 332274, hrt := by decide, hc1 := Block61440.hc1771181, hpExp := Block61440.hpExp771181, ht := by decide },
  { original := ⟨61569, by norm_num⟩, p := 771209, hp := Block61440.hp771209, r := 533450, t := 240605, hrt := by decide, hc1 := Block61440.hc1771209, hpExp := Block61440.hpExp771209, ht := by decide },
  { original := ⟨61570, by norm_num⟩, p := 771227, hp := Block61440.hp771227, r := 369676, t := 443801, hrt := by decide, hc1 := Block61440.hc1771227, hpExp := Block61440.hpExp771227, ht := by decide },
  { original := ⟨61571, by norm_num⟩, p := 771233, hp := Block61440.hp771233, r := 54790, t := 479718, hrt := by decide, hc1 := Block61440.hc1771233, hpExp := Block61440.hpExp771233, ht := by decide },
  { original := ⟨61572, by norm_num⟩, p := 771233, hp := Block61440.hp771233, r := 85208, t := 546676, hrt := by decide, hc1 := Block61440.hc1771233, hpExp := Block61440.hpExp771233, ht := by decide },
  { original := ⟨61573, by norm_num⟩, p := 771233, hp := Block61440.hp771233, r := 494298, t := 516072, hrt := by decide, hc1 := Block61440.hc1771233, hpExp := Block61440.hpExp771233, ht := by decide },
  { original := ⟨61574, by norm_num⟩, p := 771269, hp := Block61440.hp771269, r := 81883, t := 453571, hrt := by decide, hc1 := Block61440.hc1771269, hpExp := Block61440.hpExp771269, ht := by decide },
  { original := ⟨61575, by norm_num⟩, p := 771269, hp := Block61440.hp771269, r := 429798, t := 35420, hrt := by decide, hc1 := Block61440.hc1771269, hpExp := Block61440.hpExp771269, ht := by decide },
  { original := ⟨61576, by norm_num⟩, p := 771269, hp := Block61440.hp771269, r := 446420, t := 282278, hrt := by decide, hc1 := Block61440.hc1771269, hpExp := Block61440.hpExp771269, ht := by decide },
  { original := ⟨61577, by norm_num⟩, p := 771289, hp := Block61440.hp771289, r := 14619, t := 56530, hrt := by decide, hc1 := Block61440.hc1771289, hpExp := Block61440.hpExp771289, ht := by decide },
  { original := ⟨61578, by norm_num⟩, p := 771289, hp := Block61440.hp771289, r := 207711, t := 471892, hrt := by decide, hc1 := Block61440.hc1771289, hpExp := Block61440.hpExp771289, ht := by decide },
  { original := ⟨61579, by norm_num⟩, p := 771289, hp := Block61440.hp771289, r := 650906, t := 242867, hrt := by decide, hc1 := Block61440.hc1771289, hpExp := Block61440.hpExp771289, ht := by decide },
  { original := ⟨61580, by norm_num⟩, p := 771293, hp := Block61440.hp771293, r := 719368, t := 67126, hrt := by decide, hc1 := Block61440.hc1771293, hpExp := Block61440.hpExp771293, ht := by decide },
  { original := ⟨61581, by norm_num⟩, p := 771301, hp := Block61440.hp771301, r := 408518, t := 264640, hrt := by decide, hc1 := Block61440.hc1771301, hpExp := Block61440.hpExp771301, ht := by decide },
  { original := ⟨61582, by norm_num⟩, p := 771401, hp := Block61440.hp771401, r := 349485, t := 690682, hrt := by decide, hc1 := Block61440.hc1771401, hpExp := Block61440.hpExp771401, ht := by decide },
  { original := ⟨61583, by norm_num⟩, p := 771403, hp := Block61440.hp771403, r := 230852, t := 753230, hrt := by decide, hc1 := Block61440.hc1771403, hpExp := Block61440.hpExp771403, ht := by decide },
  { original := ⟨61584, by norm_num⟩, p := 771431, hp := Block61440.hp771431, r := 180119, t := 588074, hrt := by decide, hc1 := Block61440.hc1771431, hpExp := Block61440.hpExp771431, ht := by decide },
  { original := ⟨61585, by norm_num⟩, p := 771431, hp := Block61440.hp771431, r := 409386, t := 29746, hrt := by decide, hc1 := Block61440.hc1771431, hpExp := Block61440.hpExp771431, ht := by decide },
  { original := ⟨61586, by norm_num⟩, p := 771431, hp := Block61440.hp771431, r := 575885, t := 153611, hrt := by decide, hc1 := Block61440.hc1771431, hpExp := Block61440.hpExp771431, ht := by decide },
  { original := ⟨61587, by norm_num⟩, p := 771439, hp := Block61440.hp771439, r := 174587, t := 5757, hrt := by decide, hc1 := Block61440.hc1771439, hpExp := Block61440.hpExp771439, ht := by decide },
  { original := ⟨61588, by norm_num⟩, p := 771473, hp := Block61440.hp771473, r := 647430, t := 542200, hrt := by decide, hc1 := Block61440.hc1771473, hpExp := Block61440.hpExp771473, ht := by decide },
  { original := ⟨61589, by norm_num⟩, p := 771481, hp := Block61440.hp771481, r := 30468, t := 487452, hrt := by decide, hc1 := Block61440.hc1771481, hpExp := Block61440.hpExp771481, ht := by decide },
  { original := ⟨61590, by norm_num⟩, p := 771481, hp := Block61440.hp771481, r := 402410, t := 271647, hrt := by decide, hc1 := Block61440.hc1771481, hpExp := Block61440.hpExp771481, ht := by decide },
  { original := ⟨61591, by norm_num⟩, p := 771481, hp := Block61440.hp771481, r := 575204, t := 12382, hrt := by decide, hc1 := Block61440.hc1771481, hpExp := Block61440.hpExp771481, ht := by decide },
  { original := ⟨61592, by norm_num⟩, p := 771503, hp := Block61440.hp771503, r := 338479, t := 450369, hrt := by decide, hc1 := Block61440.hc1771503, hpExp := Block61440.hpExp771503, ht := by decide },
  { original := ⟨61593, by norm_num⟩, p := 771527, hp := Block61440.hp771527, r := 225597, t := 83083, hrt := by decide, hc1 := Block61440.hc1771527, hpExp := Block61440.hpExp771527, ht := by decide },
  { original := ⟨61594, by norm_num⟩, p := 771527, hp := Block61440.hp771527, r := 279606, t := 546866, hrt := by decide, hc1 := Block61440.hc1771527, hpExp := Block61440.hpExp771527, ht := by decide },
  { original := ⟨61595, by norm_num⟩, p := 771527, hp := Block61440.hp771527, r := 422315, t := 141578, hrt := by decide, hc1 := Block61440.hc1771527, hpExp := Block61440.hpExp771527, ht := by decide },
  { original := ⟨61596, by norm_num⟩, p := 771553, hp := Block61440.hp771553, r := 705205, t := 414008, hrt := by decide, hc1 := Block61440.hc1771553, hpExp := Block61440.hpExp771553, ht := by decide },
  { original := ⟨61597, by norm_num⟩, p := 771569, hp := Block61440.hp771569, r := 158203, t := 198412, hrt := by decide, hc1 := Block61440.hc1771569, hpExp := Block61440.hpExp771569, ht := by decide },
  { original := ⟨61598, by norm_num⟩, p := 771583, hp := Block61440.hp771583, r := 720278, t := 620000, hrt := by decide, hc1 := Block61440.hc1771583, hpExp := Block61440.hpExp771583, ht := by decide },
  { original := ⟨61599, by norm_num⟩, p := 771619, hp := Block61440.hp771619, r := 117644, t := 519501, hrt := by decide, hc1 := Block61440.hc1771619, hpExp := Block61440.hpExp771619, ht := by decide },
  { original := ⟨61600, by norm_num⟩, p := 771619, hp := Block61440.hp771619, r := 234683, t := 739779, hrt := by decide, hc1 := Block61440.hc1771619, hpExp := Block61440.hpExp771619, ht := by decide },
  { original := ⟨61601, by norm_num⟩, p := 771619, hp := Block61440.hp771619, r := 294885, t := 283958, hrt := by decide, hc1 := Block61440.hc1771619, hpExp := Block61440.hpExp771619, ht := by decide },
  { original := ⟨61602, by norm_num⟩, p := 771623, hp := Block61440.hp771623, r := 449144, t := 676114, hrt := by decide, hc1 := Block61440.hc1771623, hpExp := Block61440.hpExp771623, ht := by decide },
  { original := ⟨61603, by norm_num⟩, p := 771629, hp := Block61440.hp771629, r := 693403, t := 504790, hrt := by decide, hc1 := Block61440.hc1771629, hpExp := Block61440.hpExp771629, ht := by decide },
  { original := ⟨61604, by norm_num⟩, p := 771637, hp := Block61440.hp771637, r := 354015, t := 488706, hrt := by decide, hc1 := Block61440.hc1771637, hpExp := Block61440.hpExp771637, ht := by decide },
  { original := ⟨61605, by norm_num⟩, p := 771637, hp := Block61440.hp771637, r := 574941, t := 176424, hrt := by decide, hc1 := Block61440.hc1771637, hpExp := Block61440.hpExp771637, ht := by decide },
  { original := ⟨61606, by norm_num⟩, p := 771637, hp := Block61440.hp771637, r := 718370, t := 106507, hrt := by decide, hc1 := Block61440.hc1771637, hpExp := Block61440.hpExp771637, ht := by decide },
  { original := ⟨61607, by norm_num⟩, p := 771643, hp := Block61440.hp771643, r := 248688, t := 447802, hrt := by decide, hc1 := Block61440.hc1771643, hpExp := Block61440.hpExp771643, ht := by decide },
  { original := ⟨61608, by norm_num⟩, p := 771653, hp := Block61440.hp771653, r := 39220, t := 432742, hrt := by decide, hc1 := Block61440.hc1771653, hpExp := Block61440.hpExp771653, ht := by decide },
  { original := ⟨61609, by norm_num⟩, p := 771679, hp := Block61440.hp771679, r := 123373, t := 163933, hrt := by decide, hc1 := Block61440.hc1771679, hpExp := Block61440.hpExp771679, ht := by decide },
  { original := ⟨61610, by norm_num⟩, p := 771679, hp := Block61440.hp771679, r := 129881, t := 138116, hrt := by decide, hc1 := Block61440.hc1771679, hpExp := Block61440.hpExp771679, ht := by decide },
  { original := ⟨61611, by norm_num⟩, p := 771679, hp := Block61440.hp771679, r := 307255, t := 469630, hrt := by decide, hc1 := Block61440.hc1771679, hpExp := Block61440.hpExp771679, ht := by decide },
  { original := ⟨61612, by norm_num⟩, p := 771691, hp := Block61440.hp771691, r := 190887, t := 173420, hrt := by decide, hc1 := Block61440.hc1771691, hpExp := Block61440.hpExp771691, ht := by decide },
  { original := ⟨61613, by norm_num⟩, p := 771703, hp := Block61440.hp771703, r := 723153, t := 475545, hrt := by decide, hc1 := Block61440.hc1771703, hpExp := Block61440.hpExp771703, ht := by decide },
  { original := ⟨61614, by norm_num⟩, p := 771739, hp := Block61440.hp771739, r := 239151, t := 665753, hrt := by decide, hc1 := Block61440.hc1771739, hpExp := Block61440.hpExp771739, ht := by decide },
  { original := ⟨61615, by norm_num⟩, p := 771769, hp := Block61440.hp771769, r := 340841, t := 598803, hrt := by decide, hc1 := Block61440.hc1771769, hpExp := Block61440.hpExp771769, ht := by decide },
  { original := ⟨61616, by norm_num⟩, p := 771781, hp := Block61440.hp771781, r := 143225, t := 586874, hrt := by decide, hc1 := Block61440.hc1771781, hpExp := Block61440.hpExp771781, ht := by decide },
  { original := ⟨61617, by norm_num⟩, p := 771781, hp := Block61440.hp771781, r := 401159, t := 160751, hrt := by decide, hc1 := Block61440.hc1771781, hpExp := Block61440.hpExp771781, ht := by decide },
  { original := ⟨61618, by norm_num⟩, p := 771781, hp := Block61440.hp771781, r := 442084, t := 24156, hrt := by decide, hc1 := Block61440.hc1771781, hpExp := Block61440.hpExp771781, ht := by decide },
  { original := ⟨61619, by norm_num⟩, p := 771853, hp := Block61440.hp771853, r := 343231, t := 287180, hrt := by decide, hc1 := Block61440.hc1771853, hpExp := Block61440.hpExp771853, ht := by decide },
  { original := ⟨61620, by norm_num⟩, p := 771877, hp := Block61440.hp771877, r := 571032, t := 55815, hrt := by decide, hc1 := Block61440.hc1771877, hpExp := Block61440.hpExp771877, ht := by decide },
  { original := ⟨61621, by norm_num⟩, p := 771887, hp := Block61440.hp771887, r := 43622, t := 235341, hrt := by decide, hc1 := Block61440.hc1771887, hpExp := Block61440.hpExp771887, ht := by decide },
  { original := ⟨61622, by norm_num⟩, p := 771899, hp := Block61440.hp771899, r := 367633, t := 256811, hrt := by decide, hc1 := Block61440.hc1771899, hpExp := Block61440.hpExp771899, ht := by decide },
  { original := ⟨61623, by norm_num⟩, p := 771899, hp := Block61440.hp771899, r := 400321, t := 23381, hrt := by decide, hc1 := Block61440.hc1771899, hpExp := Block61440.hpExp771899, ht := by decide },
  { original := ⟨61624, by norm_num⟩, p := 771899, hp := Block61440.hp771899, r := 594493, t := 491707, hrt := by decide, hc1 := Block61440.hc1771899, hpExp := Block61440.hpExp771899, ht := by decide },
  { original := ⟨61625, by norm_num⟩, p := 771937, hp := Block61440.hp771937, r := 57092, t := 584844, hrt := by decide, hc1 := Block61440.hc1771937, hpExp := Block61440.hpExp771937, ht := by decide },
  { original := ⟨61626, by norm_num⟩, p := 771937, hp := Block61440.hp771937, r := 76640, t := 59297, hrt := by decide, hc1 := Block61440.hc1771937, hpExp := Block61440.hpExp771937, ht := by decide },
  { original := ⟨61627, by norm_num⟩, p := 771937, hp := Block61440.hp771937, r := 343159, t := 127796, hrt := by decide, hc1 := Block61440.hc1771937, hpExp := Block61440.hpExp771937, ht := by decide },
  { original := ⟨61628, by norm_num⟩, p := 771961, hp := Block61440.hp771961, r := 117571, t := 256229, hrt := by decide, hc1 := Block61440.hc1771961, hpExp := Block61440.hpExp771961, ht := by decide },
  { original := ⟨61629, by norm_num⟩, p := 771971, hp := Block61440.hp771971, r := 640504, t := 415607, hrt := by decide, hc1 := Block61440.hc1771971, hpExp := Block61440.hpExp771971, ht := by decide },
  { original := ⟨61630, by norm_num⟩, p := 771997, hp := Block61440.hp771997, r := 88037, t := 144968, hrt := by decide, hc1 := Block61440.hc1771997, hpExp := Block61440.hpExp771997, ht := by decide },
  { original := ⟨61631, by norm_num⟩, p := 772001, hp := Block61440.hp772001, r := 104262, t := 494324, hrt := by decide, hc1 := Block61440.hc1772001, hpExp := Block61440.hpExp772001, ht := by decide },
  { original := ⟨61632, by norm_num⟩, p := 772001, hp := Block61440.hp772001, r := 183804, t := 431209, hrt := by decide, hc1 := Block61440.hc1772001, hpExp := Block61440.hpExp772001, ht := by decide },
  { original := ⟨61633, by norm_num⟩, p := 772001, hp := Block61440.hp772001, r := 747756, t := 618469, hrt := by decide, hc1 := Block61440.hc1772001, hpExp := Block61440.hpExp772001, ht := by decide },
  { original := ⟨61634, by norm_num⟩, p := 772003, hp := Block61440.hp772003, r := 193337, t := 29259, hrt := by decide, hc1 := Block61440.hc1772003, hpExp := Block61440.hpExp772003, ht := by decide },
  { original := ⟨61635, by norm_num⟩, p := 772003, hp := Block61440.hp772003, r := 519760, t := 1760, hrt := by decide, hc1 := Block61440.hc1772003, hpExp := Block61440.hpExp772003, ht := by decide },
  { original := ⟨61636, by norm_num⟩, p := 772003, hp := Block61440.hp772003, r := 738001, t := 740984, hrt := by decide, hc1 := Block61440.hc1772003, hpExp := Block61440.hpExp772003, ht := by decide },
  { original := ⟨61637, by norm_num⟩, p := 772061, hp := Block61440.hp772061, r := 388569, t := 308383, hrt := by decide, hc1 := Block61440.hc1772061, hpExp := Block61440.hpExp772061, ht := by decide },
  { original := ⟨61638, by norm_num⟩, p := 772081, hp := Block61440.hp772081, r := 299283, t := 45730, hrt := by decide, hc1 := Block61440.hc1772081, hpExp := Block61440.hpExp772081, ht := by decide },
  { original := ⟨61639, by norm_num⟩, p := 772091, hp := Block61440.hp772091, r := 41742, t := 81108, hrt := by decide, hc1 := Block61440.hc1772091, hpExp := Block61440.hpExp772091, ht := by decide },
  { original := ⟨61640, by norm_num⟩, p := 772091, hp := Block61440.hp772091, r := 142856, t := 396081, hrt := by decide, hc1 := Block61440.hc1772091, hpExp := Block61440.hpExp772091, ht := by decide },
  { original := ⟨61641, by norm_num⟩, p := 772091, hp := Block61440.hp772091, r := 372205, t := 294902, hrt := by decide, hc1 := Block61440.hc1772091, hpExp := Block61440.hpExp772091, ht := by decide },
  { original := ⟨61642, by norm_num⟩, p := 772139, hp := Block61440.hp772139, r := 484002, t := 513862, hrt := by decide, hc1 := Block61440.hc1772139, hpExp := Block61440.hpExp772139, ht := by decide },
  { original := ⟨61643, by norm_num⟩, p := 772159, hp := Block61440.hp772159, r := 170663, t := 328153, hrt := by decide, hc1 := Block61440.hc1772159, hpExp := Block61440.hpExp772159, ht := by decide },
  { original := ⟨61644, by norm_num⟩, p := 772169, hp := Block61440.hp772169, r := 540904, t := 443055, hrt := by decide, hc1 := Block61440.hc1772169, hpExp := Block61440.hpExp772169, ht := by decide },
  { original := ⟨61645, by norm_num⟩, p := 772181, hp := Block61440.hp772181, r := 467201, t := 478305, hrt := by decide, hc1 := Block61440.hc1772181, hpExp := Block61440.hpExp772181, ht := by decide },
  { original := ⟨61646, by norm_num⟩, p := 772229, hp := Block61440.hp772229, r := 615138, t := 74274, hrt := by decide, hc1 := Block61440.hc1772229, hpExp := Block61440.hpExp772229, ht := by decide },
  { original := ⟨61647, by norm_num⟩, p := 772231, hp := Block61440.hp772231, r := 132212, t := 232166, hrt := by decide, hc1 := Block61440.hc1772231, hpExp := Block61440.hpExp772231, ht := by decide },
  { original := ⟨61648, by norm_num⟩, p := 772279, hp := Block61440.hp772279, r := 107948, t := 434278, hrt := by decide, hc1 := Block61440.hc1772279, hpExp := Block61440.hpExp772279, ht := by decide },
  { original := ⟨61649, by norm_num⟩, p := 772297, hp := Block61440.hp772297, r := 459777, t := 429422, hrt := by decide, hc1 := Block61440.hc1772297, hpExp := Block61440.hpExp772297, ht := by decide },
  { original := ⟨61650, by norm_num⟩, p := 772333, hp := Block61440.hp772333, r := 352532, t := 197255, hrt := by decide, hc1 := Block61440.hc1772333, hpExp := Block61440.hpExp772333, ht := by decide },
  { original := ⟨61651, by norm_num⟩, p := 772333, hp := Block61440.hp772333, r := 424941, t := 450982, hrt := by decide, hc1 := Block61440.hc1772333, hpExp := Block61440.hpExp772333, ht := by decide },
  { original := ⟨61652, by norm_num⟩, p := 772333, hp := Block61440.hp772333, r := 578564, t := 124096, hrt := by decide, hc1 := Block61440.hc1772333, hpExp := Block61440.hpExp772333, ht := by decide },
  { original := ⟨61653, by norm_num⟩, p := 772349, hp := Block61440.hp772349, r := 15839, t := 160231, hrt := by decide, hc1 := Block61440.hc1772349, hpExp := Block61440.hpExp772349, ht := by decide },
  { original := ⟨61654, by norm_num⟩, p := 772381, hp := Block61440.hp772381, r := 16150, t := 728990, hrt := by decide, hc1 := Block61440.hc1772381, hpExp := Block61440.hpExp772381, ht := by decide },
  { original := ⟨61655, by norm_num⟩, p := 772391, hp := Block61440.hp772391, r := 259678, t := 512938, hrt := by decide, hc1 := Block61440.hc1772391, hpExp := Block61440.hpExp772391, ht := by decide },
  { original := ⟨61656, by norm_num⟩, p := 772393, hp := Block61440.hp772393, r := 312499, t := 263084, hrt := by decide, hc1 := Block61440.hc1772393, hpExp := Block61440.hpExp772393, ht := by decide },
  { original := ⟨61657, by norm_num⟩, p := 772403, hp := Block61440.hp772403, r := 633764, t := 132508, hrt := by decide, hc1 := Block61440.hc1772403, hpExp := Block61440.hpExp772403, ht := by decide },
  { original := ⟨61658, by norm_num⟩, p := 772441, hp := Block61440.hp772441, r := 633158, t := 545937, hrt := by decide, hc1 := Block61440.hc1772441, hpExp := Block61440.hpExp772441, ht := by decide },
  { original := ⟨61659, by norm_num⟩, p := 772451, hp := Block61440.hp772451, r := 566461, t := 629939, hrt := by decide, hc1 := Block61440.hc1772451, hpExp := Block61440.hpExp772451, ht := by decide },
  { original := ⟨61660, by norm_num⟩, p := 772459, hp := Block61440.hp772459, r := 14869, t := 704560, hrt := by decide, hc1 := Block61440.hc1772459, hpExp := Block61440.hpExp772459, ht := by decide },
  { original := ⟨61661, by norm_num⟩, p := 772493, hp := Block61440.hp772493, r := 479044, t := 392732, hrt := by decide, hc1 := Block61440.hc1772493, hpExp := Block61440.hpExp772493, ht := by decide },
  { original := ⟨61662, by norm_num⟩, p := 772517, hp := Block61440.hp772517, r := 299719, t := 164029, hrt := by decide, hc1 := Block61440.hc1772517, hpExp := Block61440.hpExp772517, ht := by decide },
  { original := ⟨61663, by norm_num⟩, p := 772567, hp := Block61440.hp772567, r := 479238, t := 342732, hrt := by decide, hc1 := Block61440.hc1772567, hpExp := Block61440.hpExp772567, ht := by decide },
  { original := ⟨61664, by norm_num⟩, p := 772573, hp := Block61440.hp772573, r := 106886, t := 602961, hrt := by decide, hc1 := Block61440.hc1772573, hpExp := Block61440.hpExp772573, ht := by decide },
  { original := ⟨61665, by norm_num⟩, p := 772591, hp := Block61440.hp772591, r := 145769, t := 720838, hrt := by decide, hc1 := Block61440.hc1772591, hpExp := Block61440.hpExp772591, ht := by decide },
  { original := ⟨61666, by norm_num⟩, p := 772591, hp := Block61440.hp772591, r := 627878, t := 486766, hrt := by decide, hc1 := Block61440.hc1772591, hpExp := Block61440.hpExp772591, ht := by decide },
  { original := ⟨61667, by norm_num⟩, p := 772591, hp := Block61440.hp772591, r := 642413, t := 337578, hrt := by decide, hc1 := Block61440.hc1772591, hpExp := Block61440.hpExp772591, ht := by decide },
  { original := ⟨61668, by norm_num⟩, p := 772619, hp := Block61440.hp772619, r := 19006, t := 35006, hrt := by decide, hc1 := Block61440.hc1772619, hpExp := Block61440.hpExp772619, ht := by decide },
  { original := ⟨61669, by norm_num⟩, p := 772631, hp := Block61440.hp772631, r := 8029, t := 307721, hrt := by decide, hc1 := Block61440.hc1772631, hpExp := Block61440.hpExp772631, ht := by decide },
  { original := ⟨61670, by norm_num⟩, p := 772631, hp := Block61440.hp772631, r := 624942, t := 69929, hrt := by decide, hc1 := Block61440.hc1772631, hpExp := Block61440.hpExp772631, ht := by decide },
  { original := ⟨61671, by norm_num⟩, p := 772631, hp := Block61440.hp772631, r := 706405, t := 394981, hrt := by decide, hc1 := Block61440.hc1772631, hpExp := Block61440.hpExp772631, ht := by decide },
  { original := ⟨61672, by norm_num⟩, p := 772649, hp := Block61440.hp772649, r := 217223, t := 53744, hrt := by decide, hc1 := Block61440.hc1772649, hpExp := Block61440.hpExp772649, ht := by decide },
  { original := ⟨61673, by norm_num⟩, p := 772657, hp := Block61440.hp772657, r := 617071, t := 473529, hrt := by decide, hc1 := Block61440.hc1772657, hpExp := Block61440.hpExp772657, ht := by decide },
  { original := ⟨61674, by norm_num⟩, p := 772661, hp := Block61440.hp772661, r := 112945, t := 665034, hrt := by decide, hc1 := Block61440.hc1772661, hpExp := Block61440.hpExp772661, ht := by decide },
  { original := ⟨61675, by norm_num⟩, p := 772663, hp := Block61440.hp772663, r := 182796, t := 720207, hrt := by decide, hc1 := Block61440.hc1772663, hpExp := Block61440.hpExp772663, ht := by decide },
  { original := ⟨61676, by norm_num⟩, p := 772669, hp := Block61440.hp772669, r := 23168, t := 751981, hrt := by decide, hc1 := Block61440.hc1772669, hpExp := Block61440.hpExp772669, ht := by decide },
  { original := ⟨61677, by norm_num⟩, p := 772669, hp := Block61440.hp772669, r := 235367, t := 343585, hrt := by decide, hc1 := Block61440.hc1772669, hpExp := Block61440.hpExp772669, ht := by decide },
  { original := ⟨61678, by norm_num⟩, p := 772669, hp := Block61440.hp772669, r := 357502, t := 449772, hrt := by decide, hc1 := Block61440.hc1772669, hpExp := Block61440.hpExp772669, ht := by decide },
  { original := ⟨61679, by norm_num⟩, p := 772697, hp := Block61440.hp772697, r := 665407, t := 245418, hrt := by decide, hc1 := Block61440.hc1772697, hpExp := Block61440.hpExp772697, ht := by decide },
  { original := ⟨61680, by norm_num⟩, p := 772703, hp := Block61440.hp772703, r := 334362, t := 142168, hrt := by decide, hc1 := Block61440.hc1772703, hpExp := Block61440.hpExp772703, ht := by decide },
  { original := ⟨61681, by norm_num⟩, p := 772721, hp := Block61440.hp772721, r := 135269, t := 28907, hrt := by decide, hc1 := Block61440.hc1772721, hpExp := Block61440.hpExp772721, ht := by decide },
  { original := ⟨61682, by norm_num⟩, p := 772757, hp := Block61440.hp772757, r := 28425, t := 418342, hrt := by decide, hc1 := Block61440.hc1772757, hpExp := Block61440.hpExp772757, ht := by decide },
  { original := ⟨61683, by norm_num⟩, p := 772771, hp := Block61440.hp772771, r := 542744, t := 123904, hrt := by decide, hc1 := Block61440.hc1772771, hpExp := Block61440.hpExp772771, ht := by decide },
  { original := ⟨61684, by norm_num⟩, p := 772789, hp := Block61440.hp772789, r := 98854, t := 402528, hrt := by decide, hc1 := Block61440.hc1772789, hpExp := Block61440.hpExp772789, ht := by decide },
  { original := ⟨61685, by norm_num⟩, p := 772847, hp := Block61440.hp772847, r := 298126, t := 560679, hrt := by decide, hc1 := Block61440.hc1772847, hpExp := Block61440.hpExp772847, ht := by decide },
  { original := ⟨61686, by norm_num⟩, p := 772847, hp := Block61440.hp772847, r := 342201, t := 413998, hrt := by decide, hc1 := Block61440.hc1772847, hpExp := Block61440.hpExp772847, ht := by decide },
  { original := ⟨61687, by norm_num⟩, p := 772847, hp := Block61440.hp772847, r := 527810, t := 571017, hrt := by decide, hc1 := Block61440.hc1772847, hpExp := Block61440.hpExp772847, ht := by decide },
  { original := ⟨61688, by norm_num⟩, p := 772853, hp := Block61440.hp772853, r := 154387, t := 690157, hrt := by decide, hc1 := Block61440.hc1772853, hpExp := Block61440.hpExp772853, ht := by decide },
  { original := ⟨61689, by norm_num⟩, p := 772853, hp := Block61440.hp772853, r := 193087, t := 74937, hrt := by decide, hc1 := Block61440.hc1772853, hpExp := Block61440.hpExp772853, ht := by decide },
  { original := ⟨61690, by norm_num⟩, p := 772853, hp := Block61440.hp772853, r := 588224, t := 7759, hrt := by decide, hc1 := Block61440.hc1772853, hpExp := Block61440.hpExp772853, ht := by decide },
  { original := ⟨61691, by norm_num⟩, p := 772867, hp := Block61440.hp772867, r := 119312, t := 739680, hrt := by decide, hc1 := Block61440.hc1772867, hpExp := Block61440.hpExp772867, ht := by decide },
  { original := ⟨61692, by norm_num⟩, p := 772903, hp := Block61440.hp772903, r := 379802, t := 247498, hrt := by decide, hc1 := Block61440.hc1772903, hpExp := Block61440.hpExp772903, ht := by decide },
  { original := ⟨61693, by norm_num⟩, p := 772907, hp := Block61440.hp772907, r := 226488, t := 66357, hrt := by decide, hc1 := Block61440.hc1772907, hpExp := Block61440.hpExp772907, ht := by decide },
  { original := ⟨61694, by norm_num⟩, p := 772909, hp := Block61440.hp772909, r := 477138, t := 648831, hrt := by decide, hc1 := Block61440.hc1772909, hpExp := Block61440.hpExp772909, ht := by decide },
  { original := ⟨61695, by norm_num⟩, p := 772913, hp := Block61440.hp772913, r := 692004, t := 459203, hrt := by decide, hc1 := Block61440.hc1772913, hpExp := Block61440.hpExp772913, ht := by decide },
  { original := ⟨61696, by norm_num⟩, p := 772949, hp := Block61440.hp772949, r := 3754, t := 585245, hrt := by decide, hc1 := Block61440.hc1772949, hpExp := Block61440.hpExp772949, ht := by decide },
  { original := ⟨61697, by norm_num⟩, p := 772963, hp := Block61440.hp772963, r := 153752, t := 502719, hrt := by decide, hc1 := Block61440.hc1772963, hpExp := Block61440.hpExp772963, ht := by decide },
  { original := ⟨61698, by norm_num⟩, p := 772987, hp := Block61440.hp772987, r := 539472, t := 84659, hrt := by decide, hc1 := Block61440.hc1772987, hpExp := Block61440.hpExp772987, ht := by decide },
  { original := ⟨61699, by norm_num⟩, p := 772987, hp := Block61440.hp772987, r := 544167, t := 196299, hrt := by decide, hc1 := Block61440.hc1772987, hpExp := Block61440.hpExp772987, ht := by decide },
  { original := ⟨61700, by norm_num⟩, p := 772987, hp := Block61440.hp772987, r := 592816, t := 492029, hrt := by decide, hc1 := Block61440.hc1772987, hpExp := Block61440.hpExp772987, ht := by decide },
  { original := ⟨61701, by norm_num⟩, p := 773023, hp := Block61440.hp773023, r := 18846, t := 452588, hrt := by decide, hc1 := Block61440.hc1773023, hpExp := Block61440.hpExp773023, ht := by decide },
  { original := ⟨61702, by norm_num⟩, p := 773023, hp := Block61440.hp773023, r := 287188, t := 716432, hrt := by decide, hc1 := Block61440.hc1773023, hpExp := Block61440.hpExp773023, ht := by decide },
  { original := ⟨61703, by norm_num⟩, p := 773023, hp := Block61440.hp773023, r := 687572, t := 377026, hrt := by decide, hc1 := Block61440.hc1773023, hpExp := Block61440.hpExp773023, ht := by decide },
  { original := ⟨61704, by norm_num⟩, p := 773027, hp := Block61440.hp773027, r := 359225, t := 313909, hrt := by decide, hc1 := Block61440.hc1773027, hpExp := Block61440.hpExp773027, ht := by decide },
  { original := ⟨61705, by norm_num⟩, p := 773039, hp := Block61440.hp773039, r := 410771, t := 524209, hrt := by decide, hc1 := Block61440.hc1773039, hpExp := Block61440.hpExp773039, ht := by decide },
  { original := ⟨61706, by norm_num⟩, p := 773057, hp := Block61440.hp773057, r := 642833, t := 223181, hrt := by decide, hc1 := Block61440.hc1773057, hpExp := Block61440.hpExp773057, ht := by decide },
  { original := ⟨61707, by norm_num⟩, p := 773063, hp := Block61440.hp773063, r := 594384, t := 504535, hrt := by decide, hc1 := Block61440.hc1773063, hpExp := Block61440.hpExp773063, ht := by decide },
  { original := ⟨61708, by norm_num⟩, p := 773063, hp := Block61440.hp773063, r := 616672, t := 761069, hrt := by decide, hc1 := Block61440.hc1773063, hpExp := Block61440.hpExp773063, ht := by decide },
  { original := ⟨61709, by norm_num⟩, p := 773063, hp := Block61440.hp773063, r := 642050, t := 280522, hrt := by decide, hc1 := Block61440.hc1773063, hpExp := Block61440.hpExp773063, ht := by decide },
  { original := ⟨61710, by norm_num⟩, p := 773081, hp := Block61440.hp773081, r := 371150, t := 571219, hrt := by decide, hc1 := Block61440.hc1773081, hpExp := Block61440.hpExp773081, ht := by decide },
  { original := ⟨61711, by norm_num⟩, p := 773081, hp := Block61440.hp773081, r := 622834, t := 324372, hrt := by decide, hc1 := Block61440.hc1773081, hpExp := Block61440.hpExp773081, ht := by decide },
  { original := ⟨61712, by norm_num⟩, p := 773081, hp := Block61440.hp773081, r := 772597, t := 650571, hrt := by decide, hc1 := Block61440.hc1773081, hpExp := Block61440.hpExp773081, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime61440 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert61440 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert61440_original : CertSeq 61440 cert61440 := by intro i; fin_cases i <;> rfl

theorem cert61440_rawRoot (i : Fin 256) : rawEval (cert61440 i).p (cert61440 i).r = 0 := by
  exact cert_rawRoot (cert61440 i)

@[simp] theorem prime61440_absNorm (i : Fin 256) :
    (prime61440 i).asIdeal.absNorm = (cert61440 i).p := by
  simp [prime61440]

@[simp] theorem prime61440_inertiaDeg (i : Fin 256) :
    (prime61440 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime61440]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert61440_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert61440_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61440_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime61440_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
