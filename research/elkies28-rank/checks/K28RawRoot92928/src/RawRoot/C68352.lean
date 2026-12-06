import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block68352
theorem hp862571 : Nat.Prime 862571 := by norm_num
theorem hc1862571 : (K28Cubic.c1 : ZMod 862571) ≠ 0 := by decide
theorem hpExp862571 : ¬ 862571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862573 : Nat.Prime 862573 := by norm_num
theorem hc1862573 : (K28Cubic.c1 : ZMod 862573) ≠ 0 := by decide
theorem hpExp862573 : ¬ 862573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862583 : Nat.Prime 862583 := by norm_num
theorem hc1862583 : (K28Cubic.c1 : ZMod 862583) ≠ 0 := by decide
theorem hpExp862583 : ¬ 862583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862607 : Nat.Prime 862607 := by norm_num
theorem hc1862607 : (K28Cubic.c1 : ZMod 862607) ≠ 0 := by decide
theorem hpExp862607 : ¬ 862607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862627 : Nat.Prime 862627 := by norm_num
theorem hc1862627 : (K28Cubic.c1 : ZMod 862627) ≠ 0 := by decide
theorem hpExp862627 : ¬ 862627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862633 : Nat.Prime 862633 := by norm_num
theorem hc1862633 : (K28Cubic.c1 : ZMod 862633) ≠ 0 := by decide
theorem hpExp862633 : ¬ 862633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862649 : Nat.Prime 862649 := by norm_num
theorem hc1862649 : (K28Cubic.c1 : ZMod 862649) ≠ 0 := by decide
theorem hpExp862649 : ¬ 862649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862651 : Nat.Prime 862651 := by norm_num
theorem hc1862651 : (K28Cubic.c1 : ZMod 862651) ≠ 0 := by decide
theorem hpExp862651 : ¬ 862651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862669 : Nat.Prime 862669 := by norm_num
theorem hc1862669 : (K28Cubic.c1 : ZMod 862669) ≠ 0 := by decide
theorem hpExp862669 : ¬ 862669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862703 : Nat.Prime 862703 := by norm_num
theorem hc1862703 : (K28Cubic.c1 : ZMod 862703) ≠ 0 := by decide
theorem hpExp862703 : ¬ 862703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862727 : Nat.Prime 862727 := by norm_num
theorem hc1862727 : (K28Cubic.c1 : ZMod 862727) ≠ 0 := by decide
theorem hpExp862727 : ¬ 862727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862769 : Nat.Prime 862769 := by norm_num
theorem hc1862769 : (K28Cubic.c1 : ZMod 862769) ≠ 0 := by decide
theorem hpExp862769 : ¬ 862769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862783 : Nat.Prime 862783 := by norm_num
theorem hc1862783 : (K28Cubic.c1 : ZMod 862783) ≠ 0 := by decide
theorem hpExp862783 : ¬ 862783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862811 : Nat.Prime 862811 := by norm_num
theorem hc1862811 : (K28Cubic.c1 : ZMod 862811) ≠ 0 := by decide
theorem hpExp862811 : ¬ 862811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862819 : Nat.Prime 862819 := by norm_num
theorem hc1862819 : (K28Cubic.c1 : ZMod 862819) ≠ 0 := by decide
theorem hpExp862819 : ¬ 862819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862861 : Nat.Prime 862861 := by norm_num
theorem hc1862861 : (K28Cubic.c1 : ZMod 862861) ≠ 0 := by decide
theorem hpExp862861 : ¬ 862861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862879 : Nat.Prime 862879 := by norm_num
theorem hc1862879 : (K28Cubic.c1 : ZMod 862879) ≠ 0 := by decide
theorem hpExp862879 : ¬ 862879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862907 : Nat.Prime 862907 := by norm_num
theorem hc1862907 : (K28Cubic.c1 : ZMod 862907) ≠ 0 := by decide
theorem hpExp862907 : ¬ 862907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862913 : Nat.Prime 862913 := by norm_num
theorem hc1862913 : (K28Cubic.c1 : ZMod 862913) ≠ 0 := by decide
theorem hpExp862913 : ¬ 862913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862919 : Nat.Prime 862919 := by norm_num
theorem hc1862919 : (K28Cubic.c1 : ZMod 862919) ≠ 0 := by decide
theorem hpExp862919 : ¬ 862919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862921 : Nat.Prime 862921 := by norm_num
theorem hc1862921 : (K28Cubic.c1 : ZMod 862921) ≠ 0 := by decide
theorem hpExp862921 : ¬ 862921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862943 : Nat.Prime 862943 := by norm_num
theorem hc1862943 : (K28Cubic.c1 : ZMod 862943) ≠ 0 := by decide
theorem hpExp862943 : ¬ 862943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp862997 : Nat.Prime 862997 := by norm_num
theorem hc1862997 : (K28Cubic.c1 : ZMod 862997) ≠ 0 := by decide
theorem hpExp862997 : ¬ 862997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 862997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863003 : Nat.Prime 863003 := by norm_num
theorem hc1863003 : (K28Cubic.c1 : ZMod 863003) ≠ 0 := by decide
theorem hpExp863003 : ¬ 863003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863017 : Nat.Prime 863017 := by norm_num
theorem hc1863017 : (K28Cubic.c1 : ZMod 863017) ≠ 0 := by decide
theorem hpExp863017 : ¬ 863017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863047 : Nat.Prime 863047 := by norm_num
theorem hc1863047 : (K28Cubic.c1 : ZMod 863047) ≠ 0 := by decide
theorem hpExp863047 : ¬ 863047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863087 : Nat.Prime 863087 := by norm_num
theorem hc1863087 : (K28Cubic.c1 : ZMod 863087) ≠ 0 := by decide
theorem hpExp863087 : ¬ 863087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863119 : Nat.Prime 863119 := by norm_num
theorem hc1863119 : (K28Cubic.c1 : ZMod 863119) ≠ 0 := by decide
theorem hpExp863119 : ¬ 863119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863143 : Nat.Prime 863143 := by norm_num
theorem hc1863143 : (K28Cubic.c1 : ZMod 863143) ≠ 0 := by decide
theorem hpExp863143 : ¬ 863143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863153 : Nat.Prime 863153 := by norm_num
theorem hc1863153 : (K28Cubic.c1 : ZMod 863153) ≠ 0 := by decide
theorem hpExp863153 : ¬ 863153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863197 : Nat.Prime 863197 := by norm_num
theorem hc1863197 : (K28Cubic.c1 : ZMod 863197) ≠ 0 := by decide
theorem hpExp863197 : ¬ 863197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863231 : Nat.Prime 863231 := by norm_num
theorem hc1863231 : (K28Cubic.c1 : ZMod 863231) ≠ 0 := by decide
theorem hpExp863231 : ¬ 863231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863251 : Nat.Prime 863251 := by norm_num
theorem hc1863251 : (K28Cubic.c1 : ZMod 863251) ≠ 0 := by decide
theorem hpExp863251 : ¬ 863251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863299 : Nat.Prime 863299 := by norm_num
theorem hc1863299 : (K28Cubic.c1 : ZMod 863299) ≠ 0 := by decide
theorem hpExp863299 : ¬ 863299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863363 : Nat.Prime 863363 := by norm_num
theorem hc1863363 : (K28Cubic.c1 : ZMod 863363) ≠ 0 := by decide
theorem hpExp863363 : ¬ 863363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863393 : Nat.Prime 863393 := by norm_num
theorem hc1863393 : (K28Cubic.c1 : ZMod 863393) ≠ 0 := by decide
theorem hpExp863393 : ¬ 863393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863491 : Nat.Prime 863491 := by norm_num
theorem hc1863491 : (K28Cubic.c1 : ZMod 863491) ≠ 0 := by decide
theorem hpExp863491 : ¬ 863491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863509 : Nat.Prime 863509 := by norm_num
theorem hc1863509 : (K28Cubic.c1 : ZMod 863509) ≠ 0 := by decide
theorem hpExp863509 : ¬ 863509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863521 : Nat.Prime 863521 := by norm_num
theorem hc1863521 : (K28Cubic.c1 : ZMod 863521) ≠ 0 := by decide
theorem hpExp863521 : ¬ 863521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863537 : Nat.Prime 863537 := by norm_num
theorem hc1863537 : (K28Cubic.c1 : ZMod 863537) ≠ 0 := by decide
theorem hpExp863537 : ¬ 863537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863609 : Nat.Prime 863609 := by norm_num
theorem hc1863609 : (K28Cubic.c1 : ZMod 863609) ≠ 0 := by decide
theorem hpExp863609 : ¬ 863609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863671 : Nat.Prime 863671 := by norm_num
theorem hc1863671 : (K28Cubic.c1 : ZMod 863671) ≠ 0 := by decide
theorem hpExp863671 : ¬ 863671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863689 : Nat.Prime 863689 := by norm_num
theorem hc1863689 : (K28Cubic.c1 : ZMod 863689) ≠ 0 := by decide
theorem hpExp863689 : ¬ 863689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863711 : Nat.Prime 863711 := by norm_num
theorem hc1863711 : (K28Cubic.c1 : ZMod 863711) ≠ 0 := by decide
theorem hpExp863711 : ¬ 863711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863743 : Nat.Prime 863743 := by norm_num
theorem hc1863743 : (K28Cubic.c1 : ZMod 863743) ≠ 0 := by decide
theorem hpExp863743 : ¬ 863743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863771 : Nat.Prime 863771 := by norm_num
theorem hc1863771 : (K28Cubic.c1 : ZMod 863771) ≠ 0 := by decide
theorem hpExp863771 : ¬ 863771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863783 : Nat.Prime 863783 := by norm_num
theorem hc1863783 : (K28Cubic.c1 : ZMod 863783) ≠ 0 := by decide
theorem hpExp863783 : ¬ 863783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863801 : Nat.Prime 863801 := by norm_num
theorem hc1863801 : (K28Cubic.c1 : ZMod 863801) ≠ 0 := by decide
theorem hpExp863801 : ¬ 863801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863803 : Nat.Prime 863803 := by norm_num
theorem hc1863803 : (K28Cubic.c1 : ZMod 863803) ≠ 0 := by decide
theorem hpExp863803 : ¬ 863803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863833 : Nat.Prime 863833 := by norm_num
theorem hc1863833 : (K28Cubic.c1 : ZMod 863833) ≠ 0 := by decide
theorem hpExp863833 : ¬ 863833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863843 : Nat.Prime 863843 := by norm_num
theorem hc1863843 : (K28Cubic.c1 : ZMod 863843) ≠ 0 := by decide
theorem hpExp863843 : ¬ 863843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863879 : Nat.Prime 863879 := by norm_num
theorem hc1863879 : (K28Cubic.c1 : ZMod 863879) ≠ 0 := by decide
theorem hpExp863879 : ¬ 863879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863887 : Nat.Prime 863887 := by norm_num
theorem hc1863887 : (K28Cubic.c1 : ZMod 863887) ≠ 0 := by decide
theorem hpExp863887 : ¬ 863887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863897 : Nat.Prime 863897 := by norm_num
theorem hc1863897 : (K28Cubic.c1 : ZMod 863897) ≠ 0 := by decide
theorem hpExp863897 : ¬ 863897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863899 : Nat.Prime 863899 := by norm_num
theorem hc1863899 : (K28Cubic.c1 : ZMod 863899) ≠ 0 := by decide
theorem hpExp863899 : ¬ 863899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863909 : Nat.Prime 863909 := by norm_num
theorem hc1863909 : (K28Cubic.c1 : ZMod 863909) ≠ 0 := by decide
theorem hpExp863909 : ¬ 863909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863917 : Nat.Prime 863917 := by norm_num
theorem hc1863917 : (K28Cubic.c1 : ZMod 863917) ≠ 0 := by decide
theorem hpExp863917 : ¬ 863917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863921 : Nat.Prime 863921 := by norm_num
theorem hc1863921 : (K28Cubic.c1 : ZMod 863921) ≠ 0 := by decide
theorem hpExp863921 : ¬ 863921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863959 : Nat.Prime 863959 := by norm_num
theorem hc1863959 : (K28Cubic.c1 : ZMod 863959) ≠ 0 := by decide
theorem hpExp863959 : ¬ 863959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp863983 : Nat.Prime 863983 := by norm_num
theorem hc1863983 : (K28Cubic.c1 : ZMod 863983) ≠ 0 := by decide
theorem hpExp863983 : ¬ 863983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864007 : Nat.Prime 864007 := by norm_num
theorem hc1864007 : (K28Cubic.c1 : ZMod 864007) ≠ 0 := by decide
theorem hpExp864007 : ¬ 864007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864013 : Nat.Prime 864013 := by norm_num
theorem hc1864013 : (K28Cubic.c1 : ZMod 864013) ≠ 0 := by decide
theorem hpExp864013 : ¬ 864013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864029 : Nat.Prime 864029 := by norm_num
theorem hc1864029 : (K28Cubic.c1 : ZMod 864029) ≠ 0 := by decide
theorem hpExp864029 : ¬ 864029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864047 : Nat.Prime 864047 := by norm_num
theorem hc1864047 : (K28Cubic.c1 : ZMod 864047) ≠ 0 := by decide
theorem hpExp864047 : ¬ 864047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864049 : Nat.Prime 864049 := by norm_num
theorem hc1864049 : (K28Cubic.c1 : ZMod 864049) ≠ 0 := by decide
theorem hpExp864049 : ¬ 864049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864053 : Nat.Prime 864053 := by norm_num
theorem hc1864053 : (K28Cubic.c1 : ZMod 864053) ≠ 0 := by decide
theorem hpExp864053 : ¬ 864053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864079 : Nat.Prime 864079 := by norm_num
theorem hc1864079 : (K28Cubic.c1 : ZMod 864079) ≠ 0 := by decide
theorem hpExp864079 : ¬ 864079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864091 : Nat.Prime 864091 := by norm_num
theorem hc1864091 : (K28Cubic.c1 : ZMod 864091) ≠ 0 := by decide
theorem hpExp864091 : ¬ 864091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864103 : Nat.Prime 864103 := by norm_num
theorem hc1864103 : (K28Cubic.c1 : ZMod 864103) ≠ 0 := by decide
theorem hpExp864103 : ¬ 864103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864107 : Nat.Prime 864107 := by norm_num
theorem hc1864107 : (K28Cubic.c1 : ZMod 864107) ≠ 0 := by decide
theorem hpExp864107 : ¬ 864107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864119 : Nat.Prime 864119 := by norm_num
theorem hc1864119 : (K28Cubic.c1 : ZMod 864119) ≠ 0 := by decide
theorem hpExp864119 : ¬ 864119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864121 : Nat.Prime 864121 := by norm_num
theorem hc1864121 : (K28Cubic.c1 : ZMod 864121) ≠ 0 := by decide
theorem hpExp864121 : ¬ 864121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864131 : Nat.Prime 864131 := by norm_num
theorem hc1864131 : (K28Cubic.c1 : ZMod 864131) ≠ 0 := by decide
theorem hpExp864131 : ¬ 864131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864137 : Nat.Prime 864137 := by norm_num
theorem hc1864137 : (K28Cubic.c1 : ZMod 864137) ≠ 0 := by decide
theorem hpExp864137 : ¬ 864137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864191 : Nat.Prime 864191 := by norm_num
theorem hc1864191 : (K28Cubic.c1 : ZMod 864191) ≠ 0 := by decide
theorem hpExp864191 : ¬ 864191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864203 : Nat.Prime 864203 := by norm_num
theorem hc1864203 : (K28Cubic.c1 : ZMod 864203) ≠ 0 := by decide
theorem hpExp864203 : ¬ 864203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864211 : Nat.Prime 864211 := by norm_num
theorem hc1864211 : (K28Cubic.c1 : ZMod 864211) ≠ 0 := by decide
theorem hpExp864211 : ¬ 864211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864221 : Nat.Prime 864221 := by norm_num
theorem hc1864221 : (K28Cubic.c1 : ZMod 864221) ≠ 0 := by decide
theorem hpExp864221 : ¬ 864221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864223 : Nat.Prime 864223 := by norm_num
theorem hc1864223 : (K28Cubic.c1 : ZMod 864223) ≠ 0 := by decide
theorem hpExp864223 : ¬ 864223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864251 : Nat.Prime 864251 := by norm_num
theorem hc1864251 : (K28Cubic.c1 : ZMod 864251) ≠ 0 := by decide
theorem hpExp864251 : ¬ 864251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864289 : Nat.Prime 864289 := by norm_num
theorem hc1864289 : (K28Cubic.c1 : ZMod 864289) ≠ 0 := by decide
theorem hpExp864289 : ¬ 864289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864299 : Nat.Prime 864299 := by norm_num
theorem hc1864299 : (K28Cubic.c1 : ZMod 864299) ≠ 0 := by decide
theorem hpExp864299 : ¬ 864299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864301 : Nat.Prime 864301 := by norm_num
theorem hc1864301 : (K28Cubic.c1 : ZMod 864301) ≠ 0 := by decide
theorem hpExp864301 : ¬ 864301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864307 : Nat.Prime 864307 := by norm_num
theorem hc1864307 : (K28Cubic.c1 : ZMod 864307) ≠ 0 := by decide
theorem hpExp864307 : ¬ 864307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864319 : Nat.Prime 864319 := by norm_num
theorem hc1864319 : (K28Cubic.c1 : ZMod 864319) ≠ 0 := by decide
theorem hpExp864319 : ¬ 864319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864323 : Nat.Prime 864323 := by norm_num
theorem hc1864323 : (K28Cubic.c1 : ZMod 864323) ≠ 0 := by decide
theorem hpExp864323 : ¬ 864323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864341 : Nat.Prime 864341 := by norm_num
theorem hc1864341 : (K28Cubic.c1 : ZMod 864341) ≠ 0 := by decide
theorem hpExp864341 : ¬ 864341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864359 : Nat.Prime 864359 := by norm_num
theorem hc1864359 : (K28Cubic.c1 : ZMod 864359) ≠ 0 := by decide
theorem hpExp864359 : ¬ 864359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864361 : Nat.Prime 864361 := by norm_num
theorem hc1864361 : (K28Cubic.c1 : ZMod 864361) ≠ 0 := by decide
theorem hpExp864361 : ¬ 864361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864379 : Nat.Prime 864379 := by norm_num
theorem hc1864379 : (K28Cubic.c1 : ZMod 864379) ≠ 0 := by decide
theorem hpExp864379 : ¬ 864379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864419 : Nat.Prime 864419 := by norm_num
theorem hc1864419 : (K28Cubic.c1 : ZMod 864419) ≠ 0 := by decide
theorem hpExp864419 : ¬ 864419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864427 : Nat.Prime 864427 := by norm_num
theorem hc1864427 : (K28Cubic.c1 : ZMod 864427) ≠ 0 := by decide
theorem hpExp864427 : ¬ 864427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864533 : Nat.Prime 864533 := by norm_num
theorem hc1864533 : (K28Cubic.c1 : ZMod 864533) ≠ 0 := by decide
theorem hpExp864533 : ¬ 864533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864541 : Nat.Prime 864541 := by norm_num
theorem hc1864541 : (K28Cubic.c1 : ZMod 864541) ≠ 0 := by decide
theorem hpExp864541 : ¬ 864541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864551 : Nat.Prime 864551 := by norm_num
theorem hc1864551 : (K28Cubic.c1 : ZMod 864551) ≠ 0 := by decide
theorem hpExp864551 : ¬ 864551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864583 : Nat.Prime 864583 := by norm_num
theorem hc1864583 : (K28Cubic.c1 : ZMod 864583) ≠ 0 := by decide
theorem hpExp864583 : ¬ 864583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864587 : Nat.Prime 864587 := by norm_num
theorem hc1864587 : (K28Cubic.c1 : ZMod 864587) ≠ 0 := by decide
theorem hpExp864587 : ¬ 864587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864613 : Nat.Prime 864613 := by norm_num
theorem hc1864613 : (K28Cubic.c1 : ZMod 864613) ≠ 0 := by decide
theorem hpExp864613 : ¬ 864613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864623 : Nat.Prime 864623 := by norm_num
theorem hc1864623 : (K28Cubic.c1 : ZMod 864623) ≠ 0 := by decide
theorem hpExp864623 : ¬ 864623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864641 : Nat.Prime 864641 := by norm_num
theorem hc1864641 : (K28Cubic.c1 : ZMod 864641) ≠ 0 := by decide
theorem hpExp864641 : ¬ 864641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864673 : Nat.Prime 864673 := by norm_num
theorem hc1864673 : (K28Cubic.c1 : ZMod 864673) ≠ 0 := by decide
theorem hpExp864673 : ¬ 864673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864679 : Nat.Prime 864679 := by norm_num
theorem hc1864679 : (K28Cubic.c1 : ZMod 864679) ≠ 0 := by decide
theorem hpExp864679 : ¬ 864679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864691 : Nat.Prime 864691 := by norm_num
theorem hc1864691 : (K28Cubic.c1 : ZMod 864691) ≠ 0 := by decide
theorem hpExp864691 : ¬ 864691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864707 : Nat.Prime 864707 := by norm_num
theorem hc1864707 : (K28Cubic.c1 : ZMod 864707) ≠ 0 := by decide
theorem hpExp864707 : ¬ 864707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864733 : Nat.Prime 864733 := by norm_num
theorem hc1864733 : (K28Cubic.c1 : ZMod 864733) ≠ 0 := by decide
theorem hpExp864733 : ¬ 864733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864757 : Nat.Prime 864757 := by norm_num
theorem hc1864757 : (K28Cubic.c1 : ZMod 864757) ≠ 0 := by decide
theorem hpExp864757 : ¬ 864757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864781 : Nat.Prime 864781 := by norm_num
theorem hc1864781 : (K28Cubic.c1 : ZMod 864781) ≠ 0 := by decide
theorem hpExp864781 : ¬ 864781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864793 : Nat.Prime 864793 := by norm_num
theorem hc1864793 : (K28Cubic.c1 : ZMod 864793) ≠ 0 := by decide
theorem hpExp864793 : ¬ 864793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864803 : Nat.Prime 864803 := by norm_num
theorem hc1864803 : (K28Cubic.c1 : ZMod 864803) ≠ 0 := by decide
theorem hpExp864803 : ¬ 864803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864811 : Nat.Prime 864811 := by norm_num
theorem hc1864811 : (K28Cubic.c1 : ZMod 864811) ≠ 0 := by decide
theorem hpExp864811 : ¬ 864811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864911 : Nat.Prime 864911 := by norm_num
theorem hc1864911 : (K28Cubic.c1 : ZMod 864911) ≠ 0 := by decide
theorem hpExp864911 : ¬ 864911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864947 : Nat.Prime 864947 := by norm_num
theorem hc1864947 : (K28Cubic.c1 : ZMod 864947) ≠ 0 := by decide
theorem hpExp864947 : ¬ 864947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864979 : Nat.Prime 864979 := by norm_num
theorem hc1864979 : (K28Cubic.c1 : ZMod 864979) ≠ 0 := by decide
theorem hpExp864979 : ¬ 864979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp864989 : Nat.Prime 864989 := by norm_num
theorem hc1864989 : (K28Cubic.c1 : ZMod 864989) ≠ 0 := by decide
theorem hpExp864989 : ¬ 864989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 864989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865001 : Nat.Prime 865001 := by norm_num
theorem hc1865001 : (K28Cubic.c1 : ZMod 865001) ≠ 0 := by decide
theorem hpExp865001 : ¬ 865001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865003 : Nat.Prime 865003 := by norm_num
theorem hc1865003 : (K28Cubic.c1 : ZMod 865003) ≠ 0 := by decide
theorem hpExp865003 : ¬ 865003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865043 : Nat.Prime 865043 := by norm_num
theorem hc1865043 : (K28Cubic.c1 : ZMod 865043) ≠ 0 := by decide
theorem hpExp865043 : ¬ 865043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865049 : Nat.Prime 865049 := by norm_num
theorem hc1865049 : (K28Cubic.c1 : ZMod 865049) ≠ 0 := by decide
theorem hpExp865049 : ¬ 865049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865057 : Nat.Prime 865057 := by norm_num
theorem hc1865057 : (K28Cubic.c1 : ZMod 865057) ≠ 0 := by decide
theorem hpExp865057 : ¬ 865057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865069 : Nat.Prime 865069 := by norm_num
theorem hc1865069 : (K28Cubic.c1 : ZMod 865069) ≠ 0 := by decide
theorem hpExp865069 : ¬ 865069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865087 : Nat.Prime 865087 := by norm_num
theorem hc1865087 : (K28Cubic.c1 : ZMod 865087) ≠ 0 := by decide
theorem hpExp865087 : ¬ 865087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865103 : Nat.Prime 865103 := by norm_num
theorem hc1865103 : (K28Cubic.c1 : ZMod 865103) ≠ 0 := by decide
theorem hpExp865103 : ¬ 865103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865121 : Nat.Prime 865121 := by norm_num
theorem hc1865121 : (K28Cubic.c1 : ZMod 865121) ≠ 0 := by decide
theorem hpExp865121 : ¬ 865121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865159 : Nat.Prime 865159 := by norm_num
theorem hc1865159 : (K28Cubic.c1 : ZMod 865159) ≠ 0 := by decide
theorem hpExp865159 : ¬ 865159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865177 : Nat.Prime 865177 := by norm_num
theorem hc1865177 : (K28Cubic.c1 : ZMod 865177) ≠ 0 := by decide
theorem hpExp865177 : ¬ 865177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865201 : Nat.Prime 865201 := by norm_num
theorem hc1865201 : (K28Cubic.c1 : ZMod 865201) ≠ 0 := by decide
theorem hpExp865201 : ¬ 865201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865213 : Nat.Prime 865213 := by norm_num
theorem hc1865213 : (K28Cubic.c1 : ZMod 865213) ≠ 0 := by decide
theorem hpExp865213 : ¬ 865213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865217 : Nat.Prime 865217 := by norm_num
theorem hc1865217 : (K28Cubic.c1 : ZMod 865217) ≠ 0 := by decide
theorem hpExp865217 : ¬ 865217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865231 : Nat.Prime 865231 := by norm_num
theorem hc1865231 : (K28Cubic.c1 : ZMod 865231) ≠ 0 := by decide
theorem hpExp865231 : ¬ 865231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865253 : Nat.Prime 865253 := by norm_num
theorem hc1865253 : (K28Cubic.c1 : ZMod 865253) ≠ 0 := by decide
theorem hpExp865253 : ¬ 865253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865259 : Nat.Prime 865259 := by norm_num
theorem hc1865259 : (K28Cubic.c1 : ZMod 865259) ≠ 0 := by decide
theorem hpExp865259 : ¬ 865259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865261 : Nat.Prime 865261 := by norm_num
theorem hc1865261 : (K28Cubic.c1 : ZMod 865261) ≠ 0 := by decide
theorem hpExp865261 : ¬ 865261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865301 : Nat.Prime 865301 := by norm_num
theorem hc1865301 : (K28Cubic.c1 : ZMod 865301) ≠ 0 := by decide
theorem hpExp865301 : ¬ 865301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865307 : Nat.Prime 865307 := by norm_num
theorem hc1865307 : (K28Cubic.c1 : ZMod 865307) ≠ 0 := by decide
theorem hpExp865307 : ¬ 865307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865327 : Nat.Prime 865327 := by norm_num
theorem hc1865327 : (K28Cubic.c1 : ZMod 865327) ≠ 0 := by decide
theorem hpExp865327 : ¬ 865327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865339 : Nat.Prime 865339 := by norm_num
theorem hc1865339 : (K28Cubic.c1 : ZMod 865339) ≠ 0 := by decide
theorem hpExp865339 : ¬ 865339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865343 : Nat.Prime 865343 := by norm_num
theorem hc1865343 : (K28Cubic.c1 : ZMod 865343) ≠ 0 := by decide
theorem hpExp865343 : ¬ 865343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865349 : Nat.Prime 865349 := by norm_num
theorem hc1865349 : (K28Cubic.c1 : ZMod 865349) ≠ 0 := by decide
theorem hpExp865349 : ¬ 865349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865363 : Nat.Prime 865363 := by norm_num
theorem hc1865363 : (K28Cubic.c1 : ZMod 865363) ≠ 0 := by decide
theorem hpExp865363 : ¬ 865363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865379 : Nat.Prime 865379 := by norm_num
theorem hc1865379 : (K28Cubic.c1 : ZMod 865379) ≠ 0 := by decide
theorem hpExp865379 : ¬ 865379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865409 : Nat.Prime 865409 := by norm_num
theorem hc1865409 : (K28Cubic.c1 : ZMod 865409) ≠ 0 := by decide
theorem hpExp865409 : ¬ 865409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865481 : Nat.Prime 865481 := by norm_num
theorem hc1865481 : (K28Cubic.c1 : ZMod 865481) ≠ 0 := by decide
theorem hpExp865481 : ¬ 865481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865511 : Nat.Prime 865511 := by norm_num
theorem hc1865511 : (K28Cubic.c1 : ZMod 865511) ≠ 0 := by decide
theorem hpExp865511 : ¬ 865511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865577 : Nat.Prime 865577 := by norm_num
theorem hc1865577 : (K28Cubic.c1 : ZMod 865577) ≠ 0 := by decide
theorem hpExp865577 : ¬ 865577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865591 : Nat.Prime 865591 := by norm_num
theorem hc1865591 : (K28Cubic.c1 : ZMod 865591) ≠ 0 := by decide
theorem hpExp865591 : ¬ 865591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865597 : Nat.Prime 865597 := by norm_num
theorem hc1865597 : (K28Cubic.c1 : ZMod 865597) ≠ 0 := by decide
theorem hpExp865597 : ¬ 865597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865609 : Nat.Prime 865609 := by norm_num
theorem hc1865609 : (K28Cubic.c1 : ZMod 865609) ≠ 0 := by decide
theorem hpExp865609 : ¬ 865609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865637 : Nat.Prime 865637 := by norm_num
theorem hc1865637 : (K28Cubic.c1 : ZMod 865637) ≠ 0 := by decide
theorem hpExp865637 : ¬ 865637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865643 : Nat.Prime 865643 := by norm_num
theorem hc1865643 : (K28Cubic.c1 : ZMod 865643) ≠ 0 := by decide
theorem hpExp865643 : ¬ 865643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865661 : Nat.Prime 865661 := by norm_num
theorem hc1865661 : (K28Cubic.c1 : ZMod 865661) ≠ 0 := by decide
theorem hpExp865661 : ¬ 865661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865687 : Nat.Prime 865687 := by norm_num
theorem hc1865687 : (K28Cubic.c1 : ZMod 865687) ≠ 0 := by decide
theorem hpExp865687 : ¬ 865687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865721 : Nat.Prime 865721 := by norm_num
theorem hc1865721 : (K28Cubic.c1 : ZMod 865721) ≠ 0 := by decide
theorem hpExp865721 : ¬ 865721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865741 : Nat.Prime 865741 := by norm_num
theorem hc1865741 : (K28Cubic.c1 : ZMod 865741) ≠ 0 := by decide
theorem hpExp865741 : ¬ 865741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865769 : Nat.Prime 865769 := by norm_num
theorem hc1865769 : (K28Cubic.c1 : ZMod 865769) ≠ 0 := by decide
theorem hpExp865769 : ¬ 865769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865771 : Nat.Prime 865771 := by norm_num
theorem hc1865771 : (K28Cubic.c1 : ZMod 865771) ≠ 0 := by decide
theorem hpExp865771 : ¬ 865771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865783 : Nat.Prime 865783 := by norm_num
theorem hc1865783 : (K28Cubic.c1 : ZMod 865783) ≠ 0 := by decide
theorem hpExp865783 : ¬ 865783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865801 : Nat.Prime 865801 := by norm_num
theorem hc1865801 : (K28Cubic.c1 : ZMod 865801) ≠ 0 := by decide
theorem hpExp865801 : ¬ 865801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865817 : Nat.Prime 865817 := by norm_num
theorem hc1865817 : (K28Cubic.c1 : ZMod 865817) ≠ 0 := by decide
theorem hpExp865817 : ¬ 865817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865859 : Nat.Prime 865859 := by norm_num
theorem hc1865859 : (K28Cubic.c1 : ZMod 865859) ≠ 0 := by decide
theorem hpExp865859 : ¬ 865859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865867 : Nat.Prime 865867 := by norm_num
theorem hc1865867 : (K28Cubic.c1 : ZMod 865867) ≠ 0 := by decide
theorem hpExp865867 : ¬ 865867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865937 : Nat.Prime 865937 := by norm_num
theorem hc1865937 : (K28Cubic.c1 : ZMod 865937) ≠ 0 := by decide
theorem hpExp865937 : ¬ 865937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865957 : Nat.Prime 865957 := by norm_num
theorem hc1865957 : (K28Cubic.c1 : ZMod 865957) ≠ 0 := by decide
theorem hpExp865957 : ¬ 865957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865979 : Nat.Prime 865979 := by norm_num
theorem hc1865979 : (K28Cubic.c1 : ZMod 865979) ≠ 0 := by decide
theorem hpExp865979 : ¬ 865979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp865993 : Nat.Prime 865993 := by norm_num
theorem hc1865993 : (K28Cubic.c1 : ZMod 865993) ≠ 0 := by decide
theorem hpExp865993 : ¬ 865993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 865993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866003 : Nat.Prime 866003 := by norm_num
theorem hc1866003 : (K28Cubic.c1 : ZMod 866003) ≠ 0 := by decide
theorem hpExp866003 : ¬ 866003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866011 : Nat.Prime 866011 := by norm_num
theorem hc1866011 : (K28Cubic.c1 : ZMod 866011) ≠ 0 := by decide
theorem hpExp866011 : ¬ 866011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866053 : Nat.Prime 866053 := by norm_num
theorem hc1866053 : (K28Cubic.c1 : ZMod 866053) ≠ 0 := by decide
theorem hpExp866053 : ¬ 866053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866083 : Nat.Prime 866083 := by norm_num
theorem hc1866083 : (K28Cubic.c1 : ZMod 866083) ≠ 0 := by decide
theorem hpExp866083 : ¬ 866083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866087 : Nat.Prime 866087 := by norm_num
theorem hc1866087 : (K28Cubic.c1 : ZMod 866087) ≠ 0 := by decide
theorem hpExp866087 : ¬ 866087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866093 : Nat.Prime 866093 := by norm_num
theorem hc1866093 : (K28Cubic.c1 : ZMod 866093) ≠ 0 := by decide
theorem hpExp866093 : ¬ 866093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866101 : Nat.Prime 866101 := by norm_num
theorem hc1866101 : (K28Cubic.c1 : ZMod 866101) ≠ 0 := by decide
theorem hpExp866101 : ¬ 866101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp866123 : Nat.Prime 866123 := by norm_num
theorem hc1866123 : (K28Cubic.c1 : ZMod 866123) ≠ 0 := by decide
theorem hpExp866123 : ¬ 866123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 866123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block68352

/-- Raw-root certificates 68352 through 68607; original columns are stored explicitly. -/
def cert68352 : Fin 256 → RootCert := ![
  { original := ⟨68369, by norm_num⟩, p := 862571, hp := Block68352.hp862571, r := 95186, t := 855656, hrt := by decide, hc1 := Block68352.hc1862571, hpExp := Block68352.hpExp862571, ht := by decide },
  { original := ⟨68370, by norm_num⟩, p := 862573, hp := Block68352.hp862573, r := 421856, t := 326355, hrt := by decide, hc1 := Block68352.hc1862573, hpExp := Block68352.hpExp862573, ht := by decide },
  { original := ⟨68371, by norm_num⟩, p := 862583, hp := Block68352.hp862583, r := 595802, t := 692131, hrt := by decide, hc1 := Block68352.hc1862583, hpExp := Block68352.hpExp862583, ht := by decide },
  { original := ⟨68372, by norm_num⟩, p := 862607, hp := Block68352.hp862607, r := 202123, t := 658340, hrt := by decide, hc1 := Block68352.hc1862607, hpExp := Block68352.hpExp862607, ht := by decide },
  { original := ⟨68373, by norm_num⟩, p := 862627, hp := Block68352.hp862627, r := 183858, t := 783974, hrt := by decide, hc1 := Block68352.hc1862627, hpExp := Block68352.hpExp862627, ht := by decide },
  { original := ⟨68374, by norm_num⟩, p := 862633, hp := Block68352.hp862633, r := 287879, t := 374400, hrt := by decide, hc1 := Block68352.hc1862633, hpExp := Block68352.hpExp862633, ht := by decide },
  { original := ⟨68375, by norm_num⟩, p := 862633, hp := Block68352.hp862633, r := 438998, t := 232716, hrt := by decide, hc1 := Block68352.hc1862633, hpExp := Block68352.hpExp862633, ht := by decide },
  { original := ⟨68376, by norm_num⟩, p := 862633, hp := Block68352.hp862633, r := 541458, t := 255517, hrt := by decide, hc1 := Block68352.hc1862633, hpExp := Block68352.hpExp862633, ht := by decide },
  { original := ⟨68377, by norm_num⟩, p := 862649, hp := Block68352.hp862649, r := 344315, t := 525578, hrt := by decide, hc1 := Block68352.hc1862649, hpExp := Block68352.hpExp862649, ht := by decide },
  { original := ⟨68378, by norm_num⟩, p := 862651, hp := Block68352.hp862651, r := 816642, t := 291579, hrt := by decide, hc1 := Block68352.hc1862651, hpExp := Block68352.hpExp862651, ht := by decide },
  { original := ⟨68379, by norm_num⟩, p := 862669, hp := Block68352.hp862669, r := 460720, t := 790673, hrt := by decide, hc1 := Block68352.hc1862669, hpExp := Block68352.hpExp862669, ht := by decide },
  { original := ⟨68380, by norm_num⟩, p := 862703, hp := Block68352.hp862703, r := 784287, t := 810692, hrt := by decide, hc1 := Block68352.hc1862703, hpExp := Block68352.hpExp862703, ht := by decide },
  { original := ⟨68381, by norm_num⟩, p := 862727, hp := Block68352.hp862727, r := 91035, t := 292005, hrt := by decide, hc1 := Block68352.hc1862727, hpExp := Block68352.hpExp862727, ht := by decide },
  { original := ⟨68382, by norm_num⟩, p := 862727, hp := Block68352.hp862727, r := 685431, t := 797741, hrt := by decide, hc1 := Block68352.hc1862727, hpExp := Block68352.hpExp862727, ht := by decide },
  { original := ⟨68383, by norm_num⟩, p := 862727, hp := Block68352.hp862727, r := 721595, t := 635708, hrt := by decide, hc1 := Block68352.hc1862727, hpExp := Block68352.hpExp862727, ht := by decide },
  { original := ⟨68384, by norm_num⟩, p := 862769, hp := Block68352.hp862769, r := 671068, t := 723429, hrt := by decide, hc1 := Block68352.hc1862769, hpExp := Block68352.hpExp862769, ht := by decide },
  { original := ⟨68385, by norm_num⟩, p := 862783, hp := Block68352.hp862783, r := 790420, t := 110007, hrt := by decide, hc1 := Block68352.hc1862783, hpExp := Block68352.hpExp862783, ht := by decide },
  { original := ⟨68386, by norm_num⟩, p := 862811, hp := Block68352.hp862811, r := 420462, t := 410530, hrt := by decide, hc1 := Block68352.hc1862811, hpExp := Block68352.hpExp862811, ht := by decide },
  { original := ⟨68387, by norm_num⟩, p := 862819, hp := Block68352.hp862819, r := 354032, t := 423925, hrt := by decide, hc1 := Block68352.hc1862819, hpExp := Block68352.hpExp862819, ht := by decide },
  { original := ⟨68388, by norm_num⟩, p := 862861, hp := Block68352.hp862861, r := 741170, t := 785788, hrt := by decide, hc1 := Block68352.hc1862861, hpExp := Block68352.hpExp862861, ht := by decide },
  { original := ⟨68389, by norm_num⟩, p := 862879, hp := Block68352.hp862879, r := 202621, t := 98497, hrt := by decide, hc1 := Block68352.hc1862879, hpExp := Block68352.hpExp862879, ht := by decide },
  { original := ⟨68390, by norm_num⟩, p := 862879, hp := Block68352.hp862879, r := 400589, t := 595503, hrt := by decide, hc1 := Block68352.hc1862879, hpExp := Block68352.hpExp862879, ht := by decide },
  { original := ⟨68391, by norm_num⟩, p := 862879, hp := Block68352.hp862879, r := 423650, t := 168879, hrt := by decide, hc1 := Block68352.hc1862879, hpExp := Block68352.hpExp862879, ht := by decide },
  { original := ⟨68392, by norm_num⟩, p := 862907, hp := Block68352.hp862907, r := 300435, t := 180566, hrt := by decide, hc1 := Block68352.hc1862907, hpExp := Block68352.hpExp862907, ht := by decide },
  { original := ⟨68393, by norm_num⟩, p := 862913, hp := Block68352.hp862913, r := 500567, t := 553129, hrt := by decide, hc1 := Block68352.hc1862913, hpExp := Block68352.hpExp862913, ht := by decide },
  { original := ⟨68394, by norm_num⟩, p := 862919, hp := Block68352.hp862919, r := 345800, t := 776736, hrt := by decide, hc1 := Block68352.hc1862919, hpExp := Block68352.hpExp862919, ht := by decide },
  { original := ⟨68395, by norm_num⟩, p := 862921, hp := Block68352.hp862921, r := 723431, t := 763582, hrt := by decide, hc1 := Block68352.hc1862921, hpExp := Block68352.hpExp862921, ht := by decide },
  { original := ⟨68396, by norm_num⟩, p := 862943, hp := Block68352.hp862943, r := 751255, t := 218389, hrt := by decide, hc1 := Block68352.hc1862943, hpExp := Block68352.hpExp862943, ht := by decide },
  { original := ⟨68397, by norm_num⟩, p := 862997, hp := Block68352.hp862997, r := 630561, t := 409396, hrt := by decide, hc1 := Block68352.hc1862997, hpExp := Block68352.hpExp862997, ht := by decide },
  { original := ⟨68398, by norm_num⟩, p := 863003, hp := Block68352.hp863003, r := 357072, t := 731509, hrt := by decide, hc1 := Block68352.hc1863003, hpExp := Block68352.hpExp863003, ht := by decide },
  { original := ⟨68399, by norm_num⟩, p := 863003, hp := Block68352.hp863003, r := 399608, t := 110622, hrt := by decide, hc1 := Block68352.hc1863003, hpExp := Block68352.hpExp863003, ht := by decide },
  { original := ⟨68400, by norm_num⟩, p := 863003, hp := Block68352.hp863003, r := 743476, t := 20872, hrt := by decide, hc1 := Block68352.hc1863003, hpExp := Block68352.hpExp863003, ht := by decide },
  { original := ⟨68401, by norm_num⟩, p := 863017, hp := Block68352.hp863017, r := 122303, t := 662388, hrt := by decide, hc1 := Block68352.hc1863017, hpExp := Block68352.hpExp863017, ht := by decide },
  { original := ⟨68402, by norm_num⟩, p := 863017, hp := Block68352.hp863017, r := 463444, t := 132051, hrt := by decide, hc1 := Block68352.hc1863017, hpExp := Block68352.hpExp863017, ht := by decide },
  { original := ⟨68403, by norm_num⟩, p := 863017, hp := Block68352.hp863017, r := 656289, t := 68578, hrt := by decide, hc1 := Block68352.hc1863017, hpExp := Block68352.hpExp863017, ht := by decide },
  { original := ⟨68404, by norm_num⟩, p := 863047, hp := Block68352.hp863047, r := 818400, t := 83887, hrt := by decide, hc1 := Block68352.hc1863047, hpExp := Block68352.hpExp863047, ht := by decide },
  { original := ⟨68405, by norm_num⟩, p := 863087, hp := Block68352.hp863087, r := 30102, t := 685251, hrt := by decide, hc1 := Block68352.hc1863087, hpExp := Block68352.hpExp863087, ht := by decide },
  { original := ⟨68406, by norm_num⟩, p := 863119, hp := Block68352.hp863119, r := 552624, t := 769644, hrt := by decide, hc1 := Block68352.hc1863119, hpExp := Block68352.hpExp863119, ht := by decide },
  { original := ⟨68407, by norm_num⟩, p := 863143, hp := Block68352.hp863143, r := 195995, t := 397794, hrt := by decide, hc1 := Block68352.hc1863143, hpExp := Block68352.hpExp863143, ht := by decide },
  { original := ⟨68408, by norm_num⟩, p := 863153, hp := Block68352.hp863153, r := 455382, t := 556023, hrt := by decide, hc1 := Block68352.hc1863153, hpExp := Block68352.hpExp863153, ht := by decide },
  { original := ⟨68409, by norm_num⟩, p := 863197, hp := Block68352.hp863197, r := 2101, t := 210547, hrt := by decide, hc1 := Block68352.hc1863197, hpExp := Block68352.hpExp863197, ht := by decide },
  { original := ⟨68410, by norm_num⟩, p := 863197, hp := Block68352.hp863197, r := 76766, t := 386865, hrt := by decide, hc1 := Block68352.hc1863197, hpExp := Block68352.hpExp863197, ht := by decide },
  { original := ⟨68411, by norm_num⟩, p := 863197, hp := Block68352.hp863197, r := 332256, t := 265785, hrt := by decide, hc1 := Block68352.hc1863197, hpExp := Block68352.hpExp863197, ht := by decide },
  { original := ⟨68412, by norm_num⟩, p := 863231, hp := Block68352.hp863231, r := 775146, t := 167643, hrt := by decide, hc1 := Block68352.hc1863231, hpExp := Block68352.hpExp863231, ht := by decide },
  { original := ⟨68413, by norm_num⟩, p := 863251, hp := Block68352.hp863251, r := 449928, t := 261912, hrt := by decide, hc1 := Block68352.hc1863251, hpExp := Block68352.hpExp863251, ht := by decide },
  { original := ⟨68414, by norm_num⟩, p := 863299, hp := Block68352.hp863299, r := 307153, t := 27688, hrt := by decide, hc1 := Block68352.hc1863299, hpExp := Block68352.hpExp863299, ht := by decide },
  { original := ⟨68415, by norm_num⟩, p := 863299, hp := Block68352.hp863299, r := 421440, t := 521008, hrt := by decide, hc1 := Block68352.hc1863299, hpExp := Block68352.hpExp863299, ht := by decide },
  { original := ⟨68416, by norm_num⟩, p := 863299, hp := Block68352.hp863299, r := 459135, t := 314603, hrt := by decide, hc1 := Block68352.hc1863299, hpExp := Block68352.hpExp863299, ht := by decide },
  { original := ⟨68417, by norm_num⟩, p := 863363, hp := Block68352.hp863363, r := 29260, t := 232306, hrt := by decide, hc1 := Block68352.hc1863363, hpExp := Block68352.hpExp863363, ht := by decide },
  { original := ⟨68418, by norm_num⟩, p := 863363, hp := Block68352.hp863363, r := 405661, t := 824577, hrt := by decide, hc1 := Block68352.hc1863363, hpExp := Block68352.hpExp863363, ht := by decide },
  { original := ⟨68419, by norm_num⟩, p := 863363, hp := Block68352.hp863363, r := 649491, t := 669843, hrt := by decide, hc1 := Block68352.hc1863363, hpExp := Block68352.hpExp863363, ht := by decide },
  { original := ⟨68420, by norm_num⟩, p := 863393, hp := Block68352.hp863393, r := 283101, t := 32517, hrt := by decide, hc1 := Block68352.hc1863393, hpExp := Block68352.hpExp863393, ht := by decide },
  { original := ⟨68421, by norm_num⟩, p := 863393, hp := Block68352.hp863393, r := 797065, t := 473536, hrt := by decide, hc1 := Block68352.hc1863393, hpExp := Block68352.hpExp863393, ht := by decide },
  { original := ⟨68422, by norm_num⟩, p := 863393, hp := Block68352.hp863393, r := 850400, t := 357340, hrt := by decide, hc1 := Block68352.hc1863393, hpExp := Block68352.hpExp863393, ht := by decide },
  { original := ⟨68423, by norm_num⟩, p := 863491, hp := Block68352.hp863491, r := 713197, t := 172949, hrt := by decide, hc1 := Block68352.hc1863491, hpExp := Block68352.hpExp863491, ht := by decide },
  { original := ⟨68424, by norm_num⟩, p := 863509, hp := Block68352.hp863509, r := 681406, t := 394106, hrt := by decide, hc1 := Block68352.hc1863509, hpExp := Block68352.hpExp863509, ht := by decide },
  { original := ⟨68425, by norm_num⟩, p := 863521, hp := Block68352.hp863521, r := 676951, t := 149579, hrt := by decide, hc1 := Block68352.hc1863521, hpExp := Block68352.hpExp863521, ht := by decide },
  { original := ⟨68426, by norm_num⟩, p := 863537, hp := Block68352.hp863537, r := 22069, t := 129963, hrt := by decide, hc1 := Block68352.hc1863537, hpExp := Block68352.hpExp863537, ht := by decide },
  { original := ⟨68427, by norm_num⟩, p := 863537, hp := Block68352.hp863537, r := 81451, t := 826719, hrt := by decide, hc1 := Block68352.hc1863537, hpExp := Block68352.hpExp863537, ht := by decide },
  { original := ⟨68428, by norm_num⟩, p := 863537, hp := Block68352.hp863537, r := 714506, t := 770392, hrt := by decide, hc1 := Block68352.hc1863537, hpExp := Block68352.hpExp863537, ht := by decide },
  { original := ⟨68429, by norm_num⟩, p := 863609, hp := Block68352.hp863609, r := 465928, t := 614349, hrt := by decide, hc1 := Block68352.hc1863609, hpExp := Block68352.hpExp863609, ht := by decide },
  { original := ⟨68430, by norm_num⟩, p := 863671, hp := Block68352.hp863671, r := 666607, t := 217829, hrt := by decide, hc1 := Block68352.hc1863671, hpExp := Block68352.hpExp863671, ht := by decide },
  { original := ⟨68431, by norm_num⟩, p := 863689, hp := Block68352.hp863689, r := 556544, t := 739021, hrt := by decide, hc1 := Block68352.hc1863689, hpExp := Block68352.hpExp863689, ht := by decide },
  { original := ⟨68432, by norm_num⟩, p := 863689, hp := Block68352.hp863689, r := 649555, t := 187584, hrt := by decide, hc1 := Block68352.hc1863689, hpExp := Block68352.hpExp863689, ht := by decide },
  { original := ⟨68433, by norm_num⟩, p := 863689, hp := Block68352.hp863689, r := 749860, t := 800773, hrt := by decide, hc1 := Block68352.hc1863689, hpExp := Block68352.hpExp863689, ht := by decide },
  { original := ⟨68434, by norm_num⟩, p := 863711, hp := Block68352.hp863711, r := 524324, t := 458566, hrt := by decide, hc1 := Block68352.hc1863711, hpExp := Block68352.hpExp863711, ht := by decide },
  { original := ⟨68435, by norm_num⟩, p := 863743, hp := Block68352.hp863743, r := 63294, t := 136655, hrt := by decide, hc1 := Block68352.hc1863743, hpExp := Block68352.hpExp863743, ht := by decide },
  { original := ⟨68436, by norm_num⟩, p := 863771, hp := Block68352.hp863771, r := 47941, t := 839468, hrt := by decide, hc1 := Block68352.hc1863771, hpExp := Block68352.hpExp863771, ht := by decide },
  { original := ⟨68437, by norm_num⟩, p := 863771, hp := Block68352.hp863771, r := 240724, t := 806227, hrt := by decide, hc1 := Block68352.hc1863771, hpExp := Block68352.hpExp863771, ht := by decide },
  { original := ⟨68438, by norm_num⟩, p := 863771, hp := Block68352.hp863771, r := 858433, t := 81847, hrt := by decide, hc1 := Block68352.hc1863771, hpExp := Block68352.hpExp863771, ht := by decide },
  { original := ⟨68439, by norm_num⟩, p := 863783, hp := Block68352.hp863783, r := 458898, t := 665247, hrt := by decide, hc1 := Block68352.hc1863783, hpExp := Block68352.hpExp863783, ht := by decide },
  { original := ⟨68440, by norm_num⟩, p := 863801, hp := Block68352.hp863801, r := 560124, t := 291167, hrt := by decide, hc1 := Block68352.hc1863801, hpExp := Block68352.hpExp863801, ht := by decide },
  { original := ⟨68441, by norm_num⟩, p := 863803, hp := Block68352.hp863803, r := 448093, t := 550532, hrt := by decide, hc1 := Block68352.hc1863803, hpExp := Block68352.hpExp863803, ht := by decide },
  { original := ⟨68442, by norm_num⟩, p := 863833, hp := Block68352.hp863833, r := 28046, t := 539926, hrt := by decide, hc1 := Block68352.hc1863833, hpExp := Block68352.hpExp863833, ht := by decide },
  { original := ⟨68443, by norm_num⟩, p := 863833, hp := Block68352.hp863833, r := 738707, t := 628673, hrt := by decide, hc1 := Block68352.hc1863833, hpExp := Block68352.hpExp863833, ht := by decide },
  { original := ⟨68444, by norm_num⟩, p := 863833, hp := Block68352.hp863833, r := 801531, t := 559067, hrt := by decide, hc1 := Block68352.hc1863833, hpExp := Block68352.hpExp863833, ht := by decide },
  { original := ⟨68445, by norm_num⟩, p := 863843, hp := Block68352.hp863843, r := 345143, t := 356795, hrt := by decide, hc1 := Block68352.hc1863843, hpExp := Block68352.hpExp863843, ht := by decide },
  { original := ⟨68446, by norm_num⟩, p := 863879, hp := Block68352.hp863879, r := 143620, t := 835869, hrt := by decide, hc1 := Block68352.hc1863879, hpExp := Block68352.hpExp863879, ht := by decide },
  { original := ⟨68447, by norm_num⟩, p := 863887, hp := Block68352.hp863887, r := 578639, t := 162674, hrt := by decide, hc1 := Block68352.hc1863887, hpExp := Block68352.hpExp863887, ht := by decide },
  { original := ⟨68448, by norm_num⟩, p := 863897, hp := Block68352.hp863897, r := 3483, t := 710255, hrt := by decide, hc1 := Block68352.hc1863897, hpExp := Block68352.hpExp863897, ht := by decide },
  { original := ⟨68449, by norm_num⟩, p := 863899, hp := Block68352.hp863899, r := 853794, t := 7502, hrt := by decide, hc1 := Block68352.hc1863899, hpExp := Block68352.hpExp863899, ht := by decide },
  { original := ⟨68450, by norm_num⟩, p := 863909, hp := Block68352.hp863909, r := 112971, t := 166900, hrt := by decide, hc1 := Block68352.hc1863909, hpExp := Block68352.hpExp863909, ht := by decide },
  { original := ⟨68451, by norm_num⟩, p := 863909, hp := Block68352.hp863909, r := 451259, t := 153928, hrt := by decide, hc1 := Block68352.hc1863909, hpExp := Block68352.hpExp863909, ht := by decide },
  { original := ⟨68452, by norm_num⟩, p := 863909, hp := Block68352.hp863909, r := 846061, t := 543081, hrt := by decide, hc1 := Block68352.hc1863909, hpExp := Block68352.hpExp863909, ht := by decide },
  { original := ⟨68453, by norm_num⟩, p := 863917, hp := Block68352.hp863917, r := 345015, t := 519607, hrt := by decide, hc1 := Block68352.hc1863917, hpExp := Block68352.hpExp863917, ht := by decide },
  { original := ⟨68454, by norm_num⟩, p := 863921, hp := Block68352.hp863921, r := 270687, t := 40192, hrt := by decide, hc1 := Block68352.hc1863921, hpExp := Block68352.hpExp863921, ht := by decide },
  { original := ⟨68455, by norm_num⟩, p := 863959, hp := Block68352.hp863959, r := 5375, t := 70394, hrt := by decide, hc1 := Block68352.hc1863959, hpExp := Block68352.hpExp863959, ht := by decide },
  { original := ⟨68456, by norm_num⟩, p := 863959, hp := Block68352.hp863959, r := 37804, t := 774236, hrt := by decide, hc1 := Block68352.hc1863959, hpExp := Block68352.hpExp863959, ht := by decide },
  { original := ⟨68457, by norm_num⟩, p := 863959, hp := Block68352.hp863959, r := 248600, t := 19329, hrt := by decide, hc1 := Block68352.hc1863959, hpExp := Block68352.hpExp863959, ht := by decide },
  { original := ⟨68458, by norm_num⟩, p := 863983, hp := Block68352.hp863983, r := 359025, t := 776035, hrt := by decide, hc1 := Block68352.hc1863983, hpExp := Block68352.hpExp863983, ht := by decide },
  { original := ⟨68459, by norm_num⟩, p := 863983, hp := Block68352.hp863983, r := 795683, t := 772779, hrt := by decide, hc1 := Block68352.hc1863983, hpExp := Block68352.hpExp863983, ht := by decide },
  { original := ⟨68460, by norm_num⟩, p := 863983, hp := Block68352.hp863983, r := 861959, t := 179152, hrt := by decide, hc1 := Block68352.hc1863983, hpExp := Block68352.hpExp863983, ht := by decide },
  { original := ⟨68461, by norm_num⟩, p := 864007, hp := Block68352.hp864007, r := 668785, t := 818052, hrt := by decide, hc1 := Block68352.hc1864007, hpExp := Block68352.hpExp864007, ht := by decide },
  { original := ⟨68462, by norm_num⟩, p := 864013, hp := Block68352.hp864013, r := 185184, t := 418553, hrt := by decide, hc1 := Block68352.hc1864013, hpExp := Block68352.hpExp864013, ht := by decide },
  { original := ⟨68463, by norm_num⟩, p := 864029, hp := Block68352.hp864029, r := 568639, t := 609387, hrt := by decide, hc1 := Block68352.hc1864029, hpExp := Block68352.hpExp864029, ht := by decide },
  { original := ⟨68464, by norm_num⟩, p := 864047, hp := Block68352.hp864047, r := 44512, t := 165821, hrt := by decide, hc1 := Block68352.hc1864047, hpExp := Block68352.hpExp864047, ht := by decide },
  { original := ⟨68465, by norm_num⟩, p := 864047, hp := Block68352.hp864047, r := 78035, t := 284985, hrt := by decide, hc1 := Block68352.hc1864047, hpExp := Block68352.hpExp864047, ht := by decide },
  { original := ⟨68466, by norm_num⟩, p := 864047, hp := Block68352.hp864047, r := 236163, t := 413241, hrt := by decide, hc1 := Block68352.hc1864047, hpExp := Block68352.hpExp864047, ht := by decide },
  { original := ⟨68467, by norm_num⟩, p := 864049, hp := Block68352.hp864049, r := 310904, t := 339510, hrt := by decide, hc1 := Block68352.hc1864049, hpExp := Block68352.hpExp864049, ht := by decide },
  { original := ⟨68468, by norm_num⟩, p := 864049, hp := Block68352.hp864049, r := 312660, t := 123142, hrt := by decide, hc1 := Block68352.hc1864049, hpExp := Block68352.hpExp864049, ht := by decide },
  { original := ⟨68469, by norm_num⟩, p := 864049, hp := Block68352.hp864049, r := 453542, t := 401397, hrt := by decide, hc1 := Block68352.hc1864049, hpExp := Block68352.hpExp864049, ht := by decide },
  { original := ⟨68470, by norm_num⟩, p := 864053, hp := Block68352.hp864053, r := 60929, t := 591401, hrt := by decide, hc1 := Block68352.hc1864053, hpExp := Block68352.hpExp864053, ht := by decide },
  { original := ⟨68471, by norm_num⟩, p := 864079, hp := Block68352.hp864079, r := 325417, t := 434692, hrt := by decide, hc1 := Block68352.hc1864079, hpExp := Block68352.hpExp864079, ht := by decide },
  { original := ⟨68472, by norm_num⟩, p := 864091, hp := Block68352.hp864091, r := 430399, t := 744014, hrt := by decide, hc1 := Block68352.hc1864091, hpExp := Block68352.hpExp864091, ht := by decide },
  { original := ⟨68473, by norm_num⟩, p := 864103, hp := Block68352.hp864103, r := 819311, t := 599995, hrt := by decide, hc1 := Block68352.hc1864103, hpExp := Block68352.hpExp864103, ht := by decide },
  { original := ⟨68474, by norm_num⟩, p := 864107, hp := Block68352.hp864107, r := 673225, t := 742531, hrt := by decide, hc1 := Block68352.hc1864107, hpExp := Block68352.hpExp864107, ht := by decide },
  { original := ⟨68475, by norm_num⟩, p := 864119, hp := Block68352.hp864119, r := 733831, t := 101232, hrt := by decide, hc1 := Block68352.hc1864119, hpExp := Block68352.hpExp864119, ht := by decide },
  { original := ⟨68476, by norm_num⟩, p := 864121, hp := Block68352.hp864121, r := 622835, t := 69968, hrt := by decide, hc1 := Block68352.hc1864121, hpExp := Block68352.hpExp864121, ht := by decide },
  { original := ⟨68477, by norm_num⟩, p := 864131, hp := Block68352.hp864131, r := 38117, t := 513758, hrt := by decide, hc1 := Block68352.hc1864131, hpExp := Block68352.hpExp864131, ht := by decide },
  { original := ⟨68478, by norm_num⟩, p := 864131, hp := Block68352.hp864131, r := 342761, t := 758802, hrt := by decide, hc1 := Block68352.hc1864131, hpExp := Block68352.hpExp864131, ht := by decide },
  { original := ⟨68479, by norm_num⟩, p := 864131, hp := Block68352.hp864131, r := 700722, t := 455702, hrt := by decide, hc1 := Block68352.hc1864131, hpExp := Block68352.hpExp864131, ht := by decide },
  { original := ⟨68480, by norm_num⟩, p := 864137, hp := Block68352.hp864137, r := 477245, t := 399336, hrt := by decide, hc1 := Block68352.hc1864137, hpExp := Block68352.hpExp864137, ht := by decide },
  { original := ⟨68481, by norm_num⟩, p := 864191, hp := Block68352.hp864191, r := 645352, t := 424856, hrt := by decide, hc1 := Block68352.hc1864191, hpExp := Block68352.hpExp864191, ht := by decide },
  { original := ⟨68482, by norm_num⟩, p := 864203, hp := Block68352.hp864203, r := 506583, t := 153538, hrt := by decide, hc1 := Block68352.hc1864203, hpExp := Block68352.hpExp864203, ht := by decide },
  { original := ⟨68483, by norm_num⟩, p := 864211, hp := Block68352.hp864211, r := 196708, t := 579880, hrt := by decide, hc1 := Block68352.hc1864211, hpExp := Block68352.hpExp864211, ht := by decide },
  { original := ⟨68484, by norm_num⟩, p := 864221, hp := Block68352.hp864221, r := 235549, t := 10385, hrt := by decide, hc1 := Block68352.hc1864221, hpExp := Block68352.hpExp864221, ht := by decide },
  { original := ⟨68485, by norm_num⟩, p := 864223, hp := Block68352.hp864223, r := 357788, t := 358195, hrt := by decide, hc1 := Block68352.hc1864223, hpExp := Block68352.hpExp864223, ht := by decide },
  { original := ⟨68486, by norm_num⟩, p := 864251, hp := Block68352.hp864251, r := 58279, t := 449286, hrt := by decide, hc1 := Block68352.hc1864251, hpExp := Block68352.hpExp864251, ht := by decide },
  { original := ⟨68487, by norm_num⟩, p := 864289, hp := Block68352.hp864289, r := 607375, t := 820130, hrt := by decide, hc1 := Block68352.hc1864289, hpExp := Block68352.hpExp864289, ht := by decide },
  { original := ⟨68488, by norm_num⟩, p := 864299, hp := Block68352.hp864299, r := 387766, t := 399458, hrt := by decide, hc1 := Block68352.hc1864299, hpExp := Block68352.hpExp864299, ht := by decide },
  { original := ⟨68489, by norm_num⟩, p := 864301, hp := Block68352.hp864301, r := 96285, t := 510097, hrt := by decide, hc1 := Block68352.hc1864301, hpExp := Block68352.hpExp864301, ht := by decide },
  { original := ⟨68490, by norm_num⟩, p := 864307, hp := Block68352.hp864307, r := 16520, t := 385525, hrt := by decide, hc1 := Block68352.hc1864307, hpExp := Block68352.hpExp864307, ht := by decide },
  { original := ⟨68491, by norm_num⟩, p := 864319, hp := Block68352.hp864319, r := 447968, t := 62479, hrt := by decide, hc1 := Block68352.hc1864319, hpExp := Block68352.hpExp864319, ht := by decide },
  { original := ⟨68492, by norm_num⟩, p := 864323, hp := Block68352.hp864323, r := 789019, t := 450081, hrt := by decide, hc1 := Block68352.hc1864323, hpExp := Block68352.hpExp864323, ht := by decide },
  { original := ⟨68493, by norm_num⟩, p := 864341, hp := Block68352.hp864341, r := 694622, t := 474123, hrt := by decide, hc1 := Block68352.hc1864341, hpExp := Block68352.hpExp864341, ht := by decide },
  { original := ⟨68494, by norm_num⟩, p := 864359, hp := Block68352.hp864359, r := 556084, t := 42936, hrt := by decide, hc1 := Block68352.hc1864359, hpExp := Block68352.hpExp864359, ht := by decide },
  { original := ⟨68495, by norm_num⟩, p := 864361, hp := Block68352.hp864361, r := 525123, t := 342115, hrt := by decide, hc1 := Block68352.hc1864361, hpExp := Block68352.hpExp864361, ht := by decide },
  { original := ⟨68496, by norm_num⟩, p := 864379, hp := Block68352.hp864379, r := 389497, t := 164093, hrt := by decide, hc1 := Block68352.hc1864379, hpExp := Block68352.hpExp864379, ht := by decide },
  { original := ⟨68497, by norm_num⟩, p := 864379, hp := Block68352.hp864379, r := 659120, t := 140501, hrt := by decide, hc1 := Block68352.hc1864379, hpExp := Block68352.hpExp864379, ht := by decide },
  { original := ⟨68498, by norm_num⟩, p := 864379, hp := Block68352.hp864379, r := 729249, t := 559785, hrt := by decide, hc1 := Block68352.hc1864379, hpExp := Block68352.hpExp864379, ht := by decide },
  { original := ⟨68499, by norm_num⟩, p := 864419, hp := Block68352.hp864419, r := 624051, t := 405145, hrt := by decide, hc1 := Block68352.hc1864419, hpExp := Block68352.hpExp864419, ht := by decide },
  { original := ⟨68500, by norm_num⟩, p := 864427, hp := Block68352.hp864427, r := 506377, t := 575144, hrt := by decide, hc1 := Block68352.hc1864427, hpExp := Block68352.hpExp864427, ht := by decide },
  { original := ⟨68501, by norm_num⟩, p := 864533, hp := Block68352.hp864533, r := 123360, t := 645029, hrt := by decide, hc1 := Block68352.hc1864533, hpExp := Block68352.hpExp864533, ht := by decide },
  { original := ⟨68502, by norm_num⟩, p := 864541, hp := Block68352.hp864541, r := 707183, t := 109561, hrt := by decide, hc1 := Block68352.hc1864541, hpExp := Block68352.hpExp864541, ht := by decide },
  { original := ⟨68503, by norm_num⟩, p := 864551, hp := Block68352.hp864551, r := 476745, t := 577445, hrt := by decide, hc1 := Block68352.hc1864551, hpExp := Block68352.hpExp864551, ht := by decide },
  { original := ⟨68504, by norm_num⟩, p := 864583, hp := Block68352.hp864583, r := 63480, t := 161456, hrt := by decide, hc1 := Block68352.hc1864583, hpExp := Block68352.hpExp864583, ht := by decide },
  { original := ⟨68505, by norm_num⟩, p := 864587, hp := Block68352.hp864587, r := 820265, t := 82688, hrt := by decide, hc1 := Block68352.hc1864587, hpExp := Block68352.hpExp864587, ht := by decide },
  { original := ⟨68506, by norm_num⟩, p := 864613, hp := Block68352.hp864613, r := 786408, t := 748569, hrt := by decide, hc1 := Block68352.hc1864613, hpExp := Block68352.hpExp864613, ht := by decide },
  { original := ⟨68507, by norm_num⟩, p := 864623, hp := Block68352.hp864623, r := 860413, t := 460164, hrt := by decide, hc1 := Block68352.hc1864623, hpExp := Block68352.hpExp864623, ht := by decide },
  { original := ⟨68508, by norm_num⟩, p := 864641, hp := Block68352.hp864641, r := 656023, t := 520332, hrt := by decide, hc1 := Block68352.hc1864641, hpExp := Block68352.hpExp864641, ht := by decide },
  { original := ⟨68509, by norm_num⟩, p := 864673, hp := Block68352.hp864673, r := 812587, t := 478752, hrt := by decide, hc1 := Block68352.hc1864673, hpExp := Block68352.hpExp864673, ht := by decide },
  { original := ⟨68510, by norm_num⟩, p := 864679, hp := Block68352.hp864679, r := 192562, t := 250986, hrt := by decide, hc1 := Block68352.hc1864679, hpExp := Block68352.hpExp864679, ht := by decide },
  { original := ⟨68511, by norm_num⟩, p := 864691, hp := Block68352.hp864691, r := 155805, t := 472371, hrt := by decide, hc1 := Block68352.hc1864691, hpExp := Block68352.hpExp864691, ht := by decide },
  { original := ⟨68512, by norm_num⟩, p := 864691, hp := Block68352.hp864691, r := 289301, t := 3966, hrt := by decide, hc1 := Block68352.hc1864691, hpExp := Block68352.hpExp864691, ht := by decide },
  { original := ⟨68513, by norm_num⟩, p := 864691, hp := Block68352.hp864691, r := 793746, t := 388354, hrt := by decide, hc1 := Block68352.hc1864691, hpExp := Block68352.hpExp864691, ht := by decide },
  { original := ⟨68514, by norm_num⟩, p := 864707, hp := Block68352.hp864707, r := 60695, t := 671319, hrt := by decide, hc1 := Block68352.hc1864707, hpExp := Block68352.hpExp864707, ht := by decide },
  { original := ⟨68515, by norm_num⟩, p := 864707, hp := Block68352.hp864707, r := 704605, t := 122467, hrt := by decide, hc1 := Block68352.hc1864707, hpExp := Block68352.hpExp864707, ht := by decide },
  { original := ⟨68516, by norm_num⟩, p := 864707, hp := Block68352.hp864707, r := 833675, t := 70921, hrt := by decide, hc1 := Block68352.hc1864707, hpExp := Block68352.hpExp864707, ht := by decide },
  { original := ⟨68517, by norm_num⟩, p := 864733, hp := Block68352.hp864733, r := 826343, t := 651227, hrt := by decide, hc1 := Block68352.hc1864733, hpExp := Block68352.hpExp864733, ht := by decide },
  { original := ⟨68518, by norm_num⟩, p := 864757, hp := Block68352.hp864757, r := 49541, t := 587380, hrt := by decide, hc1 := Block68352.hc1864757, hpExp := Block68352.hpExp864757, ht := by decide },
  { original := ⟨68519, by norm_num⟩, p := 864757, hp := Block68352.hp864757, r := 54947, t := 69474, hrt := by decide, hc1 := Block68352.hc1864757, hpExp := Block68352.hpExp864757, ht := by decide },
  { original := ⟨68520, by norm_num⟩, p := 864757, hp := Block68352.hp864757, r := 750970, t := 207903, hrt := by decide, hc1 := Block68352.hc1864757, hpExp := Block68352.hpExp864757, ht := by decide },
  { original := ⟨68521, by norm_num⟩, p := 864781, hp := Block68352.hp864781, r := 810545, t := 409888, hrt := by decide, hc1 := Block68352.hc1864781, hpExp := Block68352.hpExp864781, ht := by decide },
  { original := ⟨68522, by norm_num⟩, p := 864793, hp := Block68352.hp864793, r := 345564, t := 419786, hrt := by decide, hc1 := Block68352.hc1864793, hpExp := Block68352.hpExp864793, ht := by decide },
  { original := ⟨68523, by norm_num⟩, p := 864803, hp := Block68352.hp864803, r := 364467, t := 200087, hrt := by decide, hc1 := Block68352.hc1864803, hpExp := Block68352.hpExp864803, ht := by decide },
  { original := ⟨68524, by norm_num⟩, p := 864811, hp := Block68352.hp864811, r := 221038, t := 774772, hrt := by decide, hc1 := Block68352.hc1864811, hpExp := Block68352.hpExp864811, ht := by decide },
  { original := ⟨68525, by norm_num⟩, p := 864911, hp := Block68352.hp864911, r := 143121, t := 780520, hrt := by decide, hc1 := Block68352.hc1864911, hpExp := Block68352.hpExp864911, ht := by decide },
  { original := ⟨68526, by norm_num⟩, p := 864911, hp := Block68352.hp864911, r := 219975, t := 40618, hrt := by decide, hc1 := Block68352.hc1864911, hpExp := Block68352.hpExp864911, ht := by decide },
  { original := ⟨68527, by norm_num⟩, p := 864911, hp := Block68352.hp864911, r := 645310, t := 43773, hrt := by decide, hc1 := Block68352.hc1864911, hpExp := Block68352.hpExp864911, ht := by decide },
  { original := ⟨68528, by norm_num⟩, p := 864947, hp := Block68352.hp864947, r := 585573, t := 647647, hrt := by decide, hc1 := Block68352.hc1864947, hpExp := Block68352.hpExp864947, ht := by decide },
  { original := ⟨68529, by norm_num⟩, p := 864979, hp := Block68352.hp864979, r := 566429, t := 458856, hrt := by decide, hc1 := Block68352.hc1864979, hpExp := Block68352.hpExp864979, ht := by decide },
  { original := ⟨68530, by norm_num⟩, p := 864989, hp := Block68352.hp864989, r := 70814, t := 849433, hrt := by decide, hc1 := Block68352.hc1864989, hpExp := Block68352.hpExp864989, ht := by decide },
  { original := ⟨68531, by norm_num⟩, p := 865001, hp := Block68352.hp865001, r := 180139, t := 398758, hrt := by decide, hc1 := Block68352.hc1865001, hpExp := Block68352.hpExp865001, ht := by decide },
  { original := ⟨68532, by norm_num⟩, p := 865003, hp := Block68352.hp865003, r := 28183, t := 171643, hrt := by decide, hc1 := Block68352.hc1865003, hpExp := Block68352.hpExp865003, ht := by decide },
  { original := ⟨68533, by norm_num⟩, p := 865043, hp := Block68352.hp865043, r := 401654, t := 650265, hrt := by decide, hc1 := Block68352.hc1865043, hpExp := Block68352.hpExp865043, ht := by decide },
  { original := ⟨68534, by norm_num⟩, p := 865049, hp := Block68352.hp865049, r := 794386, t := 822485, hrt := by decide, hc1 := Block68352.hc1865049, hpExp := Block68352.hpExp865049, ht := by decide },
  { original := ⟨68535, by norm_num⟩, p := 865057, hp := Block68352.hp865057, r := 313876, t := 113430, hrt := by decide, hc1 := Block68352.hc1865057, hpExp := Block68352.hpExp865057, ht := by decide },
  { original := ⟨68536, by norm_num⟩, p := 865057, hp := Block68352.hp865057, r := 386390, t := 279322, hrt := by decide, hc1 := Block68352.hc1865057, hpExp := Block68352.hpExp865057, ht := by decide },
  { original := ⟨68537, by norm_num⟩, p := 865057, hp := Block68352.hp865057, r := 741393, t := 472305, hrt := by decide, hc1 := Block68352.hc1865057, hpExp := Block68352.hpExp865057, ht := by decide },
  { original := ⟨68538, by norm_num⟩, p := 865069, hp := Block68352.hp865069, r := 665527, t := 672181, hrt := by decide, hc1 := Block68352.hc1865069, hpExp := Block68352.hpExp865069, ht := by decide },
  { original := ⟨68539, by norm_num⟩, p := 865087, hp := Block68352.hp865087, r := 687083, t := 327027, hrt := by decide, hc1 := Block68352.hc1865087, hpExp := Block68352.hpExp865087, ht := by decide },
  { original := ⟨68540, by norm_num⟩, p := 865103, hp := Block68352.hp865103, r := 790057, t := 581649, hrt := by decide, hc1 := Block68352.hc1865103, hpExp := Block68352.hpExp865103, ht := by decide },
  { original := ⟨68541, by norm_num⟩, p := 865121, hp := Block68352.hp865121, r := 425667, t := 310575, hrt := by decide, hc1 := Block68352.hc1865121, hpExp := Block68352.hpExp865121, ht := by decide },
  { original := ⟨68542, by norm_num⟩, p := 865159, hp := Block68352.hp865159, r := 522841, t := 596008, hrt := by decide, hc1 := Block68352.hc1865159, hpExp := Block68352.hpExp865159, ht := by decide },
  { original := ⟨68543, by norm_num⟩, p := 865177, hp := Block68352.hp865177, r := 43581, t := 46895, hrt := by decide, hc1 := Block68352.hc1865177, hpExp := Block68352.hpExp865177, ht := by decide },
  { original := ⟨68544, by norm_num⟩, p := 865177, hp := Block68352.hp865177, r := 199124, t := 133416, hrt := by decide, hc1 := Block68352.hc1865177, hpExp := Block68352.hpExp865177, ht := by decide },
  { original := ⟨68545, by norm_num⟩, p := 865177, hp := Block68352.hp865177, r := 467500, t := 684866, hrt := by decide, hc1 := Block68352.hc1865177, hpExp := Block68352.hpExp865177, ht := by decide },
  { original := ⟨68546, by norm_num⟩, p := 865201, hp := Block68352.hp865201, r := 707190, t := 288642, hrt := by decide, hc1 := Block68352.hc1865201, hpExp := Block68352.hpExp865201, ht := by decide },
  { original := ⟨68547, by norm_num⟩, p := 865213, hp := Block68352.hp865213, r := 563337, t := 294391, hrt := by decide, hc1 := Block68352.hc1865213, hpExp := Block68352.hpExp865213, ht := by decide },
  { original := ⟨68548, by norm_num⟩, p := 865217, hp := Block68352.hp865217, r := 156615, t := 625407, hrt := by decide, hc1 := Block68352.hc1865217, hpExp := Block68352.hpExp865217, ht := by decide },
  { original := ⟨68549, by norm_num⟩, p := 865217, hp := Block68352.hp865217, r := 279306, t := 499418, hrt := by decide, hc1 := Block68352.hc1865217, hpExp := Block68352.hpExp865217, ht := by decide },
  { original := ⟨68550, by norm_num⟩, p := 865217, hp := Block68352.hp865217, r := 396407, t := 605609, hrt := by decide, hc1 := Block68352.hc1865217, hpExp := Block68352.hpExp865217, ht := by decide },
  { original := ⟨68551, by norm_num⟩, p := 865231, hp := Block68352.hp865231, r := 450183, t := 831710, hrt := by decide, hc1 := Block68352.hc1865231, hpExp := Block68352.hpExp865231, ht := by decide },
  { original := ⟨68552, by norm_num⟩, p := 865253, hp := Block68352.hp865253, r := 556059, t := 232780, hrt := by decide, hc1 := Block68352.hc1865253, hpExp := Block68352.hpExp865253, ht := by decide },
  { original := ⟨68553, by norm_num⟩, p := 865253, hp := Block68352.hp865253, r := 579717, t := 294943, hrt := by decide, hc1 := Block68352.hc1865253, hpExp := Block68352.hpExp865253, ht := by decide },
  { original := ⟨68554, by norm_num⟩, p := 865253, hp := Block68352.hp865253, r := 784626, t := 337530, hrt := by decide, hc1 := Block68352.hc1865253, hpExp := Block68352.hpExp865253, ht := by decide },
  { original := ⟨68555, by norm_num⟩, p := 865259, hp := Block68352.hp865259, r := 628476, t := 381197, hrt := by decide, hc1 := Block68352.hc1865259, hpExp := Block68352.hpExp865259, ht := by decide },
  { original := ⟨68556, by norm_num⟩, p := 865261, hp := Block68352.hp865261, r := 441708, t := 550230, hrt := by decide, hc1 := Block68352.hc1865261, hpExp := Block68352.hpExp865261, ht := by decide },
  { original := ⟨68557, by norm_num⟩, p := 865301, hp := Block68352.hp865301, r := 229529, t := 23360, hrt := by decide, hc1 := Block68352.hc1865301, hpExp := Block68352.hpExp865301, ht := by decide },
  { original := ⟨68558, by norm_num⟩, p := 865301, hp := Block68352.hp865301, r := 391255, t := 222019, hrt := by decide, hc1 := Block68352.hc1865301, hpExp := Block68352.hpExp865301, ht := by decide },
  { original := ⟨68559, by norm_num⟩, p := 865301, hp := Block68352.hp865301, r := 539818, t := 619922, hrt := by decide, hc1 := Block68352.hc1865301, hpExp := Block68352.hpExp865301, ht := by decide },
  { original := ⟨68560, by norm_num⟩, p := 865307, hp := Block68352.hp865307, r := 451230, t := 580815, hrt := by decide, hc1 := Block68352.hc1865307, hpExp := Block68352.hpExp865307, ht := by decide },
  { original := ⟨68561, by norm_num⟩, p := 865327, hp := Block68352.hp865327, r := 99789, t := 51187, hrt := by decide, hc1 := Block68352.hc1865327, hpExp := Block68352.hpExp865327, ht := by decide },
  { original := ⟨68562, by norm_num⟩, p := 865327, hp := Block68352.hp865327, r := 261037, t := 761530, hrt := by decide, hc1 := Block68352.hc1865327, hpExp := Block68352.hpExp865327, ht := by decide },
  { original := ⟨68563, by norm_num⟩, p := 865327, hp := Block68352.hp865327, r := 495931, t := 52610, hrt := by decide, hc1 := Block68352.hc1865327, hpExp := Block68352.hpExp865327, ht := by decide },
  { original := ⟨68564, by norm_num⟩, p := 865339, hp := Block68352.hp865339, r := 815171, t := 709710, hrt := by decide, hc1 := Block68352.hc1865339, hpExp := Block68352.hpExp865339, ht := by decide },
  { original := ⟨68565, by norm_num⟩, p := 865343, hp := Block68352.hp865343, r := 351304, t := 352470, hrt := by decide, hc1 := Block68352.hc1865343, hpExp := Block68352.hpExp865343, ht := by decide },
  { original := ⟨68566, by norm_num⟩, p := 865349, hp := Block68352.hp865349, r := 570091, t := 523237, hrt := by decide, hc1 := Block68352.hc1865349, hpExp := Block68352.hpExp865349, ht := by decide },
  { original := ⟨68567, by norm_num⟩, p := 865363, hp := Block68352.hp865363, r := 380984, t := 650020, hrt := by decide, hc1 := Block68352.hc1865363, hpExp := Block68352.hpExp865363, ht := by decide },
  { original := ⟨68568, by norm_num⟩, p := 865379, hp := Block68352.hp865379, r := 327822, t := 409130, hrt := by decide, hc1 := Block68352.hc1865379, hpExp := Block68352.hpExp865379, ht := by decide },
  { original := ⟨68569, by norm_num⟩, p := 865379, hp := Block68352.hp865379, r := 436094, t := 614630, hrt := by decide, hc1 := Block68352.hc1865379, hpExp := Block68352.hpExp865379, ht := by decide },
  { original := ⟨68570, by norm_num⟩, p := 865379, hp := Block68352.hp865379, r := 720480, t := 706998, hrt := by decide, hc1 := Block68352.hc1865379, hpExp := Block68352.hpExp865379, ht := by decide },
  { original := ⟨68571, by norm_num⟩, p := 865409, hp := Block68352.hp865409, r := 403145, t := 596733, hrt := by decide, hc1 := Block68352.hc1865409, hpExp := Block68352.hpExp865409, ht := by decide },
  { original := ⟨68572, by norm_num⟩, p := 865409, hp := Block68352.hp865409, r := 513758, t := 490382, hrt := by decide, hc1 := Block68352.hc1865409, hpExp := Block68352.hpExp865409, ht := by decide },
  { original := ⟨68573, by norm_num⟩, p := 865409, hp := Block68352.hp865409, r := 649123, t := 643703, hrt := by decide, hc1 := Block68352.hc1865409, hpExp := Block68352.hpExp865409, ht := by decide },
  { original := ⟨68574, by norm_num⟩, p := 865481, hp := Block68352.hp865481, r := 296214, t := 703074, hrt := by decide, hc1 := Block68352.hc1865481, hpExp := Block68352.hpExp865481, ht := by decide },
  { original := ⟨68575, by norm_num⟩, p := 865511, hp := Block68352.hp865511, r := 707642, t := 777152, hrt := by decide, hc1 := Block68352.hc1865511, hpExp := Block68352.hpExp865511, ht := by decide },
  { original := ⟨68576, by norm_num⟩, p := 865577, hp := Block68352.hp865577, r := 84274, t := 219201, hrt := by decide, hc1 := Block68352.hc1865577, hpExp := Block68352.hpExp865577, ht := by decide },
  { original := ⟨68577, by norm_num⟩, p := 865577, hp := Block68352.hp865577, r := 321921, t := 355219, hrt := by decide, hc1 := Block68352.hc1865577, hpExp := Block68352.hpExp865577, ht := by decide },
  { original := ⟨68578, by norm_num⟩, p := 865577, hp := Block68352.hp865577, r := 672456, t := 291157, hrt := by decide, hc1 := Block68352.hc1865577, hpExp := Block68352.hpExp865577, ht := by decide },
  { original := ⟨68579, by norm_num⟩, p := 865591, hp := Block68352.hp865591, r := 718111, t := 151751, hrt := by decide, hc1 := Block68352.hc1865591, hpExp := Block68352.hpExp865591, ht := by decide },
  { original := ⟨68580, by norm_num⟩, p := 865597, hp := Block68352.hp865597, r := 362322, t := 854883, hrt := by decide, hc1 := Block68352.hc1865597, hpExp := Block68352.hpExp865597, ht := by decide },
  { original := ⟨68581, by norm_num⟩, p := 865597, hp := Block68352.hp865597, r := 417156, t := 600553, hrt := by decide, hc1 := Block68352.hc1865597, hpExp := Block68352.hpExp865597, ht := by decide },
  { original := ⟨68582, by norm_num⟩, p := 865597, hp := Block68352.hp865597, r := 427452, t := 275758, hrt := by decide, hc1 := Block68352.hc1865597, hpExp := Block68352.hpExp865597, ht := by decide },
  { original := ⟨68583, by norm_num⟩, p := 865609, hp := Block68352.hp865609, r := 848544, t := 147022, hrt := by decide, hc1 := Block68352.hc1865609, hpExp := Block68352.hpExp865609, ht := by decide },
  { original := ⟨68584, by norm_num⟩, p := 865637, hp := Block68352.hp865637, r := 589523, t := 236764, hrt := by decide, hc1 := Block68352.hc1865637, hpExp := Block68352.hpExp865637, ht := by decide },
  { original := ⟨68585, by norm_num⟩, p := 865637, hp := Block68352.hp865637, r := 655206, t := 313564, hrt := by decide, hc1 := Block68352.hc1865637, hpExp := Block68352.hpExp865637, ht := by decide },
  { original := ⟨68586, by norm_num⟩, p := 865637, hp := Block68352.hp865637, r := 831911, t := 315309, hrt := by decide, hc1 := Block68352.hc1865637, hpExp := Block68352.hpExp865637, ht := by decide },
  { original := ⟨68587, by norm_num⟩, p := 865643, hp := Block68352.hp865643, r := 577539, t := 86364, hrt := by decide, hc1 := Block68352.hc1865643, hpExp := Block68352.hpExp865643, ht := by decide },
  { original := ⟨68588, by norm_num⟩, p := 865661, hp := Block68352.hp865661, r := 390389, t := 234552, hrt := by decide, hc1 := Block68352.hc1865661, hpExp := Block68352.hpExp865661, ht := by decide },
  { original := ⟨68589, by norm_num⟩, p := 865661, hp := Block68352.hp865661, r := 630279, t := 99250, hrt := by decide, hc1 := Block68352.hc1865661, hpExp := Block68352.hpExp865661, ht := by decide },
  { original := ⟨68590, by norm_num⟩, p := 865661, hp := Block68352.hp865661, r := 709399, t := 531859, hrt := by decide, hc1 := Block68352.hc1865661, hpExp := Block68352.hpExp865661, ht := by decide },
  { original := ⟨68591, by norm_num⟩, p := 865687, hp := Block68352.hp865687, r := 474785, t := 745706, hrt := by decide, hc1 := Block68352.hc1865687, hpExp := Block68352.hpExp865687, ht := by decide },
  { original := ⟨68592, by norm_num⟩, p := 865721, hp := Block68352.hp865721, r := 335495, t := 2868, hrt := by decide, hc1 := Block68352.hc1865721, hpExp := Block68352.hpExp865721, ht := by decide },
  { original := ⟨68593, by norm_num⟩, p := 865741, hp := Block68352.hp865741, r := 746107, t := 786060, hrt := by decide, hc1 := Block68352.hc1865741, hpExp := Block68352.hpExp865741, ht := by decide },
  { original := ⟨68594, by norm_num⟩, p := 865769, hp := Block68352.hp865769, r := 410610, t := 608244, hrt := by decide, hc1 := Block68352.hc1865769, hpExp := Block68352.hpExp865769, ht := by decide },
  { original := ⟨68595, by norm_num⟩, p := 865771, hp := Block68352.hp865771, r := 228221, t := 834203, hrt := by decide, hc1 := Block68352.hc1865771, hpExp := Block68352.hpExp865771, ht := by decide },
  { original := ⟨68596, by norm_num⟩, p := 865771, hp := Block68352.hp865771, r := 439795, t := 136485, hrt := by decide, hc1 := Block68352.hc1865771, hpExp := Block68352.hpExp865771, ht := by decide },
  { original := ⟨68597, by norm_num⟩, p := 865771, hp := Block68352.hp865771, r := 533913, t := 760854, hrt := by decide, hc1 := Block68352.hc1865771, hpExp := Block68352.hpExp865771, ht := by decide },
  { original := ⟨68598, by norm_num⟩, p := 865783, hp := Block68352.hp865783, r := 230562, t := 385753, hrt := by decide, hc1 := Block68352.hc1865783, hpExp := Block68352.hpExp865783, ht := by decide },
  { original := ⟨68599, by norm_num⟩, p := 865783, hp := Block68352.hp865783, r := 578257, t := 107872, hrt := by decide, hc1 := Block68352.hc1865783, hpExp := Block68352.hpExp865783, ht := by decide },
  { original := ⟨68600, by norm_num⟩, p := 865783, hp := Block68352.hp865783, r := 646103, t := 372158, hrt := by decide, hc1 := Block68352.hc1865783, hpExp := Block68352.hpExp865783, ht := by decide },
  { original := ⟨68601, by norm_num⟩, p := 865801, hp := Block68352.hp865801, r := 523439, t := 286757, hrt := by decide, hc1 := Block68352.hc1865801, hpExp := Block68352.hpExp865801, ht := by decide },
  { original := ⟨68602, by norm_num⟩, p := 865817, hp := Block68352.hp865817, r := 538470, t := 184216, hrt := by decide, hc1 := Block68352.hc1865817, hpExp := Block68352.hpExp865817, ht := by decide },
  { original := ⟨68603, by norm_num⟩, p := 865817, hp := Block68352.hp865817, r := 664049, t := 693633, hrt := by decide, hc1 := Block68352.hc1865817, hpExp := Block68352.hpExp865817, ht := by decide },
  { original := ⟨68604, by norm_num⟩, p := 865817, hp := Block68352.hp865817, r := 843809, t := 853785, hrt := by decide, hc1 := Block68352.hc1865817, hpExp := Block68352.hpExp865817, ht := by decide },
  { original := ⟨68605, by norm_num⟩, p := 865859, hp := Block68352.hp865859, r := 114338, t := 515535, hrt := by decide, hc1 := Block68352.hc1865859, hpExp := Block68352.hpExp865859, ht := by decide },
  { original := ⟨68606, by norm_num⟩, p := 865867, hp := Block68352.hp865867, r := 618280, t := 766133, hrt := by decide, hc1 := Block68352.hc1865867, hpExp := Block68352.hpExp865867, ht := by decide },
  { original := ⟨68607, by norm_num⟩, p := 865937, hp := Block68352.hp865937, r := 689458, t := 601325, hrt := by decide, hc1 := Block68352.hc1865937, hpExp := Block68352.hpExp865937, ht := by decide },
  { original := ⟨68608, by norm_num⟩, p := 865957, hp := Block68352.hp865957, r := 182440, t := 511444, hrt := by decide, hc1 := Block68352.hc1865957, hpExp := Block68352.hpExp865957, ht := by decide },
  { original := ⟨68609, by norm_num⟩, p := 865979, hp := Block68352.hp865979, r := 147018, t := 717610, hrt := by decide, hc1 := Block68352.hc1865979, hpExp := Block68352.hpExp865979, ht := by decide },
  { original := ⟨68610, by norm_num⟩, p := 865993, hp := Block68352.hp865993, r := 183277, t := 814309, hrt := by decide, hc1 := Block68352.hc1865993, hpExp := Block68352.hpExp865993, ht := by decide },
  { original := ⟨68611, by norm_num⟩, p := 865993, hp := Block68352.hp865993, r := 377631, t := 568257, hrt := by decide, hc1 := Block68352.hc1865993, hpExp := Block68352.hpExp865993, ht := by decide },
  { original := ⟨68612, by norm_num⟩, p := 865993, hp := Block68352.hp865993, r := 816686, t := 349420, hrt := by decide, hc1 := Block68352.hc1865993, hpExp := Block68352.hpExp865993, ht := by decide },
  { original := ⟨68613, by norm_num⟩, p := 866003, hp := Block68352.hp866003, r := 226192, t := 447630, hrt := by decide, hc1 := Block68352.hc1866003, hpExp := Block68352.hpExp866003, ht := by decide },
  { original := ⟨68614, by norm_num⟩, p := 866011, hp := Block68352.hp866011, r := 378, t := 487058, hrt := by decide, hc1 := Block68352.hc1866011, hpExp := Block68352.hpExp866011, ht := by decide },
  { original := ⟨68615, by norm_num⟩, p := 866011, hp := Block68352.hp866011, r := 11655, t := 504849, hrt := by decide, hc1 := Block68352.hc1866011, hpExp := Block68352.hpExp866011, ht := by decide },
  { original := ⟨68616, by norm_num⟩, p := 866011, hp := Block68352.hp866011, r := 751329, t := 740115, hrt := by decide, hc1 := Block68352.hc1866011, hpExp := Block68352.hpExp866011, ht := by decide },
  { original := ⟨68617, by norm_num⟩, p := 866053, hp := Block68352.hp866053, r := 566717, t := 424502, hrt := by decide, hc1 := Block68352.hc1866053, hpExp := Block68352.hpExp866053, ht := by decide },
  { original := ⟨68618, by norm_num⟩, p := 866083, hp := Block68352.hp866083, r := 708549, t := 825648, hrt := by decide, hc1 := Block68352.hc1866083, hpExp := Block68352.hpExp866083, ht := by decide },
  { original := ⟨68619, by norm_num⟩, p := 866087, hp := Block68352.hp866087, r := 855769, t := 159514, hrt := by decide, hc1 := Block68352.hc1866087, hpExp := Block68352.hpExp866087, ht := by decide },
  { original := ⟨68620, by norm_num⟩, p := 866093, hp := Block68352.hp866093, r := 14020, t := 765866, hrt := by decide, hc1 := Block68352.hc1866093, hpExp := Block68352.hpExp866093, ht := by decide },
  { original := ⟨68621, by norm_num⟩, p := 866093, hp := Block68352.hp866093, r := 163645, t := 428257, hrt := by decide, hc1 := Block68352.hc1866093, hpExp := Block68352.hpExp866093, ht := by decide },
  { original := ⟨68622, by norm_num⟩, p := 866093, hp := Block68352.hp866093, r := 507654, t := 538063, hrt := by decide, hc1 := Block68352.hc1866093, hpExp := Block68352.hpExp866093, ht := by decide },
  { original := ⟨68623, by norm_num⟩, p := 866101, hp := Block68352.hp866101, r := 120273, t := 495743, hrt := by decide, hc1 := Block68352.hc1866101, hpExp := Block68352.hpExp866101, ht := by decide },
  { original := ⟨68624, by norm_num⟩, p := 866123, hp := Block68352.hp866123, r := 726289, t := 790483, hrt := by decide, hc1 := Block68352.hc1866123, hpExp := Block68352.hpExp866123, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime68352 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert68352 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert68352_original : CertSeq 68352 cert68352 := by intro i; fin_cases i <;> rfl

theorem cert68352_rawRoot (i : Fin 256) : rawEval (cert68352 i).p (cert68352 i).r = 0 := by
  exact cert_rawRoot (cert68352 i)

@[simp] theorem prime68352_absNorm (i : Fin 256) :
    (prime68352 i).asIdeal.absNorm = (cert68352 i).p := by
  simp [prime68352]

@[simp] theorem prime68352_inertiaDeg (i : Fin 256) :
    (prime68352 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime68352]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert68352_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert68352_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68352_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime68352_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
