import K28CompactRoot

open Polynomial NumberField IsDedekindDomain
open Elkies28.K28PrimeThree Elkies28.K28RawSegment Elkies28.K28CompactRoot

namespace Elkies28.K28CompactRootSample
noncomputable section

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
theorem hp29 : ¬ 29 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 29 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

def t29_11 : ZMod 29 := 9
theorem ht29_11 : hEval 29 (t29_11) = 0 := by decide
noncomputable def v29_11 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 29 (t29_11) (hp29) (ht29_11)

local instance : Fact (Nat.Prime 31) := ⟨by norm_num⟩
theorem hp31 : ¬ 31 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 31 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

def t31_3 : ZMod 31 := 7
theorem ht31_3 : hEval 31 (t31_3) = 0 := by decide
noncomputable def v31_3 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 31 (t31_3) (hp31) (ht31_3)

local instance : Fact (Nat.Prime 1202507) := ⟨by norm_num⟩
theorem hp1202507 : ¬ 1202507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

def t1202507_1129206 : ZMod 1202507 := 25590
theorem ht1202507_1129206 : hEval 1202507 (t1202507_1129206) = 0 := by decide
noncomputable def v1202507_1129206 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 1202507 (t1202507_1129206) (hp1202507) (ht1202507_1129206)

local instance : Fact (Nat.Prime 1202561) := ⟨by norm_num⟩
theorem hp1202561 : ¬ 1202561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

def t1202561_295137 : ZMod 1202561 := 109003
theorem ht1202561_295137 : hEval 1202561 (t1202561_295137) = 0 := by decide
noncomputable def v1202561_295137 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 1202561 (t1202561_295137) (hp1202561) (ht1202561_295137)

def t1202561_523165 : ZMod 1202561 := 997704
theorem ht1202561_523165 : hEval 1202561 (t1202561_523165) = 0 := by decide
noncomputable def v1202561_523165 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 1202561 (t1202561_523165) (hp1202561) (ht1202561_523165)

def t1202561_761438 : ZMod 1202561 := 95854
theorem ht1202561_761438 : hEval 1202561 (t1202561_761438) = 0 := by decide
noncomputable def v1202561_761438 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 1202561 (t1202561_761438) (hp1202561) (ht1202561_761438)

local instance : Fact (Nat.Prime 1202629) := ⟨by norm_num⟩
theorem hp1202629 : ¬ 1202629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1202629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])

def t1202629_55510 : ZMod 1202629 := 466843
theorem ht1202629_55510 : hEval 1202629 (t1202629_55510) = 0 := by decide
noncomputable def v1202629_55510 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 1202629 (t1202629_55510) (hp1202629) (ht1202629_55510)

def t1202629_100227 : ZMod 1202629 := 1180496
theorem ht1202629_100227 : hEval 1202629 (t1202629_100227) = 0 := by decide
noncomputable def v1202629_100227 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 1202629 (t1202629_100227) (hp1202629) (ht1202629_100227)

def t1202629_838091 : ZMod 1202629 := 757919
theorem ht1202629_838091 : hEval 1202629 (t1202629_838091) = 0 := by decide
noncomputable def v1202629_838091 : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfRoot 1202629 (t1202629_838091) (hp1202629) (ht1202629_838091)

#print axioms Elkies28.K28CompactRoot.linear_mem_monicFactorsMod
#print axioms Elkies28.K28CompactRoot.primeOfRoot_inertiaDeg
#print axioms Elkies28.K28CompactRoot.primeOfRoot_absNorm
end
end Elkies28.K28CompactRootSample
