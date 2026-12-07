import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R075
import roots.K28R076
import roots.K28R077

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G026
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem075 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C075.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem076 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C076.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem077 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C077.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row136148
local instance : Fact (Nat.Prime 164117) := ⟨Elkies28.K28R075.datum047.prime⟩
noncomputable def split : SplitData 164117 where
  t0 := Elkies28.K28R075.datum047.translatedRoot
  t1 := Elkies28.K28R075.datum048.translatedRoot
  t2 := Elkies28.K28R075.datum049.translatedRoot
  exponent := Elkies28.K28R075.datum047.exponent
  root0 := Elkies28.K28R075.datum047.root
  root1 := Elkies28.K28R075.datum048.root
  root2 := Elkies28.K28R075.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15064, by decide⟩ ⟨15065, by decide⟩ ⟨15066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136148) = [(15064, 2), (15065, 2), (15066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum047 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum048 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum049 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum047 (mem075 Elkies28.K28R075.datum047 hm0) ⟨15064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum048 (mem075 Elkies28.K28R075.datum048 hm1) ⟨15065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum049 (mem075 Elkies28.K28R075.datum049 hm2) ⟨15066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136148

namespace Row136149
local instance : Fact (Nat.Prime 164201) := ⟨Elkies28.K28R075.datum053.prime⟩
noncomputable def split : SplitData 164201 where
  t0 := Elkies28.K28R075.datum053.translatedRoot
  t1 := Elkies28.K28R075.datum054.translatedRoot
  t2 := Elkies28.K28R075.datum055.translatedRoot
  exponent := Elkies28.K28R075.datum053.exponent
  root0 := Elkies28.K28R075.datum053.root
  root1 := Elkies28.K28R075.datum054.root
  root2 := Elkies28.K28R075.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15070, by decide⟩ ⟨15071, by decide⟩ ⟨15072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136149) = [(15070, 2), (15071, 2), (15072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum053 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum054 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum055 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum053 (mem075 Elkies28.K28R075.datum053 hm0) ⟨15070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum054 (mem075 Elkies28.K28R075.datum054 hm1) ⟨15071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum055 (mem075 Elkies28.K28R075.datum055 hm2) ⟨15072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136149

namespace Row136150
local instance : Fact (Nat.Prime 164279) := ⟨Elkies28.K28R075.datum059.prime⟩
noncomputable def split : SplitData 164279 where
  t0 := Elkies28.K28R075.datum059.translatedRoot
  t1 := Elkies28.K28R075.datum060.translatedRoot
  t2 := Elkies28.K28R075.datum061.translatedRoot
  exponent := Elkies28.K28R075.datum059.exponent
  root0 := Elkies28.K28R075.datum059.root
  root1 := Elkies28.K28R075.datum060.root
  root2 := Elkies28.K28R075.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15076, by decide⟩ ⟨15077, by decide⟩ ⟨15078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136150) = [(15076, 2), (15077, 2), (15078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum059 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum060 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum061 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum059 (mem075 Elkies28.K28R075.datum059 hm0) ⟨15076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum060 (mem075 Elkies28.K28R075.datum060 hm1) ⟨15077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum061 (mem075 Elkies28.K28R075.datum061 hm2) ⟨15078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136150

namespace Row136151
local instance : Fact (Nat.Prime 164321) := ⟨Elkies28.K28R075.datum064.prime⟩
noncomputable def split : SplitData 164321 where
  t0 := Elkies28.K28R075.datum064.translatedRoot
  t1 := Elkies28.K28R075.datum065.translatedRoot
  t2 := Elkies28.K28R075.datum066.translatedRoot
  exponent := Elkies28.K28R075.datum064.exponent
  root0 := Elkies28.K28R075.datum064.root
  root1 := Elkies28.K28R075.datum065.root
  root2 := Elkies28.K28R075.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15081, by decide⟩ ⟨15082, by decide⟩ ⟨15083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136151) = [(15081, 2), (15082, 2), (15083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum064 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum065 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum066 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum064 (mem075 Elkies28.K28R075.datum064 hm0) ⟨15081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum065 (mem075 Elkies28.K28R075.datum065 hm1) ⟨15082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum066 (mem075 Elkies28.K28R075.datum066 hm2) ⟨15083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136151

namespace Row136152
local instance : Fact (Nat.Prime 164341) := ⟨Elkies28.K28R075.datum067.prime⟩
noncomputable def split : SplitData 164341 where
  t0 := Elkies28.K28R075.datum067.translatedRoot
  t1 := Elkies28.K28R075.datum068.translatedRoot
  t2 := Elkies28.K28R075.datum069.translatedRoot
  exponent := Elkies28.K28R075.datum067.exponent
  root0 := Elkies28.K28R075.datum067.root
  root1 := Elkies28.K28R075.datum068.root
  root2 := Elkies28.K28R075.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15084, by decide⟩ ⟨15085, by decide⟩ ⟨15086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136152) = [(15084, 2), (15085, 2), (15086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum067 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum068 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum069 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum067 (mem075 Elkies28.K28R075.datum067 hm0) ⟨15084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum068 (mem075 Elkies28.K28R075.datum068 hm1) ⟨15085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum069 (mem075 Elkies28.K28R075.datum069 hm2) ⟨15086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136152

namespace Row136153
local instance : Fact (Nat.Prime 164443) := ⟨Elkies28.K28R075.datum074.prime⟩
noncomputable def split : SplitData 164443 where
  t0 := Elkies28.K28R075.datum074.translatedRoot
  t1 := Elkies28.K28R075.datum075.translatedRoot
  t2 := Elkies28.K28R075.datum076.translatedRoot
  exponent := Elkies28.K28R075.datum074.exponent
  root0 := Elkies28.K28R075.datum074.root
  root1 := Elkies28.K28R075.datum075.root
  root2 := Elkies28.K28R075.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15091, by decide⟩ ⟨15092, by decide⟩ ⟨15093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136153) = [(15091, 2), (15092, 2), (15093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum074 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum075 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum076 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum074 (mem075 Elkies28.K28R075.datum074 hm0) ⟨15091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum075 (mem075 Elkies28.K28R075.datum075 hm1) ⟨15092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum076 (mem075 Elkies28.K28R075.datum076 hm2) ⟨15093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136153

namespace Row136154
local instance : Fact (Nat.Prime 164513) := ⟨Elkies28.K28R075.datum078.prime⟩
noncomputable def split : SplitData 164513 where
  t0 := Elkies28.K28R075.datum078.translatedRoot
  t1 := Elkies28.K28R075.datum079.translatedRoot
  t2 := Elkies28.K28R075.datum080.translatedRoot
  exponent := Elkies28.K28R075.datum078.exponent
  root0 := Elkies28.K28R075.datum078.root
  root1 := Elkies28.K28R075.datum079.root
  root2 := Elkies28.K28R075.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15095, by decide⟩ ⟨15096, by decide⟩ ⟨15097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136154) = [(15095, 2), (15096, 2), (15097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum078 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum079 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum080 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum078 (mem075 Elkies28.K28R075.datum078 hm0) ⟨15095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum079 (mem075 Elkies28.K28R075.datum079 hm1) ⟨15096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum080 (mem075 Elkies28.K28R075.datum080 hm2) ⟨15097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136154

namespace Row136155
local instance : Fact (Nat.Prime 164599) := ⟨Elkies28.K28R075.datum083.prime⟩
noncomputable def split : SplitData 164599 where
  t0 := Elkies28.K28R075.datum083.translatedRoot
  t1 := Elkies28.K28R075.datum084.translatedRoot
  t2 := Elkies28.K28R075.datum085.translatedRoot
  exponent := Elkies28.K28R075.datum083.exponent
  root0 := Elkies28.K28R075.datum083.root
  root1 := Elkies28.K28R075.datum084.root
  root2 := Elkies28.K28R075.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15100, by decide⟩ ⟨15101, by decide⟩ ⟨15102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136155) = [(15100, 2), (15101, 2), (15102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum083 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum084 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum085 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum083 (mem075 Elkies28.K28R075.datum083 hm0) ⟨15100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum084 (mem075 Elkies28.K28R075.datum084 hm1) ⟨15101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum085 (mem075 Elkies28.K28R075.datum085 hm2) ⟨15102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136155

namespace Row136156
local instance : Fact (Nat.Prime 164837) := ⟨Elkies28.K28R075.datum098.prime⟩
noncomputable def split : SplitData 164837 where
  t0 := Elkies28.K28R075.datum098.translatedRoot
  t1 := Elkies28.K28R075.datum099.translatedRoot
  t2 := Elkies28.K28R075.datum100.translatedRoot
  exponent := Elkies28.K28R075.datum098.exponent
  root0 := Elkies28.K28R075.datum098.root
  root1 := Elkies28.K28R075.datum099.root
  root2 := Elkies28.K28R075.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15115, by decide⟩ ⟨15116, by decide⟩ ⟨15117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136156) = [(15115, 2), (15116, 2), (15117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum098 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum099 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum100 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum098 (mem075 Elkies28.K28R075.datum098 hm0) ⟨15115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum099 (mem075 Elkies28.K28R075.datum099 hm1) ⟨15116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum100 (mem075 Elkies28.K28R075.datum100 hm2) ⟨15117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136156

namespace Row136157
local instance : Fact (Nat.Prime 164881) := ⟨Elkies28.K28R075.datum102.prime⟩
noncomputable def split : SplitData 164881 where
  t0 := Elkies28.K28R075.datum102.translatedRoot
  t1 := Elkies28.K28R075.datum103.translatedRoot
  t2 := Elkies28.K28R075.datum104.translatedRoot
  exponent := Elkies28.K28R075.datum102.exponent
  root0 := Elkies28.K28R075.datum102.root
  root1 := Elkies28.K28R075.datum103.root
  root2 := Elkies28.K28R075.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15119, by decide⟩ ⟨15120, by decide⟩ ⟨15121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136157) = [(15119, 2), (15120, 2), (15121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum102 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum103 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum104 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum102 (mem075 Elkies28.K28R075.datum102 hm0) ⟨15119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum103 (mem075 Elkies28.K28R075.datum103 hm1) ⟨15120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum104 (mem075 Elkies28.K28R075.datum104 hm2) ⟨15121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136157

namespace Row136158
local instance : Fact (Nat.Prime 164911) := ⟨Elkies28.K28R075.datum105.prime⟩
noncomputable def split : SplitData 164911 where
  t0 := Elkies28.K28R075.datum105.translatedRoot
  t1 := Elkies28.K28R075.datum106.translatedRoot
  t2 := Elkies28.K28R075.datum107.translatedRoot
  exponent := Elkies28.K28R075.datum105.exponent
  root0 := Elkies28.K28R075.datum105.root
  root1 := Elkies28.K28R075.datum106.root
  root2 := Elkies28.K28R075.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15122, by decide⟩ ⟨15123, by decide⟩ ⟨15124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136158) = [(15122, 2), (15123, 2), (15124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum105 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum106 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum107 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum105 (mem075 Elkies28.K28R075.datum105 hm0) ⟨15122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum106 (mem075 Elkies28.K28R075.datum106 hm1) ⟨15123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum107 (mem075 Elkies28.K28R075.datum107 hm2) ⟨15124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136158

namespace Row136159
local instance : Fact (Nat.Prime 164987) := ⟨Elkies28.K28R075.datum110.prime⟩
noncomputable def split : SplitData 164987 where
  t0 := Elkies28.K28R075.datum110.translatedRoot
  t1 := Elkies28.K28R075.datum111.translatedRoot
  t2 := Elkies28.K28R075.datum112.translatedRoot
  exponent := Elkies28.K28R075.datum110.exponent
  root0 := Elkies28.K28R075.datum110.root
  root1 := Elkies28.K28R075.datum111.root
  root2 := Elkies28.K28R075.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15127, by decide⟩ ⟨15128, by decide⟩ ⟨15129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136159) = [(15127, 2), (15128, 2), (15129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum110 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum111 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum112 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum110 (mem075 Elkies28.K28R075.datum110 hm0) ⟨15127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum111 (mem075 Elkies28.K28R075.datum111 hm1) ⟨15128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum112 (mem075 Elkies28.K28R075.datum112 hm2) ⟨15129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136159

namespace Row136160
local instance : Fact (Nat.Prime 165133) := ⟨Elkies28.K28R075.datum118.prime⟩
noncomputable def split : SplitData 165133 where
  t0 := Elkies28.K28R075.datum118.translatedRoot
  t1 := Elkies28.K28R075.datum119.translatedRoot
  t2 := Elkies28.K28R075.datum120.translatedRoot
  exponent := Elkies28.K28R075.datum118.exponent
  root0 := Elkies28.K28R075.datum118.root
  root1 := Elkies28.K28R075.datum119.root
  root2 := Elkies28.K28R075.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15135, by decide⟩ ⟨15136, by decide⟩ ⟨15137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136160) = [(15135, 2), (15136, 2), (15137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum118 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum119 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum120 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum118 (mem075 Elkies28.K28R075.datum118 hm0) ⟨15135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum119 (mem075 Elkies28.K28R075.datum119 hm1) ⟨15136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum120 (mem075 Elkies28.K28R075.datum120 hm2) ⟨15137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136160

namespace Row136161
local instance : Fact (Nat.Prime 165229) := ⟨Elkies28.K28R075.datum124.prime⟩
noncomputable def split : SplitData 165229 where
  t0 := Elkies28.K28R075.datum124.translatedRoot
  t1 := Elkies28.K28R075.datum125.translatedRoot
  t2 := Elkies28.K28R075.datum126.translatedRoot
  exponent := Elkies28.K28R075.datum124.exponent
  root0 := Elkies28.K28R075.datum124.root
  root1 := Elkies28.K28R075.datum125.root
  root2 := Elkies28.K28R075.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15141, by decide⟩ ⟨15142, by decide⟩ ⟨15143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136161) = [(15141, 2), (15142, 2), (15143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum124 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum125 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum126 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum124 (mem075 Elkies28.K28R075.datum124 hm0) ⟨15141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum125 (mem075 Elkies28.K28R075.datum125 hm1) ⟨15142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum126 (mem075 Elkies28.K28R075.datum126 hm2) ⟨15143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136161

namespace Row136162
local instance : Fact (Nat.Prime 165293) := ⟨Elkies28.K28R075.datum129.prime⟩
noncomputable def split : SplitData 165293 where
  t0 := Elkies28.K28R075.datum129.translatedRoot
  t1 := Elkies28.K28R075.datum130.translatedRoot
  t2 := Elkies28.K28R075.datum131.translatedRoot
  exponent := Elkies28.K28R075.datum129.exponent
  root0 := Elkies28.K28R075.datum129.root
  root1 := Elkies28.K28R075.datum130.root
  root2 := Elkies28.K28R075.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15146, by decide⟩ ⟨15147, by decide⟩ ⟨15148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136162) = [(15146, 2), (15147, 2), (15148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum129 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum130 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum131 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum129 (mem075 Elkies28.K28R075.datum129 hm0) ⟨15146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum130 (mem075 Elkies28.K28R075.datum130 hm1) ⟨15147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum131 (mem075 Elkies28.K28R075.datum131 hm2) ⟨15148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136162

namespace Row136163
local instance : Fact (Nat.Prime 165383) := ⟨Elkies28.K28R075.datum133.prime⟩
noncomputable def split : SplitData 165383 where
  t0 := Elkies28.K28R075.datum133.translatedRoot
  t1 := Elkies28.K28R075.datum134.translatedRoot
  t2 := Elkies28.K28R075.datum135.translatedRoot
  exponent := Elkies28.K28R075.datum133.exponent
  root0 := Elkies28.K28R075.datum133.root
  root1 := Elkies28.K28R075.datum134.root
  root2 := Elkies28.K28R075.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15150, by decide⟩ ⟨15151, by decide⟩ ⟨15152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136163) = [(15150, 2), (15151, 2), (15152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum133 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum134 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum135 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum133 (mem075 Elkies28.K28R075.datum133 hm0) ⟨15150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum134 (mem075 Elkies28.K28R075.datum134 hm1) ⟨15151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum135 (mem075 Elkies28.K28R075.datum135 hm2) ⟨15152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136163

namespace Row136164
local instance : Fact (Nat.Prime 165391) := ⟨Elkies28.K28R075.datum136.prime⟩
noncomputable def split : SplitData 165391 where
  t0 := Elkies28.K28R075.datum136.translatedRoot
  t1 := Elkies28.K28R075.datum137.translatedRoot
  t2 := Elkies28.K28R075.datum138.translatedRoot
  exponent := Elkies28.K28R075.datum136.exponent
  root0 := Elkies28.K28R075.datum136.root
  root1 := Elkies28.K28R075.datum137.root
  root2 := Elkies28.K28R075.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15153, by decide⟩ ⟨15154, by decide⟩ ⟨15155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136164) = [(15153, 2), (15154, 2), (15155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum136 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum137 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum138 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum136 (mem075 Elkies28.K28R075.datum136 hm0) ⟨15153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum137 (mem075 Elkies28.K28R075.datum137 hm1) ⟨15154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum138 (mem075 Elkies28.K28R075.datum138 hm2) ⟨15155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136164

namespace Row136165
local instance : Fact (Nat.Prime 165443) := ⟨Elkies28.K28R075.datum141.prime⟩
noncomputable def split : SplitData 165443 where
  t0 := Elkies28.K28R075.datum141.translatedRoot
  t1 := Elkies28.K28R075.datum142.translatedRoot
  t2 := Elkies28.K28R075.datum143.translatedRoot
  exponent := Elkies28.K28R075.datum141.exponent
  root0 := Elkies28.K28R075.datum141.root
  root1 := Elkies28.K28R075.datum142.root
  root2 := Elkies28.K28R075.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15158, by decide⟩ ⟨15159, by decide⟩ ⟨15160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136165) = [(15158, 2), (15159, 2), (15160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum141 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum142 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum143 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum141 (mem075 Elkies28.K28R075.datum141 hm0) ⟨15158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum142 (mem075 Elkies28.K28R075.datum142 hm1) ⟨15159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum143 (mem075 Elkies28.K28R075.datum143 hm2) ⟨15160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136165

namespace Row136166
local instance : Fact (Nat.Prime 165523) := ⟨Elkies28.K28R075.datum150.prime⟩
noncomputable def split : SplitData 165523 where
  t0 := Elkies28.K28R075.datum150.translatedRoot
  t1 := Elkies28.K28R075.datum151.translatedRoot
  t2 := Elkies28.K28R075.datum152.translatedRoot
  exponent := Elkies28.K28R075.datum150.exponent
  root0 := Elkies28.K28R075.datum150.root
  root1 := Elkies28.K28R075.datum151.root
  root2 := Elkies28.K28R075.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15167, by decide⟩ ⟨15168, by decide⟩ ⟨15169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136166) = [(15167, 2), (15168, 2), (15169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum150 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum151 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum152 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum150 (mem075 Elkies28.K28R075.datum150 hm0) ⟨15167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum151 (mem075 Elkies28.K28R075.datum151 hm1) ⟨15168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum152 (mem075 Elkies28.K28R075.datum152 hm2) ⟨15169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136166

namespace Row136167
local instance : Fact (Nat.Prime 165533) := ⟨Elkies28.K28R075.datum153.prime⟩
noncomputable def split : SplitData 165533 where
  t0 := Elkies28.K28R075.datum153.translatedRoot
  t1 := Elkies28.K28R075.datum154.translatedRoot
  t2 := Elkies28.K28R075.datum155.translatedRoot
  exponent := Elkies28.K28R075.datum153.exponent
  root0 := Elkies28.K28R075.datum153.root
  root1 := Elkies28.K28R075.datum154.root
  root2 := Elkies28.K28R075.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15170, by decide⟩ ⟨15171, by decide⟩ ⟨15172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136167) = [(15170, 2), (15171, 2), (15172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum153 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum154 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum155 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum153 (mem075 Elkies28.K28R075.datum153 hm0) ⟨15170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum154 (mem075 Elkies28.K28R075.datum154 hm1) ⟨15171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum155 (mem075 Elkies28.K28R075.datum155 hm2) ⟨15172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136167

namespace Row136168
local instance : Fact (Nat.Prime 165541) := ⟨Elkies28.K28R075.datum156.prime⟩
noncomputable def split : SplitData 165541 where
  t0 := Elkies28.K28R075.datum156.translatedRoot
  t1 := Elkies28.K28R075.datum157.translatedRoot
  t2 := Elkies28.K28R075.datum158.translatedRoot
  exponent := Elkies28.K28R075.datum156.exponent
  root0 := Elkies28.K28R075.datum156.root
  root1 := Elkies28.K28R075.datum157.root
  root2 := Elkies28.K28R075.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15173, by decide⟩ ⟨15174, by decide⟩ ⟨15175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136168) = [(15173, 2), (15174, 2), (15175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum156 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum157 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum158 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum156 (mem075 Elkies28.K28R075.datum156 hm0) ⟨15173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum157 (mem075 Elkies28.K28R075.datum157 hm1) ⟨15174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum158 (mem075 Elkies28.K28R075.datum158 hm2) ⟨15175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136168

namespace Row136169
local instance : Fact (Nat.Prime 165551) := ⟨Elkies28.K28R075.datum159.prime⟩
noncomputable def split : SplitData 165551 where
  t0 := Elkies28.K28R075.datum159.translatedRoot
  t1 := Elkies28.K28R075.datum160.translatedRoot
  t2 := Elkies28.K28R075.datum161.translatedRoot
  exponent := Elkies28.K28R075.datum159.exponent
  root0 := Elkies28.K28R075.datum159.root
  root1 := Elkies28.K28R075.datum160.root
  root2 := Elkies28.K28R075.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15176, by decide⟩ ⟨15177, by decide⟩ ⟨15178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136169) = [(15176, 2), (15177, 2), (15178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum159 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum160 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum161 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum159 (mem075 Elkies28.K28R075.datum159 hm0) ⟨15176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum160 (mem075 Elkies28.K28R075.datum160 hm1) ⟨15177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum161 (mem075 Elkies28.K28R075.datum161 hm2) ⟨15178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136169

namespace Row136170
local instance : Fact (Nat.Prime 165559) := ⟨Elkies28.K28R075.datum163.prime⟩
noncomputable def split : SplitData 165559 where
  t0 := Elkies28.K28R075.datum163.translatedRoot
  t1 := Elkies28.K28R075.datum164.translatedRoot
  t2 := Elkies28.K28R075.datum165.translatedRoot
  exponent := Elkies28.K28R075.datum163.exponent
  root0 := Elkies28.K28R075.datum163.root
  root1 := Elkies28.K28R075.datum164.root
  root2 := Elkies28.K28R075.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15180, by decide⟩ ⟨15181, by decide⟩ ⟨15182, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136170) = [(15180, 2), (15181, 2), (15182, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum163 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum164 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum165 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum163 (mem075 Elkies28.K28R075.datum163 hm0) ⟨15180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum164 (mem075 Elkies28.K28R075.datum164 hm1) ⟨15181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum165 (mem075 Elkies28.K28R075.datum165 hm2) ⟨15182, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136170

namespace Row136171
local instance : Fact (Nat.Prime 165589) := ⟨Elkies28.K28R075.datum168.prime⟩
noncomputable def split : SplitData 165589 where
  t0 := Elkies28.K28R075.datum168.translatedRoot
  t1 := Elkies28.K28R075.datum169.translatedRoot
  t2 := Elkies28.K28R075.datum170.translatedRoot
  exponent := Elkies28.K28R075.datum168.exponent
  root0 := Elkies28.K28R075.datum168.root
  root1 := Elkies28.K28R075.datum169.root
  root2 := Elkies28.K28R075.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15185, by decide⟩ ⟨15186, by decide⟩ ⟨15187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136171) = [(15185, 2), (15186, 2), (15187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum168 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum169 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum170 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum168 (mem075 Elkies28.K28R075.datum168 hm0) ⟨15185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum169 (mem075 Elkies28.K28R075.datum169 hm1) ⟨15186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum170 (mem075 Elkies28.K28R075.datum170 hm2) ⟨15187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136171

namespace Row136172
local instance : Fact (Nat.Prime 165611) := ⟨Elkies28.K28R075.datum171.prime⟩
noncomputable def split : SplitData 165611 where
  t0 := Elkies28.K28R075.datum171.translatedRoot
  t1 := Elkies28.K28R075.datum172.translatedRoot
  t2 := Elkies28.K28R075.datum173.translatedRoot
  exponent := Elkies28.K28R075.datum171.exponent
  root0 := Elkies28.K28R075.datum171.root
  root1 := Elkies28.K28R075.datum172.root
  root2 := Elkies28.K28R075.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15188, by decide⟩ ⟨15189, by decide⟩ ⟨15190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136172) = [(15188, 2), (15189, 2), (15190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum171 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum172 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum173 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum171 (mem075 Elkies28.K28R075.datum171 hm0) ⟨15188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum172 (mem075 Elkies28.K28R075.datum172 hm1) ⟨15189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum173 (mem075 Elkies28.K28R075.datum173 hm2) ⟨15190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136172

namespace Row136173
local instance : Fact (Nat.Prime 165673) := ⟨Elkies28.K28R075.datum177.prime⟩
noncomputable def split : SplitData 165673 where
  t0 := Elkies28.K28R075.datum177.translatedRoot
  t1 := Elkies28.K28R075.datum178.translatedRoot
  t2 := Elkies28.K28R075.datum179.translatedRoot
  exponent := Elkies28.K28R075.datum177.exponent
  root0 := Elkies28.K28R075.datum177.root
  root1 := Elkies28.K28R075.datum178.root
  root2 := Elkies28.K28R075.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15194, by decide⟩ ⟨15195, by decide⟩ ⟨15196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136173) = [(15194, 2), (15195, 2), (15196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum177 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum178 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum179 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum177 (mem075 Elkies28.K28R075.datum177 hm0) ⟨15194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum178 (mem075 Elkies28.K28R075.datum178 hm1) ⟨15195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum179 (mem075 Elkies28.K28R075.datum179 hm2) ⟨15196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136173

namespace Row136174
local instance : Fact (Nat.Prime 165703) := ⟨Elkies28.K28R075.datum181.prime⟩
noncomputable def split : SplitData 165703 where
  t0 := Elkies28.K28R075.datum181.translatedRoot
  t1 := Elkies28.K28R075.datum182.translatedRoot
  t2 := Elkies28.K28R075.datum183.translatedRoot
  exponent := Elkies28.K28R075.datum181.exponent
  root0 := Elkies28.K28R075.datum181.root
  root1 := Elkies28.K28R075.datum182.root
  root2 := Elkies28.K28R075.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15198, by decide⟩ ⟨15199, by decide⟩ ⟨15200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136174) = [(15198, 2), (15199, 2), (15200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum181 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum182 ∈ Elkies28.K28C075.rawData := by simp [Elkies28.K28C075.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum183 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum181 (mem075 Elkies28.K28R075.datum181 hm0) ⟨15198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum182 (mem075 Elkies28.K28R075.datum182 hm1) ⟨15199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum183 (mem076 Elkies28.K28R075.datum183 hm2) ⟨15200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136174

namespace Row136175
local instance : Fact (Nat.Prime 165749) := ⟨Elkies28.K28R075.datum188.prime⟩
noncomputable def split : SplitData 165749 where
  t0 := Elkies28.K28R075.datum188.translatedRoot
  t1 := Elkies28.K28R075.datum189.translatedRoot
  t2 := Elkies28.K28R075.datum190.translatedRoot
  exponent := Elkies28.K28R075.datum188.exponent
  root0 := Elkies28.K28R075.datum188.root
  root1 := Elkies28.K28R075.datum189.root
  root2 := Elkies28.K28R075.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15205, by decide⟩ ⟨15206, by decide⟩ ⟨15207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136175) = [(15205, 2), (15206, 2), (15207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum188 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum189 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum190 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum188 (mem076 Elkies28.K28R075.datum188 hm0) ⟨15205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum189 (mem076 Elkies28.K28R075.datum189 hm1) ⟨15206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum190 (mem076 Elkies28.K28R075.datum190 hm2) ⟨15207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136175

namespace Row136176
local instance : Fact (Nat.Prime 165779) := ⟨Elkies28.K28R075.datum191.prime⟩
noncomputable def split : SplitData 165779 where
  t0 := Elkies28.K28R075.datum191.translatedRoot
  t1 := Elkies28.K28R075.datum192.translatedRoot
  t2 := Elkies28.K28R075.datum193.translatedRoot
  exponent := Elkies28.K28R075.datum191.exponent
  root0 := Elkies28.K28R075.datum191.root
  root1 := Elkies28.K28R075.datum192.root
  root2 := Elkies28.K28R075.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15208, by decide⟩ ⟨15209, by decide⟩ ⟨15210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136176) = [(15208, 2), (15209, 2), (15210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum191 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum192 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum193 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum191 (mem076 Elkies28.K28R075.datum191 hm0) ⟨15208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum192 (mem076 Elkies28.K28R075.datum192 hm1) ⟨15209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum193 (mem076 Elkies28.K28R075.datum193 hm2) ⟨15210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136176

namespace Row136177
local instance : Fact (Nat.Prime 165883) := ⟨Elkies28.K28R075.datum197.prime⟩
noncomputable def split : SplitData 165883 where
  t0 := Elkies28.K28R075.datum197.translatedRoot
  t1 := Elkies28.K28R075.datum198.translatedRoot
  t2 := Elkies28.K28R075.datum199.translatedRoot
  exponent := Elkies28.K28R075.datum197.exponent
  root0 := Elkies28.K28R075.datum197.root
  root1 := Elkies28.K28R075.datum198.root
  root2 := Elkies28.K28R075.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15214, by decide⟩ ⟨15215, by decide⟩ ⟨15216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136177) = [(15214, 2), (15215, 2), (15216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum197 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum198 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R075.datum199 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R075.datum197 (mem076 Elkies28.K28R075.datum197 hm0) ⟨15214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum198 (mem076 Elkies28.K28R075.datum198 hm1) ⟨15215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R075.datum199 (mem076 Elkies28.K28R075.datum199 hm2) ⟨15216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136177

namespace Row136178
local instance : Fact (Nat.Prime 165887) := ⟨Elkies28.K28R076.datum000.prime⟩
noncomputable def split : SplitData 165887 where
  t0 := Elkies28.K28R076.datum000.translatedRoot
  t1 := Elkies28.K28R076.datum001.translatedRoot
  t2 := Elkies28.K28R076.datum002.translatedRoot
  exponent := Elkies28.K28R076.datum000.exponent
  root0 := Elkies28.K28R076.datum000.root
  root1 := Elkies28.K28R076.datum001.root
  root2 := Elkies28.K28R076.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15217, by decide⟩ ⟨15218, by decide⟩ ⟨15219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136178) = [(15217, 2), (15218, 2), (15219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum000 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum001 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum002 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum000 (mem076 Elkies28.K28R076.datum000 hm0) ⟨15217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum001 (mem076 Elkies28.K28R076.datum001 hm1) ⟨15218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum002 (mem076 Elkies28.K28R076.datum002 hm2) ⟨15219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136178

namespace Row136179
local instance : Fact (Nat.Prime 166013) := ⟨Elkies28.K28R076.datum007.prime⟩
noncomputable def split : SplitData 166013 where
  t0 := Elkies28.K28R076.datum007.translatedRoot
  t1 := Elkies28.K28R076.datum008.translatedRoot
  t2 := Elkies28.K28R076.datum009.translatedRoot
  exponent := Elkies28.K28R076.datum007.exponent
  root0 := Elkies28.K28R076.datum007.root
  root1 := Elkies28.K28R076.datum008.root
  root2 := Elkies28.K28R076.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15224, by decide⟩ ⟨15225, by decide⟩ ⟨15226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136179) = [(15224, 2), (15225, 2), (15226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum007 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum008 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum009 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum007 (mem076 Elkies28.K28R076.datum007 hm0) ⟨15224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum008 (mem076 Elkies28.K28R076.datum008 hm1) ⟨15225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum009 (mem076 Elkies28.K28R076.datum009 hm2) ⟨15226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136179

namespace Row136180
local instance : Fact (Nat.Prime 166147) := ⟨Elkies28.K28R076.datum015.prime⟩
noncomputable def split : SplitData 166147 where
  t0 := Elkies28.K28R076.datum015.translatedRoot
  t1 := Elkies28.K28R076.datum016.translatedRoot
  t2 := Elkies28.K28R076.datum017.translatedRoot
  exponent := Elkies28.K28R076.datum015.exponent
  root0 := Elkies28.K28R076.datum015.root
  root1 := Elkies28.K28R076.datum016.root
  root2 := Elkies28.K28R076.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15232, by decide⟩ ⟨15233, by decide⟩ ⟨15234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136180) = [(15232, 2), (15233, 2), (15234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum015 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum016 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum017 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum015 (mem076 Elkies28.K28R076.datum015 hm0) ⟨15232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum016 (mem076 Elkies28.K28R076.datum016 hm1) ⟨15233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum017 (mem076 Elkies28.K28R076.datum017 hm2) ⟨15234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136180

namespace Row136181
local instance : Fact (Nat.Prime 166151) := ⟨Elkies28.K28R076.datum018.prime⟩
noncomputable def split : SplitData 166151 where
  t0 := Elkies28.K28R076.datum018.translatedRoot
  t1 := Elkies28.K28R076.datum019.translatedRoot
  t2 := Elkies28.K28R076.datum020.translatedRoot
  exponent := Elkies28.K28R076.datum018.exponent
  root0 := Elkies28.K28R076.datum018.root
  root1 := Elkies28.K28R076.datum019.root
  root2 := Elkies28.K28R076.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15235, by decide⟩ ⟨15236, by decide⟩ ⟨15237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136181) = [(15235, 2), (15236, 2), (15237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum018 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum019 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum020 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum018 (mem076 Elkies28.K28R076.datum018 hm0) ⟨15235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum019 (mem076 Elkies28.K28R076.datum019 hm1) ⟨15236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum020 (mem076 Elkies28.K28R076.datum020 hm2) ⟨15237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136181

namespace Row136182
local instance : Fact (Nat.Prime 166183) := ⟨Elkies28.K28R076.datum022.prime⟩
noncomputable def split : SplitData 166183 where
  t0 := Elkies28.K28R076.datum022.translatedRoot
  t1 := Elkies28.K28R076.datum023.translatedRoot
  t2 := Elkies28.K28R076.datum024.translatedRoot
  exponent := Elkies28.K28R076.datum022.exponent
  root0 := Elkies28.K28R076.datum022.root
  root1 := Elkies28.K28R076.datum023.root
  root2 := Elkies28.K28R076.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15239, by decide⟩ ⟨15240, by decide⟩ ⟨15241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136182) = [(15239, 2), (15240, 2), (15241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum022 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum023 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum024 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum022 (mem076 Elkies28.K28R076.datum022 hm0) ⟨15239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum023 (mem076 Elkies28.K28R076.datum023 hm1) ⟨15240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum024 (mem076 Elkies28.K28R076.datum024 hm2) ⟨15241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136182

namespace Row136183
local instance : Fact (Nat.Prime 166237) := ⟨Elkies28.K28R076.datum026.prime⟩
noncomputable def split : SplitData 166237 where
  t0 := Elkies28.K28R076.datum026.translatedRoot
  t1 := Elkies28.K28R076.datum027.translatedRoot
  t2 := Elkies28.K28R076.datum028.translatedRoot
  exponent := Elkies28.K28R076.datum026.exponent
  root0 := Elkies28.K28R076.datum026.root
  root1 := Elkies28.K28R076.datum027.root
  root2 := Elkies28.K28R076.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15243, by decide⟩ ⟨15244, by decide⟩ ⟨15245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136183) = [(15243, 2), (15244, 2), (15245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum026 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum027 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum028 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum026 (mem076 Elkies28.K28R076.datum026 hm0) ⟨15243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum027 (mem076 Elkies28.K28R076.datum027 hm1) ⟨15244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum028 (mem076 Elkies28.K28R076.datum028 hm2) ⟨15245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136183

namespace Row136184
local instance : Fact (Nat.Prime 166273) := ⟨Elkies28.K28R076.datum030.prime⟩
noncomputable def split : SplitData 166273 where
  t0 := Elkies28.K28R076.datum030.translatedRoot
  t1 := Elkies28.K28R076.datum031.translatedRoot
  t2 := Elkies28.K28R076.datum032.translatedRoot
  exponent := Elkies28.K28R076.datum030.exponent
  root0 := Elkies28.K28R076.datum030.root
  root1 := Elkies28.K28R076.datum031.root
  root2 := Elkies28.K28R076.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15247, by decide⟩ ⟨15248, by decide⟩ ⟨15249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136184) = [(15247, 2), (15248, 2), (15249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum030 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum031 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum032 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum030 (mem076 Elkies28.K28R076.datum030 hm0) ⟨15247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum031 (mem076 Elkies28.K28R076.datum031 hm1) ⟨15248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum032 (mem076 Elkies28.K28R076.datum032 hm2) ⟨15249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136184

namespace Row136185
local instance : Fact (Nat.Prime 166319) := ⟨Elkies28.K28R076.datum036.prime⟩
noncomputable def split : SplitData 166319 where
  t0 := Elkies28.K28R076.datum036.translatedRoot
  t1 := Elkies28.K28R076.datum037.translatedRoot
  t2 := Elkies28.K28R076.datum038.translatedRoot
  exponent := Elkies28.K28R076.datum036.exponent
  root0 := Elkies28.K28R076.datum036.root
  root1 := Elkies28.K28R076.datum037.root
  root2 := Elkies28.K28R076.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15253, by decide⟩ ⟨15254, by decide⟩ ⟨15255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136185) = [(15253, 2), (15254, 2), (15255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum036 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum037 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum038 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum036 (mem076 Elkies28.K28R076.datum036 hm0) ⟨15253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum037 (mem076 Elkies28.K28R076.datum037 hm1) ⟨15254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum038 (mem076 Elkies28.K28R076.datum038 hm2) ⟨15255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136185

namespace Row136186
local instance : Fact (Nat.Prime 166393) := ⟨Elkies28.K28R076.datum042.prime⟩
noncomputable def split : SplitData 166393 where
  t0 := Elkies28.K28R076.datum042.translatedRoot
  t1 := Elkies28.K28R076.datum043.translatedRoot
  t2 := Elkies28.K28R076.datum044.translatedRoot
  exponent := Elkies28.K28R076.datum042.exponent
  root0 := Elkies28.K28R076.datum042.root
  root1 := Elkies28.K28R076.datum043.root
  root2 := Elkies28.K28R076.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15259, by decide⟩ ⟨15260, by decide⟩ ⟨15261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136186) = [(15259, 2), (15260, 2), (15261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum042 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum043 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum044 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum042 (mem076 Elkies28.K28R076.datum042 hm0) ⟨15259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum043 (mem076 Elkies28.K28R076.datum043 hm1) ⟨15260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum044 (mem076 Elkies28.K28R076.datum044 hm2) ⟨15261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136186

namespace Row136187
local instance : Fact (Nat.Prime 166399) := ⟨Elkies28.K28R076.datum045.prime⟩
noncomputable def split : SplitData 166399 where
  t0 := Elkies28.K28R076.datum045.translatedRoot
  t1 := Elkies28.K28R076.datum046.translatedRoot
  t2 := Elkies28.K28R076.datum047.translatedRoot
  exponent := Elkies28.K28R076.datum045.exponent
  root0 := Elkies28.K28R076.datum045.root
  root1 := Elkies28.K28R076.datum046.root
  root2 := Elkies28.K28R076.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15262, by decide⟩ ⟨15263, by decide⟩ ⟨15264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136187) = [(15262, 2), (15263, 2), (15264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum045 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum046 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum047 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum045 (mem076 Elkies28.K28R076.datum045 hm0) ⟨15262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum046 (mem076 Elkies28.K28R076.datum046 hm1) ⟨15263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum047 (mem076 Elkies28.K28R076.datum047 hm2) ⟨15264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136187

namespace Row136188
local instance : Fact (Nat.Prime 166403) := ⟨Elkies28.K28R076.datum048.prime⟩
noncomputable def split : SplitData 166403 where
  t0 := Elkies28.K28R076.datum048.translatedRoot
  t1 := Elkies28.K28R076.datum049.translatedRoot
  t2 := Elkies28.K28R076.datum050.translatedRoot
  exponent := Elkies28.K28R076.datum048.exponent
  root0 := Elkies28.K28R076.datum048.root
  root1 := Elkies28.K28R076.datum049.root
  root2 := Elkies28.K28R076.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15265, by decide⟩ ⟨15266, by decide⟩ ⟨15267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136188) = [(15265, 2), (15266, 2), (15267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum048 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum049 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum050 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum048 (mem076 Elkies28.K28R076.datum048 hm0) ⟨15265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum049 (mem076 Elkies28.K28R076.datum049 hm1) ⟨15266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum050 (mem076 Elkies28.K28R076.datum050 hm2) ⟨15267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136188

namespace Row136189
local instance : Fact (Nat.Prime 166409) := ⟨Elkies28.K28R076.datum051.prime⟩
noncomputable def split : SplitData 166409 where
  t0 := Elkies28.K28R076.datum051.translatedRoot
  t1 := Elkies28.K28R076.datum052.translatedRoot
  t2 := Elkies28.K28R076.datum053.translatedRoot
  exponent := Elkies28.K28R076.datum051.exponent
  root0 := Elkies28.K28R076.datum051.root
  root1 := Elkies28.K28R076.datum052.root
  root2 := Elkies28.K28R076.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15268, by decide⟩ ⟨15269, by decide⟩ ⟨15270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136189) = [(15268, 2), (15269, 2), (15270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum051 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum052 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum053 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum051 (mem076 Elkies28.K28R076.datum051 hm0) ⟨15268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum052 (mem076 Elkies28.K28R076.datum052 hm1) ⟨15269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum053 (mem076 Elkies28.K28R076.datum053 hm2) ⟨15270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136189

namespace Row136190
local instance : Fact (Nat.Prime 166471) := ⟨Elkies28.K28R076.datum055.prime⟩
noncomputable def split : SplitData 166471 where
  t0 := Elkies28.K28R076.datum055.translatedRoot
  t1 := Elkies28.K28R076.datum056.translatedRoot
  t2 := Elkies28.K28R076.datum057.translatedRoot
  exponent := Elkies28.K28R076.datum055.exponent
  root0 := Elkies28.K28R076.datum055.root
  root1 := Elkies28.K28R076.datum056.root
  root2 := Elkies28.K28R076.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15272, by decide⟩ ⟨15273, by decide⟩ ⟨15274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136190) = [(15272, 2), (15273, 2), (15274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum055 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum056 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum057 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum055 (mem076 Elkies28.K28R076.datum055 hm0) ⟨15272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum056 (mem076 Elkies28.K28R076.datum056 hm1) ⟨15273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum057 (mem076 Elkies28.K28R076.datum057 hm2) ⟨15274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136190

namespace Row136191
local instance : Fact (Nat.Prime 166541) := ⟨Elkies28.K28R076.datum059.prime⟩
noncomputable def split : SplitData 166541 where
  t0 := Elkies28.K28R076.datum059.translatedRoot
  t1 := Elkies28.K28R076.datum060.translatedRoot
  t2 := Elkies28.K28R076.datum061.translatedRoot
  exponent := Elkies28.K28R076.datum059.exponent
  root0 := Elkies28.K28R076.datum059.root
  root1 := Elkies28.K28R076.datum060.root
  root2 := Elkies28.K28R076.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15276, by decide⟩ ⟨15277, by decide⟩ ⟨15278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136191) = [(15276, 2), (15277, 2), (15278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum059 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum060 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum061 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum059 (mem076 Elkies28.K28R076.datum059 hm0) ⟨15276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum060 (mem076 Elkies28.K28R076.datum060 hm1) ⟨15277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum061 (mem076 Elkies28.K28R076.datum061 hm2) ⟨15278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136191

namespace Row136192
local instance : Fact (Nat.Prime 166703) := ⟨Elkies28.K28R076.datum074.prime⟩
noncomputable def split : SplitData 166703 where
  t0 := Elkies28.K28R076.datum074.translatedRoot
  t1 := Elkies28.K28R076.datum075.translatedRoot
  t2 := Elkies28.K28R076.datum076.translatedRoot
  exponent := Elkies28.K28R076.datum074.exponent
  root0 := Elkies28.K28R076.datum074.root
  root1 := Elkies28.K28R076.datum075.root
  root2 := Elkies28.K28R076.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15291, by decide⟩ ⟨15292, by decide⟩ ⟨15293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136192) = [(15291, 2), (15292, 2), (15293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum074 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum075 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum076 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum074 (mem076 Elkies28.K28R076.datum074 hm0) ⟨15291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum075 (mem076 Elkies28.K28R076.datum075 hm1) ⟨15292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum076 (mem076 Elkies28.K28R076.datum076 hm2) ⟨15293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136192

namespace Row136193
local instance : Fact (Nat.Prime 166807) := ⟨Elkies28.K28R076.datum078.prime⟩
noncomputable def split : SplitData 166807 where
  t0 := Elkies28.K28R076.datum078.translatedRoot
  t1 := Elkies28.K28R076.datum079.translatedRoot
  t2 := Elkies28.K28R076.datum080.translatedRoot
  exponent := Elkies28.K28R076.datum078.exponent
  root0 := Elkies28.K28R076.datum078.root
  root1 := Elkies28.K28R076.datum079.root
  root2 := Elkies28.K28R076.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15295, by decide⟩ ⟨15296, by decide⟩ ⟨15297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136193) = [(15295, 2), (15296, 2), (15297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum078 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum079 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum080 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum078 (mem076 Elkies28.K28R076.datum078 hm0) ⟨15295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum079 (mem076 Elkies28.K28R076.datum079 hm1) ⟨15296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum080 (mem076 Elkies28.K28R076.datum080 hm2) ⟨15297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136193

namespace Row136194
local instance : Fact (Nat.Prime 166849) := ⟨Elkies28.K28R076.datum084.prime⟩
noncomputable def split : SplitData 166849 where
  t0 := Elkies28.K28R076.datum084.translatedRoot
  t1 := Elkies28.K28R076.datum085.translatedRoot
  t2 := Elkies28.K28R076.datum086.translatedRoot
  exponent := Elkies28.K28R076.datum084.exponent
  root0 := Elkies28.K28R076.datum084.root
  root1 := Elkies28.K28R076.datum085.root
  root2 := Elkies28.K28R076.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15301, by decide⟩ ⟨15302, by decide⟩ ⟨15303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136194) = [(15301, 2), (15302, 2), (15303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum084 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum085 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum086 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum084 (mem076 Elkies28.K28R076.datum084 hm0) ⟨15301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum085 (mem076 Elkies28.K28R076.datum085 hm1) ⟨15302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum086 (mem076 Elkies28.K28R076.datum086 hm2) ⟨15303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136194

namespace Row136195
local instance : Fact (Nat.Prime 166909) := ⟨Elkies28.K28R076.datum091.prime⟩
noncomputable def split : SplitData 166909 where
  t0 := Elkies28.K28R076.datum091.translatedRoot
  t1 := Elkies28.K28R076.datum092.translatedRoot
  t2 := Elkies28.K28R076.datum093.translatedRoot
  exponent := Elkies28.K28R076.datum091.exponent
  root0 := Elkies28.K28R076.datum091.root
  root1 := Elkies28.K28R076.datum092.root
  root2 := Elkies28.K28R076.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15308, by decide⟩ ⟨15309, by decide⟩ ⟨15310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136195) = [(15308, 2), (15309, 2), (15310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum091 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum092 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum093 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum091 (mem076 Elkies28.K28R076.datum091 hm0) ⟨15308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum092 (mem076 Elkies28.K28R076.datum092 hm1) ⟨15309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum093 (mem076 Elkies28.K28R076.datum093 hm2) ⟨15310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136195

namespace Row136196
local instance : Fact (Nat.Prime 166987) := ⟨Elkies28.K28R076.datum098.prime⟩
noncomputable def split : SplitData 166987 where
  t0 := Elkies28.K28R076.datum098.translatedRoot
  t1 := Elkies28.K28R076.datum099.translatedRoot
  t2 := Elkies28.K28R076.datum100.translatedRoot
  exponent := Elkies28.K28R076.datum098.exponent
  root0 := Elkies28.K28R076.datum098.root
  root1 := Elkies28.K28R076.datum099.root
  root2 := Elkies28.K28R076.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15315, by decide⟩ ⟨15316, by decide⟩ ⟨15317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136196) = [(15315, 2), (15316, 2), (15317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum098 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum099 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum100 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum098 (mem076 Elkies28.K28R076.datum098 hm0) ⟨15315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum099 (mem076 Elkies28.K28R076.datum099 hm1) ⟨15316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum100 (mem076 Elkies28.K28R076.datum100 hm2) ⟨15317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136196

namespace Row136197
local instance : Fact (Nat.Prime 167051) := ⟨Elkies28.K28R076.datum104.prime⟩
noncomputable def split : SplitData 167051 where
  t0 := Elkies28.K28R076.datum104.translatedRoot
  t1 := Elkies28.K28R076.datum105.translatedRoot
  t2 := Elkies28.K28R076.datum106.translatedRoot
  exponent := Elkies28.K28R076.datum104.exponent
  root0 := Elkies28.K28R076.datum104.root
  root1 := Elkies28.K28R076.datum105.root
  root2 := Elkies28.K28R076.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15321, by decide⟩ ⟨15322, by decide⟩ ⟨15323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136197) = [(15321, 2), (15322, 2), (15323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum104 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum105 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum106 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum104 (mem076 Elkies28.K28R076.datum104 hm0) ⟨15321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum105 (mem076 Elkies28.K28R076.datum105 hm1) ⟨15322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum106 (mem076 Elkies28.K28R076.datum106 hm2) ⟨15323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136197

namespace Row136198
local instance : Fact (Nat.Prime 167077) := ⟨Elkies28.K28R076.datum107.prime⟩
noncomputable def split : SplitData 167077 where
  t0 := Elkies28.K28R076.datum107.translatedRoot
  t1 := Elkies28.K28R076.datum108.translatedRoot
  t2 := Elkies28.K28R076.datum109.translatedRoot
  exponent := Elkies28.K28R076.datum107.exponent
  root0 := Elkies28.K28R076.datum107.root
  root1 := Elkies28.K28R076.datum108.root
  root2 := Elkies28.K28R076.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15324, by decide⟩ ⟨15325, by decide⟩ ⟨15326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136198) = [(15324, 2), (15325, 2), (15326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum107 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum108 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum109 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum107 (mem076 Elkies28.K28R076.datum107 hm0) ⟨15324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum108 (mem076 Elkies28.K28R076.datum108 hm1) ⟨15325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum109 (mem076 Elkies28.K28R076.datum109 hm2) ⟨15326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136198

namespace Row136199
local instance : Fact (Nat.Prime 167117) := ⟨Elkies28.K28R076.datum111.prime⟩
noncomputable def split : SplitData 167117 where
  t0 := Elkies28.K28R076.datum111.translatedRoot
  t1 := Elkies28.K28R076.datum112.translatedRoot
  t2 := Elkies28.K28R076.datum113.translatedRoot
  exponent := Elkies28.K28R076.datum111.exponent
  root0 := Elkies28.K28R076.datum111.root
  root1 := Elkies28.K28R076.datum112.root
  root2 := Elkies28.K28R076.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15328, by decide⟩ ⟨15329, by decide⟩ ⟨15330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136199) = [(15328, 2), (15329, 2), (15330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum111 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum112 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum113 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum111 (mem076 Elkies28.K28R076.datum111 hm0) ⟨15328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum112 (mem076 Elkies28.K28R076.datum112 hm1) ⟨15329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum113 (mem076 Elkies28.K28R076.datum113 hm2) ⟨15330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136199

namespace Row136200
local instance : Fact (Nat.Prime 167317) := ⟨Elkies28.K28R076.datum126.prime⟩
noncomputable def split : SplitData 167317 where
  t0 := Elkies28.K28R076.datum126.translatedRoot
  t1 := Elkies28.K28R076.datum127.translatedRoot
  t2 := Elkies28.K28R076.datum128.translatedRoot
  exponent := Elkies28.K28R076.datum126.exponent
  root0 := Elkies28.K28R076.datum126.root
  root1 := Elkies28.K28R076.datum127.root
  root2 := Elkies28.K28R076.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15343, by decide⟩ ⟨15344, by decide⟩ ⟨15345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136200) = [(15343, 2), (15344, 2), (15345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum126 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum127 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum128 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum126 (mem076 Elkies28.K28R076.datum126 hm0) ⟨15343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum127 (mem076 Elkies28.K28R076.datum127 hm1) ⟨15344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum128 (mem076 Elkies28.K28R076.datum128 hm2) ⟨15345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136200

namespace Row136201
local instance : Fact (Nat.Prime 167329) := ⟨Elkies28.K28R076.datum129.prime⟩
noncomputable def split : SplitData 167329 where
  t0 := Elkies28.K28R076.datum129.translatedRoot
  t1 := Elkies28.K28R076.datum130.translatedRoot
  t2 := Elkies28.K28R076.datum131.translatedRoot
  exponent := Elkies28.K28R076.datum129.exponent
  root0 := Elkies28.K28R076.datum129.root
  root1 := Elkies28.K28R076.datum130.root
  root2 := Elkies28.K28R076.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15346, by decide⟩ ⟨15347, by decide⟩ ⟨15348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136201) = [(15346, 2), (15347, 2), (15348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum129 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum130 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum131 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum129 (mem076 Elkies28.K28R076.datum129 hm0) ⟨15346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum130 (mem076 Elkies28.K28R076.datum130 hm1) ⟨15347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum131 (mem076 Elkies28.K28R076.datum131 hm2) ⟨15348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136201

namespace Row136202
local instance : Fact (Nat.Prime 167341) := ⟨Elkies28.K28R076.datum133.prime⟩
noncomputable def split : SplitData 167341 where
  t0 := Elkies28.K28R076.datum133.translatedRoot
  t1 := Elkies28.K28R076.datum134.translatedRoot
  t2 := Elkies28.K28R076.datum135.translatedRoot
  exponent := Elkies28.K28R076.datum133.exponent
  root0 := Elkies28.K28R076.datum133.root
  root1 := Elkies28.K28R076.datum134.root
  root2 := Elkies28.K28R076.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15350, by decide⟩ ⟨15351, by decide⟩ ⟨15352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136202) = [(15350, 2), (15351, 2), (15352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum133 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum134 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum135 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum133 (mem076 Elkies28.K28R076.datum133 hm0) ⟨15350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum134 (mem076 Elkies28.K28R076.datum134 hm1) ⟨15351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum135 (mem076 Elkies28.K28R076.datum135 hm2) ⟨15352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136202

namespace Row136203
local instance : Fact (Nat.Prime 167381) := ⟨Elkies28.K28R076.datum136.prime⟩
noncomputable def split : SplitData 167381 where
  t0 := Elkies28.K28R076.datum136.translatedRoot
  t1 := Elkies28.K28R076.datum137.translatedRoot
  t2 := Elkies28.K28R076.datum138.translatedRoot
  exponent := Elkies28.K28R076.datum136.exponent
  root0 := Elkies28.K28R076.datum136.root
  root1 := Elkies28.K28R076.datum137.root
  root2 := Elkies28.K28R076.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15353, by decide⟩ ⟨15354, by decide⟩ ⟨15355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136203) = [(15353, 2), (15354, 2), (15355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum136 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum137 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum138 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum136 (mem076 Elkies28.K28R076.datum136 hm0) ⟨15353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum137 (mem076 Elkies28.K28R076.datum137 hm1) ⟨15354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum138 (mem076 Elkies28.K28R076.datum138 hm2) ⟨15355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136203

namespace Row136204
local instance : Fact (Nat.Prime 167449) := ⟨Elkies28.K28R076.datum144.prime⟩
noncomputable def split : SplitData 167449 where
  t0 := Elkies28.K28R076.datum144.translatedRoot
  t1 := Elkies28.K28R076.datum145.translatedRoot
  t2 := Elkies28.K28R076.datum146.translatedRoot
  exponent := Elkies28.K28R076.datum144.exponent
  root0 := Elkies28.K28R076.datum144.root
  root1 := Elkies28.K28R076.datum145.root
  root2 := Elkies28.K28R076.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15361, by decide⟩ ⟨15362, by decide⟩ ⟨15363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136204) = [(15361, 2), (15362, 2), (15363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum144 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum145 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum146 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum144 (mem076 Elkies28.K28R076.datum144 hm0) ⟨15361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum145 (mem076 Elkies28.K28R076.datum145 hm1) ⟨15362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum146 (mem076 Elkies28.K28R076.datum146 hm2) ⟨15363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136204

namespace Row136205
local instance : Fact (Nat.Prime 167491) := ⟨Elkies28.K28R076.datum149.prime⟩
noncomputable def split : SplitData 167491 where
  t0 := Elkies28.K28R076.datum149.translatedRoot
  t1 := Elkies28.K28R076.datum150.translatedRoot
  t2 := Elkies28.K28R076.datum151.translatedRoot
  exponent := Elkies28.K28R076.datum149.exponent
  root0 := Elkies28.K28R076.datum149.root
  root1 := Elkies28.K28R076.datum150.root
  root2 := Elkies28.K28R076.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15366, by decide⟩ ⟨15367, by decide⟩ ⟨15368, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136205) = [(15366, 2), (15367, 2), (15368, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum149 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum150 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum151 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum149 (mem076 Elkies28.K28R076.datum149 hm0) ⟨15366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum150 (mem076 Elkies28.K28R076.datum150 hm1) ⟨15367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum151 (mem076 Elkies28.K28R076.datum151 hm2) ⟨15368, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136205

namespace Row136206
local instance : Fact (Nat.Prime 167593) := ⟨Elkies28.K28R076.datum155.prime⟩
noncomputable def split : SplitData 167593 where
  t0 := Elkies28.K28R076.datum155.translatedRoot
  t1 := Elkies28.K28R076.datum156.translatedRoot
  t2 := Elkies28.K28R076.datum157.translatedRoot
  exponent := Elkies28.K28R076.datum155.exponent
  root0 := Elkies28.K28R076.datum155.root
  root1 := Elkies28.K28R076.datum156.root
  root2 := Elkies28.K28R076.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15372, by decide⟩ ⟨15373, by decide⟩ ⟨15374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136206) = [(15372, 2), (15373, 2), (15374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum155 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum156 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum157 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum155 (mem076 Elkies28.K28R076.datum155 hm0) ⟨15372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum156 (mem076 Elkies28.K28R076.datum156 hm1) ⟨15373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum157 (mem076 Elkies28.K28R076.datum157 hm2) ⟨15374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136206

namespace Row136207
local instance : Fact (Nat.Prime 167627) := ⟨Elkies28.K28R076.datum161.prime⟩
noncomputable def split : SplitData 167627 where
  t0 := Elkies28.K28R076.datum161.translatedRoot
  t1 := Elkies28.K28R076.datum162.translatedRoot
  t2 := Elkies28.K28R076.datum163.translatedRoot
  exponent := Elkies28.K28R076.datum161.exponent
  root0 := Elkies28.K28R076.datum161.root
  root1 := Elkies28.K28R076.datum162.root
  root2 := Elkies28.K28R076.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15378, by decide⟩ ⟨15379, by decide⟩ ⟨15380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136207) = [(15378, 2), (15379, 2), (15380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum161 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum162 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum163 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum161 (mem076 Elkies28.K28R076.datum161 hm0) ⟨15378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum162 (mem076 Elkies28.K28R076.datum162 hm1) ⟨15379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum163 (mem076 Elkies28.K28R076.datum163 hm2) ⟨15380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136207

namespace Row136208
local instance : Fact (Nat.Prime 167641) := ⟨Elkies28.K28R076.datum164.prime⟩
noncomputable def split : SplitData 167641 where
  t0 := Elkies28.K28R076.datum164.translatedRoot
  t1 := Elkies28.K28R076.datum165.translatedRoot
  t2 := Elkies28.K28R076.datum166.translatedRoot
  exponent := Elkies28.K28R076.datum164.exponent
  root0 := Elkies28.K28R076.datum164.root
  root1 := Elkies28.K28R076.datum165.root
  root2 := Elkies28.K28R076.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15381, by decide⟩ ⟨15382, by decide⟩ ⟨15383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136208) = [(15381, 2), (15382, 2), (15383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum164 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum165 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum166 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum164 (mem076 Elkies28.K28R076.datum164 hm0) ⟨15381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum165 (mem076 Elkies28.K28R076.datum165 hm1) ⟨15382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum166 (mem076 Elkies28.K28R076.datum166 hm2) ⟨15383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136208

namespace Row136209
local instance : Fact (Nat.Prime 167747) := ⟨Elkies28.K28R076.datum168.prime⟩
noncomputable def split : SplitData 167747 where
  t0 := Elkies28.K28R076.datum168.translatedRoot
  t1 := Elkies28.K28R076.datum169.translatedRoot
  t2 := Elkies28.K28R076.datum170.translatedRoot
  exponent := Elkies28.K28R076.datum168.exponent
  root0 := Elkies28.K28R076.datum168.root
  root1 := Elkies28.K28R076.datum169.root
  root2 := Elkies28.K28R076.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15385, by decide⟩ ⟨15386, by decide⟩ ⟨15387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136209) = [(15385, 2), (15386, 2), (15387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum168 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum169 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum170 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum168 (mem076 Elkies28.K28R076.datum168 hm0) ⟨15385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum169 (mem076 Elkies28.K28R076.datum169 hm1) ⟨15386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum170 (mem076 Elkies28.K28R076.datum170 hm2) ⟨15387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136209

namespace Row136210
local instance : Fact (Nat.Prime 167863) := ⟨Elkies28.K28R076.datum177.prime⟩
noncomputable def split : SplitData 167863 where
  t0 := Elkies28.K28R076.datum177.translatedRoot
  t1 := Elkies28.K28R076.datum178.translatedRoot
  t2 := Elkies28.K28R076.datum179.translatedRoot
  exponent := Elkies28.K28R076.datum177.exponent
  root0 := Elkies28.K28R076.datum177.root
  root1 := Elkies28.K28R076.datum178.root
  root2 := Elkies28.K28R076.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15394, by decide⟩ ⟨15395, by decide⟩ ⟨15396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136210) = [(15394, 2), (15395, 2), (15396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum177 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum178 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum179 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum177 (mem076 Elkies28.K28R076.datum177 hm0) ⟨15394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum178 (mem076 Elkies28.K28R076.datum178 hm1) ⟨15395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum179 (mem076 Elkies28.K28R076.datum179 hm2) ⟨15396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136210

namespace Row136211
local instance : Fact (Nat.Prime 167873) := ⟨Elkies28.K28R076.datum180.prime⟩
noncomputable def split : SplitData 167873 where
  t0 := Elkies28.K28R076.datum180.translatedRoot
  t1 := Elkies28.K28R076.datum181.translatedRoot
  t2 := Elkies28.K28R076.datum182.translatedRoot
  exponent := Elkies28.K28R076.datum180.exponent
  root0 := Elkies28.K28R076.datum180.root
  root1 := Elkies28.K28R076.datum181.root
  root2 := Elkies28.K28R076.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15397, by decide⟩ ⟨15398, by decide⟩ ⟨15399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136211) = [(15397, 2), (15398, 2), (15399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum180 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum181 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum182 ∈ Elkies28.K28C076.rawData := by simp [Elkies28.K28C076.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum180 (mem076 Elkies28.K28R076.datum180 hm0) ⟨15397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum181 (mem076 Elkies28.K28R076.datum181 hm1) ⟨15398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum182 (mem076 Elkies28.K28R076.datum182 hm2) ⟨15399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136211

namespace Row136212
local instance : Fact (Nat.Prime 167879) := ⟨Elkies28.K28R076.datum183.prime⟩
noncomputable def split : SplitData 167879 where
  t0 := Elkies28.K28R076.datum183.translatedRoot
  t1 := Elkies28.K28R076.datum184.translatedRoot
  t2 := Elkies28.K28R076.datum185.translatedRoot
  exponent := Elkies28.K28R076.datum183.exponent
  root0 := Elkies28.K28R076.datum183.root
  root1 := Elkies28.K28R076.datum184.root
  root2 := Elkies28.K28R076.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15400, by decide⟩ ⟨15401, by decide⟩ ⟨15402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136212) = [(15400, 2), (15401, 2), (15402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum183 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum184 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum185 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum183 (mem077 Elkies28.K28R076.datum183 hm0) ⟨15400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum184 (mem077 Elkies28.K28R076.datum184 hm1) ⟨15401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum185 (mem077 Elkies28.K28R076.datum185 hm2) ⟨15402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136212

namespace Row136213
local instance : Fact (Nat.Prime 167971) := ⟨Elkies28.K28R076.datum188.prime⟩
noncomputable def split : SplitData 167971 where
  t0 := Elkies28.K28R076.datum188.translatedRoot
  t1 := Elkies28.K28R076.datum189.translatedRoot
  t2 := Elkies28.K28R076.datum190.translatedRoot
  exponent := Elkies28.K28R076.datum188.exponent
  root0 := Elkies28.K28R076.datum188.root
  root1 := Elkies28.K28R076.datum189.root
  root2 := Elkies28.K28R076.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15405, by decide⟩ ⟨15406, by decide⟩ ⟨15407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136213) = [(15405, 2), (15406, 2), (15407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum188 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum189 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum190 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum188 (mem077 Elkies28.K28R076.datum188 hm0) ⟨15405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum189 (mem077 Elkies28.K28R076.datum189 hm1) ⟨15406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum190 (mem077 Elkies28.K28R076.datum190 hm2) ⟨15407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136213

namespace Row136214
local instance : Fact (Nat.Prime 168023) := ⟨Elkies28.K28R076.datum192.prime⟩
noncomputable def split : SplitData 168023 where
  t0 := Elkies28.K28R076.datum192.translatedRoot
  t1 := Elkies28.K28R076.datum193.translatedRoot
  t2 := Elkies28.K28R076.datum194.translatedRoot
  exponent := Elkies28.K28R076.datum192.exponent
  root0 := Elkies28.K28R076.datum192.root
  root1 := Elkies28.K28R076.datum193.root
  root2 := Elkies28.K28R076.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15409, by decide⟩ ⟨15410, by decide⟩ ⟨15411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136214) = [(15409, 2), (15410, 2), (15411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum192 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum193 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum194 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R076.datum192 (mem077 Elkies28.K28R076.datum192 hm0) ⟨15409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum193 (mem077 Elkies28.K28R076.datum193 hm1) ⟨15410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R076.datum194 (mem077 Elkies28.K28R076.datum194 hm2) ⟨15411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136214

namespace Row136215
local instance : Fact (Nat.Prime 168151) := ⟨Elkies28.K28R077.datum001.prime⟩
noncomputable def split : SplitData 168151 where
  t0 := Elkies28.K28R077.datum001.translatedRoot
  t1 := Elkies28.K28R077.datum002.translatedRoot
  t2 := Elkies28.K28R077.datum003.translatedRoot
  exponent := Elkies28.K28R077.datum001.exponent
  root0 := Elkies28.K28R077.datum001.root
  root1 := Elkies28.K28R077.datum002.root
  root2 := Elkies28.K28R077.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15418, by decide⟩ ⟨15419, by decide⟩ ⟨15420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136215) = [(15418, 2), (15419, 2), (15420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum001 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum002 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum003 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum001 (mem077 Elkies28.K28R077.datum001 hm0) ⟨15418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum002 (mem077 Elkies28.K28R077.datum002 hm1) ⟨15419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum003 (mem077 Elkies28.K28R077.datum003 hm2) ⟨15420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136215

namespace Row136216
local instance : Fact (Nat.Prime 168227) := ⟨Elkies28.K28R077.datum007.prime⟩
noncomputable def split : SplitData 168227 where
  t0 := Elkies28.K28R077.datum007.translatedRoot
  t1 := Elkies28.K28R077.datum008.translatedRoot
  t2 := Elkies28.K28R077.datum009.translatedRoot
  exponent := Elkies28.K28R077.datum007.exponent
  root0 := Elkies28.K28R077.datum007.root
  root1 := Elkies28.K28R077.datum008.root
  root2 := Elkies28.K28R077.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15424, by decide⟩ ⟨15425, by decide⟩ ⟨15426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136216) = [(15424, 2), (15425, 2), (15426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum007 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum008 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum009 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum007 (mem077 Elkies28.K28R077.datum007 hm0) ⟨15424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum008 (mem077 Elkies28.K28R077.datum008 hm1) ⟨15425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum009 (mem077 Elkies28.K28R077.datum009 hm2) ⟨15426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136216

namespace Row136217
local instance : Fact (Nat.Prime 168253) := ⟨Elkies28.K28R077.datum011.prime⟩
noncomputable def split : SplitData 168253 where
  t0 := Elkies28.K28R077.datum011.translatedRoot
  t1 := Elkies28.K28R077.datum012.translatedRoot
  t2 := Elkies28.K28R077.datum013.translatedRoot
  exponent := Elkies28.K28R077.datum011.exponent
  root0 := Elkies28.K28R077.datum011.root
  root1 := Elkies28.K28R077.datum012.root
  root2 := Elkies28.K28R077.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15428, by decide⟩ ⟨15429, by decide⟩ ⟨15430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136217) = [(15428, 2), (15429, 2), (15430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum011 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum012 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum013 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum011 (mem077 Elkies28.K28R077.datum011 hm0) ⟨15428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum012 (mem077 Elkies28.K28R077.datum012 hm1) ⟨15429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum013 (mem077 Elkies28.K28R077.datum013 hm2) ⟨15430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136217

namespace Row136218
local instance : Fact (Nat.Prime 168263) := ⟨Elkies28.K28R077.datum014.prime⟩
noncomputable def split : SplitData 168263 where
  t0 := Elkies28.K28R077.datum014.translatedRoot
  t1 := Elkies28.K28R077.datum015.translatedRoot
  t2 := Elkies28.K28R077.datum016.translatedRoot
  exponent := Elkies28.K28R077.datum014.exponent
  root0 := Elkies28.K28R077.datum014.root
  root1 := Elkies28.K28R077.datum015.root
  root2 := Elkies28.K28R077.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15431, by decide⟩ ⟨15432, by decide⟩ ⟨15433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136218) = [(15431, 2), (15432, 2), (15433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum014 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum015 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum016 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum014 (mem077 Elkies28.K28R077.datum014 hm0) ⟨15431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum015 (mem077 Elkies28.K28R077.datum015 hm1) ⟨15432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum016 (mem077 Elkies28.K28R077.datum016 hm2) ⟨15433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136218

namespace Row136219
local instance : Fact (Nat.Prime 168331) := ⟨Elkies28.K28R077.datum020.prime⟩
noncomputable def split : SplitData 168331 where
  t0 := Elkies28.K28R077.datum020.translatedRoot
  t1 := Elkies28.K28R077.datum021.translatedRoot
  t2 := Elkies28.K28R077.datum022.translatedRoot
  exponent := Elkies28.K28R077.datum020.exponent
  root0 := Elkies28.K28R077.datum020.root
  root1 := Elkies28.K28R077.datum021.root
  root2 := Elkies28.K28R077.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15437, by decide⟩ ⟨15438, by decide⟩ ⟨15439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136219) = [(15437, 2), (15438, 2), (15439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum020 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum021 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum022 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum020 (mem077 Elkies28.K28R077.datum020 hm0) ⟨15437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum021 (mem077 Elkies28.K28R077.datum021 hm1) ⟨15438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum022 (mem077 Elkies28.K28R077.datum022 hm2) ⟨15439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136219

namespace Row136220
local instance : Fact (Nat.Prime 168347) := ⟨Elkies28.K28R077.datum023.prime⟩
noncomputable def split : SplitData 168347 where
  t0 := Elkies28.K28R077.datum023.translatedRoot
  t1 := Elkies28.K28R077.datum024.translatedRoot
  t2 := Elkies28.K28R077.datum025.translatedRoot
  exponent := Elkies28.K28R077.datum023.exponent
  root0 := Elkies28.K28R077.datum023.root
  root1 := Elkies28.K28R077.datum024.root
  root2 := Elkies28.K28R077.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15440, by decide⟩ ⟨15441, by decide⟩ ⟨15442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136220) = [(15440, 2), (15441, 2), (15442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum023 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum024 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum025 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum023 (mem077 Elkies28.K28R077.datum023 hm0) ⟨15440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum024 (mem077 Elkies28.K28R077.datum024 hm1) ⟨15441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum025 (mem077 Elkies28.K28R077.datum025 hm2) ⟨15442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136220

namespace Row136221
local instance : Fact (Nat.Prime 168433) := ⟨Elkies28.K28R077.datum028.prime⟩
noncomputable def split : SplitData 168433 where
  t0 := Elkies28.K28R077.datum028.translatedRoot
  t1 := Elkies28.K28R077.datum029.translatedRoot
  t2 := Elkies28.K28R077.datum030.translatedRoot
  exponent := Elkies28.K28R077.datum028.exponent
  root0 := Elkies28.K28R077.datum028.root
  root1 := Elkies28.K28R077.datum029.root
  root2 := Elkies28.K28R077.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15445, by decide⟩ ⟨15446, by decide⟩ ⟨15447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136221) = [(15445, 2), (15446, 2), (15447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum028 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum029 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum030 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum028 (mem077 Elkies28.K28R077.datum028 hm0) ⟨15445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum029 (mem077 Elkies28.K28R077.datum029 hm1) ⟨15446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum030 (mem077 Elkies28.K28R077.datum030 hm2) ⟨15447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136221

namespace Row136222
local instance : Fact (Nat.Prime 168449) := ⟨Elkies28.K28R077.datum031.prime⟩
noncomputable def split : SplitData 168449 where
  t0 := Elkies28.K28R077.datum031.translatedRoot
  t1 := Elkies28.K28R077.datum032.translatedRoot
  t2 := Elkies28.K28R077.datum033.translatedRoot
  exponent := Elkies28.K28R077.datum031.exponent
  root0 := Elkies28.K28R077.datum031.root
  root1 := Elkies28.K28R077.datum032.root
  root2 := Elkies28.K28R077.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15448, by decide⟩ ⟨15449, by decide⟩ ⟨15450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136222) = [(15448, 2), (15449, 2), (15450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum031 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum032 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum033 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum031 (mem077 Elkies28.K28R077.datum031 hm0) ⟨15448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum032 (mem077 Elkies28.K28R077.datum032 hm1) ⟨15449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum033 (mem077 Elkies28.K28R077.datum033 hm2) ⟨15450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136222

namespace Row136223
local instance : Fact (Nat.Prime 168457) := ⟨Elkies28.K28R077.datum035.prime⟩
noncomputable def split : SplitData 168457 where
  t0 := Elkies28.K28R077.datum035.translatedRoot
  t1 := Elkies28.K28R077.datum036.translatedRoot
  t2 := Elkies28.K28R077.datum037.translatedRoot
  exponent := Elkies28.K28R077.datum035.exponent
  root0 := Elkies28.K28R077.datum035.root
  root1 := Elkies28.K28R077.datum036.root
  root2 := Elkies28.K28R077.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15452, by decide⟩ ⟨15453, by decide⟩ ⟨15454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136223) = [(15452, 2), (15453, 2), (15454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum035 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum036 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum037 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum035 (mem077 Elkies28.K28R077.datum035 hm0) ⟨15452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum036 (mem077 Elkies28.K28R077.datum036 hm1) ⟨15453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum037 (mem077 Elkies28.K28R077.datum037 hm2) ⟨15454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136223

namespace Row136224
local instance : Fact (Nat.Prime 168491) := ⟨Elkies28.K28R077.datum039.prime⟩
noncomputable def split : SplitData 168491 where
  t0 := Elkies28.K28R077.datum039.translatedRoot
  t1 := Elkies28.K28R077.datum040.translatedRoot
  t2 := Elkies28.K28R077.datum041.translatedRoot
  exponent := Elkies28.K28R077.datum039.exponent
  root0 := Elkies28.K28R077.datum039.root
  root1 := Elkies28.K28R077.datum040.root
  root2 := Elkies28.K28R077.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15456, by decide⟩ ⟨15457, by decide⟩ ⟨15458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136224) = [(15456, 2), (15457, 2), (15458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum039 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum040 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum041 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum039 (mem077 Elkies28.K28R077.datum039 hm0) ⟨15456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum040 (mem077 Elkies28.K28R077.datum040 hm1) ⟨15457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum041 (mem077 Elkies28.K28R077.datum041 hm2) ⟨15458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136224

namespace Row136225
local instance : Fact (Nat.Prime 168499) := ⟨Elkies28.K28R077.datum042.prime⟩
noncomputable def split : SplitData 168499 where
  t0 := Elkies28.K28R077.datum042.translatedRoot
  t1 := Elkies28.K28R077.datum043.translatedRoot
  t2 := Elkies28.K28R077.datum044.translatedRoot
  exponent := Elkies28.K28R077.datum042.exponent
  root0 := Elkies28.K28R077.datum042.root
  root1 := Elkies28.K28R077.datum043.root
  root2 := Elkies28.K28R077.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15459, by decide⟩ ⟨15460, by decide⟩ ⟨15461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136225) = [(15459, 2), (15460, 2), (15461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum042 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum043 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum044 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum042 (mem077 Elkies28.K28R077.datum042 hm0) ⟨15459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum043 (mem077 Elkies28.K28R077.datum043 hm1) ⟨15460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum044 (mem077 Elkies28.K28R077.datum044 hm2) ⟨15461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136225

namespace Row136226
local instance : Fact (Nat.Prime 168769) := ⟨Elkies28.K28R077.datum058.prime⟩
noncomputable def split : SplitData 168769 where
  t0 := Elkies28.K28R077.datum058.translatedRoot
  t1 := Elkies28.K28R077.datum059.translatedRoot
  t2 := Elkies28.K28R077.datum060.translatedRoot
  exponent := Elkies28.K28R077.datum058.exponent
  root0 := Elkies28.K28R077.datum058.root
  root1 := Elkies28.K28R077.datum059.root
  root2 := Elkies28.K28R077.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15475, by decide⟩ ⟨15476, by decide⟩ ⟨15477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136226) = [(15475, 2), (15476, 2), (15477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum058 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum059 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum060 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum058 (mem077 Elkies28.K28R077.datum058 hm0) ⟨15475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum059 (mem077 Elkies28.K28R077.datum059 hm1) ⟨15476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum060 (mem077 Elkies28.K28R077.datum060 hm2) ⟨15477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136226

namespace Row136227
local instance : Fact (Nat.Prime 168887) := ⟨Elkies28.K28R077.datum064.prime⟩
noncomputable def split : SplitData 168887 where
  t0 := Elkies28.K28R077.datum064.translatedRoot
  t1 := Elkies28.K28R077.datum065.translatedRoot
  t2 := Elkies28.K28R077.datum066.translatedRoot
  exponent := Elkies28.K28R077.datum064.exponent
  root0 := Elkies28.K28R077.datum064.root
  root1 := Elkies28.K28R077.datum065.root
  root2 := Elkies28.K28R077.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15481, by decide⟩ ⟨15482, by decide⟩ ⟨15483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136227) = [(15481, 2), (15482, 2), (15483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum064 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum065 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum066 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum064 (mem077 Elkies28.K28R077.datum064 hm0) ⟨15481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum065 (mem077 Elkies28.K28R077.datum065 hm1) ⟨15482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum066 (mem077 Elkies28.K28R077.datum066 hm2) ⟨15483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136227

namespace Row136228
local instance : Fact (Nat.Prime 168901) := ⟨Elkies28.K28R077.datum068.prime⟩
noncomputable def split : SplitData 168901 where
  t0 := Elkies28.K28R077.datum068.translatedRoot
  t1 := Elkies28.K28R077.datum069.translatedRoot
  t2 := Elkies28.K28R077.datum070.translatedRoot
  exponent := Elkies28.K28R077.datum068.exponent
  root0 := Elkies28.K28R077.datum068.root
  root1 := Elkies28.K28R077.datum069.root
  root2 := Elkies28.K28R077.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15485, by decide⟩ ⟨15486, by decide⟩ ⟨15487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136228) = [(15485, 2), (15486, 2), (15487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum068 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum069 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum070 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum068 (mem077 Elkies28.K28R077.datum068 hm0) ⟨15485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum069 (mem077 Elkies28.K28R077.datum069 hm1) ⟨15486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum070 (mem077 Elkies28.K28R077.datum070 hm2) ⟨15487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136228

namespace Row136229
local instance : Fact (Nat.Prime 168937) := ⟨Elkies28.K28R077.datum072.prime⟩
noncomputable def split : SplitData 168937 where
  t0 := Elkies28.K28R077.datum072.translatedRoot
  t1 := Elkies28.K28R077.datum073.translatedRoot
  t2 := Elkies28.K28R077.datum074.translatedRoot
  exponent := Elkies28.K28R077.datum072.exponent
  root0 := Elkies28.K28R077.datum072.root
  root1 := Elkies28.K28R077.datum073.root
  root2 := Elkies28.K28R077.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15489, by decide⟩ ⟨15490, by decide⟩ ⟨15491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136229) = [(15489, 2), (15490, 2), (15491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum072 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum073 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum074 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum072 (mem077 Elkies28.K28R077.datum072 hm0) ⟨15489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum073 (mem077 Elkies28.K28R077.datum073 hm1) ⟨15490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum074 (mem077 Elkies28.K28R077.datum074 hm2) ⟨15491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136229

namespace Row136230
local instance : Fact (Nat.Prime 168977) := ⟨Elkies28.K28R077.datum076.prime⟩
noncomputable def split : SplitData 168977 where
  t0 := Elkies28.K28R077.datum076.translatedRoot
  t1 := Elkies28.K28R077.datum077.translatedRoot
  t2 := Elkies28.K28R077.datum078.translatedRoot
  exponent := Elkies28.K28R077.datum076.exponent
  root0 := Elkies28.K28R077.datum076.root
  root1 := Elkies28.K28R077.datum077.root
  root2 := Elkies28.K28R077.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15493, by decide⟩ ⟨15494, by decide⟩ ⟨15495, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136230) = [(15493, 2), (15494, 2), (15495, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum076 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum077 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum078 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum076 (mem077 Elkies28.K28R077.datum076 hm0) ⟨15493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum077 (mem077 Elkies28.K28R077.datum077 hm1) ⟨15494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum078 (mem077 Elkies28.K28R077.datum078 hm2) ⟨15495, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136230

namespace Row136231
local instance : Fact (Nat.Prime 169079) := ⟨Elkies28.K28R077.datum081.prime⟩
noncomputable def split : SplitData 169079 where
  t0 := Elkies28.K28R077.datum081.translatedRoot
  t1 := Elkies28.K28R077.datum082.translatedRoot
  t2 := Elkies28.K28R077.datum083.translatedRoot
  exponent := Elkies28.K28R077.datum081.exponent
  root0 := Elkies28.K28R077.datum081.root
  root1 := Elkies28.K28R077.datum082.root
  root2 := Elkies28.K28R077.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15498, by decide⟩ ⟨15499, by decide⟩ ⟨15500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136231) = [(15498, 2), (15499, 2), (15500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum081 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum082 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum083 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum081 (mem077 Elkies28.K28R077.datum081 hm0) ⟨15498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum082 (mem077 Elkies28.K28R077.datum082 hm1) ⟨15499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum083 (mem077 Elkies28.K28R077.datum083 hm2) ⟨15500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136231

namespace Row136232
local instance : Fact (Nat.Prime 169151) := ⟨Elkies28.K28R077.datum085.prime⟩
noncomputable def split : SplitData 169151 where
  t0 := Elkies28.K28R077.datum085.translatedRoot
  t1 := Elkies28.K28R077.datum086.translatedRoot
  t2 := Elkies28.K28R077.datum087.translatedRoot
  exponent := Elkies28.K28R077.datum085.exponent
  root0 := Elkies28.K28R077.datum085.root
  root1 := Elkies28.K28R077.datum086.root
  root2 := Elkies28.K28R077.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15502, by decide⟩ ⟨15503, by decide⟩ ⟨15504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136232) = [(15502, 2), (15503, 2), (15504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum085 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum086 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum087 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum085 (mem077 Elkies28.K28R077.datum085 hm0) ⟨15502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum086 (mem077 Elkies28.K28R077.datum086 hm1) ⟨15503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum087 (mem077 Elkies28.K28R077.datum087 hm2) ⟨15504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136232

namespace Row136233
local instance : Fact (Nat.Prime 169199) := ⟨Elkies28.K28R077.datum090.prime⟩
noncomputable def split : SplitData 169199 where
  t0 := Elkies28.K28R077.datum090.translatedRoot
  t1 := Elkies28.K28R077.datum091.translatedRoot
  t2 := Elkies28.K28R077.datum092.translatedRoot
  exponent := Elkies28.K28R077.datum090.exponent
  root0 := Elkies28.K28R077.datum090.root
  root1 := Elkies28.K28R077.datum091.root
  root2 := Elkies28.K28R077.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15507, by decide⟩ ⟨15508, by decide⟩ ⟨15509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136233) = [(15507, 2), (15508, 2), (15509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum090 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum091 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum092 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum090 (mem077 Elkies28.K28R077.datum090 hm0) ⟨15507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum091 (mem077 Elkies28.K28R077.datum091 hm1) ⟨15508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum092 (mem077 Elkies28.K28R077.datum092 hm2) ⟨15509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136233

namespace Row136234
local instance : Fact (Nat.Prime 169219) := ⟨Elkies28.K28R077.datum094.prime⟩
noncomputable def split : SplitData 169219 where
  t0 := Elkies28.K28R077.datum094.translatedRoot
  t1 := Elkies28.K28R077.datum095.translatedRoot
  t2 := Elkies28.K28R077.datum096.translatedRoot
  exponent := Elkies28.K28R077.datum094.exponent
  root0 := Elkies28.K28R077.datum094.root
  root1 := Elkies28.K28R077.datum095.root
  root2 := Elkies28.K28R077.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15511, by decide⟩ ⟨15512, by decide⟩ ⟨15513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136234) = [(15511, 2), (15512, 2), (15513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum094 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum095 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum096 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum094 (mem077 Elkies28.K28R077.datum094 hm0) ⟨15511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum095 (mem077 Elkies28.K28R077.datum095 hm1) ⟨15512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum096 (mem077 Elkies28.K28R077.datum096 hm2) ⟨15513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136234

namespace Row136235
local instance : Fact (Nat.Prime 169243) := ⟨Elkies28.K28R077.datum098.prime⟩
noncomputable def split : SplitData 169243 where
  t0 := Elkies28.K28R077.datum098.translatedRoot
  t1 := Elkies28.K28R077.datum099.translatedRoot
  t2 := Elkies28.K28R077.datum100.translatedRoot
  exponent := Elkies28.K28R077.datum098.exponent
  root0 := Elkies28.K28R077.datum098.root
  root1 := Elkies28.K28R077.datum099.root
  root2 := Elkies28.K28R077.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15515, by decide⟩ ⟨15516, by decide⟩ ⟨15517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136235) = [(15515, 2), (15516, 2), (15517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum098 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum099 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum100 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum098 (mem077 Elkies28.K28R077.datum098 hm0) ⟨15515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum099 (mem077 Elkies28.K28R077.datum099 hm1) ⟨15516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum100 (mem077 Elkies28.K28R077.datum100 hm2) ⟨15517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136235

namespace Row136236
local instance : Fact (Nat.Prime 169259) := ⟨Elkies28.K28R077.datum102.prime⟩
noncomputable def split : SplitData 169259 where
  t0 := Elkies28.K28R077.datum102.translatedRoot
  t1 := Elkies28.K28R077.datum103.translatedRoot
  t2 := Elkies28.K28R077.datum104.translatedRoot
  exponent := Elkies28.K28R077.datum102.exponent
  root0 := Elkies28.K28R077.datum102.root
  root1 := Elkies28.K28R077.datum103.root
  root2 := Elkies28.K28R077.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15519, by decide⟩ ⟨15520, by decide⟩ ⟨15521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136236) = [(15519, 2), (15520, 2), (15521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum102 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum103 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum104 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum102 (mem077 Elkies28.K28R077.datum102 hm0) ⟨15519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum103 (mem077 Elkies28.K28R077.datum103 hm1) ⟨15520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum104 (mem077 Elkies28.K28R077.datum104 hm2) ⟨15521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136236

namespace Row136237
local instance : Fact (Nat.Prime 169313) := ⟨Elkies28.K28R077.datum106.prime⟩
noncomputable def split : SplitData 169313 where
  t0 := Elkies28.K28R077.datum106.translatedRoot
  t1 := Elkies28.K28R077.datum107.translatedRoot
  t2 := Elkies28.K28R077.datum108.translatedRoot
  exponent := Elkies28.K28R077.datum106.exponent
  root0 := Elkies28.K28R077.datum106.root
  root1 := Elkies28.K28R077.datum107.root
  root2 := Elkies28.K28R077.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15523, by decide⟩ ⟨15524, by decide⟩ ⟨15525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136237) = [(15523, 2), (15524, 2), (15525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum106 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum107 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum108 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum106 (mem077 Elkies28.K28R077.datum106 hm0) ⟨15523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum107 (mem077 Elkies28.K28R077.datum107 hm1) ⟨15524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum108 (mem077 Elkies28.K28R077.datum108 hm2) ⟨15525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136237

namespace Row136238
local instance : Fact (Nat.Prime 169319) := ⟨Elkies28.K28R077.datum109.prime⟩
noncomputable def split : SplitData 169319 where
  t0 := Elkies28.K28R077.datum109.translatedRoot
  t1 := Elkies28.K28R077.datum110.translatedRoot
  t2 := Elkies28.K28R077.datum111.translatedRoot
  exponent := Elkies28.K28R077.datum109.exponent
  root0 := Elkies28.K28R077.datum109.root
  root1 := Elkies28.K28R077.datum110.root
  root2 := Elkies28.K28R077.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15526, by decide⟩ ⟨15527, by decide⟩ ⟨15528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136238) = [(15526, 2), (15527, 2), (15528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum109 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum110 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum111 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum109 (mem077 Elkies28.K28R077.datum109 hm0) ⟨15526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum110 (mem077 Elkies28.K28R077.datum110 hm1) ⟨15527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum111 (mem077 Elkies28.K28R077.datum111 hm2) ⟨15528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136238

namespace Row136239
local instance : Fact (Nat.Prime 169457) := ⟨Elkies28.K28R077.datum115.prime⟩
noncomputable def split : SplitData 169457 where
  t0 := Elkies28.K28R077.datum115.translatedRoot
  t1 := Elkies28.K28R077.datum116.translatedRoot
  t2 := Elkies28.K28R077.datum117.translatedRoot
  exponent := Elkies28.K28R077.datum115.exponent
  root0 := Elkies28.K28R077.datum115.root
  root1 := Elkies28.K28R077.datum116.root
  root2 := Elkies28.K28R077.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15532, by decide⟩ ⟨15533, by decide⟩ ⟨15534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136239) = [(15532, 2), (15533, 2), (15534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum115 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum116 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum117 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum115 (mem077 Elkies28.K28R077.datum115 hm0) ⟨15532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum116 (mem077 Elkies28.K28R077.datum116 hm1) ⟨15533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum117 (mem077 Elkies28.K28R077.datum117 hm2) ⟨15534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136239

namespace Row136240
local instance : Fact (Nat.Prime 169583) := ⟨Elkies28.K28R077.datum126.prime⟩
noncomputable def split : SplitData 169583 where
  t0 := Elkies28.K28R077.datum126.translatedRoot
  t1 := Elkies28.K28R077.datum127.translatedRoot
  t2 := Elkies28.K28R077.datum128.translatedRoot
  exponent := Elkies28.K28R077.datum126.exponent
  root0 := Elkies28.K28R077.datum126.root
  root1 := Elkies28.K28R077.datum127.root
  root2 := Elkies28.K28R077.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15543, by decide⟩ ⟨15544, by decide⟩ ⟨15545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136240) = [(15543, 2), (15544, 2), (15545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum126 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum127 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum128 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum126 (mem077 Elkies28.K28R077.datum126 hm0) ⟨15543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum127 (mem077 Elkies28.K28R077.datum127 hm1) ⟨15544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum128 (mem077 Elkies28.K28R077.datum128 hm2) ⟨15545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136240

namespace Row136241
local instance : Fact (Nat.Prime 169633) := ⟨Elkies28.K28R077.datum129.prime⟩
noncomputable def split : SplitData 169633 where
  t0 := Elkies28.K28R077.datum129.translatedRoot
  t1 := Elkies28.K28R077.datum130.translatedRoot
  t2 := Elkies28.K28R077.datum131.translatedRoot
  exponent := Elkies28.K28R077.datum129.exponent
  root0 := Elkies28.K28R077.datum129.root
  root1 := Elkies28.K28R077.datum130.root
  root2 := Elkies28.K28R077.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15546, by decide⟩ ⟨15547, by decide⟩ ⟨15548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136241) = [(15546, 2), (15547, 2), (15548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum129 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum130 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum131 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum129 (mem077 Elkies28.K28R077.datum129 hm0) ⟨15546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum130 (mem077 Elkies28.K28R077.datum130 hm1) ⟨15547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum131 (mem077 Elkies28.K28R077.datum131 hm2) ⟨15548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136241

namespace Row136242
local instance : Fact (Nat.Prime 169639) := ⟨Elkies28.K28R077.datum132.prime⟩
noncomputable def split : SplitData 169639 where
  t0 := Elkies28.K28R077.datum132.translatedRoot
  t1 := Elkies28.K28R077.datum133.translatedRoot
  t2 := Elkies28.K28R077.datum134.translatedRoot
  exponent := Elkies28.K28R077.datum132.exponent
  root0 := Elkies28.K28R077.datum132.root
  root1 := Elkies28.K28R077.datum133.root
  root2 := Elkies28.K28R077.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15549, by decide⟩ ⟨15550, by decide⟩ ⟨15551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136242) = [(15549, 2), (15550, 2), (15551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum132 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum133 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum134 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum132 (mem077 Elkies28.K28R077.datum132 hm0) ⟨15549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum133 (mem077 Elkies28.K28R077.datum133 hm1) ⟨15550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum134 (mem077 Elkies28.K28R077.datum134 hm2) ⟨15551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136242

namespace Row136243
local instance : Fact (Nat.Prime 169709) := ⟨Elkies28.K28R077.datum140.prime⟩
noncomputable def split : SplitData 169709 where
  t0 := Elkies28.K28R077.datum140.translatedRoot
  t1 := Elkies28.K28R077.datum141.translatedRoot
  t2 := Elkies28.K28R077.datum142.translatedRoot
  exponent := Elkies28.K28R077.datum140.exponent
  root0 := Elkies28.K28R077.datum140.root
  root1 := Elkies28.K28R077.datum141.root
  root2 := Elkies28.K28R077.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15557, by decide⟩ ⟨15558, by decide⟩ ⟨15559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136243) = [(15557, 2), (15558, 2), (15559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum140 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum141 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum142 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum140 (mem077 Elkies28.K28R077.datum140 hm0) ⟨15557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum141 (mem077 Elkies28.K28R077.datum141 hm1) ⟨15558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum142 (mem077 Elkies28.K28R077.datum142 hm2) ⟨15559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136243

namespace Row136244
local instance : Fact (Nat.Prime 169753) := ⟨Elkies28.K28R077.datum145.prime⟩
noncomputable def split : SplitData 169753 where
  t0 := Elkies28.K28R077.datum145.translatedRoot
  t1 := Elkies28.K28R077.datum146.translatedRoot
  t2 := Elkies28.K28R077.datum147.translatedRoot
  exponent := Elkies28.K28R077.datum145.exponent
  root0 := Elkies28.K28R077.datum145.root
  root1 := Elkies28.K28R077.datum146.root
  root2 := Elkies28.K28R077.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15562, by decide⟩ ⟨15563, by decide⟩ ⟨15564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136244) = [(15562, 2), (15563, 2), (15564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum145 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum146 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum147 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum145 (mem077 Elkies28.K28R077.datum145 hm0) ⟨15562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum146 (mem077 Elkies28.K28R077.datum146 hm1) ⟨15563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum147 (mem077 Elkies28.K28R077.datum147 hm2) ⟨15564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136244

namespace Row136245
local instance : Fact (Nat.Prime 169789) := ⟨Elkies28.K28R077.datum150.prime⟩
noncomputable def split : SplitData 169789 where
  t0 := Elkies28.K28R077.datum150.translatedRoot
  t1 := Elkies28.K28R077.datum151.translatedRoot
  t2 := Elkies28.K28R077.datum152.translatedRoot
  exponent := Elkies28.K28R077.datum150.exponent
  root0 := Elkies28.K28R077.datum150.root
  root1 := Elkies28.K28R077.datum151.root
  root2 := Elkies28.K28R077.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15567, by decide⟩ ⟨15568, by decide⟩ ⟨15569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136245) = [(15567, 2), (15568, 2), (15569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum150 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum151 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum152 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum150 (mem077 Elkies28.K28R077.datum150 hm0) ⟨15567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum151 (mem077 Elkies28.K28R077.datum151 hm1) ⟨15568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum152 (mem077 Elkies28.K28R077.datum152 hm2) ⟨15569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136245

namespace Row136246
local instance : Fact (Nat.Prime 169891) := ⟨Elkies28.K28R077.datum158.prime⟩
noncomputable def split : SplitData 169891 where
  t0 := Elkies28.K28R077.datum158.translatedRoot
  t1 := Elkies28.K28R077.datum159.translatedRoot
  t2 := Elkies28.K28R077.datum160.translatedRoot
  exponent := Elkies28.K28R077.datum158.exponent
  root0 := Elkies28.K28R077.datum158.root
  root1 := Elkies28.K28R077.datum159.root
  root2 := Elkies28.K28R077.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15575, by decide⟩ ⟨15576, by decide⟩ ⟨15577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136246) = [(15575, 2), (15576, 2), (15577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum158 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum159 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum160 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum158 (mem077 Elkies28.K28R077.datum158 hm0) ⟨15575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum159 (mem077 Elkies28.K28R077.datum159 hm1) ⟨15576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum160 (mem077 Elkies28.K28R077.datum160 hm2) ⟨15577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136246

namespace Row136247
local instance : Fact (Nat.Prime 169913) := ⟨Elkies28.K28R077.datum161.prime⟩
noncomputable def split : SplitData 169913 where
  t0 := Elkies28.K28R077.datum161.translatedRoot
  t1 := Elkies28.K28R077.datum162.translatedRoot
  t2 := Elkies28.K28R077.datum163.translatedRoot
  exponent := Elkies28.K28R077.datum161.exponent
  root0 := Elkies28.K28R077.datum161.root
  root1 := Elkies28.K28R077.datum162.root
  root2 := Elkies28.K28R077.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨15578, by decide⟩ ⟨15579, by decide⟩ ⟨15580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136247) = [(15578, 2), (15579, 2), (15580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum161 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum162 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R077.datum163 ∈ Elkies28.K28C077.rawData := by simp [Elkies28.K28C077.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R077.datum161 (mem077 Elkies28.K28R077.datum161 hm0) ⟨15578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum162 (mem077 Elkies28.K28R077.datum162 hm1) ⟨15579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R077.datum163 (mem077 Elkies28.K28R077.datum163 hm2) ⟨15580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136247

def part000 : List (Fin 149155) := [rowFin 136148, rowFin 136149, rowFin 136150, rowFin 136151, rowFin 136152, rowFin 136153, rowFin 136154, rowFin 136155, rowFin 136156, rowFin 136157]

def part001 : List (Fin 149155) := [rowFin 136158, rowFin 136159, rowFin 136160, rowFin 136161, rowFin 136162, rowFin 136163, rowFin 136164, rowFin 136165, rowFin 136166, rowFin 136167]

def part002 : List (Fin 149155) := [rowFin 136168, rowFin 136169, rowFin 136170, rowFin 136171, rowFin 136172, rowFin 136173, rowFin 136174, rowFin 136175, rowFin 136176, rowFin 136177]

def part003 : List (Fin 149155) := [rowFin 136178, rowFin 136179, rowFin 136180, rowFin 136181, rowFin 136182, rowFin 136183, rowFin 136184, rowFin 136185, rowFin 136186, rowFin 136187]

def part004 : List (Fin 149155) := [rowFin 136188, rowFin 136189, rowFin 136190, rowFin 136191, rowFin 136192, rowFin 136193, rowFin 136194, rowFin 136195, rowFin 136196, rowFin 136197]

def part005 : List (Fin 149155) := [rowFin 136198, rowFin 136199, rowFin 136200, rowFin 136201, rowFin 136202, rowFin 136203, rowFin 136204, rowFin 136205, rowFin 136206, rowFin 136207]

def part006 : List (Fin 149155) := [rowFin 136208, rowFin 136209, rowFin 136210, rowFin 136211, rowFin 136212, rowFin 136213, rowFin 136214, rowFin 136215, rowFin 136216, rowFin 136217]

def part007 : List (Fin 149155) := [rowFin 136218, rowFin 136219, rowFin 136220, rowFin 136221, rowFin 136222, rowFin 136223, rowFin 136224, rowFin 136225, rowFin 136226, rowFin 136227]

def part008 : List (Fin 149155) := [rowFin 136228, rowFin 136229, rowFin 136230, rowFin 136231, rowFin 136232, rowFin 136233, rowFin 136234, rowFin 136235, rowFin 136236, rowFin 136237]

def part009 : List (Fin 149155) := [rowFin 136238, rowFin 136239, rowFin 136240, rowFin 136241, rowFin 136242, rowFin 136243, rowFin 136244, rowFin 136245, rowFin 136246, rowFin 136247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136148.done (And.intro Row136149.done (And.intro Row136150.done (And.intro Row136151.done (And.intro Row136152.done (And.intro Row136153.done (And.intro Row136154.done (And.intro Row136155.done (And.intro Row136156.done (Row136157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136158.done (And.intro Row136159.done (And.intro Row136160.done (And.intro Row136161.done (And.intro Row136162.done (And.intro Row136163.done (And.intro Row136164.done (And.intro Row136165.done (And.intro Row136166.done (Row136167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136168.done (And.intro Row136169.done (And.intro Row136170.done (And.intro Row136171.done (And.intro Row136172.done (And.intro Row136173.done (And.intro Row136174.done (And.intro Row136175.done (And.intro Row136176.done (Row136177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136178.done (And.intro Row136179.done (And.intro Row136180.done (And.intro Row136181.done (And.intro Row136182.done (And.intro Row136183.done (And.intro Row136184.done (And.intro Row136185.done (And.intro Row136186.done (Row136187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136188.done (And.intro Row136189.done (And.intro Row136190.done (And.intro Row136191.done (And.intro Row136192.done (And.intro Row136193.done (And.intro Row136194.done (And.intro Row136195.done (And.intro Row136196.done (Row136197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136198.done (And.intro Row136199.done (And.intro Row136200.done (And.intro Row136201.done (And.intro Row136202.done (And.intro Row136203.done (And.intro Row136204.done (And.intro Row136205.done (And.intro Row136206.done (Row136207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136208.done (And.intro Row136209.done (And.intro Row136210.done (And.intro Row136211.done (And.intro Row136212.done (And.intro Row136213.done (And.intro Row136214.done (And.intro Row136215.done (And.intro Row136216.done (Row136217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136218.done (And.intro Row136219.done (And.intro Row136220.done (And.intro Row136221.done (And.intro Row136222.done (And.intro Row136223.done (And.intro Row136224.done (And.intro Row136225.done (And.intro Row136226.done (Row136227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136228.done (And.intro Row136229.done (And.intro Row136230.done (And.intro Row136231.done (And.intro Row136232.done (And.intro Row136233.done (And.intro Row136234.done (And.intro Row136235.done (And.intro Row136236.done (Row136237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136238.done (And.intro Row136239.done (And.intro Row136240.done (And.intro Row136241.done (And.intro Row136242.done (And.intro Row136243.done (And.intro Row136244.done (And.intro Row136245.done (And.intro Row136246.done (Row136247.done)))))))))

theorem proofsThrough001 : (part000 ++ part001).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofs000, proofs001⟩

theorem proofsThrough002 : (part000 ++ part001 ++ part002).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough001, proofs002⟩

theorem proofsThrough003 : (part000 ++ part001 ++ part002 ++ part003).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough002, proofs003⟩

theorem proofsThrough004 : (part000 ++ part001 ++ part002 ++ part003 ++ part004).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough003, proofs004⟩

theorem proofsThrough005 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough004, proofs005⟩

theorem proofsThrough006 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough005, proofs006⟩

theorem proofsThrough007 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough006, proofs007⟩

theorem proofsThrough008 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough007, proofs008⟩

theorem proofsThrough009 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough008, proofs009⟩

theorem proofs : indices.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough009, (by simp)⟩

theorem done {i : Fin 149155} (hi : i ∈ indices) :
    ordinaryPi (FullData.A.row i) = 0 :=
  (List.forall_iff_forall_mem.mp proofs) i hi


end
end Elkies28.ScalarShards.G026
