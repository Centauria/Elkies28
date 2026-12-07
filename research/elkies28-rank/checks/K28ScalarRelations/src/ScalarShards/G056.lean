import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q039
import roots.K28Q040

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G056
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem165 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C165.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem166 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C166.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem167 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C167.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))

private lemma mem168 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C168.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

namespace Row139148
local instance : Fact (Nat.Prime 391063) := ⟨Elkies28.K28Q039.datum054.prime⟩
noncomputable def split : SplitData 391063 where
  t0 := Elkies28.K28Q039.datum054.translatedRoot
  t1 := Elkies28.K28Q039.datum055.translatedRoot
  t2 := Elkies28.K28Q039.datum056.translatedRoot
  exponent := Elkies28.K28Q039.datum054.exponent
  root0 := Elkies28.K28Q039.datum054.root
  root1 := Elkies28.K28Q039.datum055.root
  root2 := Elkies28.K28Q039.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33071, by decide⟩ ⟨33072, by decide⟩ ⟨33073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139148) = [(33071, 2), (33072, 2), (33073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum054 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum055 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum056 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum054 (mem165 Elkies28.K28Q039.datum054 hm0) ⟨33071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum055 (mem165 Elkies28.K28Q039.datum055 hm1) ⟨33072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum056 (mem165 Elkies28.K28Q039.datum056 hm2) ⟨33073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139148

namespace Row139149
local instance : Fact (Nat.Prime 391133) := ⟨Elkies28.K28Q039.datum060.prime⟩
noncomputable def split : SplitData 391133 where
  t0 := Elkies28.K28Q039.datum060.translatedRoot
  t1 := Elkies28.K28Q039.datum061.translatedRoot
  t2 := Elkies28.K28Q039.datum062.translatedRoot
  exponent := Elkies28.K28Q039.datum060.exponent
  root0 := Elkies28.K28Q039.datum060.root
  root1 := Elkies28.K28Q039.datum061.root
  root2 := Elkies28.K28Q039.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33077, by decide⟩ ⟨33078, by decide⟩ ⟨33079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139149) = [(33077, 2), (33078, 2), (33079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum060 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum061 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum062 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum060 (mem165 Elkies28.K28Q039.datum060 hm0) ⟨33077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum061 (mem165 Elkies28.K28Q039.datum061 hm1) ⟨33078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum062 (mem165 Elkies28.K28Q039.datum062 hm2) ⟨33079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139149

namespace Row139150
local instance : Fact (Nat.Prime 391159) := ⟨Elkies28.K28Q039.datum064.prime⟩
noncomputable def split : SplitData 391159 where
  t0 := Elkies28.K28Q039.datum064.translatedRoot
  t1 := Elkies28.K28Q039.datum065.translatedRoot
  t2 := Elkies28.K28Q039.datum066.translatedRoot
  exponent := Elkies28.K28Q039.datum064.exponent
  root0 := Elkies28.K28Q039.datum064.root
  root1 := Elkies28.K28Q039.datum065.root
  root2 := Elkies28.K28Q039.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33081, by decide⟩ ⟨33082, by decide⟩ ⟨33083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139150) = [(33081, 2), (33082, 2), (33083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum064 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum065 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum066 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum064 (mem165 Elkies28.K28Q039.datum064 hm0) ⟨33081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum065 (mem165 Elkies28.K28Q039.datum065 hm1) ⟨33082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum066 (mem165 Elkies28.K28Q039.datum066 hm2) ⟨33083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139150

namespace Row139151
local instance : Fact (Nat.Prime 391177) := ⟨Elkies28.K28Q039.datum068.prime⟩
noncomputable def split : SplitData 391177 where
  t0 := Elkies28.K28Q039.datum068.translatedRoot
  t1 := Elkies28.K28Q039.datum069.translatedRoot
  t2 := Elkies28.K28Q039.datum070.translatedRoot
  exponent := Elkies28.K28Q039.datum068.exponent
  root0 := Elkies28.K28Q039.datum068.root
  root1 := Elkies28.K28Q039.datum069.root
  root2 := Elkies28.K28Q039.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33085, by decide⟩ ⟨33086, by decide⟩ ⟨33087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139151) = [(33085, 2), (33086, 2), (33087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum068 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum069 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum070 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum068 (mem165 Elkies28.K28Q039.datum068 hm0) ⟨33085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum069 (mem165 Elkies28.K28Q039.datum069 hm1) ⟨33086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum070 (mem165 Elkies28.K28Q039.datum070 hm2) ⟨33087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139151

namespace Row139152
local instance : Fact (Nat.Prime 391247) := ⟨Elkies28.K28Q039.datum075.prime⟩
noncomputable def split : SplitData 391247 where
  t0 := Elkies28.K28Q039.datum075.translatedRoot
  t1 := Elkies28.K28Q039.datum076.translatedRoot
  t2 := Elkies28.K28Q039.datum077.translatedRoot
  exponent := Elkies28.K28Q039.datum075.exponent
  root0 := Elkies28.K28Q039.datum075.root
  root1 := Elkies28.K28Q039.datum076.root
  root2 := Elkies28.K28Q039.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33092, by decide⟩ ⟨33093, by decide⟩ ⟨33094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139152) = [(33092, 2), (33093, 2), (33094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum075 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum076 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum077 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum075 (mem165 Elkies28.K28Q039.datum075 hm0) ⟨33092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum076 (mem165 Elkies28.K28Q039.datum076 hm1) ⟨33093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum077 (mem165 Elkies28.K28Q039.datum077 hm2) ⟨33094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139152

namespace Row139153
local instance : Fact (Nat.Prime 391249) := ⟨Elkies28.K28Q039.datum078.prime⟩
noncomputable def split : SplitData 391249 where
  t0 := Elkies28.K28Q039.datum078.translatedRoot
  t1 := Elkies28.K28Q039.datum079.translatedRoot
  t2 := Elkies28.K28Q039.datum080.translatedRoot
  exponent := Elkies28.K28Q039.datum078.exponent
  root0 := Elkies28.K28Q039.datum078.root
  root1 := Elkies28.K28Q039.datum079.root
  root2 := Elkies28.K28Q039.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33095, by decide⟩ ⟨33096, by decide⟩ ⟨33097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139153) = [(33095, 2), (33096, 2), (33097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum078 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum079 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum080 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum078 (mem165 Elkies28.K28Q039.datum078 hm0) ⟨33095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum079 (mem165 Elkies28.K28Q039.datum079 hm1) ⟨33096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum080 (mem165 Elkies28.K28Q039.datum080 hm2) ⟨33097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139153

namespace Row139154
local instance : Fact (Nat.Prime 391301) := ⟨Elkies28.K28Q039.datum084.prime⟩
noncomputable def split : SplitData 391301 where
  t0 := Elkies28.K28Q039.datum084.translatedRoot
  t1 := Elkies28.K28Q039.datum085.translatedRoot
  t2 := Elkies28.K28Q039.datum086.translatedRoot
  exponent := Elkies28.K28Q039.datum084.exponent
  root0 := Elkies28.K28Q039.datum084.root
  root1 := Elkies28.K28Q039.datum085.root
  root2 := Elkies28.K28Q039.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33101, by decide⟩ ⟨33102, by decide⟩ ⟨33103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139154) = [(33101, 2), (33102, 2), (33103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum084 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum085 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum086 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum084 (mem165 Elkies28.K28Q039.datum084 hm0) ⟨33101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum085 (mem165 Elkies28.K28Q039.datum085 hm1) ⟨33102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum086 (mem165 Elkies28.K28Q039.datum086 hm2) ⟨33103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139154

namespace Row139155
local instance : Fact (Nat.Prime 391351) := ⟨Elkies28.K28Q039.datum089.prime⟩
noncomputable def split : SplitData 391351 where
  t0 := Elkies28.K28Q039.datum089.translatedRoot
  t1 := Elkies28.K28Q039.datum090.translatedRoot
  t2 := Elkies28.K28Q039.datum091.translatedRoot
  exponent := Elkies28.K28Q039.datum089.exponent
  root0 := Elkies28.K28Q039.datum089.root
  root1 := Elkies28.K28Q039.datum090.root
  root2 := Elkies28.K28Q039.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33106, by decide⟩ ⟨33107, by decide⟩ ⟨33108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139155) = [(33106, 2), (33107, 2), (33108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum089 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum090 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum091 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum089 (mem165 Elkies28.K28Q039.datum089 hm0) ⟨33106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum090 (mem165 Elkies28.K28Q039.datum090 hm1) ⟨33107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum091 (mem165 Elkies28.K28Q039.datum091 hm2) ⟨33108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139155

namespace Row139156
local instance : Fact (Nat.Prime 391373) := ⟨Elkies28.K28Q039.datum093.prime⟩
noncomputable def split : SplitData 391373 where
  t0 := Elkies28.K28Q039.datum093.translatedRoot
  t1 := Elkies28.K28Q039.datum094.translatedRoot
  t2 := Elkies28.K28Q039.datum095.translatedRoot
  exponent := Elkies28.K28Q039.datum093.exponent
  root0 := Elkies28.K28Q039.datum093.root
  root1 := Elkies28.K28Q039.datum094.root
  root2 := Elkies28.K28Q039.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33110, by decide⟩ ⟨33111, by decide⟩ ⟨33112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139156) = [(33110, 2), (33111, 2), (33112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum093 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum094 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum095 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum093 (mem165 Elkies28.K28Q039.datum093 hm0) ⟨33110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum094 (mem165 Elkies28.K28Q039.datum094 hm1) ⟨33111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum095 (mem165 Elkies28.K28Q039.datum095 hm2) ⟨33112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139156

namespace Row139157
local instance : Fact (Nat.Prime 391487) := ⟨Elkies28.K28Q039.datum101.prime⟩
noncomputable def split : SplitData 391487 where
  t0 := Elkies28.K28Q039.datum101.translatedRoot
  t1 := Elkies28.K28Q039.datum102.translatedRoot
  t2 := Elkies28.K28Q039.datum103.translatedRoot
  exponent := Elkies28.K28Q039.datum101.exponent
  root0 := Elkies28.K28Q039.datum101.root
  root1 := Elkies28.K28Q039.datum102.root
  root2 := Elkies28.K28Q039.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33118, by decide⟩ ⟨33119, by decide⟩ ⟨33120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139157) = [(33118, 2), (33119, 2), (33120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum101 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum102 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum103 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum101 (mem165 Elkies28.K28Q039.datum101 hm0) ⟨33118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum102 (mem165 Elkies28.K28Q039.datum102 hm1) ⟨33119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum103 (mem165 Elkies28.K28Q039.datum103 hm2) ⟨33120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139157

namespace Row139158
local instance : Fact (Nat.Prime 391691) := ⟨Elkies28.K28Q039.datum110.prime⟩
noncomputable def split : SplitData 391691 where
  t0 := Elkies28.K28Q039.datum110.translatedRoot
  t1 := Elkies28.K28Q039.datum111.translatedRoot
  t2 := Elkies28.K28Q039.datum112.translatedRoot
  exponent := Elkies28.K28Q039.datum110.exponent
  root0 := Elkies28.K28Q039.datum110.root
  root1 := Elkies28.K28Q039.datum111.root
  root2 := Elkies28.K28Q039.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33127, by decide⟩ ⟨33128, by decide⟩ ⟨33129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139158) = [(33127, 2), (33128, 2), (33129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum110 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum111 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum112 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum110 (mem165 Elkies28.K28Q039.datum110 hm0) ⟨33127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum111 (mem165 Elkies28.K28Q039.datum111 hm1) ⟨33128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum112 (mem165 Elkies28.K28Q039.datum112 hm2) ⟨33129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139158

namespace Row139159
local instance : Fact (Nat.Prime 391753) := ⟨Elkies28.K28Q039.datum115.prime⟩
noncomputable def split : SplitData 391753 where
  t0 := Elkies28.K28Q039.datum115.translatedRoot
  t1 := Elkies28.K28Q039.datum116.translatedRoot
  t2 := Elkies28.K28Q039.datum117.translatedRoot
  exponent := Elkies28.K28Q039.datum115.exponent
  root0 := Elkies28.K28Q039.datum115.root
  root1 := Elkies28.K28Q039.datum116.root
  root2 := Elkies28.K28Q039.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33132, by decide⟩ ⟨33133, by decide⟩ ⟨33134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139159) = [(33132, 2), (33133, 2), (33134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum115 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum116 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum117 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum115 (mem165 Elkies28.K28Q039.datum115 hm0) ⟨33132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum116 (mem165 Elkies28.K28Q039.datum116 hm1) ⟨33133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum117 (mem165 Elkies28.K28Q039.datum117 hm2) ⟨33134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139159

namespace Row139160
local instance : Fact (Nat.Prime 391861) := ⟨Elkies28.K28Q039.datum122.prime⟩
noncomputable def split : SplitData 391861 where
  t0 := Elkies28.K28Q039.datum122.translatedRoot
  t1 := Elkies28.K28Q039.datum123.translatedRoot
  t2 := Elkies28.K28Q039.datum124.translatedRoot
  exponent := Elkies28.K28Q039.datum122.exponent
  root0 := Elkies28.K28Q039.datum122.root
  root1 := Elkies28.K28Q039.datum123.root
  root2 := Elkies28.K28Q039.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33139, by decide⟩ ⟨33140, by decide⟩ ⟨33141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139160) = [(33139, 2), (33140, 2), (33141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum122 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum123 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum124 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum122 (mem165 Elkies28.K28Q039.datum122 hm0) ⟨33139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum123 (mem165 Elkies28.K28Q039.datum123 hm1) ⟨33140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum124 (mem165 Elkies28.K28Q039.datum124 hm2) ⟨33141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139160

namespace Row139161
local instance : Fact (Nat.Prime 391903) := ⟨Elkies28.K28Q039.datum129.prime⟩
noncomputable def split : SplitData 391903 where
  t0 := Elkies28.K28Q039.datum129.translatedRoot
  t1 := Elkies28.K28Q039.datum130.translatedRoot
  t2 := Elkies28.K28Q039.datum131.translatedRoot
  exponent := Elkies28.K28Q039.datum129.exponent
  root0 := Elkies28.K28Q039.datum129.root
  root1 := Elkies28.K28Q039.datum130.root
  root2 := Elkies28.K28Q039.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33146, by decide⟩ ⟨33147, by decide⟩ ⟨33148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139161) = [(33146, 2), (33147, 2), (33148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum129 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum130 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum131 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum129 (mem165 Elkies28.K28Q039.datum129 hm0) ⟨33146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum130 (mem165 Elkies28.K28Q039.datum130 hm1) ⟨33147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum131 (mem165 Elkies28.K28Q039.datum131 hm2) ⟨33148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139161

namespace Row139162
local instance : Fact (Nat.Prime 392053) := ⟨Elkies28.K28Q039.datum136.prime⟩
noncomputable def split : SplitData 392053 where
  t0 := Elkies28.K28Q039.datum136.translatedRoot
  t1 := Elkies28.K28Q039.datum137.translatedRoot
  t2 := Elkies28.K28Q039.datum138.translatedRoot
  exponent := Elkies28.K28Q039.datum136.exponent
  root0 := Elkies28.K28Q039.datum136.root
  root1 := Elkies28.K28Q039.datum137.root
  root2 := Elkies28.K28Q039.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33153, by decide⟩ ⟨33154, by decide⟩ ⟨33155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139162) = [(33153, 2), (33154, 2), (33155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum136 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum137 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum138 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum136 (mem165 Elkies28.K28Q039.datum136 hm0) ⟨33153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum137 (mem165 Elkies28.K28Q039.datum137 hm1) ⟨33154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum138 (mem165 Elkies28.K28Q039.datum138 hm2) ⟨33155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139162

namespace Row139163
local instance : Fact (Nat.Prime 392087) := ⟨Elkies28.K28Q039.datum140.prime⟩
noncomputable def split : SplitData 392087 where
  t0 := Elkies28.K28Q039.datum140.translatedRoot
  t1 := Elkies28.K28Q039.datum141.translatedRoot
  t2 := Elkies28.K28Q039.datum142.translatedRoot
  exponent := Elkies28.K28Q039.datum140.exponent
  root0 := Elkies28.K28Q039.datum140.root
  root1 := Elkies28.K28Q039.datum141.root
  root2 := Elkies28.K28Q039.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33157, by decide⟩ ⟨33158, by decide⟩ ⟨33159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139163) = [(33157, 2), (33158, 2), (33159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum140 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum141 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum142 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum140 (mem165 Elkies28.K28Q039.datum140 hm0) ⟨33157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum141 (mem165 Elkies28.K28Q039.datum141 hm1) ⟨33158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum142 (mem165 Elkies28.K28Q039.datum142 hm2) ⟨33159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139163

namespace Row139164
local instance : Fact (Nat.Prime 392111) := ⟨Elkies28.K28Q039.datum144.prime⟩
noncomputable def split : SplitData 392111 where
  t0 := Elkies28.K28Q039.datum144.translatedRoot
  t1 := Elkies28.K28Q039.datum145.translatedRoot
  t2 := Elkies28.K28Q039.datum146.translatedRoot
  exponent := Elkies28.K28Q039.datum144.exponent
  root0 := Elkies28.K28Q039.datum144.root
  root1 := Elkies28.K28Q039.datum145.root
  root2 := Elkies28.K28Q039.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33161, by decide⟩ ⟨33162, by decide⟩ ⟨33163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139164) = [(33161, 2), (33162, 2), (33163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum144 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum145 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum146 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum144 (mem165 Elkies28.K28Q039.datum144 hm0) ⟨33161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum145 (mem165 Elkies28.K28Q039.datum145 hm1) ⟨33162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum146 (mem165 Elkies28.K28Q039.datum146 hm2) ⟨33163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139164

namespace Row139165
local instance : Fact (Nat.Prime 392213) := ⟨Elkies28.K28Q039.datum150.prime⟩
noncomputable def split : SplitData 392213 where
  t0 := Elkies28.K28Q039.datum150.translatedRoot
  t1 := Elkies28.K28Q039.datum151.translatedRoot
  t2 := Elkies28.K28Q039.datum152.translatedRoot
  exponent := Elkies28.K28Q039.datum150.exponent
  root0 := Elkies28.K28Q039.datum150.root
  root1 := Elkies28.K28Q039.datum151.root
  root2 := Elkies28.K28Q039.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33167, by decide⟩ ⟨33168, by decide⟩ ⟨33169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139165) = [(33167, 2), (33168, 2), (33169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum150 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum151 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum152 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum150 (mem165 Elkies28.K28Q039.datum150 hm0) ⟨33167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum151 (mem165 Elkies28.K28Q039.datum151 hm1) ⟨33168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum152 (mem165 Elkies28.K28Q039.datum152 hm2) ⟨33169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139165

namespace Row139166
local instance : Fact (Nat.Prime 392299) := ⟨Elkies28.K28Q039.datum159.prime⟩
noncomputable def split : SplitData 392299 where
  t0 := Elkies28.K28Q039.datum159.translatedRoot
  t1 := Elkies28.K28Q039.datum160.translatedRoot
  t2 := Elkies28.K28Q039.datum161.translatedRoot
  exponent := Elkies28.K28Q039.datum159.exponent
  root0 := Elkies28.K28Q039.datum159.root
  root1 := Elkies28.K28Q039.datum160.root
  root2 := Elkies28.K28Q039.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33176, by decide⟩ ⟨33177, by decide⟩ ⟨33178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139166) = [(33176, 2), (33177, 2), (33178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum159 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum160 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum161 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum159 (mem165 Elkies28.K28Q039.datum159 hm0) ⟨33176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum160 (mem165 Elkies28.K28Q039.datum160 hm1) ⟨33177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum161 (mem165 Elkies28.K28Q039.datum161 hm2) ⟨33178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139166

namespace Row139167
local instance : Fact (Nat.Prime 392333) := ⟨Elkies28.K28Q039.datum162.prime⟩
noncomputable def split : SplitData 392333 where
  t0 := Elkies28.K28Q039.datum162.translatedRoot
  t1 := Elkies28.K28Q039.datum163.translatedRoot
  t2 := Elkies28.K28Q039.datum164.translatedRoot
  exponent := Elkies28.K28Q039.datum162.exponent
  root0 := Elkies28.K28Q039.datum162.root
  root1 := Elkies28.K28Q039.datum163.root
  root2 := Elkies28.K28Q039.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33179, by decide⟩ ⟨33180, by decide⟩ ⟨33181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139167) = [(33179, 2), (33180, 2), (33181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum162 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum163 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum164 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum162 (mem165 Elkies28.K28Q039.datum162 hm0) ⟨33179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum163 (mem165 Elkies28.K28Q039.datum163 hm1) ⟨33180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum164 (mem165 Elkies28.K28Q039.datum164 hm2) ⟨33181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139167

namespace Row139168
local instance : Fact (Nat.Prime 392543) := ⟨Elkies28.K28Q039.datum174.prime⟩
noncomputable def split : SplitData 392543 where
  t0 := Elkies28.K28Q039.datum174.translatedRoot
  t1 := Elkies28.K28Q039.datum175.translatedRoot
  t2 := Elkies28.K28Q039.datum176.translatedRoot
  exponent := Elkies28.K28Q039.datum174.exponent
  root0 := Elkies28.K28Q039.datum174.root
  root1 := Elkies28.K28Q039.datum175.root
  root2 := Elkies28.K28Q039.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33191, by decide⟩ ⟨33192, by decide⟩ ⟨33193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139168) = [(33191, 2), (33192, 2), (33193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum174 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum175 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum176 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum174 (mem165 Elkies28.K28Q039.datum174 hm0) ⟨33191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum175 (mem165 Elkies28.K28Q039.datum175 hm1) ⟨33192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum176 (mem165 Elkies28.K28Q039.datum176 hm2) ⟨33193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139168

namespace Row139169
local instance : Fact (Nat.Prime 392593) := ⟨Elkies28.K28Q039.datum178.prime⟩
noncomputable def split : SplitData 392593 where
  t0 := Elkies28.K28Q039.datum178.translatedRoot
  t1 := Elkies28.K28Q039.datum179.translatedRoot
  t2 := Elkies28.K28Q039.datum180.translatedRoot
  exponent := Elkies28.K28Q039.datum178.exponent
  root0 := Elkies28.K28Q039.datum178.root
  root1 := Elkies28.K28Q039.datum179.root
  root2 := Elkies28.K28Q039.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33195, by decide⟩ ⟨33196, by decide⟩ ⟨33197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139169) = [(33195, 2), (33196, 2), (33197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum178 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum179 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum180 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum178 (mem165 Elkies28.K28Q039.datum178 hm0) ⟨33195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum179 (mem165 Elkies28.K28Q039.datum179 hm1) ⟨33196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum180 (mem165 Elkies28.K28Q039.datum180 hm2) ⟨33197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139169

namespace Row139170
local instance : Fact (Nat.Prime 392611) := ⟨Elkies28.K28Q039.datum181.prime⟩
noncomputable def split : SplitData 392611 where
  t0 := Elkies28.K28Q039.datum181.translatedRoot
  t1 := Elkies28.K28Q039.datum182.translatedRoot
  t2 := Elkies28.K28Q039.datum183.translatedRoot
  exponent := Elkies28.K28Q039.datum181.exponent
  root0 := Elkies28.K28Q039.datum181.root
  root1 := Elkies28.K28Q039.datum182.root
  root2 := Elkies28.K28Q039.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33198, by decide⟩ ⟨33199, by decide⟩ ⟨33200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139170) = [(33198, 2), (33199, 2), (33200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum181 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum182 ∈ Elkies28.K28C165.rawData := by simp [Elkies28.K28C165.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum183 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum181 (mem165 Elkies28.K28Q039.datum181 hm0) ⟨33198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum182 (mem165 Elkies28.K28Q039.datum182 hm1) ⟨33199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum183 (mem166 Elkies28.K28Q039.datum183 hm2) ⟨33200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139170

namespace Row139171
local instance : Fact (Nat.Prime 392647) := ⟨Elkies28.K28Q039.datum185.prime⟩
noncomputable def split : SplitData 392647 where
  t0 := Elkies28.K28Q039.datum185.translatedRoot
  t1 := Elkies28.K28Q039.datum186.translatedRoot
  t2 := Elkies28.K28Q039.datum187.translatedRoot
  exponent := Elkies28.K28Q039.datum185.exponent
  root0 := Elkies28.K28Q039.datum185.root
  root1 := Elkies28.K28Q039.datum186.root
  root2 := Elkies28.K28Q039.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33202, by decide⟩ ⟨33203, by decide⟩ ⟨33204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139171) = [(33202, 2), (33203, 2), (33204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum185 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum186 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum187 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum185 (mem166 Elkies28.K28Q039.datum185 hm0) ⟨33202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum186 (mem166 Elkies28.K28Q039.datum186 hm1) ⟨33203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum187 (mem166 Elkies28.K28Q039.datum187 hm2) ⟨33204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139171

namespace Row139172
local instance : Fact (Nat.Prime 392699) := ⟨Elkies28.K28Q039.datum188.prime⟩
noncomputable def split : SplitData 392699 where
  t0 := Elkies28.K28Q039.datum188.translatedRoot
  t1 := Elkies28.K28Q039.datum189.translatedRoot
  t2 := Elkies28.K28Q039.datum190.translatedRoot
  exponent := Elkies28.K28Q039.datum188.exponent
  root0 := Elkies28.K28Q039.datum188.root
  root1 := Elkies28.K28Q039.datum189.root
  root2 := Elkies28.K28Q039.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33205, by decide⟩ ⟨33206, by decide⟩ ⟨33207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139172) = [(33205, 2), (33206, 2), (33207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum188 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum189 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum190 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum188 (mem166 Elkies28.K28Q039.datum188 hm0) ⟨33205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum189 (mem166 Elkies28.K28Q039.datum189 hm1) ⟨33206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum190 (mem166 Elkies28.K28Q039.datum190 hm2) ⟨33207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139172

namespace Row139173
local instance : Fact (Nat.Prime 392741) := ⟨Elkies28.K28Q039.datum192.prime⟩
noncomputable def split : SplitData 392741 where
  t0 := Elkies28.K28Q039.datum192.translatedRoot
  t1 := Elkies28.K28Q039.datum193.translatedRoot
  t2 := Elkies28.K28Q039.datum194.translatedRoot
  exponent := Elkies28.K28Q039.datum192.exponent
  root0 := Elkies28.K28Q039.datum192.root
  root1 := Elkies28.K28Q039.datum193.root
  root2 := Elkies28.K28Q039.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33209, by decide⟩ ⟨33210, by decide⟩ ⟨33211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139173) = [(33209, 2), (33210, 2), (33211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum192 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum193 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum194 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum192 (mem166 Elkies28.K28Q039.datum192 hm0) ⟨33209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum193 (mem166 Elkies28.K28Q039.datum193 hm1) ⟨33210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum194 (mem166 Elkies28.K28Q039.datum194 hm2) ⟨33211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139173

namespace Row139174
local instance : Fact (Nat.Prime 392761) := ⟨Elkies28.K28Q039.datum195.prime⟩
noncomputable def split : SplitData 392761 where
  t0 := Elkies28.K28Q039.datum195.translatedRoot
  t1 := Elkies28.K28Q039.datum196.translatedRoot
  t2 := Elkies28.K28Q039.datum197.translatedRoot
  exponent := Elkies28.K28Q039.datum195.exponent
  root0 := Elkies28.K28Q039.datum195.root
  root1 := Elkies28.K28Q039.datum196.root
  root2 := Elkies28.K28Q039.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33212, by decide⟩ ⟨33213, by decide⟩ ⟨33214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139174) = [(33212, 2), (33213, 2), (33214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum195 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum196 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum197 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum195 (mem166 Elkies28.K28Q039.datum195 hm0) ⟨33212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum196 (mem166 Elkies28.K28Q039.datum196 hm1) ⟨33213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum197 (mem166 Elkies28.K28Q039.datum197 hm2) ⟨33214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139174

namespace Row139175
local instance : Fact (Nat.Prime 392831) := ⟨Elkies28.K28Q039.datum200.prime⟩
noncomputable def split : SplitData 392831 where
  t0 := Elkies28.K28Q039.datum200.translatedRoot
  t1 := Elkies28.K28Q039.datum201.translatedRoot
  t2 := Elkies28.K28Q039.datum202.translatedRoot
  exponent := Elkies28.K28Q039.datum200.exponent
  root0 := Elkies28.K28Q039.datum200.root
  root1 := Elkies28.K28Q039.datum201.root
  root2 := Elkies28.K28Q039.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33217, by decide⟩ ⟨33218, by decide⟩ ⟨33219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139175) = [(33217, 2), (33218, 2), (33219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum200 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum201 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum202 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum200 (mem166 Elkies28.K28Q039.datum200 hm0) ⟨33217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum201 (mem166 Elkies28.K28Q039.datum201 hm1) ⟨33218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum202 (mem166 Elkies28.K28Q039.datum202 hm2) ⟨33219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139175

namespace Row139176
local instance : Fact (Nat.Prime 392857) := ⟨Elkies28.K28Q039.datum204.prime⟩
noncomputable def split : SplitData 392857 where
  t0 := Elkies28.K28Q039.datum204.translatedRoot
  t1 := Elkies28.K28Q039.datum205.translatedRoot
  t2 := Elkies28.K28Q039.datum206.translatedRoot
  exponent := Elkies28.K28Q039.datum204.exponent
  root0 := Elkies28.K28Q039.datum204.root
  root1 := Elkies28.K28Q039.datum205.root
  root2 := Elkies28.K28Q039.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33221, by decide⟩ ⟨33222, by decide⟩ ⟨33223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139176) = [(33221, 2), (33222, 2), (33223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum204 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum205 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum206 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum204 (mem166 Elkies28.K28Q039.datum204 hm0) ⟨33221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum205 (mem166 Elkies28.K28Q039.datum205 hm1) ⟨33222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum206 (mem166 Elkies28.K28Q039.datum206 hm2) ⟨33223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139176

namespace Row139177
local instance : Fact (Nat.Prime 392923) := ⟨Elkies28.K28Q039.datum209.prime⟩
noncomputable def split : SplitData 392923 where
  t0 := Elkies28.K28Q039.datum209.translatedRoot
  t1 := Elkies28.K28Q039.datum210.translatedRoot
  t2 := Elkies28.K28Q039.datum211.translatedRoot
  exponent := Elkies28.K28Q039.datum209.exponent
  root0 := Elkies28.K28Q039.datum209.root
  root1 := Elkies28.K28Q039.datum210.root
  root2 := Elkies28.K28Q039.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33226, by decide⟩ ⟨33227, by decide⟩ ⟨33228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139177) = [(33226, 2), (33227, 2), (33228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum209 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum210 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum211 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum209 (mem166 Elkies28.K28Q039.datum209 hm0) ⟨33226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum210 (mem166 Elkies28.K28Q039.datum210 hm1) ⟨33227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum211 (mem166 Elkies28.K28Q039.datum211 hm2) ⟨33228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139177

namespace Row139178
local instance : Fact (Nat.Prime 393007) := ⟨Elkies28.K28Q039.datum216.prime⟩
noncomputable def split : SplitData 393007 where
  t0 := Elkies28.K28Q039.datum216.translatedRoot
  t1 := Elkies28.K28Q039.datum217.translatedRoot
  t2 := Elkies28.K28Q039.datum218.translatedRoot
  exponent := Elkies28.K28Q039.datum216.exponent
  root0 := Elkies28.K28Q039.datum216.root
  root1 := Elkies28.K28Q039.datum217.root
  root2 := Elkies28.K28Q039.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33233, by decide⟩ ⟨33234, by decide⟩ ⟨33235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139178) = [(33233, 2), (33234, 2), (33235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum216 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum217 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum218 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum216 (mem166 Elkies28.K28Q039.datum216 hm0) ⟨33233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum217 (mem166 Elkies28.K28Q039.datum217 hm1) ⟨33234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum218 (mem166 Elkies28.K28Q039.datum218 hm2) ⟨33235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139178

namespace Row139179
local instance : Fact (Nat.Prime 393073) := ⟨Elkies28.K28Q039.datum220.prime⟩
noncomputable def split : SplitData 393073 where
  t0 := Elkies28.K28Q039.datum220.translatedRoot
  t1 := Elkies28.K28Q039.datum221.translatedRoot
  t2 := Elkies28.K28Q039.datum222.translatedRoot
  exponent := Elkies28.K28Q039.datum220.exponent
  root0 := Elkies28.K28Q039.datum220.root
  root1 := Elkies28.K28Q039.datum221.root
  root2 := Elkies28.K28Q039.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33237, by decide⟩ ⟨33238, by decide⟩ ⟨33239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139179) = [(33237, 2), (33238, 2), (33239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum220 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum221 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum222 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum220 (mem166 Elkies28.K28Q039.datum220 hm0) ⟨33237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum221 (mem166 Elkies28.K28Q039.datum221 hm1) ⟨33238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum222 (mem166 Elkies28.K28Q039.datum222 hm2) ⟨33239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139179

namespace Row139180
local instance : Fact (Nat.Prime 393077) := ⟨Elkies28.K28Q039.datum223.prime⟩
noncomputable def split : SplitData 393077 where
  t0 := Elkies28.K28Q039.datum223.translatedRoot
  t1 := Elkies28.K28Q039.datum224.translatedRoot
  t2 := Elkies28.K28Q039.datum225.translatedRoot
  exponent := Elkies28.K28Q039.datum223.exponent
  root0 := Elkies28.K28Q039.datum223.root
  root1 := Elkies28.K28Q039.datum224.root
  root2 := Elkies28.K28Q039.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33240, by decide⟩ ⟨33241, by decide⟩ ⟨33242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139180) = [(33240, 2), (33241, 2), (33242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum223 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum224 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum225 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum223 (mem166 Elkies28.K28Q039.datum223 hm0) ⟨33240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum224 (mem166 Elkies28.K28Q039.datum224 hm1) ⟨33241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum225 (mem166 Elkies28.K28Q039.datum225 hm2) ⟨33242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139180

namespace Row139181
local instance : Fact (Nat.Prime 393083) := ⟨Elkies28.K28Q039.datum226.prime⟩
noncomputable def split : SplitData 393083 where
  t0 := Elkies28.K28Q039.datum226.translatedRoot
  t1 := Elkies28.K28Q039.datum227.translatedRoot
  t2 := Elkies28.K28Q039.datum228.translatedRoot
  exponent := Elkies28.K28Q039.datum226.exponent
  root0 := Elkies28.K28Q039.datum226.root
  root1 := Elkies28.K28Q039.datum227.root
  root2 := Elkies28.K28Q039.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33243, by decide⟩ ⟨33244, by decide⟩ ⟨33245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139181) = [(33243, 2), (33244, 2), (33245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum226 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum227 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum228 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum226 (mem166 Elkies28.K28Q039.datum226 hm0) ⟨33243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum227 (mem166 Elkies28.K28Q039.datum227 hm1) ⟨33244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum228 (mem166 Elkies28.K28Q039.datum228 hm2) ⟨33245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139181

namespace Row139182
local instance : Fact (Nat.Prime 393191) := ⟨Elkies28.K28Q039.datum235.prime⟩
noncomputable def split : SplitData 393191 where
  t0 := Elkies28.K28Q039.datum235.translatedRoot
  t1 := Elkies28.K28Q039.datum236.translatedRoot
  t2 := Elkies28.K28Q039.datum237.translatedRoot
  exponent := Elkies28.K28Q039.datum235.exponent
  root0 := Elkies28.K28Q039.datum235.root
  root1 := Elkies28.K28Q039.datum236.root
  root2 := Elkies28.K28Q039.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33252, by decide⟩ ⟨33253, by decide⟩ ⟨33254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139182) = [(33252, 2), (33253, 2), (33254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum235 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum236 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum237 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum235 (mem166 Elkies28.K28Q039.datum235 hm0) ⟨33252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum236 (mem166 Elkies28.K28Q039.datum236 hm1) ⟨33253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum237 (mem166 Elkies28.K28Q039.datum237 hm2) ⟨33254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139182

namespace Row139183
local instance : Fact (Nat.Prime 393203) := ⟨Elkies28.K28Q039.datum238.prime⟩
noncomputable def split : SplitData 393203 where
  t0 := Elkies28.K28Q039.datum238.translatedRoot
  t1 := Elkies28.K28Q039.datum239.translatedRoot
  t2 := Elkies28.K28Q039.datum240.translatedRoot
  exponent := Elkies28.K28Q039.datum238.exponent
  root0 := Elkies28.K28Q039.datum238.root
  root1 := Elkies28.K28Q039.datum239.root
  root2 := Elkies28.K28Q039.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33255, by decide⟩ ⟨33256, by decide⟩ ⟨33257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139183) = [(33255, 2), (33256, 2), (33257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum238 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum239 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum240 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum238 (mem166 Elkies28.K28Q039.datum238 hm0) ⟨33255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum239 (mem166 Elkies28.K28Q039.datum239 hm1) ⟨33256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum240 (mem166 Elkies28.K28Q039.datum240 hm2) ⟨33257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139183

namespace Row139184
local instance : Fact (Nat.Prime 393209) := ⟨Elkies28.K28Q039.datum241.prime⟩
noncomputable def split : SplitData 393209 where
  t0 := Elkies28.K28Q039.datum241.translatedRoot
  t1 := Elkies28.K28Q039.datum242.translatedRoot
  t2 := Elkies28.K28Q039.datum243.translatedRoot
  exponent := Elkies28.K28Q039.datum241.exponent
  root0 := Elkies28.K28Q039.datum241.root
  root1 := Elkies28.K28Q039.datum242.root
  root2 := Elkies28.K28Q039.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33258, by decide⟩ ⟨33259, by decide⟩ ⟨33260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139184) = [(33258, 2), (33259, 2), (33260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum241 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum242 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum243 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum241 (mem166 Elkies28.K28Q039.datum241 hm0) ⟨33258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum242 (mem166 Elkies28.K28Q039.datum242 hm1) ⟨33259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum243 (mem166 Elkies28.K28Q039.datum243 hm2) ⟨33260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139184

namespace Row139185
local instance : Fact (Nat.Prime 393257) := ⟨Elkies28.K28Q039.datum245.prime⟩
noncomputable def split : SplitData 393257 where
  t0 := Elkies28.K28Q039.datum245.translatedRoot
  t1 := Elkies28.K28Q039.datum246.translatedRoot
  t2 := Elkies28.K28Q039.datum247.translatedRoot
  exponent := Elkies28.K28Q039.datum245.exponent
  root0 := Elkies28.K28Q039.datum245.root
  root1 := Elkies28.K28Q039.datum246.root
  root2 := Elkies28.K28Q039.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33262, by decide⟩ ⟨33263, by decide⟩ ⟨33264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139185) = [(33262, 2), (33263, 2), (33264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum245 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum246 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum247 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum245 (mem166 Elkies28.K28Q039.datum245 hm0) ⟨33262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum246 (mem166 Elkies28.K28Q039.datum246 hm1) ⟨33263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum247 (mem166 Elkies28.K28Q039.datum247 hm2) ⟨33264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139185

namespace Row139186
local instance : Fact (Nat.Prime 393287) := ⟨Elkies28.K28Q039.datum248.prime⟩
noncomputable def split : SplitData 393287 where
  t0 := Elkies28.K28Q039.datum248.translatedRoot
  t1 := Elkies28.K28Q039.datum249.translatedRoot
  t2 := Elkies28.K28Q039.datum250.translatedRoot
  exponent := Elkies28.K28Q039.datum248.exponent
  root0 := Elkies28.K28Q039.datum248.root
  root1 := Elkies28.K28Q039.datum249.root
  root2 := Elkies28.K28Q039.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33265, by decide⟩ ⟨33266, by decide⟩ ⟨33267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139186) = [(33265, 2), (33266, 2), (33267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum248 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum249 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum250 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum248 (mem166 Elkies28.K28Q039.datum248 hm0) ⟨33265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum249 (mem166 Elkies28.K28Q039.datum249 hm1) ⟨33266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum250 (mem166 Elkies28.K28Q039.datum250 hm2) ⟨33267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139186

namespace Row139187
local instance : Fact (Nat.Prime 393383) := ⟨Elkies28.K28Q039.datum253.prime⟩
noncomputable def split : SplitData 393383 where
  t0 := Elkies28.K28Q039.datum253.translatedRoot
  t1 := Elkies28.K28Q039.datum254.translatedRoot
  t2 := Elkies28.K28Q039.datum255.translatedRoot
  exponent := Elkies28.K28Q039.datum253.exponent
  root0 := Elkies28.K28Q039.datum253.root
  root1 := Elkies28.K28Q039.datum254.root
  root2 := Elkies28.K28Q039.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33270, by decide⟩ ⟨33271, by decide⟩ ⟨33272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139187) = [(33270, 2), (33271, 2), (33272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum253 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum254 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum255 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum253 (mem166 Elkies28.K28Q039.datum253 hm0) ⟨33270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum254 (mem166 Elkies28.K28Q039.datum254 hm1) ⟨33271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum255 (mem166 Elkies28.K28Q039.datum255 hm2) ⟨33272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139187

namespace Row139188
local instance : Fact (Nat.Prime 393413) := ⟨Elkies28.K28Q039.datum258.prime⟩
noncomputable def split : SplitData 393413 where
  t0 := Elkies28.K28Q039.datum258.translatedRoot
  t1 := Elkies28.K28Q039.datum259.translatedRoot
  t2 := Elkies28.K28Q039.datum260.translatedRoot
  exponent := Elkies28.K28Q039.datum258.exponent
  root0 := Elkies28.K28Q039.datum258.root
  root1 := Elkies28.K28Q039.datum259.root
  root2 := Elkies28.K28Q039.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33275, by decide⟩ ⟨33276, by decide⟩ ⟨33277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139188) = [(33275, 2), (33276, 2), (33277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum258 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum259 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum260 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum258 (mem166 Elkies28.K28Q039.datum258 hm0) ⟨33275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum259 (mem166 Elkies28.K28Q039.datum259 hm1) ⟨33276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum260 (mem166 Elkies28.K28Q039.datum260 hm2) ⟨33277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139188

namespace Row139189
local instance : Fact (Nat.Prime 393521) := ⟨Elkies28.K28Q039.datum263.prime⟩
noncomputable def split : SplitData 393521 where
  t0 := Elkies28.K28Q039.datum263.translatedRoot
  t1 := Elkies28.K28Q039.datum264.translatedRoot
  t2 := Elkies28.K28Q039.datum265.translatedRoot
  exponent := Elkies28.K28Q039.datum263.exponent
  root0 := Elkies28.K28Q039.datum263.root
  root1 := Elkies28.K28Q039.datum264.root
  root2 := Elkies28.K28Q039.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33280, by decide⟩ ⟨33281, by decide⟩ ⟨33282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139189) = [(33280, 2), (33281, 2), (33282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum263 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum264 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum265 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum263 (mem166 Elkies28.K28Q039.datum263 hm0) ⟨33280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum264 (mem166 Elkies28.K28Q039.datum264 hm1) ⟨33281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum265 (mem166 Elkies28.K28Q039.datum265 hm2) ⟨33282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139189

namespace Row139190
local instance : Fact (Nat.Prime 393539) := ⟨Elkies28.K28Q039.datum266.prime⟩
noncomputable def split : SplitData 393539 where
  t0 := Elkies28.K28Q039.datum266.translatedRoot
  t1 := Elkies28.K28Q039.datum267.translatedRoot
  t2 := Elkies28.K28Q039.datum268.translatedRoot
  exponent := Elkies28.K28Q039.datum266.exponent
  root0 := Elkies28.K28Q039.datum266.root
  root1 := Elkies28.K28Q039.datum267.root
  root2 := Elkies28.K28Q039.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33283, by decide⟩ ⟨33284, by decide⟩ ⟨33285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139190) = [(33283, 2), (33284, 2), (33285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum266 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum267 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum268 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum266 (mem166 Elkies28.K28Q039.datum266 hm0) ⟨33283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum267 (mem166 Elkies28.K28Q039.datum267 hm1) ⟨33284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum268 (mem166 Elkies28.K28Q039.datum268 hm2) ⟨33285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139190

namespace Row139191
local instance : Fact (Nat.Prime 393541) := ⟨Elkies28.K28Q039.datum269.prime⟩
noncomputable def split : SplitData 393541 where
  t0 := Elkies28.K28Q039.datum269.translatedRoot
  t1 := Elkies28.K28Q039.datum270.translatedRoot
  t2 := Elkies28.K28Q039.datum271.translatedRoot
  exponent := Elkies28.K28Q039.datum269.exponent
  root0 := Elkies28.K28Q039.datum269.root
  root1 := Elkies28.K28Q039.datum270.root
  root2 := Elkies28.K28Q039.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33286, by decide⟩ ⟨33287, by decide⟩ ⟨33288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139191) = [(33286, 2), (33287, 2), (33288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum269 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum270 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum271 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum269 (mem166 Elkies28.K28Q039.datum269 hm0) ⟨33286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum270 (mem166 Elkies28.K28Q039.datum270 hm1) ⟨33287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum271 (mem166 Elkies28.K28Q039.datum271 hm2) ⟨33288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139191

namespace Row139192
local instance : Fact (Nat.Prime 393667) := ⟨Elkies28.K28Q039.datum281.prime⟩
noncomputable def split : SplitData 393667 where
  t0 := Elkies28.K28Q039.datum281.translatedRoot
  t1 := Elkies28.K28Q039.datum282.translatedRoot
  t2 := Elkies28.K28Q039.datum283.translatedRoot
  exponent := Elkies28.K28Q039.datum281.exponent
  root0 := Elkies28.K28Q039.datum281.root
  root1 := Elkies28.K28Q039.datum282.root
  root2 := Elkies28.K28Q039.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33298, by decide⟩ ⟨33299, by decide⟩ ⟨33300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139192) = [(33298, 2), (33299, 2), (33300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum281 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum282 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum283 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum281 (mem166 Elkies28.K28Q039.datum281 hm0) ⟨33298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum282 (mem166 Elkies28.K28Q039.datum282 hm1) ⟨33299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum283 (mem166 Elkies28.K28Q039.datum283 hm2) ⟨33300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139192

namespace Row139193
local instance : Fact (Nat.Prime 393671) := ⟨Elkies28.K28Q039.datum284.prime⟩
noncomputable def split : SplitData 393671 where
  t0 := Elkies28.K28Q039.datum284.translatedRoot
  t1 := Elkies28.K28Q039.datum285.translatedRoot
  t2 := Elkies28.K28Q039.datum286.translatedRoot
  exponent := Elkies28.K28Q039.datum284.exponent
  root0 := Elkies28.K28Q039.datum284.root
  root1 := Elkies28.K28Q039.datum285.root
  root2 := Elkies28.K28Q039.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33301, by decide⟩ ⟨33302, by decide⟩ ⟨33303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139193) = [(33301, 2), (33302, 2), (33303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum284 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum285 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum286 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum284 (mem166 Elkies28.K28Q039.datum284 hm0) ⟨33301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum285 (mem166 Elkies28.K28Q039.datum285 hm1) ⟨33302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum286 (mem166 Elkies28.K28Q039.datum286 hm2) ⟨33303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139193

namespace Row139194
local instance : Fact (Nat.Prime 394049) := ⟨Elkies28.K28Q039.datum303.prime⟩
noncomputable def split : SplitData 394049 where
  t0 := Elkies28.K28Q039.datum303.translatedRoot
  t1 := Elkies28.K28Q039.datum304.translatedRoot
  t2 := Elkies28.K28Q039.datum305.translatedRoot
  exponent := Elkies28.K28Q039.datum303.exponent
  root0 := Elkies28.K28Q039.datum303.root
  root1 := Elkies28.K28Q039.datum304.root
  root2 := Elkies28.K28Q039.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33320, by decide⟩ ⟨33321, by decide⟩ ⟨33322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139194) = [(33320, 2), (33321, 2), (33322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum303 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum304 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum305 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum303 (mem166 Elkies28.K28Q039.datum303 hm0) ⟨33320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum304 (mem166 Elkies28.K28Q039.datum304 hm1) ⟨33321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum305 (mem166 Elkies28.K28Q039.datum305 hm2) ⟨33322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139194

namespace Row139195
local instance : Fact (Nat.Prime 394123) := ⟨Elkies28.K28Q039.datum309.prime⟩
noncomputable def split : SplitData 394123 where
  t0 := Elkies28.K28Q039.datum309.translatedRoot
  t1 := Elkies28.K28Q039.datum310.translatedRoot
  t2 := Elkies28.K28Q039.datum311.translatedRoot
  exponent := Elkies28.K28Q039.datum309.exponent
  root0 := Elkies28.K28Q039.datum309.root
  root1 := Elkies28.K28Q039.datum310.root
  root2 := Elkies28.K28Q039.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33326, by decide⟩ ⟨33327, by decide⟩ ⟨33328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139195) = [(33326, 2), (33327, 2), (33328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum309 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum310 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum311 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum309 (mem166 Elkies28.K28Q039.datum309 hm0) ⟨33326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum310 (mem166 Elkies28.K28Q039.datum310 hm1) ⟨33327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum311 (mem166 Elkies28.K28Q039.datum311 hm2) ⟨33328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139195

namespace Row139196
local instance : Fact (Nat.Prime 394187) := ⟨Elkies28.K28Q039.datum314.prime⟩
noncomputable def split : SplitData 394187 where
  t0 := Elkies28.K28Q039.datum314.translatedRoot
  t1 := Elkies28.K28Q039.datum315.translatedRoot
  t2 := Elkies28.K28Q039.datum316.translatedRoot
  exponent := Elkies28.K28Q039.datum314.exponent
  root0 := Elkies28.K28Q039.datum314.root
  root1 := Elkies28.K28Q039.datum315.root
  root2 := Elkies28.K28Q039.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33331, by decide⟩ ⟨33332, by decide⟩ ⟨33333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139196) = [(33331, 2), (33332, 2), (33333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum314 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum315 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum316 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum314 (mem166 Elkies28.K28Q039.datum314 hm0) ⟨33331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum315 (mem166 Elkies28.K28Q039.datum315 hm1) ⟨33332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum316 (mem166 Elkies28.K28Q039.datum316 hm2) ⟨33333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139196

namespace Row139197
local instance : Fact (Nat.Prime 394249) := ⟨Elkies28.K28Q039.datum318.prime⟩
noncomputable def split : SplitData 394249 where
  t0 := Elkies28.K28Q039.datum318.translatedRoot
  t1 := Elkies28.K28Q039.datum319.translatedRoot
  t2 := Elkies28.K28Q039.datum320.translatedRoot
  exponent := Elkies28.K28Q039.datum318.exponent
  root0 := Elkies28.K28Q039.datum318.root
  root1 := Elkies28.K28Q039.datum319.root
  root2 := Elkies28.K28Q039.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33335, by decide⟩ ⟨33336, by decide⟩ ⟨33337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139197) = [(33335, 2), (33336, 2), (33337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum318 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum319 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum320 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum318 (mem166 Elkies28.K28Q039.datum318 hm0) ⟨33335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum319 (mem166 Elkies28.K28Q039.datum319 hm1) ⟨33336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum320 (mem166 Elkies28.K28Q039.datum320 hm2) ⟨33337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139197

namespace Row139198
local instance : Fact (Nat.Prime 394409) := ⟨Elkies28.K28Q039.datum328.prime⟩
noncomputable def split : SplitData 394409 where
  t0 := Elkies28.K28Q039.datum328.translatedRoot
  t1 := Elkies28.K28Q039.datum329.translatedRoot
  t2 := Elkies28.K28Q039.datum330.translatedRoot
  exponent := Elkies28.K28Q039.datum328.exponent
  root0 := Elkies28.K28Q039.datum328.root
  root1 := Elkies28.K28Q039.datum329.root
  root2 := Elkies28.K28Q039.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33345, by decide⟩ ⟨33346, by decide⟩ ⟨33347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139198) = [(33345, 2), (33346, 2), (33347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum328 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum329 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum330 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum328 (mem166 Elkies28.K28Q039.datum328 hm0) ⟨33345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum329 (mem166 Elkies28.K28Q039.datum329 hm1) ⟨33346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum330 (mem166 Elkies28.K28Q039.datum330 hm2) ⟨33347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139198

namespace Row139199
local instance : Fact (Nat.Prime 394489) := ⟨Elkies28.K28Q039.datum333.prime⟩
noncomputable def split : SplitData 394489 where
  t0 := Elkies28.K28Q039.datum333.translatedRoot
  t1 := Elkies28.K28Q039.datum334.translatedRoot
  t2 := Elkies28.K28Q039.datum335.translatedRoot
  exponent := Elkies28.K28Q039.datum333.exponent
  root0 := Elkies28.K28Q039.datum333.root
  root1 := Elkies28.K28Q039.datum334.root
  root2 := Elkies28.K28Q039.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33350, by decide⟩ ⟨33351, by decide⟩ ⟨33352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139199) = [(33350, 2), (33351, 2), (33352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum333 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum334 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum335 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum333 (mem166 Elkies28.K28Q039.datum333 hm0) ⟨33350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum334 (mem166 Elkies28.K28Q039.datum334 hm1) ⟨33351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum335 (mem166 Elkies28.K28Q039.datum335 hm2) ⟨33352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139199

namespace Row139200
local instance : Fact (Nat.Prime 394577) := ⟨Elkies28.K28Q039.datum340.prime⟩
noncomputable def split : SplitData 394577 where
  t0 := Elkies28.K28Q039.datum340.translatedRoot
  t1 := Elkies28.K28Q039.datum341.translatedRoot
  t2 := Elkies28.K28Q039.datum342.translatedRoot
  exponent := Elkies28.K28Q039.datum340.exponent
  root0 := Elkies28.K28Q039.datum340.root
  root1 := Elkies28.K28Q039.datum341.root
  root2 := Elkies28.K28Q039.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33357, by decide⟩ ⟨33358, by decide⟩ ⟨33359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139200) = [(33357, 2), (33358, 2), (33359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum340 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum341 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum342 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum340 (mem166 Elkies28.K28Q039.datum340 hm0) ⟨33357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum341 (mem166 Elkies28.K28Q039.datum341 hm1) ⟨33358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum342 (mem166 Elkies28.K28Q039.datum342 hm2) ⟨33359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139200

namespace Row139201
local instance : Fact (Nat.Prime 394601) := ⟨Elkies28.K28Q039.datum344.prime⟩
noncomputable def split : SplitData 394601 where
  t0 := Elkies28.K28Q039.datum344.translatedRoot
  t1 := Elkies28.K28Q039.datum345.translatedRoot
  t2 := Elkies28.K28Q039.datum346.translatedRoot
  exponent := Elkies28.K28Q039.datum344.exponent
  root0 := Elkies28.K28Q039.datum344.root
  root1 := Elkies28.K28Q039.datum345.root
  root2 := Elkies28.K28Q039.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33361, by decide⟩ ⟨33362, by decide⟩ ⟨33363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139201) = [(33361, 2), (33362, 2), (33363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum344 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum345 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum346 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum344 (mem166 Elkies28.K28Q039.datum344 hm0) ⟨33361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum345 (mem166 Elkies28.K28Q039.datum345 hm1) ⟨33362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum346 (mem166 Elkies28.K28Q039.datum346 hm2) ⟨33363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139201

namespace Row139202
local instance : Fact (Nat.Prime 394633) := ⟨Elkies28.K28Q039.datum347.prime⟩
noncomputable def split : SplitData 394633 where
  t0 := Elkies28.K28Q039.datum347.translatedRoot
  t1 := Elkies28.K28Q039.datum348.translatedRoot
  t2 := Elkies28.K28Q039.datum349.translatedRoot
  exponent := Elkies28.K28Q039.datum347.exponent
  root0 := Elkies28.K28Q039.datum347.root
  root1 := Elkies28.K28Q039.datum348.root
  root2 := Elkies28.K28Q039.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33364, by decide⟩ ⟨33365, by decide⟩ ⟨33366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139202) = [(33364, 2), (33365, 2), (33366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum347 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum348 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum349 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum347 (mem166 Elkies28.K28Q039.datum347 hm0) ⟨33364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum348 (mem166 Elkies28.K28Q039.datum348 hm1) ⟨33365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum349 (mem166 Elkies28.K28Q039.datum349 hm2) ⟨33366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139202

namespace Row139203
local instance : Fact (Nat.Prime 395159) := ⟨Elkies28.K28Q039.datum375.prime⟩
noncomputable def split : SplitData 395159 where
  t0 := Elkies28.K28Q039.datum375.translatedRoot
  t1 := Elkies28.K28Q039.datum376.translatedRoot
  t2 := Elkies28.K28Q039.datum377.translatedRoot
  exponent := Elkies28.K28Q039.datum375.exponent
  root0 := Elkies28.K28Q039.datum375.root
  root1 := Elkies28.K28Q039.datum376.root
  root2 := Elkies28.K28Q039.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33392, by decide⟩ ⟨33393, by decide⟩ ⟨33394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139203) = [(33392, 2), (33393, 2), (33394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum375 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum376 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum377 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum375 (mem166 Elkies28.K28Q039.datum375 hm0) ⟨33392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum376 (mem166 Elkies28.K28Q039.datum376 hm1) ⟨33393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum377 (mem166 Elkies28.K28Q039.datum377 hm2) ⟨33394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139203

namespace Row139204
local instance : Fact (Nat.Prime 395251) := ⟨Elkies28.K28Q039.datum381.prime⟩
noncomputable def split : SplitData 395251 where
  t0 := Elkies28.K28Q039.datum381.translatedRoot
  t1 := Elkies28.K28Q039.datum382.translatedRoot
  t2 := Elkies28.K28Q039.datum383.translatedRoot
  exponent := Elkies28.K28Q039.datum381.exponent
  root0 := Elkies28.K28Q039.datum381.root
  root1 := Elkies28.K28Q039.datum382.root
  root2 := Elkies28.K28Q039.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33398, by decide⟩ ⟨33399, by decide⟩ ⟨33400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139204) = [(33398, 2), (33399, 2), (33400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum381 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum382 ∈ Elkies28.K28C166.rawData := by simp [Elkies28.K28C166.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum383 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum381 (mem166 Elkies28.K28Q039.datum381 hm0) ⟨33398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum382 (mem166 Elkies28.K28Q039.datum382 hm1) ⟨33399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum383 (mem167 Elkies28.K28Q039.datum383 hm2) ⟨33400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139204

namespace Row139205
local instance : Fact (Nat.Prime 395273) := ⟨Elkies28.K28Q039.datum385.prime⟩
noncomputable def split : SplitData 395273 where
  t0 := Elkies28.K28Q039.datum385.translatedRoot
  t1 := Elkies28.K28Q039.datum386.translatedRoot
  t2 := Elkies28.K28Q039.datum387.translatedRoot
  exponent := Elkies28.K28Q039.datum385.exponent
  root0 := Elkies28.K28Q039.datum385.root
  root1 := Elkies28.K28Q039.datum386.root
  root2 := Elkies28.K28Q039.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33402, by decide⟩ ⟨33403, by decide⟩ ⟨33404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139205) = [(33402, 2), (33403, 2), (33404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum385 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum386 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum387 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum385 (mem167 Elkies28.K28Q039.datum385 hm0) ⟨33402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum386 (mem167 Elkies28.K28Q039.datum386 hm1) ⟨33403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum387 (mem167 Elkies28.K28Q039.datum387 hm2) ⟨33404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139205

namespace Row139206
local instance : Fact (Nat.Prime 395287) := ⟨Elkies28.K28Q039.datum388.prime⟩
noncomputable def split : SplitData 395287 where
  t0 := Elkies28.K28Q039.datum388.translatedRoot
  t1 := Elkies28.K28Q039.datum389.translatedRoot
  t2 := Elkies28.K28Q039.datum390.translatedRoot
  exponent := Elkies28.K28Q039.datum388.exponent
  root0 := Elkies28.K28Q039.datum388.root
  root1 := Elkies28.K28Q039.datum389.root
  root2 := Elkies28.K28Q039.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33405, by decide⟩ ⟨33406, by decide⟩ ⟨33407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139206) = [(33405, 2), (33406, 2), (33407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum388 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum389 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum390 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q039.datum388 (mem167 Elkies28.K28Q039.datum388 hm0) ⟨33405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum389 (mem167 Elkies28.K28Q039.datum389 hm1) ⟨33406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q039.datum390 (mem167 Elkies28.K28Q039.datum390 hm2) ⟨33407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139206

namespace Row139207
local instance : Fact (Nat.Prime 395621) := ⟨Elkies28.K28Q040.datum002.prime⟩
noncomputable def split : SplitData 395621 where
  t0 := Elkies28.K28Q040.datum002.translatedRoot
  t1 := Elkies28.K28Q040.datum003.translatedRoot
  t2 := Elkies28.K28Q040.datum004.translatedRoot
  exponent := Elkies28.K28Q040.datum002.exponent
  root0 := Elkies28.K28Q040.datum002.root
  root1 := Elkies28.K28Q040.datum003.root
  root2 := Elkies28.K28Q040.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33419, by decide⟩ ⟨33420, by decide⟩ ⟨33421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139207) = [(33419, 2), (33420, 2), (33421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum002 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum003 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum004 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum002 (mem167 Elkies28.K28Q040.datum002 hm0) ⟨33419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum003 (mem167 Elkies28.K28Q040.datum003 hm1) ⟨33420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum004 (mem167 Elkies28.K28Q040.datum004 hm2) ⟨33421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139207

namespace Row139208
local instance : Fact (Nat.Prime 395701) := ⟨Elkies28.K28Q040.datum006.prime⟩
noncomputable def split : SplitData 395701 where
  t0 := Elkies28.K28Q040.datum006.translatedRoot
  t1 := Elkies28.K28Q040.datum007.translatedRoot
  t2 := Elkies28.K28Q040.datum008.translatedRoot
  exponent := Elkies28.K28Q040.datum006.exponent
  root0 := Elkies28.K28Q040.datum006.root
  root1 := Elkies28.K28Q040.datum007.root
  root2 := Elkies28.K28Q040.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33423, by decide⟩ ⟨33424, by decide⟩ ⟨33425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139208) = [(33423, 2), (33424, 2), (33425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum006 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum007 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum008 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum006 (mem167 Elkies28.K28Q040.datum006 hm0) ⟨33423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum007 (mem167 Elkies28.K28Q040.datum007 hm1) ⟨33424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum008 (mem167 Elkies28.K28Q040.datum008 hm2) ⟨33425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139208

namespace Row139209
local instance : Fact (Nat.Prime 396001) := ⟨Elkies28.K28Q040.datum018.prime⟩
noncomputable def split : SplitData 396001 where
  t0 := Elkies28.K28Q040.datum018.translatedRoot
  t1 := Elkies28.K28Q040.datum019.translatedRoot
  t2 := Elkies28.K28Q040.datum020.translatedRoot
  exponent := Elkies28.K28Q040.datum018.exponent
  root0 := Elkies28.K28Q040.datum018.root
  root1 := Elkies28.K28Q040.datum019.root
  root2 := Elkies28.K28Q040.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33435, by decide⟩ ⟨33436, by decide⟩ ⟨33437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139209) = [(33435, 2), (33436, 2), (33437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum018 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum019 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum020 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum018 (mem167 Elkies28.K28Q040.datum018 hm0) ⟨33435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum019 (mem167 Elkies28.K28Q040.datum019 hm1) ⟨33436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum020 (mem167 Elkies28.K28Q040.datum020 hm2) ⟨33437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139209

namespace Row139210
local instance : Fact (Nat.Prime 396107) := ⟨Elkies28.K28Q040.datum027.prime⟩
noncomputable def split : SplitData 396107 where
  t0 := Elkies28.K28Q040.datum027.translatedRoot
  t1 := Elkies28.K28Q040.datum028.translatedRoot
  t2 := Elkies28.K28Q040.datum029.translatedRoot
  exponent := Elkies28.K28Q040.datum027.exponent
  root0 := Elkies28.K28Q040.datum027.root
  root1 := Elkies28.K28Q040.datum028.root
  root2 := Elkies28.K28Q040.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33444, by decide⟩ ⟨33445, by decide⟩ ⟨33446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139210) = [(33444, 2), (33445, 2), (33446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum027 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum028 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum029 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum027 (mem167 Elkies28.K28Q040.datum027 hm0) ⟨33444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum028 (mem167 Elkies28.K28Q040.datum028 hm1) ⟨33445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum029 (mem167 Elkies28.K28Q040.datum029 hm2) ⟨33446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139210

namespace Row139211
local instance : Fact (Nat.Prime 396157) := ⟨Elkies28.K28Q040.datum030.prime⟩
noncomputable def split : SplitData 396157 where
  t0 := Elkies28.K28Q040.datum030.translatedRoot
  t1 := Elkies28.K28Q040.datum031.translatedRoot
  t2 := Elkies28.K28Q040.datum032.translatedRoot
  exponent := Elkies28.K28Q040.datum030.exponent
  root0 := Elkies28.K28Q040.datum030.root
  root1 := Elkies28.K28Q040.datum031.root
  root2 := Elkies28.K28Q040.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33447, by decide⟩ ⟨33448, by decide⟩ ⟨33449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139211) = [(33447, 2), (33448, 2), (33449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum030 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum031 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum032 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum030 (mem167 Elkies28.K28Q040.datum030 hm0) ⟨33447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum031 (mem167 Elkies28.K28Q040.datum031 hm1) ⟨33448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum032 (mem167 Elkies28.K28Q040.datum032 hm2) ⟨33449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139211

namespace Row139212
local instance : Fact (Nat.Prime 396373) := ⟨Elkies28.K28Q040.datum044.prime⟩
noncomputable def split : SplitData 396373 where
  t0 := Elkies28.K28Q040.datum044.translatedRoot
  t1 := Elkies28.K28Q040.datum045.translatedRoot
  t2 := Elkies28.K28Q040.datum046.translatedRoot
  exponent := Elkies28.K28Q040.datum044.exponent
  root0 := Elkies28.K28Q040.datum044.root
  root1 := Elkies28.K28Q040.datum045.root
  root2 := Elkies28.K28Q040.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33461, by decide⟩ ⟨33462, by decide⟩ ⟨33463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139212) = [(33461, 2), (33462, 2), (33463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum044 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum045 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum046 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum044 (mem167 Elkies28.K28Q040.datum044 hm0) ⟨33461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum045 (mem167 Elkies28.K28Q040.datum045 hm1) ⟨33462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum046 (mem167 Elkies28.K28Q040.datum046 hm2) ⟨33463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139212

namespace Row139213
local instance : Fact (Nat.Prime 396379) := ⟨Elkies28.K28Q040.datum047.prime⟩
noncomputable def split : SplitData 396379 where
  t0 := Elkies28.K28Q040.datum047.translatedRoot
  t1 := Elkies28.K28Q040.datum048.translatedRoot
  t2 := Elkies28.K28Q040.datum049.translatedRoot
  exponent := Elkies28.K28Q040.datum047.exponent
  root0 := Elkies28.K28Q040.datum047.root
  root1 := Elkies28.K28Q040.datum048.root
  root2 := Elkies28.K28Q040.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33464, by decide⟩ ⟨33465, by decide⟩ ⟨33466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139213) = [(33464, 2), (33465, 2), (33466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum047 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum048 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum049 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum047 (mem167 Elkies28.K28Q040.datum047 hm0) ⟨33464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum048 (mem167 Elkies28.K28Q040.datum048 hm1) ⟨33465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum049 (mem167 Elkies28.K28Q040.datum049 hm2) ⟨33466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139213

namespace Row139214
local instance : Fact (Nat.Prime 396449) := ⟨Elkies28.K28Q040.datum053.prime⟩
noncomputable def split : SplitData 396449 where
  t0 := Elkies28.K28Q040.datum053.translatedRoot
  t1 := Elkies28.K28Q040.datum054.translatedRoot
  t2 := Elkies28.K28Q040.datum055.translatedRoot
  exponent := Elkies28.K28Q040.datum053.exponent
  root0 := Elkies28.K28Q040.datum053.root
  root1 := Elkies28.K28Q040.datum054.root
  root2 := Elkies28.K28Q040.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33470, by decide⟩ ⟨33471, by decide⟩ ⟨33472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139214) = [(33470, 2), (33471, 2), (33472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum053 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum054 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum055 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum053 (mem167 Elkies28.K28Q040.datum053 hm0) ⟨33470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum054 (mem167 Elkies28.K28Q040.datum054 hm1) ⟨33471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum055 (mem167 Elkies28.K28Q040.datum055 hm2) ⟨33472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139214

namespace Row139215
local instance : Fact (Nat.Prime 396523) := ⟨Elkies28.K28Q040.datum057.prime⟩
noncomputable def split : SplitData 396523 where
  t0 := Elkies28.K28Q040.datum057.translatedRoot
  t1 := Elkies28.K28Q040.datum058.translatedRoot
  t2 := Elkies28.K28Q040.datum059.translatedRoot
  exponent := Elkies28.K28Q040.datum057.exponent
  root0 := Elkies28.K28Q040.datum057.root
  root1 := Elkies28.K28Q040.datum058.root
  root2 := Elkies28.K28Q040.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33474, by decide⟩ ⟨33475, by decide⟩ ⟨33476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139215) = [(33474, 2), (33475, 2), (33476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum057 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum058 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum059 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum057 (mem167 Elkies28.K28Q040.datum057 hm0) ⟨33474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum058 (mem167 Elkies28.K28Q040.datum058 hm1) ⟨33475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum059 (mem167 Elkies28.K28Q040.datum059 hm2) ⟨33476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139215

namespace Row139216
local instance : Fact (Nat.Prime 396541) := ⟨Elkies28.K28Q040.datum061.prime⟩
noncomputable def split : SplitData 396541 where
  t0 := Elkies28.K28Q040.datum061.translatedRoot
  t1 := Elkies28.K28Q040.datum062.translatedRoot
  t2 := Elkies28.K28Q040.datum063.translatedRoot
  exponent := Elkies28.K28Q040.datum061.exponent
  root0 := Elkies28.K28Q040.datum061.root
  root1 := Elkies28.K28Q040.datum062.root
  root2 := Elkies28.K28Q040.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33478, by decide⟩ ⟨33479, by decide⟩ ⟨33480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139216) = [(33478, 2), (33479, 2), (33480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum061 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum062 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum063 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum061 (mem167 Elkies28.K28Q040.datum061 hm0) ⟨33478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum062 (mem167 Elkies28.K28Q040.datum062 hm1) ⟨33479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum063 (mem167 Elkies28.K28Q040.datum063 hm2) ⟨33480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139216

namespace Row139217
local instance : Fact (Nat.Prime 396563) := ⟨Elkies28.K28Q040.datum065.prime⟩
noncomputable def split : SplitData 396563 where
  t0 := Elkies28.K28Q040.datum065.translatedRoot
  t1 := Elkies28.K28Q040.datum066.translatedRoot
  t2 := Elkies28.K28Q040.datum067.translatedRoot
  exponent := Elkies28.K28Q040.datum065.exponent
  root0 := Elkies28.K28Q040.datum065.root
  root1 := Elkies28.K28Q040.datum066.root
  root2 := Elkies28.K28Q040.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33482, by decide⟩ ⟨33483, by decide⟩ ⟨33484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139217) = [(33482, 2), (33483, 2), (33484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum065 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum066 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum067 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum065 (mem167 Elkies28.K28Q040.datum065 hm0) ⟨33482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum066 (mem167 Elkies28.K28Q040.datum066 hm1) ⟨33483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum067 (mem167 Elkies28.K28Q040.datum067 hm2) ⟨33484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139217

namespace Row139218
local instance : Fact (Nat.Prime 396619) := ⟨Elkies28.K28Q040.datum069.prime⟩
noncomputable def split : SplitData 396619 where
  t0 := Elkies28.K28Q040.datum069.translatedRoot
  t1 := Elkies28.K28Q040.datum070.translatedRoot
  t2 := Elkies28.K28Q040.datum071.translatedRoot
  exponent := Elkies28.K28Q040.datum069.exponent
  root0 := Elkies28.K28Q040.datum069.root
  root1 := Elkies28.K28Q040.datum070.root
  root2 := Elkies28.K28Q040.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33486, by decide⟩ ⟨33487, by decide⟩ ⟨33488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139218) = [(33486, 2), (33487, 2), (33488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum069 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum070 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum071 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum069 (mem167 Elkies28.K28Q040.datum069 hm0) ⟨33486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum070 (mem167 Elkies28.K28Q040.datum070 hm1) ⟨33487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum071 (mem167 Elkies28.K28Q040.datum071 hm2) ⟨33488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139218

namespace Row139219
local instance : Fact (Nat.Prime 396629) := ⟨Elkies28.K28Q040.datum072.prime⟩
noncomputable def split : SplitData 396629 where
  t0 := Elkies28.K28Q040.datum072.translatedRoot
  t1 := Elkies28.K28Q040.datum073.translatedRoot
  t2 := Elkies28.K28Q040.datum074.translatedRoot
  exponent := Elkies28.K28Q040.datum072.exponent
  root0 := Elkies28.K28Q040.datum072.root
  root1 := Elkies28.K28Q040.datum073.root
  root2 := Elkies28.K28Q040.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33489, by decide⟩ ⟨33490, by decide⟩ ⟨33491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139219) = [(33489, 2), (33490, 2), (33491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum072 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum073 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum074 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum072 (mem167 Elkies28.K28Q040.datum072 hm0) ⟨33489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum073 (mem167 Elkies28.K28Q040.datum073 hm1) ⟨33490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum074 (mem167 Elkies28.K28Q040.datum074 hm2) ⟨33491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139219

namespace Row139220
local instance : Fact (Nat.Prime 396679) := ⟨Elkies28.K28Q040.datum079.prime⟩
noncomputable def split : SplitData 396679 where
  t0 := Elkies28.K28Q040.datum079.translatedRoot
  t1 := Elkies28.K28Q040.datum080.translatedRoot
  t2 := Elkies28.K28Q040.datum081.translatedRoot
  exponent := Elkies28.K28Q040.datum079.exponent
  root0 := Elkies28.K28Q040.datum079.root
  root1 := Elkies28.K28Q040.datum080.root
  root2 := Elkies28.K28Q040.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33496, by decide⟩ ⟨33497, by decide⟩ ⟨33498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139220) = [(33496, 2), (33497, 2), (33498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum079 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum080 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum081 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum079 (mem167 Elkies28.K28Q040.datum079 hm0) ⟨33496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum080 (mem167 Elkies28.K28Q040.datum080 hm1) ⟨33497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum081 (mem167 Elkies28.K28Q040.datum081 hm2) ⟨33498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139220

namespace Row139221
local instance : Fact (Nat.Prime 396709) := ⟨Elkies28.K28Q040.datum082.prime⟩
noncomputable def split : SplitData 396709 where
  t0 := Elkies28.K28Q040.datum082.translatedRoot
  t1 := Elkies28.K28Q040.datum083.translatedRoot
  t2 := Elkies28.K28Q040.datum084.translatedRoot
  exponent := Elkies28.K28Q040.datum082.exponent
  root0 := Elkies28.K28Q040.datum082.root
  root1 := Elkies28.K28Q040.datum083.root
  root2 := Elkies28.K28Q040.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33499, by decide⟩ ⟨33500, by decide⟩ ⟨33501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139221) = [(33499, 2), (33500, 2), (33501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum082 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum083 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum084 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum082 (mem167 Elkies28.K28Q040.datum082 hm0) ⟨33499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum083 (mem167 Elkies28.K28Q040.datum083 hm1) ⟨33500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum084 (mem167 Elkies28.K28Q040.datum084 hm2) ⟨33501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139221

namespace Row139222
local instance : Fact (Nat.Prime 396937) := ⟨Elkies28.K28Q040.datum093.prime⟩
noncomputable def split : SplitData 396937 where
  t0 := Elkies28.K28Q040.datum093.translatedRoot
  t1 := Elkies28.K28Q040.datum094.translatedRoot
  t2 := Elkies28.K28Q040.datum095.translatedRoot
  exponent := Elkies28.K28Q040.datum093.exponent
  root0 := Elkies28.K28Q040.datum093.root
  root1 := Elkies28.K28Q040.datum094.root
  root2 := Elkies28.K28Q040.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33510, by decide⟩ ⟨33511, by decide⟩ ⟨33512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139222) = [(33510, 2), (33511, 2), (33512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum093 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum094 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum095 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum093 (mem167 Elkies28.K28Q040.datum093 hm0) ⟨33510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum094 (mem167 Elkies28.K28Q040.datum094 hm1) ⟨33511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum095 (mem167 Elkies28.K28Q040.datum095 hm2) ⟨33512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139222

namespace Row139223
local instance : Fact (Nat.Prime 396997) := ⟨Elkies28.K28Q040.datum099.prime⟩
noncomputable def split : SplitData 396997 where
  t0 := Elkies28.K28Q040.datum099.translatedRoot
  t1 := Elkies28.K28Q040.datum100.translatedRoot
  t2 := Elkies28.K28Q040.datum101.translatedRoot
  exponent := Elkies28.K28Q040.datum099.exponent
  root0 := Elkies28.K28Q040.datum099.root
  root1 := Elkies28.K28Q040.datum100.root
  root2 := Elkies28.K28Q040.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33516, by decide⟩ ⟨33517, by decide⟩ ⟨33518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139223) = [(33516, 2), (33517, 2), (33518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum099 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum100 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum101 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum099 (mem167 Elkies28.K28Q040.datum099 hm0) ⟨33516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum100 (mem167 Elkies28.K28Q040.datum100 hm1) ⟨33517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum101 (mem167 Elkies28.K28Q040.datum101 hm2) ⟨33518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139223

namespace Row139224
local instance : Fact (Nat.Prime 397037) := ⟨Elkies28.K28Q040.datum104.prime⟩
noncomputable def split : SplitData 397037 where
  t0 := Elkies28.K28Q040.datum104.translatedRoot
  t1 := Elkies28.K28Q040.datum105.translatedRoot
  t2 := Elkies28.K28Q040.datum106.translatedRoot
  exponent := Elkies28.K28Q040.datum104.exponent
  root0 := Elkies28.K28Q040.datum104.root
  root1 := Elkies28.K28Q040.datum105.root
  root2 := Elkies28.K28Q040.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33521, by decide⟩ ⟨33522, by decide⟩ ⟨33523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139224) = [(33521, 2), (33522, 2), (33523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum104 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum105 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum106 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum104 (mem167 Elkies28.K28Q040.datum104 hm0) ⟨33521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum105 (mem167 Elkies28.K28Q040.datum105 hm1) ⟨33522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum106 (mem167 Elkies28.K28Q040.datum106 hm2) ⟨33523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139224

namespace Row139225
local instance : Fact (Nat.Prime 397093) := ⟨Elkies28.K28Q040.datum109.prime⟩
noncomputable def split : SplitData 397093 where
  t0 := Elkies28.K28Q040.datum109.translatedRoot
  t1 := Elkies28.K28Q040.datum110.translatedRoot
  t2 := Elkies28.K28Q040.datum111.translatedRoot
  exponent := Elkies28.K28Q040.datum109.exponent
  root0 := Elkies28.K28Q040.datum109.root
  root1 := Elkies28.K28Q040.datum110.root
  root2 := Elkies28.K28Q040.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33526, by decide⟩ ⟨33527, by decide⟩ ⟨33528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139225) = [(33526, 2), (33527, 2), (33528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum109 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum110 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum111 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum109 (mem167 Elkies28.K28Q040.datum109 hm0) ⟨33526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum110 (mem167 Elkies28.K28Q040.datum110 hm1) ⟨33527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum111 (mem167 Elkies28.K28Q040.datum111 hm2) ⟨33528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139225

namespace Row139226
local instance : Fact (Nat.Prime 397127) := ⟨Elkies28.K28Q040.datum113.prime⟩
noncomputable def split : SplitData 397127 where
  t0 := Elkies28.K28Q040.datum113.translatedRoot
  t1 := Elkies28.K28Q040.datum114.translatedRoot
  t2 := Elkies28.K28Q040.datum115.translatedRoot
  exponent := Elkies28.K28Q040.datum113.exponent
  root0 := Elkies28.K28Q040.datum113.root
  root1 := Elkies28.K28Q040.datum114.root
  root2 := Elkies28.K28Q040.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33530, by decide⟩ ⟨33531, by decide⟩ ⟨33532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139226) = [(33530, 2), (33531, 2), (33532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum113 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum114 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum115 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum113 (mem167 Elkies28.K28Q040.datum113 hm0) ⟨33530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum114 (mem167 Elkies28.K28Q040.datum114 hm1) ⟨33531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum115 (mem167 Elkies28.K28Q040.datum115 hm2) ⟨33532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139226

namespace Row139227
local instance : Fact (Nat.Prime 397151) := ⟨Elkies28.K28Q040.datum116.prime⟩
noncomputable def split : SplitData 397151 where
  t0 := Elkies28.K28Q040.datum116.translatedRoot
  t1 := Elkies28.K28Q040.datum117.translatedRoot
  t2 := Elkies28.K28Q040.datum118.translatedRoot
  exponent := Elkies28.K28Q040.datum116.exponent
  root0 := Elkies28.K28Q040.datum116.root
  root1 := Elkies28.K28Q040.datum117.root
  root2 := Elkies28.K28Q040.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33533, by decide⟩ ⟨33534, by decide⟩ ⟨33535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139227) = [(33533, 2), (33534, 2), (33535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum116 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum117 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum118 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum116 (mem167 Elkies28.K28Q040.datum116 hm0) ⟨33533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum117 (mem167 Elkies28.K28Q040.datum117 hm1) ⟨33534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum118 (mem167 Elkies28.K28Q040.datum118 hm2) ⟨33535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139227

namespace Row139228
local instance : Fact (Nat.Prime 397301) := ⟨Elkies28.K28Q040.datum124.prime⟩
noncomputable def split : SplitData 397301 where
  t0 := Elkies28.K28Q040.datum124.translatedRoot
  t1 := Elkies28.K28Q040.datum125.translatedRoot
  t2 := Elkies28.K28Q040.datum126.translatedRoot
  exponent := Elkies28.K28Q040.datum124.exponent
  root0 := Elkies28.K28Q040.datum124.root
  root1 := Elkies28.K28Q040.datum125.root
  root2 := Elkies28.K28Q040.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33541, by decide⟩ ⟨33542, by decide⟩ ⟨33543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139228) = [(33541, 2), (33542, 2), (33543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum124 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum125 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum126 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum124 (mem167 Elkies28.K28Q040.datum124 hm0) ⟨33541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum125 (mem167 Elkies28.K28Q040.datum125 hm1) ⟨33542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum126 (mem167 Elkies28.K28Q040.datum126 hm2) ⟨33543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139228

namespace Row139229
local instance : Fact (Nat.Prime 397379) := ⟨Elkies28.K28Q040.datum128.prime⟩
noncomputable def split : SplitData 397379 where
  t0 := Elkies28.K28Q040.datum128.translatedRoot
  t1 := Elkies28.K28Q040.datum129.translatedRoot
  t2 := Elkies28.K28Q040.datum130.translatedRoot
  exponent := Elkies28.K28Q040.datum128.exponent
  root0 := Elkies28.K28Q040.datum128.root
  root1 := Elkies28.K28Q040.datum129.root
  root2 := Elkies28.K28Q040.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33545, by decide⟩ ⟨33546, by decide⟩ ⟨33547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139229) = [(33545, 2), (33546, 2), (33547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum128 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum129 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum130 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum128 (mem167 Elkies28.K28Q040.datum128 hm0) ⟨33545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum129 (mem167 Elkies28.K28Q040.datum129 hm1) ⟨33546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum130 (mem167 Elkies28.K28Q040.datum130 hm2) ⟨33547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139229

namespace Row139230
local instance : Fact (Nat.Prime 397517) := ⟨Elkies28.K28Q040.datum136.prime⟩
noncomputable def split : SplitData 397517 where
  t0 := Elkies28.K28Q040.datum136.translatedRoot
  t1 := Elkies28.K28Q040.datum137.translatedRoot
  t2 := Elkies28.K28Q040.datum138.translatedRoot
  exponent := Elkies28.K28Q040.datum136.exponent
  root0 := Elkies28.K28Q040.datum136.root
  root1 := Elkies28.K28Q040.datum137.root
  root2 := Elkies28.K28Q040.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33553, by decide⟩ ⟨33554, by decide⟩ ⟨33555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139230) = [(33553, 2), (33554, 2), (33555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum136 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum137 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum138 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum136 (mem167 Elkies28.K28Q040.datum136 hm0) ⟨33553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum137 (mem167 Elkies28.K28Q040.datum137 hm1) ⟨33554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum138 (mem167 Elkies28.K28Q040.datum138 hm2) ⟨33555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139230

namespace Row139231
local instance : Fact (Nat.Prime 397547) := ⟨Elkies28.K28Q040.datum141.prime⟩
noncomputable def split : SplitData 397547 where
  t0 := Elkies28.K28Q040.datum141.translatedRoot
  t1 := Elkies28.K28Q040.datum142.translatedRoot
  t2 := Elkies28.K28Q040.datum143.translatedRoot
  exponent := Elkies28.K28Q040.datum141.exponent
  root0 := Elkies28.K28Q040.datum141.root
  root1 := Elkies28.K28Q040.datum142.root
  root2 := Elkies28.K28Q040.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33558, by decide⟩ ⟨33559, by decide⟩ ⟨33560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139231) = [(33558, 2), (33559, 2), (33560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum141 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum142 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum143 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum141 (mem167 Elkies28.K28Q040.datum141 hm0) ⟨33558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum142 (mem167 Elkies28.K28Q040.datum142 hm1) ⟨33559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum143 (mem167 Elkies28.K28Q040.datum143 hm2) ⟨33560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139231

namespace Row139232
local instance : Fact (Nat.Prime 397549) := ⟨Elkies28.K28Q040.datum144.prime⟩
noncomputable def split : SplitData 397549 where
  t0 := Elkies28.K28Q040.datum144.translatedRoot
  t1 := Elkies28.K28Q040.datum145.translatedRoot
  t2 := Elkies28.K28Q040.datum146.translatedRoot
  exponent := Elkies28.K28Q040.datum144.exponent
  root0 := Elkies28.K28Q040.datum144.root
  root1 := Elkies28.K28Q040.datum145.root
  root2 := Elkies28.K28Q040.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33561, by decide⟩ ⟨33562, by decide⟩ ⟨33563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139232) = [(33561, 2), (33562, 2), (33563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum144 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum145 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum146 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum144 (mem167 Elkies28.K28Q040.datum144 hm0) ⟨33561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum145 (mem167 Elkies28.K28Q040.datum145 hm1) ⟨33562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum146 (mem167 Elkies28.K28Q040.datum146 hm2) ⟨33563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139232

namespace Row139233
local instance : Fact (Nat.Prime 397673) := ⟨Elkies28.K28Q040.datum150.prime⟩
noncomputable def split : SplitData 397673 where
  t0 := Elkies28.K28Q040.datum150.translatedRoot
  t1 := Elkies28.K28Q040.datum151.translatedRoot
  t2 := Elkies28.K28Q040.datum152.translatedRoot
  exponent := Elkies28.K28Q040.datum150.exponent
  root0 := Elkies28.K28Q040.datum150.root
  root1 := Elkies28.K28Q040.datum151.root
  root2 := Elkies28.K28Q040.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33567, by decide⟩ ⟨33568, by decide⟩ ⟨33569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139233) = [(33567, 2), (33568, 2), (33569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum150 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum151 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum152 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum150 (mem167 Elkies28.K28Q040.datum150 hm0) ⟨33567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum151 (mem167 Elkies28.K28Q040.datum151 hm1) ⟨33568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum152 (mem167 Elkies28.K28Q040.datum152 hm2) ⟨33569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139233

namespace Row139234
local instance : Fact (Nat.Prime 397729) := ⟨Elkies28.K28Q040.datum154.prime⟩
noncomputable def split : SplitData 397729 where
  t0 := Elkies28.K28Q040.datum154.translatedRoot
  t1 := Elkies28.K28Q040.datum155.translatedRoot
  t2 := Elkies28.K28Q040.datum156.translatedRoot
  exponent := Elkies28.K28Q040.datum154.exponent
  root0 := Elkies28.K28Q040.datum154.root
  root1 := Elkies28.K28Q040.datum155.root
  root2 := Elkies28.K28Q040.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33571, by decide⟩ ⟨33572, by decide⟩ ⟨33573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139234) = [(33571, 2), (33572, 2), (33573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum154 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum155 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum156 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum154 (mem167 Elkies28.K28Q040.datum154 hm0) ⟨33571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum155 (mem167 Elkies28.K28Q040.datum155 hm1) ⟨33572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum156 (mem167 Elkies28.K28Q040.datum156 hm2) ⟨33573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139234

namespace Row139235
local instance : Fact (Nat.Prime 397799) := ⟨Elkies28.K28Q040.datum161.prime⟩
noncomputable def split : SplitData 397799 where
  t0 := Elkies28.K28Q040.datum161.translatedRoot
  t1 := Elkies28.K28Q040.datum162.translatedRoot
  t2 := Elkies28.K28Q040.datum163.translatedRoot
  exponent := Elkies28.K28Q040.datum161.exponent
  root0 := Elkies28.K28Q040.datum161.root
  root1 := Elkies28.K28Q040.datum162.root
  root2 := Elkies28.K28Q040.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33578, by decide⟩ ⟨33579, by decide⟩ ⟨33580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139235) = [(33578, 2), (33579, 2), (33580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum161 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum162 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum163 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum161 (mem167 Elkies28.K28Q040.datum161 hm0) ⟨33578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum162 (mem167 Elkies28.K28Q040.datum162 hm1) ⟨33579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum163 (mem167 Elkies28.K28Q040.datum163 hm2) ⟨33580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139235

namespace Row139236
local instance : Fact (Nat.Prime 398039) := ⟨Elkies28.K28Q040.datum174.prime⟩
noncomputable def split : SplitData 398039 where
  t0 := Elkies28.K28Q040.datum174.translatedRoot
  t1 := Elkies28.K28Q040.datum175.translatedRoot
  t2 := Elkies28.K28Q040.datum176.translatedRoot
  exponent := Elkies28.K28Q040.datum174.exponent
  root0 := Elkies28.K28Q040.datum174.root
  root1 := Elkies28.K28Q040.datum175.root
  root2 := Elkies28.K28Q040.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33591, by decide⟩ ⟨33592, by decide⟩ ⟨33593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139236) = [(33591, 2), (33592, 2), (33593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum174 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum175 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum176 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum174 (mem167 Elkies28.K28Q040.datum174 hm0) ⟨33591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum175 (mem167 Elkies28.K28Q040.datum175 hm1) ⟨33592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum176 (mem167 Elkies28.K28Q040.datum176 hm2) ⟨33593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139236

namespace Row139237
local instance : Fact (Nat.Prime 398129) := ⟨Elkies28.K28Q040.datum180.prime⟩
noncomputable def split : SplitData 398129 where
  t0 := Elkies28.K28Q040.datum180.translatedRoot
  t1 := Elkies28.K28Q040.datum181.translatedRoot
  t2 := Elkies28.K28Q040.datum182.translatedRoot
  exponent := Elkies28.K28Q040.datum180.exponent
  root0 := Elkies28.K28Q040.datum180.root
  root1 := Elkies28.K28Q040.datum181.root
  root2 := Elkies28.K28Q040.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33597, by decide⟩ ⟨33598, by decide⟩ ⟨33599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139237) = [(33597, 2), (33598, 2), (33599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum180 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum181 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum182 ∈ Elkies28.K28C167.rawData := by simp [Elkies28.K28C167.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum180 (mem167 Elkies28.K28Q040.datum180 hm0) ⟨33597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum181 (mem167 Elkies28.K28Q040.datum181 hm1) ⟨33598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum182 (mem167 Elkies28.K28Q040.datum182 hm2) ⟨33599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139237

namespace Row139238
local instance : Fact (Nat.Prime 398227) := ⟨Elkies28.K28Q040.datum187.prime⟩
noncomputable def split : SplitData 398227 where
  t0 := Elkies28.K28Q040.datum187.translatedRoot
  t1 := Elkies28.K28Q040.datum188.translatedRoot
  t2 := Elkies28.K28Q040.datum189.translatedRoot
  exponent := Elkies28.K28Q040.datum187.exponent
  root0 := Elkies28.K28Q040.datum187.root
  root1 := Elkies28.K28Q040.datum188.root
  root2 := Elkies28.K28Q040.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33604, by decide⟩ ⟨33605, by decide⟩ ⟨33606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139238) = [(33604, 2), (33605, 2), (33606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum187 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum188 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum189 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum187 (mem168 Elkies28.K28Q040.datum187 hm0) ⟨33604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum188 (mem168 Elkies28.K28Q040.datum188 hm1) ⟨33605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum189 (mem168 Elkies28.K28Q040.datum189 hm2) ⟨33606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139238

namespace Row139239
local instance : Fact (Nat.Prime 398261) := ⟨Elkies28.K28Q040.datum191.prime⟩
noncomputable def split : SplitData 398261 where
  t0 := Elkies28.K28Q040.datum191.translatedRoot
  t1 := Elkies28.K28Q040.datum192.translatedRoot
  t2 := Elkies28.K28Q040.datum193.translatedRoot
  exponent := Elkies28.K28Q040.datum191.exponent
  root0 := Elkies28.K28Q040.datum191.root
  root1 := Elkies28.K28Q040.datum192.root
  root2 := Elkies28.K28Q040.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33608, by decide⟩ ⟨33609, by decide⟩ ⟨33610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139239) = [(33608, 2), (33609, 2), (33610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum191 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum192 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum193 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum191 (mem168 Elkies28.K28Q040.datum191 hm0) ⟨33608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum192 (mem168 Elkies28.K28Q040.datum192 hm1) ⟨33609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum193 (mem168 Elkies28.K28Q040.datum193 hm2) ⟨33610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139239

namespace Row139240
local instance : Fact (Nat.Prime 398303) := ⟨Elkies28.K28Q040.datum196.prime⟩
noncomputable def split : SplitData 398303 where
  t0 := Elkies28.K28Q040.datum196.translatedRoot
  t1 := Elkies28.K28Q040.datum197.translatedRoot
  t2 := Elkies28.K28Q040.datum198.translatedRoot
  exponent := Elkies28.K28Q040.datum196.exponent
  root0 := Elkies28.K28Q040.datum196.root
  root1 := Elkies28.K28Q040.datum197.root
  root2 := Elkies28.K28Q040.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33613, by decide⟩ ⟨33614, by decide⟩ ⟨33615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139240) = [(33613, 2), (33614, 2), (33615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum196 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum197 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum198 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum196 (mem168 Elkies28.K28Q040.datum196 hm0) ⟨33613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum197 (mem168 Elkies28.K28Q040.datum197 hm1) ⟨33614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum198 (mem168 Elkies28.K28Q040.datum198 hm2) ⟨33615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139240

namespace Row139241
local instance : Fact (Nat.Prime 398357) := ⟨Elkies28.K28Q040.datum202.prime⟩
noncomputable def split : SplitData 398357 where
  t0 := Elkies28.K28Q040.datum202.translatedRoot
  t1 := Elkies28.K28Q040.datum203.translatedRoot
  t2 := Elkies28.K28Q040.datum204.translatedRoot
  exponent := Elkies28.K28Q040.datum202.exponent
  root0 := Elkies28.K28Q040.datum202.root
  root1 := Elkies28.K28Q040.datum203.root
  root2 := Elkies28.K28Q040.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33619, by decide⟩ ⟨33620, by decide⟩ ⟨33621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139241) = [(33619, 2), (33620, 2), (33621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum202 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum203 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum204 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum202 (mem168 Elkies28.K28Q040.datum202 hm0) ⟨33619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum203 (mem168 Elkies28.K28Q040.datum203 hm1) ⟨33620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum204 (mem168 Elkies28.K28Q040.datum204 hm2) ⟨33621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139241

namespace Row139242
local instance : Fact (Nat.Prime 398393) := ⟨Elkies28.K28Q040.datum206.prime⟩
noncomputable def split : SplitData 398393 where
  t0 := Elkies28.K28Q040.datum206.translatedRoot
  t1 := Elkies28.K28Q040.datum207.translatedRoot
  t2 := Elkies28.K28Q040.datum208.translatedRoot
  exponent := Elkies28.K28Q040.datum206.exponent
  root0 := Elkies28.K28Q040.datum206.root
  root1 := Elkies28.K28Q040.datum207.root
  root2 := Elkies28.K28Q040.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33623, by decide⟩ ⟨33624, by decide⟩ ⟨33625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139242) = [(33623, 2), (33624, 2), (33625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum206 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum207 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum208 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum206 (mem168 Elkies28.K28Q040.datum206 hm0) ⟨33623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum207 (mem168 Elkies28.K28Q040.datum207 hm1) ⟨33624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum208 (mem168 Elkies28.K28Q040.datum208 hm2) ⟨33625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139242

namespace Row139243
local instance : Fact (Nat.Prime 398467) := ⟨Elkies28.K28Q040.datum212.prime⟩
noncomputable def split : SplitData 398467 where
  t0 := Elkies28.K28Q040.datum212.translatedRoot
  t1 := Elkies28.K28Q040.datum213.translatedRoot
  t2 := Elkies28.K28Q040.datum214.translatedRoot
  exponent := Elkies28.K28Q040.datum212.exponent
  root0 := Elkies28.K28Q040.datum212.root
  root1 := Elkies28.K28Q040.datum213.root
  root2 := Elkies28.K28Q040.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33629, by decide⟩ ⟨33630, by decide⟩ ⟨33631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139243) = [(33629, 2), (33630, 2), (33631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum212 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum213 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum214 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum212 (mem168 Elkies28.K28Q040.datum212 hm0) ⟨33629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum213 (mem168 Elkies28.K28Q040.datum213 hm1) ⟨33630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum214 (mem168 Elkies28.K28Q040.datum214 hm2) ⟨33631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139243

namespace Row139244
local instance : Fact (Nat.Prime 398539) := ⟨Elkies28.K28Q040.datum216.prime⟩
noncomputable def split : SplitData 398539 where
  t0 := Elkies28.K28Q040.datum216.translatedRoot
  t1 := Elkies28.K28Q040.datum217.translatedRoot
  t2 := Elkies28.K28Q040.datum218.translatedRoot
  exponent := Elkies28.K28Q040.datum216.exponent
  root0 := Elkies28.K28Q040.datum216.root
  root1 := Elkies28.K28Q040.datum217.root
  root2 := Elkies28.K28Q040.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33633, by decide⟩ ⟨33634, by decide⟩ ⟨33635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139244) = [(33633, 2), (33634, 2), (33635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum216 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum217 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum218 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum216 (mem168 Elkies28.K28Q040.datum216 hm0) ⟨33633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum217 (mem168 Elkies28.K28Q040.datum217 hm1) ⟨33634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum218 (mem168 Elkies28.K28Q040.datum218 hm2) ⟨33635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139244

namespace Row139245
local instance : Fact (Nat.Prime 398543) := ⟨Elkies28.K28Q040.datum219.prime⟩
noncomputable def split : SplitData 398543 where
  t0 := Elkies28.K28Q040.datum219.translatedRoot
  t1 := Elkies28.K28Q040.datum220.translatedRoot
  t2 := Elkies28.K28Q040.datum221.translatedRoot
  exponent := Elkies28.K28Q040.datum219.exponent
  root0 := Elkies28.K28Q040.datum219.root
  root1 := Elkies28.K28Q040.datum220.root
  root2 := Elkies28.K28Q040.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33636, by decide⟩ ⟨33637, by decide⟩ ⟨33638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139245) = [(33636, 2), (33637, 2), (33638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum219 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum220 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum221 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum219 (mem168 Elkies28.K28Q040.datum219 hm0) ⟨33636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum220 (mem168 Elkies28.K28Q040.datum220 hm1) ⟨33637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum221 (mem168 Elkies28.K28Q040.datum221 hm2) ⟨33638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139245

namespace Row139246
local instance : Fact (Nat.Prime 398591) := ⟨Elkies28.K28Q040.datum225.prime⟩
noncomputable def split : SplitData 398591 where
  t0 := Elkies28.K28Q040.datum225.translatedRoot
  t1 := Elkies28.K28Q040.datum226.translatedRoot
  t2 := Elkies28.K28Q040.datum227.translatedRoot
  exponent := Elkies28.K28Q040.datum225.exponent
  root0 := Elkies28.K28Q040.datum225.root
  root1 := Elkies28.K28Q040.datum226.root
  root2 := Elkies28.K28Q040.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33642, by decide⟩ ⟨33643, by decide⟩ ⟨33644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139246) = [(33642, 2), (33643, 2), (33644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum225 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum226 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum227 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum225 (mem168 Elkies28.K28Q040.datum225 hm0) ⟨33642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum226 (mem168 Elkies28.K28Q040.datum226 hm1) ⟨33643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum227 (mem168 Elkies28.K28Q040.datum227 hm2) ⟨33644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139246

namespace Row139247
local instance : Fact (Nat.Prime 398609) := ⟨Elkies28.K28Q040.datum228.prime⟩
noncomputable def split : SplitData 398609 where
  t0 := Elkies28.K28Q040.datum228.translatedRoot
  t1 := Elkies28.K28Q040.datum229.translatedRoot
  t2 := Elkies28.K28Q040.datum230.translatedRoot
  exponent := Elkies28.K28Q040.datum228.exponent
  root0 := Elkies28.K28Q040.datum228.root
  root1 := Elkies28.K28Q040.datum229.root
  root2 := Elkies28.K28Q040.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33645, by decide⟩ ⟨33646, by decide⟩ ⟨33647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139247) = [(33645, 2), (33646, 2), (33647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum228 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum229 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum230 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum228 (mem168 Elkies28.K28Q040.datum228 hm0) ⟨33645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum229 (mem168 Elkies28.K28Q040.datum229 hm1) ⟨33646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum230 (mem168 Elkies28.K28Q040.datum230 hm2) ⟨33647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139247

def part000 : List (Fin 149155) := [rowFin 139148, rowFin 139149, rowFin 139150, rowFin 139151, rowFin 139152, rowFin 139153, rowFin 139154, rowFin 139155, rowFin 139156, rowFin 139157]

def part001 : List (Fin 149155) := [rowFin 139158, rowFin 139159, rowFin 139160, rowFin 139161, rowFin 139162, rowFin 139163, rowFin 139164, rowFin 139165, rowFin 139166, rowFin 139167]

def part002 : List (Fin 149155) := [rowFin 139168, rowFin 139169, rowFin 139170, rowFin 139171, rowFin 139172, rowFin 139173, rowFin 139174, rowFin 139175, rowFin 139176, rowFin 139177]

def part003 : List (Fin 149155) := [rowFin 139178, rowFin 139179, rowFin 139180, rowFin 139181, rowFin 139182, rowFin 139183, rowFin 139184, rowFin 139185, rowFin 139186, rowFin 139187]

def part004 : List (Fin 149155) := [rowFin 139188, rowFin 139189, rowFin 139190, rowFin 139191, rowFin 139192, rowFin 139193, rowFin 139194, rowFin 139195, rowFin 139196, rowFin 139197]

def part005 : List (Fin 149155) := [rowFin 139198, rowFin 139199, rowFin 139200, rowFin 139201, rowFin 139202, rowFin 139203, rowFin 139204, rowFin 139205, rowFin 139206, rowFin 139207]

def part006 : List (Fin 149155) := [rowFin 139208, rowFin 139209, rowFin 139210, rowFin 139211, rowFin 139212, rowFin 139213, rowFin 139214, rowFin 139215, rowFin 139216, rowFin 139217]

def part007 : List (Fin 149155) := [rowFin 139218, rowFin 139219, rowFin 139220, rowFin 139221, rowFin 139222, rowFin 139223, rowFin 139224, rowFin 139225, rowFin 139226, rowFin 139227]

def part008 : List (Fin 149155) := [rowFin 139228, rowFin 139229, rowFin 139230, rowFin 139231, rowFin 139232, rowFin 139233, rowFin 139234, rowFin 139235, rowFin 139236, rowFin 139237]

def part009 : List (Fin 149155) := [rowFin 139238, rowFin 139239, rowFin 139240, rowFin 139241, rowFin 139242, rowFin 139243, rowFin 139244, rowFin 139245, rowFin 139246, rowFin 139247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139148.done (And.intro Row139149.done (And.intro Row139150.done (And.intro Row139151.done (And.intro Row139152.done (And.intro Row139153.done (And.intro Row139154.done (And.intro Row139155.done (And.intro Row139156.done (Row139157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139158.done (And.intro Row139159.done (And.intro Row139160.done (And.intro Row139161.done (And.intro Row139162.done (And.intro Row139163.done (And.intro Row139164.done (And.intro Row139165.done (And.intro Row139166.done (Row139167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139168.done (And.intro Row139169.done (And.intro Row139170.done (And.intro Row139171.done (And.intro Row139172.done (And.intro Row139173.done (And.intro Row139174.done (And.intro Row139175.done (And.intro Row139176.done (Row139177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139178.done (And.intro Row139179.done (And.intro Row139180.done (And.intro Row139181.done (And.intro Row139182.done (And.intro Row139183.done (And.intro Row139184.done (And.intro Row139185.done (And.intro Row139186.done (Row139187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139188.done (And.intro Row139189.done (And.intro Row139190.done (And.intro Row139191.done (And.intro Row139192.done (And.intro Row139193.done (And.intro Row139194.done (And.intro Row139195.done (And.intro Row139196.done (Row139197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139198.done (And.intro Row139199.done (And.intro Row139200.done (And.intro Row139201.done (And.intro Row139202.done (And.intro Row139203.done (And.intro Row139204.done (And.intro Row139205.done (And.intro Row139206.done (Row139207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139208.done (And.intro Row139209.done (And.intro Row139210.done (And.intro Row139211.done (And.intro Row139212.done (And.intro Row139213.done (And.intro Row139214.done (And.intro Row139215.done (And.intro Row139216.done (Row139217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139218.done (And.intro Row139219.done (And.intro Row139220.done (And.intro Row139221.done (And.intro Row139222.done (And.intro Row139223.done (And.intro Row139224.done (And.intro Row139225.done (And.intro Row139226.done (Row139227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139228.done (And.intro Row139229.done (And.intro Row139230.done (And.intro Row139231.done (And.intro Row139232.done (And.intro Row139233.done (And.intro Row139234.done (And.intro Row139235.done (And.intro Row139236.done (Row139237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139238.done (And.intro Row139239.done (And.intro Row139240.done (And.intro Row139241.done (And.intro Row139242.done (And.intro Row139243.done (And.intro Row139244.done (And.intro Row139245.done (And.intro Row139246.done (Row139247.done)))))))))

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
end Elkies28.ScalarShards.G056
