import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z044
import roots.K28Z045

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G155
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem461 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C461.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))

private lemma mem462 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C462.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))

private lemma mem463 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C463.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))

private lemma mem464 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C464.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N058.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl h)))))

namespace Row149048
local instance : Fact (Nat.Prime 1194373) := ⟨Elkies28.K28Z044.datum929.prime⟩
noncomputable def split : SplitData 1194373 where
  t0 := Elkies28.K28Z044.datum929.translatedRoot
  t1 := Elkies28.K28Z044.datum930.translatedRoot
  t2 := Elkies28.K28Z044.datum931.translatedRoot
  exponent := Elkies28.K28Z044.datum929.exponent
  root0 := Elkies28.K28Z044.datum929.root
  root1 := Elkies28.K28Z044.datum930.root
  root2 := Elkies28.K28Z044.datum931.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92346, by decide⟩ ⟨92347, by decide⟩ ⟨92348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149048) = [(92346, 2), (92347, 2), (92348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum929 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum930 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum931 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum929 (mem461 Elkies28.K28Z044.datum929 hm0) ⟨92346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum930 (mem461 Elkies28.K28Z044.datum930 hm1) ⟨92347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum931 (mem461 Elkies28.K28Z044.datum931 hm2) ⟨92348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149048

namespace Row149049
local instance : Fact (Nat.Prime 1194493) := ⟨Elkies28.K28Z044.datum938.prime⟩
noncomputable def split : SplitData 1194493 where
  t0 := Elkies28.K28Z044.datum938.translatedRoot
  t1 := Elkies28.K28Z044.datum939.translatedRoot
  t2 := Elkies28.K28Z044.datum940.translatedRoot
  exponent := Elkies28.K28Z044.datum938.exponent
  root0 := Elkies28.K28Z044.datum938.root
  root1 := Elkies28.K28Z044.datum939.root
  root2 := Elkies28.K28Z044.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92355, by decide⟩ ⟨92356, by decide⟩ ⟨92357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149049) = [(92355, 2), (92356, 2), (92357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum938 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum939 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum940 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum938 (mem461 Elkies28.K28Z044.datum938 hm0) ⟨92355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum939 (mem461 Elkies28.K28Z044.datum939 hm1) ⟨92356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum940 (mem461 Elkies28.K28Z044.datum940 hm2) ⟨92357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149049

namespace Row149050
local instance : Fact (Nat.Prime 1194541) := ⟨Elkies28.K28Z044.datum942.prime⟩
noncomputable def split : SplitData 1194541 where
  t0 := Elkies28.K28Z044.datum942.translatedRoot
  t1 := Elkies28.K28Z044.datum943.translatedRoot
  t2 := Elkies28.K28Z044.datum944.translatedRoot
  exponent := Elkies28.K28Z044.datum942.exponent
  root0 := Elkies28.K28Z044.datum942.root
  root1 := Elkies28.K28Z044.datum943.root
  root2 := Elkies28.K28Z044.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92359, by decide⟩ ⟨92360, by decide⟩ ⟨92361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149050) = [(92359, 2), (92360, 2), (92361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum942 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum943 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum944 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum942 (mem461 Elkies28.K28Z044.datum942 hm0) ⟨92359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum943 (mem461 Elkies28.K28Z044.datum943 hm1) ⟨92360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum944 (mem461 Elkies28.K28Z044.datum944 hm2) ⟨92361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149050

namespace Row149051
local instance : Fact (Nat.Prime 1194593) := ⟨Elkies28.K28Z044.datum947.prime⟩
noncomputable def split : SplitData 1194593 where
  t0 := Elkies28.K28Z044.datum947.translatedRoot
  t1 := Elkies28.K28Z044.datum948.translatedRoot
  t2 := Elkies28.K28Z044.datum949.translatedRoot
  exponent := Elkies28.K28Z044.datum947.exponent
  root0 := Elkies28.K28Z044.datum947.root
  root1 := Elkies28.K28Z044.datum948.root
  root2 := Elkies28.K28Z044.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92364, by decide⟩ ⟨92365, by decide⟩ ⟨92366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149051) = [(92364, 2), (92365, 2), (92366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum947 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum948 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum949 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum947 (mem461 Elkies28.K28Z044.datum947 hm0) ⟨92364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum948 (mem461 Elkies28.K28Z044.datum948 hm1) ⟨92365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum949 (mem461 Elkies28.K28Z044.datum949 hm2) ⟨92366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149051

namespace Row149052
local instance : Fact (Nat.Prime 1194667) := ⟨Elkies28.K28Z044.datum952.prime⟩
noncomputable def split : SplitData 1194667 where
  t0 := Elkies28.K28Z044.datum952.translatedRoot
  t1 := Elkies28.K28Z044.datum953.translatedRoot
  t2 := Elkies28.K28Z044.datum954.translatedRoot
  exponent := Elkies28.K28Z044.datum952.exponent
  root0 := Elkies28.K28Z044.datum952.root
  root1 := Elkies28.K28Z044.datum953.root
  root2 := Elkies28.K28Z044.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92369, by decide⟩ ⟨92370, by decide⟩ ⟨92371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149052) = [(92369, 2), (92370, 2), (92371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum952 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum953 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum954 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum952 (mem461 Elkies28.K28Z044.datum952 hm0) ⟨92369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum953 (mem461 Elkies28.K28Z044.datum953 hm1) ⟨92370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum954 (mem461 Elkies28.K28Z044.datum954 hm2) ⟨92371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149052

namespace Row149053
local instance : Fact (Nat.Prime 1194769) := ⟨Elkies28.K28Z044.datum962.prime⟩
noncomputable def split : SplitData 1194769 where
  t0 := Elkies28.K28Z044.datum962.translatedRoot
  t1 := Elkies28.K28Z044.datum963.translatedRoot
  t2 := Elkies28.K28Z044.datum964.translatedRoot
  exponent := Elkies28.K28Z044.datum962.exponent
  root0 := Elkies28.K28Z044.datum962.root
  root1 := Elkies28.K28Z044.datum963.root
  root2 := Elkies28.K28Z044.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92379, by decide⟩ ⟨92380, by decide⟩ ⟨92381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149053) = [(92379, 2), (92380, 2), (92381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum962 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum963 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum964 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum962 (mem461 Elkies28.K28Z044.datum962 hm0) ⟨92379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum963 (mem461 Elkies28.K28Z044.datum963 hm1) ⟨92380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum964 (mem461 Elkies28.K28Z044.datum964 hm2) ⟨92381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149053

namespace Row149054
local instance : Fact (Nat.Prime 1194797) := ⟨Elkies28.K28Z044.datum965.prime⟩
noncomputable def split : SplitData 1194797 where
  t0 := Elkies28.K28Z044.datum965.translatedRoot
  t1 := Elkies28.K28Z044.datum966.translatedRoot
  t2 := Elkies28.K28Z044.datum967.translatedRoot
  exponent := Elkies28.K28Z044.datum965.exponent
  root0 := Elkies28.K28Z044.datum965.root
  root1 := Elkies28.K28Z044.datum966.root
  root2 := Elkies28.K28Z044.datum967.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92382, by decide⟩ ⟨92383, by decide⟩ ⟨92384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149054) = [(92382, 2), (92383, 2), (92384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum965 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum966 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum967 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum965 (mem461 Elkies28.K28Z044.datum965 hm0) ⟨92382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum966 (mem461 Elkies28.K28Z044.datum966 hm1) ⟨92383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum967 (mem461 Elkies28.K28Z044.datum967 hm2) ⟨92384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149054

namespace Row149055
local instance : Fact (Nat.Prime 1194857) := ⟨Elkies28.K28Z044.datum970.prime⟩
noncomputable def split : SplitData 1194857 where
  t0 := Elkies28.K28Z044.datum970.translatedRoot
  t1 := Elkies28.K28Z044.datum971.translatedRoot
  t2 := Elkies28.K28Z044.datum972.translatedRoot
  exponent := Elkies28.K28Z044.datum970.exponent
  root0 := Elkies28.K28Z044.datum970.root
  root1 := Elkies28.K28Z044.datum971.root
  root2 := Elkies28.K28Z044.datum972.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92387, by decide⟩ ⟨92388, by decide⟩ ⟨92389, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149055) = [(92387, 2), (92388, 2), (92389, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum970 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum971 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum972 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum970 (mem461 Elkies28.K28Z044.datum970 hm0) ⟨92387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum971 (mem461 Elkies28.K28Z044.datum971 hm1) ⟨92388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum972 (mem461 Elkies28.K28Z044.datum972 hm2) ⟨92389, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149055

namespace Row149056
local instance : Fact (Nat.Prime 1194877) := ⟨Elkies28.K28Z044.datum973.prime⟩
noncomputable def split : SplitData 1194877 where
  t0 := Elkies28.K28Z044.datum973.translatedRoot
  t1 := Elkies28.K28Z044.datum974.translatedRoot
  t2 := Elkies28.K28Z044.datum975.translatedRoot
  exponent := Elkies28.K28Z044.datum973.exponent
  root0 := Elkies28.K28Z044.datum973.root
  root1 := Elkies28.K28Z044.datum974.root
  root2 := Elkies28.K28Z044.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92390, by decide⟩ ⟨92391, by decide⟩ ⟨92392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149056) = [(92390, 2), (92391, 2), (92392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum973 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum974 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum975 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum973 (mem461 Elkies28.K28Z044.datum973 hm0) ⟨92390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum974 (mem461 Elkies28.K28Z044.datum974 hm1) ⟨92391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum975 (mem461 Elkies28.K28Z044.datum975 hm2) ⟨92392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149056

namespace Row149057
local instance : Fact (Nat.Prime 1194899) := ⟨Elkies28.K28Z044.datum978.prime⟩
noncomputable def split : SplitData 1194899 where
  t0 := Elkies28.K28Z044.datum978.translatedRoot
  t1 := Elkies28.K28Z044.datum979.translatedRoot
  t2 := Elkies28.K28Z044.datum980.translatedRoot
  exponent := Elkies28.K28Z044.datum978.exponent
  root0 := Elkies28.K28Z044.datum978.root
  root1 := Elkies28.K28Z044.datum979.root
  root2 := Elkies28.K28Z044.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92395, by decide⟩ ⟨92396, by decide⟩ ⟨92397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149057) = [(92395, 2), (92396, 2), (92397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum978 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum979 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum980 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum978 (mem461 Elkies28.K28Z044.datum978 hm0) ⟨92395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum979 (mem461 Elkies28.K28Z044.datum979 hm1) ⟨92396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum980 (mem461 Elkies28.K28Z044.datum980 hm2) ⟨92397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149057

namespace Row149058
local instance : Fact (Nat.Prime 1194971) := ⟨Elkies28.K28Z044.datum985.prime⟩
noncomputable def split : SplitData 1194971 where
  t0 := Elkies28.K28Z044.datum985.translatedRoot
  t1 := Elkies28.K28Z044.datum986.translatedRoot
  t2 := Elkies28.K28Z044.datum987.translatedRoot
  exponent := Elkies28.K28Z044.datum985.exponent
  root0 := Elkies28.K28Z044.datum985.root
  root1 := Elkies28.K28Z044.datum986.root
  root2 := Elkies28.K28Z044.datum987.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92402, by decide⟩ ⟨92403, by decide⟩ ⟨92404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149058) = [(92402, 2), (92403, 2), (92404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum985 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum986 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum987 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum985 (mem462 Elkies28.K28Z044.datum985 hm0) ⟨92402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum986 (mem462 Elkies28.K28Z044.datum986 hm1) ⟨92403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum987 (mem462 Elkies28.K28Z044.datum987 hm2) ⟨92404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149058

namespace Row149059
local instance : Fact (Nat.Prime 1195021) := ⟨Elkies28.K28Z044.datum990.prime⟩
noncomputable def split : SplitData 1195021 where
  t0 := Elkies28.K28Z044.datum990.translatedRoot
  t1 := Elkies28.K28Z044.datum991.translatedRoot
  t2 := Elkies28.K28Z044.datum992.translatedRoot
  exponent := Elkies28.K28Z044.datum990.exponent
  root0 := Elkies28.K28Z044.datum990.root
  root1 := Elkies28.K28Z044.datum991.root
  root2 := Elkies28.K28Z044.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92407, by decide⟩ ⟨92408, by decide⟩ ⟨92409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149059) = [(92407, 2), (92408, 2), (92409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum990 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum991 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum992 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum990 (mem462 Elkies28.K28Z044.datum990 hm0) ⟨92407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum991 (mem462 Elkies28.K28Z044.datum991 hm1) ⟨92408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum992 (mem462 Elkies28.K28Z044.datum992 hm2) ⟨92409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149059

namespace Row149060
local instance : Fact (Nat.Prime 1195067) := ⟨Elkies28.K28Z044.datum994.prime⟩
noncomputable def split : SplitData 1195067 where
  t0 := Elkies28.K28Z044.datum994.translatedRoot
  t1 := Elkies28.K28Z044.datum995.translatedRoot
  t2 := Elkies28.K28Z044.datum996.translatedRoot
  exponent := Elkies28.K28Z044.datum994.exponent
  root0 := Elkies28.K28Z044.datum994.root
  root1 := Elkies28.K28Z044.datum995.root
  root2 := Elkies28.K28Z044.datum996.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92411, by decide⟩ ⟨92412, by decide⟩ ⟨92413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149060) = [(92411, 2), (92412, 2), (92413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum994 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum995 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum996 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum994 (mem462 Elkies28.K28Z044.datum994 hm0) ⟨92411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum995 (mem462 Elkies28.K28Z044.datum995 hm1) ⟨92412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum996 (mem462 Elkies28.K28Z044.datum996 hm2) ⟨92413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149060

namespace Row149061
local instance : Fact (Nat.Prime 1195123) := ⟨Elkies28.K28Z044.datum998.prime⟩
noncomputable def split : SplitData 1195123 where
  t0 := Elkies28.K28Z044.datum998.translatedRoot
  t1 := Elkies28.K28Z044.datum999.translatedRoot
  t2 := Elkies28.K28Z045.datum000.translatedRoot
  exponent := Elkies28.K28Z044.datum998.exponent
  root0 := Elkies28.K28Z044.datum998.root
  root1 := Elkies28.K28Z044.datum999.root
  root2 := Elkies28.K28Z045.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92415, by decide⟩ ⟨92416, by decide⟩ ⟨92417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149061) = [(92415, 2), (92416, 2), (92417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum998 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum999 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum000 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum998 (mem462 Elkies28.K28Z044.datum998 hm0) ⟨92415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum999 (mem462 Elkies28.K28Z044.datum999 hm1) ⟨92416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum000 (mem462 Elkies28.K28Z045.datum000 hm2) ⟨92417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149061

namespace Row149062
local instance : Fact (Nat.Prime 1195153) := ⟨Elkies28.K28Z045.datum003.prime⟩
noncomputable def split : SplitData 1195153 where
  t0 := Elkies28.K28Z045.datum003.translatedRoot
  t1 := Elkies28.K28Z045.datum004.translatedRoot
  t2 := Elkies28.K28Z045.datum005.translatedRoot
  exponent := Elkies28.K28Z045.datum003.exponent
  root0 := Elkies28.K28Z045.datum003.root
  root1 := Elkies28.K28Z045.datum004.root
  root2 := Elkies28.K28Z045.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92420, by decide⟩ ⟨92421, by decide⟩ ⟨92422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149062) = [(92420, 2), (92421, 2), (92422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum003 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum004 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum005 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum003 (mem462 Elkies28.K28Z045.datum003 hm0) ⟨92420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum004 (mem462 Elkies28.K28Z045.datum004 hm1) ⟨92421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum005 (mem462 Elkies28.K28Z045.datum005 hm2) ⟨92422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149062

namespace Row149063
local instance : Fact (Nat.Prime 1195217) := ⟨Elkies28.K28Z045.datum008.prime⟩
noncomputable def split : SplitData 1195217 where
  t0 := Elkies28.K28Z045.datum008.translatedRoot
  t1 := Elkies28.K28Z045.datum009.translatedRoot
  t2 := Elkies28.K28Z045.datum010.translatedRoot
  exponent := Elkies28.K28Z045.datum008.exponent
  root0 := Elkies28.K28Z045.datum008.root
  root1 := Elkies28.K28Z045.datum009.root
  root2 := Elkies28.K28Z045.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92425, by decide⟩ ⟨92426, by decide⟩ ⟨92427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149063) = [(92425, 2), (92426, 2), (92427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum008 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum009 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum010 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum008 (mem462 Elkies28.K28Z045.datum008 hm0) ⟨92425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum009 (mem462 Elkies28.K28Z045.datum009 hm1) ⟨92426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum010 (mem462 Elkies28.K28Z045.datum010 hm2) ⟨92427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149063

namespace Row149064
local instance : Fact (Nat.Prime 1195549) := ⟨Elkies28.K28Z045.datum021.prime⟩
noncomputable def split : SplitData 1195549 where
  t0 := Elkies28.K28Z045.datum021.translatedRoot
  t1 := Elkies28.K28Z045.datum022.translatedRoot
  t2 := Elkies28.K28Z045.datum023.translatedRoot
  exponent := Elkies28.K28Z045.datum021.exponent
  root0 := Elkies28.K28Z045.datum021.root
  root1 := Elkies28.K28Z045.datum022.root
  root2 := Elkies28.K28Z045.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92438, by decide⟩ ⟨92439, by decide⟩ ⟨92440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149064) = [(92438, 2), (92439, 2), (92440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum021 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum022 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum023 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum021 (mem462 Elkies28.K28Z045.datum021 hm0) ⟨92438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum022 (mem462 Elkies28.K28Z045.datum022 hm1) ⟨92439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum023 (mem462 Elkies28.K28Z045.datum023 hm2) ⟨92440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149064

namespace Row149065
local instance : Fact (Nat.Prime 1195669) := ⟨Elkies28.K28Z045.datum027.prime⟩
noncomputable def split : SplitData 1195669 where
  t0 := Elkies28.K28Z045.datum027.translatedRoot
  t1 := Elkies28.K28Z045.datum028.translatedRoot
  t2 := Elkies28.K28Z045.datum029.translatedRoot
  exponent := Elkies28.K28Z045.datum027.exponent
  root0 := Elkies28.K28Z045.datum027.root
  root1 := Elkies28.K28Z045.datum028.root
  root2 := Elkies28.K28Z045.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92444, by decide⟩ ⟨92445, by decide⟩ ⟨92446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149065) = [(92444, 2), (92445, 2), (92446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum027 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum028 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum029 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum027 (mem462 Elkies28.K28Z045.datum027 hm0) ⟨92444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum028 (mem462 Elkies28.K28Z045.datum028 hm1) ⟨92445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum029 (mem462 Elkies28.K28Z045.datum029 hm2) ⟨92446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149065

namespace Row149066
local instance : Fact (Nat.Prime 1195673) := ⟨Elkies28.K28Z045.datum030.prime⟩
noncomputable def split : SplitData 1195673 where
  t0 := Elkies28.K28Z045.datum030.translatedRoot
  t1 := Elkies28.K28Z045.datum031.translatedRoot
  t2 := Elkies28.K28Z045.datum032.translatedRoot
  exponent := Elkies28.K28Z045.datum030.exponent
  root0 := Elkies28.K28Z045.datum030.root
  root1 := Elkies28.K28Z045.datum031.root
  root2 := Elkies28.K28Z045.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92447, by decide⟩ ⟨92448, by decide⟩ ⟨92449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149066) = [(92447, 2), (92448, 2), (92449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum030 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum031 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum032 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum030 (mem462 Elkies28.K28Z045.datum030 hm0) ⟨92447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum031 (mem462 Elkies28.K28Z045.datum031 hm1) ⟨92448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum032 (mem462 Elkies28.K28Z045.datum032 hm2) ⟨92449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149066

namespace Row149067
local instance : Fact (Nat.Prime 1195681) := ⟨Elkies28.K28Z045.datum033.prime⟩
noncomputable def split : SplitData 1195681 where
  t0 := Elkies28.K28Z045.datum033.translatedRoot
  t1 := Elkies28.K28Z045.datum034.translatedRoot
  t2 := Elkies28.K28Z045.datum035.translatedRoot
  exponent := Elkies28.K28Z045.datum033.exponent
  root0 := Elkies28.K28Z045.datum033.root
  root1 := Elkies28.K28Z045.datum034.root
  root2 := Elkies28.K28Z045.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92450, by decide⟩ ⟨92451, by decide⟩ ⟨92452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149067) = [(92450, 2), (92451, 2), (92452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum033 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum034 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum035 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum033 (mem462 Elkies28.K28Z045.datum033 hm0) ⟨92450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum034 (mem462 Elkies28.K28Z045.datum034 hm1) ⟨92451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum035 (mem462 Elkies28.K28Z045.datum035 hm2) ⟨92452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149067

namespace Row149068
local instance : Fact (Nat.Prime 1195721) := ⟨Elkies28.K28Z045.datum038.prime⟩
noncomputable def split : SplitData 1195721 where
  t0 := Elkies28.K28Z045.datum038.translatedRoot
  t1 := Elkies28.K28Z045.datum039.translatedRoot
  t2 := Elkies28.K28Z045.datum040.translatedRoot
  exponent := Elkies28.K28Z045.datum038.exponent
  root0 := Elkies28.K28Z045.datum038.root
  root1 := Elkies28.K28Z045.datum039.root
  root2 := Elkies28.K28Z045.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92455, by decide⟩ ⟨92456, by decide⟩ ⟨92457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149068) = [(92455, 2), (92456, 2), (92457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum038 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum039 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum040 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum038 (mem462 Elkies28.K28Z045.datum038 hm0) ⟨92455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum039 (mem462 Elkies28.K28Z045.datum039 hm1) ⟨92456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum040 (mem462 Elkies28.K28Z045.datum040 hm2) ⟨92457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149068

namespace Row149069
local instance : Fact (Nat.Prime 1195723) := ⟨Elkies28.K28Z045.datum041.prime⟩
noncomputable def split : SplitData 1195723 where
  t0 := Elkies28.K28Z045.datum041.translatedRoot
  t1 := Elkies28.K28Z045.datum042.translatedRoot
  t2 := Elkies28.K28Z045.datum043.translatedRoot
  exponent := Elkies28.K28Z045.datum041.exponent
  root0 := Elkies28.K28Z045.datum041.root
  root1 := Elkies28.K28Z045.datum042.root
  root2 := Elkies28.K28Z045.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92458, by decide⟩ ⟨92459, by decide⟩ ⟨92460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149069) = [(92458, 2), (92459, 2), (92460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum041 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum042 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum043 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum041 (mem462 Elkies28.K28Z045.datum041 hm0) ⟨92458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum042 (mem462 Elkies28.K28Z045.datum042 hm1) ⟨92459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum043 (mem462 Elkies28.K28Z045.datum043 hm2) ⟨92460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149069

namespace Row149070
local instance : Fact (Nat.Prime 1195807) := ⟨Elkies28.K28Z045.datum048.prime⟩
noncomputable def split : SplitData 1195807 where
  t0 := Elkies28.K28Z045.datum048.translatedRoot
  t1 := Elkies28.K28Z045.datum049.translatedRoot
  t2 := Elkies28.K28Z045.datum050.translatedRoot
  exponent := Elkies28.K28Z045.datum048.exponent
  root0 := Elkies28.K28Z045.datum048.root
  root1 := Elkies28.K28Z045.datum049.root
  root2 := Elkies28.K28Z045.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92465, by decide⟩ ⟨92466, by decide⟩ ⟨92467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149070) = [(92465, 2), (92466, 2), (92467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum048 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum049 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum050 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum048 (mem462 Elkies28.K28Z045.datum048 hm0) ⟨92465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum049 (mem462 Elkies28.K28Z045.datum049 hm1) ⟨92466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum050 (mem462 Elkies28.K28Z045.datum050 hm2) ⟨92467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149070

namespace Row149071
local instance : Fact (Nat.Prime 1195811) := ⟨Elkies28.K28Z045.datum051.prime⟩
noncomputable def split : SplitData 1195811 where
  t0 := Elkies28.K28Z045.datum051.translatedRoot
  t1 := Elkies28.K28Z045.datum052.translatedRoot
  t2 := Elkies28.K28Z045.datum053.translatedRoot
  exponent := Elkies28.K28Z045.datum051.exponent
  root0 := Elkies28.K28Z045.datum051.root
  root1 := Elkies28.K28Z045.datum052.root
  root2 := Elkies28.K28Z045.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92468, by decide⟩ ⟨92469, by decide⟩ ⟨92470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149071) = [(92468, 2), (92469, 2), (92470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum051 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum052 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum053 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum051 (mem462 Elkies28.K28Z045.datum051 hm0) ⟨92468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum052 (mem462 Elkies28.K28Z045.datum052 hm1) ⟨92469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum053 (mem462 Elkies28.K28Z045.datum053 hm2) ⟨92470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149071

namespace Row149072
local instance : Fact (Nat.Prime 1195837) := ⟨Elkies28.K28Z045.datum054.prime⟩
noncomputable def split : SplitData 1195837 where
  t0 := Elkies28.K28Z045.datum054.translatedRoot
  t1 := Elkies28.K28Z045.datum055.translatedRoot
  t2 := Elkies28.K28Z045.datum056.translatedRoot
  exponent := Elkies28.K28Z045.datum054.exponent
  root0 := Elkies28.K28Z045.datum054.root
  root1 := Elkies28.K28Z045.datum055.root
  root2 := Elkies28.K28Z045.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92471, by decide⟩ ⟨92472, by decide⟩ ⟨92473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149072) = [(92471, 2), (92472, 2), (92473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum054 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum055 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum056 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum054 (mem462 Elkies28.K28Z045.datum054 hm0) ⟨92471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum055 (mem462 Elkies28.K28Z045.datum055 hm1) ⟨92472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum056 (mem462 Elkies28.K28Z045.datum056 hm2) ⟨92473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149072

namespace Row149073
local instance : Fact (Nat.Prime 1195891) := ⟨Elkies28.K28Z045.datum058.prime⟩
noncomputable def split : SplitData 1195891 where
  t0 := Elkies28.K28Z045.datum058.translatedRoot
  t1 := Elkies28.K28Z045.datum059.translatedRoot
  t2 := Elkies28.K28Z045.datum060.translatedRoot
  exponent := Elkies28.K28Z045.datum058.exponent
  root0 := Elkies28.K28Z045.datum058.root
  root1 := Elkies28.K28Z045.datum059.root
  root2 := Elkies28.K28Z045.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92475, by decide⟩ ⟨92476, by decide⟩ ⟨92477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149073) = [(92475, 2), (92476, 2), (92477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum058 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum059 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum060 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum058 (mem462 Elkies28.K28Z045.datum058 hm0) ⟨92475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum059 (mem462 Elkies28.K28Z045.datum059 hm1) ⟨92476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum060 (mem462 Elkies28.K28Z045.datum060 hm2) ⟨92477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149073

namespace Row149074
local instance : Fact (Nat.Prime 1195897) := ⟨Elkies28.K28Z045.datum061.prime⟩
noncomputable def split : SplitData 1195897 where
  t0 := Elkies28.K28Z045.datum061.translatedRoot
  t1 := Elkies28.K28Z045.datum062.translatedRoot
  t2 := Elkies28.K28Z045.datum063.translatedRoot
  exponent := Elkies28.K28Z045.datum061.exponent
  root0 := Elkies28.K28Z045.datum061.root
  root1 := Elkies28.K28Z045.datum062.root
  root2 := Elkies28.K28Z045.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92478, by decide⟩ ⟨92479, by decide⟩ ⟨92480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149074) = [(92478, 2), (92479, 2), (92480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum061 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum062 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum063 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum061 (mem462 Elkies28.K28Z045.datum061 hm0) ⟨92478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum062 (mem462 Elkies28.K28Z045.datum062 hm1) ⟨92479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum063 (mem462 Elkies28.K28Z045.datum063 hm2) ⟨92480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149074

namespace Row149075
local instance : Fact (Nat.Prime 1195907) := ⟨Elkies28.K28Z045.datum064.prime⟩
noncomputable def split : SplitData 1195907 where
  t0 := Elkies28.K28Z045.datum064.translatedRoot
  t1 := Elkies28.K28Z045.datum065.translatedRoot
  t2 := Elkies28.K28Z045.datum066.translatedRoot
  exponent := Elkies28.K28Z045.datum064.exponent
  root0 := Elkies28.K28Z045.datum064.root
  root1 := Elkies28.K28Z045.datum065.root
  root2 := Elkies28.K28Z045.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92481, by decide⟩ ⟨92482, by decide⟩ ⟨92483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149075) = [(92481, 2), (92482, 2), (92483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum064 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum065 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum066 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum064 (mem462 Elkies28.K28Z045.datum064 hm0) ⟨92481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum065 (mem462 Elkies28.K28Z045.datum065 hm1) ⟨92482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum066 (mem462 Elkies28.K28Z045.datum066 hm2) ⟨92483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149075

namespace Row149076
local instance : Fact (Nat.Prime 1195927) := ⟨Elkies28.K28Z045.datum067.prime⟩
noncomputable def split : SplitData 1195927 where
  t0 := Elkies28.K28Z045.datum067.translatedRoot
  t1 := Elkies28.K28Z045.datum068.translatedRoot
  t2 := Elkies28.K28Z045.datum069.translatedRoot
  exponent := Elkies28.K28Z045.datum067.exponent
  root0 := Elkies28.K28Z045.datum067.root
  root1 := Elkies28.K28Z045.datum068.root
  root2 := Elkies28.K28Z045.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92484, by decide⟩ ⟨92485, by decide⟩ ⟨92486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149076) = [(92484, 2), (92485, 2), (92486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum067 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum068 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum069 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum067 (mem462 Elkies28.K28Z045.datum067 hm0) ⟨92484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum068 (mem462 Elkies28.K28Z045.datum068 hm1) ⟨92485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum069 (mem462 Elkies28.K28Z045.datum069 hm2) ⟨92486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149076

namespace Row149077
local instance : Fact (Nat.Prime 1195979) := ⟨Elkies28.K28Z045.datum070.prime⟩
noncomputable def split : SplitData 1195979 where
  t0 := Elkies28.K28Z045.datum070.translatedRoot
  t1 := Elkies28.K28Z045.datum071.translatedRoot
  t2 := Elkies28.K28Z045.datum072.translatedRoot
  exponent := Elkies28.K28Z045.datum070.exponent
  root0 := Elkies28.K28Z045.datum070.root
  root1 := Elkies28.K28Z045.datum071.root
  root2 := Elkies28.K28Z045.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92487, by decide⟩ ⟨92488, by decide⟩ ⟨92489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149077) = [(92487, 2), (92488, 2), (92489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum070 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum071 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum072 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum070 (mem462 Elkies28.K28Z045.datum070 hm0) ⟨92487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum071 (mem462 Elkies28.K28Z045.datum071 hm1) ⟨92488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum072 (mem462 Elkies28.K28Z045.datum072 hm2) ⟨92489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149077

namespace Row149078
local instance : Fact (Nat.Prime 1196029) := ⟨Elkies28.K28Z045.datum075.prime⟩
noncomputable def split : SplitData 1196029 where
  t0 := Elkies28.K28Z045.datum075.translatedRoot
  t1 := Elkies28.K28Z045.datum076.translatedRoot
  t2 := Elkies28.K28Z045.datum077.translatedRoot
  exponent := Elkies28.K28Z045.datum075.exponent
  root0 := Elkies28.K28Z045.datum075.root
  root1 := Elkies28.K28Z045.datum076.root
  root2 := Elkies28.K28Z045.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92492, by decide⟩ ⟨92493, by decide⟩ ⟨92494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149078) = [(92492, 2), (92493, 2), (92494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum075 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum076 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum077 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum075 (mem462 Elkies28.K28Z045.datum075 hm0) ⟨92492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum076 (mem462 Elkies28.K28Z045.datum076 hm1) ⟨92493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum077 (mem462 Elkies28.K28Z045.datum077 hm2) ⟨92494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149078

namespace Row149079
local instance : Fact (Nat.Prime 1196089) := ⟨Elkies28.K28Z045.datum080.prime⟩
noncomputable def split : SplitData 1196089 where
  t0 := Elkies28.K28Z045.datum080.translatedRoot
  t1 := Elkies28.K28Z045.datum081.translatedRoot
  t2 := Elkies28.K28Z045.datum082.translatedRoot
  exponent := Elkies28.K28Z045.datum080.exponent
  root0 := Elkies28.K28Z045.datum080.root
  root1 := Elkies28.K28Z045.datum081.root
  root2 := Elkies28.K28Z045.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92497, by decide⟩ ⟨92498, by decide⟩ ⟨92499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149079) = [(92497, 2), (92498, 2), (92499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum080 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum081 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum082 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum080 (mem462 Elkies28.K28Z045.datum080 hm0) ⟨92497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum081 (mem462 Elkies28.K28Z045.datum081 hm1) ⟨92498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum082 (mem462 Elkies28.K28Z045.datum082 hm2) ⟨92499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149079

namespace Row149080
local instance : Fact (Nat.Prime 1196141) := ⟨Elkies28.K28Z045.datum084.prime⟩
noncomputable def split : SplitData 1196141 where
  t0 := Elkies28.K28Z045.datum084.translatedRoot
  t1 := Elkies28.K28Z045.datum085.translatedRoot
  t2 := Elkies28.K28Z045.datum086.translatedRoot
  exponent := Elkies28.K28Z045.datum084.exponent
  root0 := Elkies28.K28Z045.datum084.root
  root1 := Elkies28.K28Z045.datum085.root
  root2 := Elkies28.K28Z045.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92501, by decide⟩ ⟨92502, by decide⟩ ⟨92503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149080) = [(92501, 2), (92502, 2), (92503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum084 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum085 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum086 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum084 (mem462 Elkies28.K28Z045.datum084 hm0) ⟨92501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum085 (mem462 Elkies28.K28Z045.datum085 hm1) ⟨92502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum086 (mem462 Elkies28.K28Z045.datum086 hm2) ⟨92503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149080

namespace Row149081
local instance : Fact (Nat.Prime 1196219) := ⟨Elkies28.K28Z045.datum088.prime⟩
noncomputable def split : SplitData 1196219 where
  t0 := Elkies28.K28Z045.datum088.translatedRoot
  t1 := Elkies28.K28Z045.datum089.translatedRoot
  t2 := Elkies28.K28Z045.datum090.translatedRoot
  exponent := Elkies28.K28Z045.datum088.exponent
  root0 := Elkies28.K28Z045.datum088.root
  root1 := Elkies28.K28Z045.datum089.root
  root2 := Elkies28.K28Z045.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92505, by decide⟩ ⟨92506, by decide⟩ ⟨92507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149081) = [(92505, 2), (92506, 2), (92507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum088 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum089 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum090 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum088 (mem462 Elkies28.K28Z045.datum088 hm0) ⟨92505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum089 (mem462 Elkies28.K28Z045.datum089 hm1) ⟨92506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum090 (mem462 Elkies28.K28Z045.datum090 hm2) ⟨92507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149081

namespace Row149082
local instance : Fact (Nat.Prime 1196231) := ⟨Elkies28.K28Z045.datum091.prime⟩
noncomputable def split : SplitData 1196231 where
  t0 := Elkies28.K28Z045.datum091.translatedRoot
  t1 := Elkies28.K28Z045.datum092.translatedRoot
  t2 := Elkies28.K28Z045.datum093.translatedRoot
  exponent := Elkies28.K28Z045.datum091.exponent
  root0 := Elkies28.K28Z045.datum091.root
  root1 := Elkies28.K28Z045.datum092.root
  root2 := Elkies28.K28Z045.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92508, by decide⟩ ⟨92509, by decide⟩ ⟨92510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149082) = [(92508, 2), (92509, 2), (92510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum091 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum092 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum093 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum091 (mem462 Elkies28.K28Z045.datum091 hm0) ⟨92508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum092 (mem462 Elkies28.K28Z045.datum092 hm1) ⟨92509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum093 (mem462 Elkies28.K28Z045.datum093 hm2) ⟨92510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149082

namespace Row149083
local instance : Fact (Nat.Prime 1196521) := ⟨Elkies28.K28Z045.datum102.prime⟩
noncomputable def split : SplitData 1196521 where
  t0 := Elkies28.K28Z045.datum102.translatedRoot
  t1 := Elkies28.K28Z045.datum103.translatedRoot
  t2 := Elkies28.K28Z045.datum104.translatedRoot
  exponent := Elkies28.K28Z045.datum102.exponent
  root0 := Elkies28.K28Z045.datum102.root
  root1 := Elkies28.K28Z045.datum103.root
  root2 := Elkies28.K28Z045.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92519, by decide⟩ ⟨92520, by decide⟩ ⟨92521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149083) = [(92519, 2), (92520, 2), (92521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum102 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum103 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum104 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum102 (mem462 Elkies28.K28Z045.datum102 hm0) ⟨92519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum103 (mem462 Elkies28.K28Z045.datum103 hm1) ⟨92520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum104 (mem462 Elkies28.K28Z045.datum104 hm2) ⟨92521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149083

namespace Row149084
local instance : Fact (Nat.Prime 1196731) := ⟨Elkies28.K28Z045.datum113.prime⟩
noncomputable def split : SplitData 1196731 where
  t0 := Elkies28.K28Z045.datum113.translatedRoot
  t1 := Elkies28.K28Z045.datum114.translatedRoot
  t2 := Elkies28.K28Z045.datum115.translatedRoot
  exponent := Elkies28.K28Z045.datum113.exponent
  root0 := Elkies28.K28Z045.datum113.root
  root1 := Elkies28.K28Z045.datum114.root
  root2 := Elkies28.K28Z045.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92530, by decide⟩ ⟨92531, by decide⟩ ⟨92532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149084) = [(92530, 2), (92531, 2), (92532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum113 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum114 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum115 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum113 (mem462 Elkies28.K28Z045.datum113 hm0) ⟨92530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum114 (mem462 Elkies28.K28Z045.datum114 hm1) ⟨92531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum115 (mem462 Elkies28.K28Z045.datum115 hm2) ⟨92532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149084

namespace Row149085
local instance : Fact (Nat.Prime 1196869) := ⟨Elkies28.K28Z045.datum122.prime⟩
noncomputable def split : SplitData 1196869 where
  t0 := Elkies28.K28Z045.datum122.translatedRoot
  t1 := Elkies28.K28Z045.datum123.translatedRoot
  t2 := Elkies28.K28Z045.datum124.translatedRoot
  exponent := Elkies28.K28Z045.datum122.exponent
  root0 := Elkies28.K28Z045.datum122.root
  root1 := Elkies28.K28Z045.datum123.root
  root2 := Elkies28.K28Z045.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92539, by decide⟩ ⟨92540, by decide⟩ ⟨92541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149085) = [(92539, 2), (92540, 2), (92541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum122 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum123 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum124 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum122 (mem462 Elkies28.K28Z045.datum122 hm0) ⟨92539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum123 (mem462 Elkies28.K28Z045.datum123 hm1) ⟨92540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum124 (mem462 Elkies28.K28Z045.datum124 hm2) ⟨92541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149085

namespace Row149086
local instance : Fact (Nat.Prime 1196927) := ⟨Elkies28.K28Z045.datum128.prime⟩
noncomputable def split : SplitData 1196927 where
  t0 := Elkies28.K28Z045.datum128.translatedRoot
  t1 := Elkies28.K28Z045.datum129.translatedRoot
  t2 := Elkies28.K28Z045.datum130.translatedRoot
  exponent := Elkies28.K28Z045.datum128.exponent
  root0 := Elkies28.K28Z045.datum128.root
  root1 := Elkies28.K28Z045.datum129.root
  root2 := Elkies28.K28Z045.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92545, by decide⟩ ⟨92546, by decide⟩ ⟨92547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149086) = [(92545, 2), (92546, 2), (92547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum128 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum129 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum130 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum128 (mem462 Elkies28.K28Z045.datum128 hm0) ⟨92545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum129 (mem462 Elkies28.K28Z045.datum129 hm1) ⟨92546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum130 (mem462 Elkies28.K28Z045.datum130 hm2) ⟨92547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149086

namespace Row149087
local instance : Fact (Nat.Prime 1197059) := ⟨Elkies28.K28Z045.datum136.prime⟩
noncomputable def split : SplitData 1197059 where
  t0 := Elkies28.K28Z045.datum136.translatedRoot
  t1 := Elkies28.K28Z045.datum137.translatedRoot
  t2 := Elkies28.K28Z045.datum138.translatedRoot
  exponent := Elkies28.K28Z045.datum136.exponent
  root0 := Elkies28.K28Z045.datum136.root
  root1 := Elkies28.K28Z045.datum137.root
  root2 := Elkies28.K28Z045.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92553, by decide⟩ ⟨92554, by decide⟩ ⟨92555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149087) = [(92553, 2), (92554, 2), (92555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum136 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum137 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum138 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum136 (mem462 Elkies28.K28Z045.datum136 hm0) ⟨92553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum137 (mem462 Elkies28.K28Z045.datum137 hm1) ⟨92554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum138 (mem462 Elkies28.K28Z045.datum138 hm2) ⟨92555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149087

namespace Row149088
local instance : Fact (Nat.Prime 1197121) := ⟨Elkies28.K28Z045.datum142.prime⟩
noncomputable def split : SplitData 1197121 where
  t0 := Elkies28.K28Z045.datum142.translatedRoot
  t1 := Elkies28.K28Z045.datum143.translatedRoot
  t2 := Elkies28.K28Z045.datum144.translatedRoot
  exponent := Elkies28.K28Z045.datum142.exponent
  root0 := Elkies28.K28Z045.datum142.root
  root1 := Elkies28.K28Z045.datum143.root
  root2 := Elkies28.K28Z045.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92559, by decide⟩ ⟨92560, by decide⟩ ⟨92561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149088) = [(92559, 2), (92560, 2), (92561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum142 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum143 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum144 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum142 (mem462 Elkies28.K28Z045.datum142 hm0) ⟨92559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum143 (mem462 Elkies28.K28Z045.datum143 hm1) ⟨92560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum144 (mem462 Elkies28.K28Z045.datum144 hm2) ⟨92561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149088

namespace Row149089
local instance : Fact (Nat.Prime 1197181) := ⟨Elkies28.K28Z045.datum146.prime⟩
noncomputable def split : SplitData 1197181 where
  t0 := Elkies28.K28Z045.datum146.translatedRoot
  t1 := Elkies28.K28Z045.datum147.translatedRoot
  t2 := Elkies28.K28Z045.datum148.translatedRoot
  exponent := Elkies28.K28Z045.datum146.exponent
  root0 := Elkies28.K28Z045.datum146.root
  root1 := Elkies28.K28Z045.datum147.root
  root2 := Elkies28.K28Z045.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92563, by decide⟩ ⟨92564, by decide⟩ ⟨92565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149089) = [(92563, 2), (92564, 2), (92565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum146 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum147 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum148 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum146 (mem462 Elkies28.K28Z045.datum146 hm0) ⟨92563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum147 (mem462 Elkies28.K28Z045.datum147 hm1) ⟨92564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum148 (mem462 Elkies28.K28Z045.datum148 hm2) ⟨92565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149089

namespace Row149090
local instance : Fact (Nat.Prime 1197269) := ⟨Elkies28.K28Z045.datum155.prime⟩
noncomputable def split : SplitData 1197269 where
  t0 := Elkies28.K28Z045.datum155.translatedRoot
  t1 := Elkies28.K28Z045.datum156.translatedRoot
  t2 := Elkies28.K28Z045.datum157.translatedRoot
  exponent := Elkies28.K28Z045.datum155.exponent
  root0 := Elkies28.K28Z045.datum155.root
  root1 := Elkies28.K28Z045.datum156.root
  root2 := Elkies28.K28Z045.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92572, by decide⟩ ⟨92573, by decide⟩ ⟨92574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149090) = [(92572, 2), (92573, 2), (92574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum155 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum156 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum157 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum155 (mem462 Elkies28.K28Z045.datum155 hm0) ⟨92572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum156 (mem462 Elkies28.K28Z045.datum156 hm1) ⟨92573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum157 (mem462 Elkies28.K28Z045.datum157 hm2) ⟨92574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149090

namespace Row149091
local instance : Fact (Nat.Prime 1197347) := ⟨Elkies28.K28Z045.datum161.prime⟩
noncomputable def split : SplitData 1197347 where
  t0 := Elkies28.K28Z045.datum161.translatedRoot
  t1 := Elkies28.K28Z045.datum162.translatedRoot
  t2 := Elkies28.K28Z045.datum163.translatedRoot
  exponent := Elkies28.K28Z045.datum161.exponent
  root0 := Elkies28.K28Z045.datum161.root
  root1 := Elkies28.K28Z045.datum162.root
  root2 := Elkies28.K28Z045.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92578, by decide⟩ ⟨92579, by decide⟩ ⟨92580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149091) = [(92578, 2), (92579, 2), (92580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum161 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum162 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum163 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum161 (mem462 Elkies28.K28Z045.datum161 hm0) ⟨92578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum162 (mem462 Elkies28.K28Z045.datum162 hm1) ⟨92579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum163 (mem462 Elkies28.K28Z045.datum163 hm2) ⟨92580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149091

namespace Row149092
local instance : Fact (Nat.Prime 1197367) := ⟨Elkies28.K28Z045.datum166.prime⟩
noncomputable def split : SplitData 1197367 where
  t0 := Elkies28.K28Z045.datum166.translatedRoot
  t1 := Elkies28.K28Z045.datum167.translatedRoot
  t2 := Elkies28.K28Z045.datum168.translatedRoot
  exponent := Elkies28.K28Z045.datum166.exponent
  root0 := Elkies28.K28Z045.datum166.root
  root1 := Elkies28.K28Z045.datum167.root
  root2 := Elkies28.K28Z045.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92583, by decide⟩ ⟨92584, by decide⟩ ⟨92585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149092) = [(92583, 2), (92584, 2), (92585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum166 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum167 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum168 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum166 (mem462 Elkies28.K28Z045.datum166 hm0) ⟨92583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum167 (mem462 Elkies28.K28Z045.datum167 hm1) ⟨92584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum168 (mem462 Elkies28.K28Z045.datum168 hm2) ⟨92585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149092

namespace Row149093
local instance : Fact (Nat.Prime 1197451) := ⟨Elkies28.K28Z045.datum171.prime⟩
noncomputable def split : SplitData 1197451 where
  t0 := Elkies28.K28Z045.datum171.translatedRoot
  t1 := Elkies28.K28Z045.datum172.translatedRoot
  t2 := Elkies28.K28Z045.datum173.translatedRoot
  exponent := Elkies28.K28Z045.datum171.exponent
  root0 := Elkies28.K28Z045.datum171.root
  root1 := Elkies28.K28Z045.datum172.root
  root2 := Elkies28.K28Z045.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92588, by decide⟩ ⟨92589, by decide⟩ ⟨92590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149093) = [(92588, 2), (92589, 2), (92590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum171 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum172 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum173 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum171 (mem462 Elkies28.K28Z045.datum171 hm0) ⟨92588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum172 (mem462 Elkies28.K28Z045.datum172 hm1) ⟨92589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum173 (mem462 Elkies28.K28Z045.datum173 hm2) ⟨92590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149093

namespace Row149094
local instance : Fact (Nat.Prime 1197617) := ⟨Elkies28.K28Z045.datum178.prime⟩
noncomputable def split : SplitData 1197617 where
  t0 := Elkies28.K28Z045.datum178.translatedRoot
  t1 := Elkies28.K28Z045.datum179.translatedRoot
  t2 := Elkies28.K28Z045.datum180.translatedRoot
  exponent := Elkies28.K28Z045.datum178.exponent
  root0 := Elkies28.K28Z045.datum178.root
  root1 := Elkies28.K28Z045.datum179.root
  root2 := Elkies28.K28Z045.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92595, by decide⟩ ⟨92596, by decide⟩ ⟨92597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149094) = [(92595, 2), (92596, 2), (92597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum178 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum179 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum180 ∈ Elkies28.K28C462.rawData := by simp [Elkies28.K28C462.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum178 (mem462 Elkies28.K28Z045.datum178 hm0) ⟨92595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum179 (mem462 Elkies28.K28Z045.datum179 hm1) ⟨92596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum180 (mem462 Elkies28.K28Z045.datum180 hm2) ⟨92597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149094

namespace Row149095
local instance : Fact (Nat.Prime 1197829) := ⟨Elkies28.K28Z045.datum187.prime⟩
noncomputable def split : SplitData 1197829 where
  t0 := Elkies28.K28Z045.datum187.translatedRoot
  t1 := Elkies28.K28Z045.datum188.translatedRoot
  t2 := Elkies28.K28Z045.datum189.translatedRoot
  exponent := Elkies28.K28Z045.datum187.exponent
  root0 := Elkies28.K28Z045.datum187.root
  root1 := Elkies28.K28Z045.datum188.root
  root2 := Elkies28.K28Z045.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92604, by decide⟩ ⟨92605, by decide⟩ ⟨92606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149095) = [(92604, 2), (92605, 2), (92606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum187 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum188 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum189 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum187 (mem463 Elkies28.K28Z045.datum187 hm0) ⟨92604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum188 (mem463 Elkies28.K28Z045.datum188 hm1) ⟨92605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum189 (mem463 Elkies28.K28Z045.datum189 hm2) ⟨92606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149095

namespace Row149096
local instance : Fact (Nat.Prime 1197881) := ⟨Elkies28.K28Z045.datum190.prime⟩
noncomputable def split : SplitData 1197881 where
  t0 := Elkies28.K28Z045.datum190.translatedRoot
  t1 := Elkies28.K28Z045.datum191.translatedRoot
  t2 := Elkies28.K28Z045.datum192.translatedRoot
  exponent := Elkies28.K28Z045.datum190.exponent
  root0 := Elkies28.K28Z045.datum190.root
  root1 := Elkies28.K28Z045.datum191.root
  root2 := Elkies28.K28Z045.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92607, by decide⟩ ⟨92608, by decide⟩ ⟨92609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149096) = [(92607, 2), (92608, 2), (92609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum190 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum191 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum192 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum190 (mem463 Elkies28.K28Z045.datum190 hm0) ⟨92607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum191 (mem463 Elkies28.K28Z045.datum191 hm1) ⟨92608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum192 (mem463 Elkies28.K28Z045.datum192 hm2) ⟨92609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149096

namespace Row149097
local instance : Fact (Nat.Prime 1197923) := ⟨Elkies28.K28Z045.datum195.prime⟩
noncomputable def split : SplitData 1197923 where
  t0 := Elkies28.K28Z045.datum195.translatedRoot
  t1 := Elkies28.K28Z045.datum196.translatedRoot
  t2 := Elkies28.K28Z045.datum197.translatedRoot
  exponent := Elkies28.K28Z045.datum195.exponent
  root0 := Elkies28.K28Z045.datum195.root
  root1 := Elkies28.K28Z045.datum196.root
  root2 := Elkies28.K28Z045.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92612, by decide⟩ ⟨92613, by decide⟩ ⟨92614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149097) = [(92612, 2), (92613, 2), (92614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum195 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum196 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum197 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum195 (mem463 Elkies28.K28Z045.datum195 hm0) ⟨92612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum196 (mem463 Elkies28.K28Z045.datum196 hm1) ⟨92613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum197 (mem463 Elkies28.K28Z045.datum197 hm2) ⟨92614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149097

namespace Row149098
local instance : Fact (Nat.Prime 1197947) := ⟨Elkies28.K28Z045.datum199.prime⟩
noncomputable def split : SplitData 1197947 where
  t0 := Elkies28.K28Z045.datum199.translatedRoot
  t1 := Elkies28.K28Z045.datum200.translatedRoot
  t2 := Elkies28.K28Z045.datum201.translatedRoot
  exponent := Elkies28.K28Z045.datum199.exponent
  root0 := Elkies28.K28Z045.datum199.root
  root1 := Elkies28.K28Z045.datum200.root
  root2 := Elkies28.K28Z045.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92616, by decide⟩ ⟨92617, by decide⟩ ⟨92618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149098) = [(92616, 2), (92617, 2), (92618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum199 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum200 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum201 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum199 (mem463 Elkies28.K28Z045.datum199 hm0) ⟨92616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum200 (mem463 Elkies28.K28Z045.datum200 hm1) ⟨92617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum201 (mem463 Elkies28.K28Z045.datum201 hm2) ⟨92618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149098

namespace Row149099
local instance : Fact (Nat.Prime 1198063) := ⟨Elkies28.K28Z045.datum206.prime⟩
noncomputable def split : SplitData 1198063 where
  t0 := Elkies28.K28Z045.datum206.translatedRoot
  t1 := Elkies28.K28Z045.datum207.translatedRoot
  t2 := Elkies28.K28Z045.datum208.translatedRoot
  exponent := Elkies28.K28Z045.datum206.exponent
  root0 := Elkies28.K28Z045.datum206.root
  root1 := Elkies28.K28Z045.datum207.root
  root2 := Elkies28.K28Z045.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92623, by decide⟩ ⟨92624, by decide⟩ ⟨92625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149099) = [(92623, 2), (92624, 2), (92625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum206 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum207 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum208 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum206 (mem463 Elkies28.K28Z045.datum206 hm0) ⟨92623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum207 (mem463 Elkies28.K28Z045.datum207 hm1) ⟨92624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum208 (mem463 Elkies28.K28Z045.datum208 hm2) ⟨92625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149099

namespace Row149100
local instance : Fact (Nat.Prime 1198201) := ⟨Elkies28.K28Z045.datum214.prime⟩
noncomputable def split : SplitData 1198201 where
  t0 := Elkies28.K28Z045.datum214.translatedRoot
  t1 := Elkies28.K28Z045.datum215.translatedRoot
  t2 := Elkies28.K28Z045.datum216.translatedRoot
  exponent := Elkies28.K28Z045.datum214.exponent
  root0 := Elkies28.K28Z045.datum214.root
  root1 := Elkies28.K28Z045.datum215.root
  root2 := Elkies28.K28Z045.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92631, by decide⟩ ⟨92632, by decide⟩ ⟨92633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149100) = [(92631, 2), (92632, 2), (92633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum214 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum215 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum216 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum214 (mem463 Elkies28.K28Z045.datum214 hm0) ⟨92631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum215 (mem463 Elkies28.K28Z045.datum215 hm1) ⟨92632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum216 (mem463 Elkies28.K28Z045.datum216 hm2) ⟨92633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149100

namespace Row149101
local instance : Fact (Nat.Prime 1198229) := ⟨Elkies28.K28Z045.datum218.prime⟩
noncomputable def split : SplitData 1198229 where
  t0 := Elkies28.K28Z045.datum218.translatedRoot
  t1 := Elkies28.K28Z045.datum219.translatedRoot
  t2 := Elkies28.K28Z045.datum220.translatedRoot
  exponent := Elkies28.K28Z045.datum218.exponent
  root0 := Elkies28.K28Z045.datum218.root
  root1 := Elkies28.K28Z045.datum219.root
  root2 := Elkies28.K28Z045.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92635, by decide⟩ ⟨92636, by decide⟩ ⟨92637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149101) = [(92635, 2), (92636, 2), (92637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum218 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum219 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum220 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum218 (mem463 Elkies28.K28Z045.datum218 hm0) ⟨92635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum219 (mem463 Elkies28.K28Z045.datum219 hm1) ⟨92636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum220 (mem463 Elkies28.K28Z045.datum220 hm2) ⟨92637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149101

namespace Row149102
local instance : Fact (Nat.Prime 1198343) := ⟨Elkies28.K28Z045.datum227.prime⟩
noncomputable def split : SplitData 1198343 where
  t0 := Elkies28.K28Z045.datum227.translatedRoot
  t1 := Elkies28.K28Z045.datum228.translatedRoot
  t2 := Elkies28.K28Z045.datum229.translatedRoot
  exponent := Elkies28.K28Z045.datum227.exponent
  root0 := Elkies28.K28Z045.datum227.root
  root1 := Elkies28.K28Z045.datum228.root
  root2 := Elkies28.K28Z045.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92644, by decide⟩ ⟨92645, by decide⟩ ⟨92646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149102) = [(92644, 2), (92645, 2), (92646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum227 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum228 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum229 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum227 (mem463 Elkies28.K28Z045.datum227 hm0) ⟨92644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum228 (mem463 Elkies28.K28Z045.datum228 hm1) ⟨92645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum229 (mem463 Elkies28.K28Z045.datum229 hm2) ⟨92646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149102

namespace Row149103
local instance : Fact (Nat.Prime 1198447) := ⟨Elkies28.K28Z045.datum233.prime⟩
noncomputable def split : SplitData 1198447 where
  t0 := Elkies28.K28Z045.datum233.translatedRoot
  t1 := Elkies28.K28Z045.datum234.translatedRoot
  t2 := Elkies28.K28Z045.datum235.translatedRoot
  exponent := Elkies28.K28Z045.datum233.exponent
  root0 := Elkies28.K28Z045.datum233.root
  root1 := Elkies28.K28Z045.datum234.root
  root2 := Elkies28.K28Z045.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92650, by decide⟩ ⟨92651, by decide⟩ ⟨92652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149103) = [(92650, 2), (92651, 2), (92652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum233 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum234 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum235 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum233 (mem463 Elkies28.K28Z045.datum233 hm0) ⟨92650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum234 (mem463 Elkies28.K28Z045.datum234 hm1) ⟨92651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum235 (mem463 Elkies28.K28Z045.datum235 hm2) ⟨92652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149103

namespace Row149104
local instance : Fact (Nat.Prime 1198481) := ⟨Elkies28.K28Z045.datum236.prime⟩
noncomputable def split : SplitData 1198481 where
  t0 := Elkies28.K28Z045.datum236.translatedRoot
  t1 := Elkies28.K28Z045.datum237.translatedRoot
  t2 := Elkies28.K28Z045.datum238.translatedRoot
  exponent := Elkies28.K28Z045.datum236.exponent
  root0 := Elkies28.K28Z045.datum236.root
  root1 := Elkies28.K28Z045.datum237.root
  root2 := Elkies28.K28Z045.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92653, by decide⟩ ⟨92654, by decide⟩ ⟨92655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149104) = [(92653, 2), (92654, 2), (92655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum236 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum237 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum238 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum236 (mem463 Elkies28.K28Z045.datum236 hm0) ⟨92653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum237 (mem463 Elkies28.K28Z045.datum237 hm1) ⟨92654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum238 (mem463 Elkies28.K28Z045.datum238 hm2) ⟨92655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149104

namespace Row149105
local instance : Fact (Nat.Prime 1198669) := ⟨Elkies28.K28Z045.datum246.prime⟩
noncomputable def split : SplitData 1198669 where
  t0 := Elkies28.K28Z045.datum246.translatedRoot
  t1 := Elkies28.K28Z045.datum247.translatedRoot
  t2 := Elkies28.K28Z045.datum248.translatedRoot
  exponent := Elkies28.K28Z045.datum246.exponent
  root0 := Elkies28.K28Z045.datum246.root
  root1 := Elkies28.K28Z045.datum247.root
  root2 := Elkies28.K28Z045.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92663, by decide⟩ ⟨92664, by decide⟩ ⟨92665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149105) = [(92663, 2), (92664, 2), (92665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum246 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum247 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum248 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum246 (mem463 Elkies28.K28Z045.datum246 hm0) ⟨92663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum247 (mem463 Elkies28.K28Z045.datum247 hm1) ⟨92664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum248 (mem463 Elkies28.K28Z045.datum248 hm2) ⟨92665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149105

namespace Row149106
local instance : Fact (Nat.Prime 1198811) := ⟨Elkies28.K28Z045.datum252.prime⟩
noncomputable def split : SplitData 1198811 where
  t0 := Elkies28.K28Z045.datum252.translatedRoot
  t1 := Elkies28.K28Z045.datum253.translatedRoot
  t2 := Elkies28.K28Z045.datum254.translatedRoot
  exponent := Elkies28.K28Z045.datum252.exponent
  root0 := Elkies28.K28Z045.datum252.root
  root1 := Elkies28.K28Z045.datum253.root
  root2 := Elkies28.K28Z045.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92669, by decide⟩ ⟨92670, by decide⟩ ⟨92671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149106) = [(92669, 2), (92670, 2), (92671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum252 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum253 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum254 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum252 (mem463 Elkies28.K28Z045.datum252 hm0) ⟨92669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum253 (mem463 Elkies28.K28Z045.datum253 hm1) ⟨92670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum254 (mem463 Elkies28.K28Z045.datum254 hm2) ⟨92671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149106

namespace Row149107
local instance : Fact (Nat.Prime 1198979) := ⟨Elkies28.K28Z045.datum260.prime⟩
noncomputable def split : SplitData 1198979 where
  t0 := Elkies28.K28Z045.datum260.translatedRoot
  t1 := Elkies28.K28Z045.datum261.translatedRoot
  t2 := Elkies28.K28Z045.datum262.translatedRoot
  exponent := Elkies28.K28Z045.datum260.exponent
  root0 := Elkies28.K28Z045.datum260.root
  root1 := Elkies28.K28Z045.datum261.root
  root2 := Elkies28.K28Z045.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92677, by decide⟩ ⟨92678, by decide⟩ ⟨92679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149107) = [(92677, 2), (92678, 2), (92679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum260 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum261 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum262 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum260 (mem463 Elkies28.K28Z045.datum260 hm0) ⟨92677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum261 (mem463 Elkies28.K28Z045.datum261 hm1) ⟨92678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum262 (mem463 Elkies28.K28Z045.datum262 hm2) ⟨92679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149107

namespace Row149108
local instance : Fact (Nat.Prime 1199047) := ⟨Elkies28.K28Z045.datum266.prime⟩
noncomputable def split : SplitData 1199047 where
  t0 := Elkies28.K28Z045.datum266.translatedRoot
  t1 := Elkies28.K28Z045.datum267.translatedRoot
  t2 := Elkies28.K28Z045.datum268.translatedRoot
  exponent := Elkies28.K28Z045.datum266.exponent
  root0 := Elkies28.K28Z045.datum266.root
  root1 := Elkies28.K28Z045.datum267.root
  root2 := Elkies28.K28Z045.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92683, by decide⟩ ⟨92684, by decide⟩ ⟨92685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149108) = [(92683, 2), (92684, 2), (92685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum266 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum267 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum268 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum266 (mem463 Elkies28.K28Z045.datum266 hm0) ⟨92683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum267 (mem463 Elkies28.K28Z045.datum267 hm1) ⟨92684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum268 (mem463 Elkies28.K28Z045.datum268 hm2) ⟨92685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149108

namespace Row149109
local instance : Fact (Nat.Prime 1199083) := ⟨Elkies28.K28Z045.datum269.prime⟩
noncomputable def split : SplitData 1199083 where
  t0 := Elkies28.K28Z045.datum269.translatedRoot
  t1 := Elkies28.K28Z045.datum270.translatedRoot
  t2 := Elkies28.K28Z045.datum271.translatedRoot
  exponent := Elkies28.K28Z045.datum269.exponent
  root0 := Elkies28.K28Z045.datum269.root
  root1 := Elkies28.K28Z045.datum270.root
  root2 := Elkies28.K28Z045.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92686, by decide⟩ ⟨92687, by decide⟩ ⟨92688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149109) = [(92686, 2), (92687, 2), (92688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum269 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum270 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum271 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum269 (mem463 Elkies28.K28Z045.datum269 hm0) ⟨92686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum270 (mem463 Elkies28.K28Z045.datum270 hm1) ⟨92687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum271 (mem463 Elkies28.K28Z045.datum271 hm2) ⟨92688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149109

namespace Row149110
local instance : Fact (Nat.Prime 1199117) := ⟨Elkies28.K28Z045.datum274.prime⟩
noncomputable def split : SplitData 1199117 where
  t0 := Elkies28.K28Z045.datum274.translatedRoot
  t1 := Elkies28.K28Z045.datum275.translatedRoot
  t2 := Elkies28.K28Z045.datum276.translatedRoot
  exponent := Elkies28.K28Z045.datum274.exponent
  root0 := Elkies28.K28Z045.datum274.root
  root1 := Elkies28.K28Z045.datum275.root
  root2 := Elkies28.K28Z045.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92691, by decide⟩ ⟨92692, by decide⟩ ⟨92693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149110) = [(92691, 2), (92692, 2), (92693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum274 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum275 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum276 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum274 (mem463 Elkies28.K28Z045.datum274 hm0) ⟨92691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum275 (mem463 Elkies28.K28Z045.datum275 hm1) ⟨92692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum276 (mem463 Elkies28.K28Z045.datum276 hm2) ⟨92693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149110

namespace Row149111
local instance : Fact (Nat.Prime 1199123) := ⟨Elkies28.K28Z045.datum277.prime⟩
noncomputable def split : SplitData 1199123 where
  t0 := Elkies28.K28Z045.datum277.translatedRoot
  t1 := Elkies28.K28Z045.datum278.translatedRoot
  t2 := Elkies28.K28Z045.datum279.translatedRoot
  exponent := Elkies28.K28Z045.datum277.exponent
  root0 := Elkies28.K28Z045.datum277.root
  root1 := Elkies28.K28Z045.datum278.root
  root2 := Elkies28.K28Z045.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92694, by decide⟩ ⟨92695, by decide⟩ ⟨92696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149111) = [(92694, 2), (92695, 2), (92696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum277 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum278 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum279 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum277 (mem463 Elkies28.K28Z045.datum277 hm0) ⟨92694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum278 (mem463 Elkies28.K28Z045.datum278 hm1) ⟨92695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum279 (mem463 Elkies28.K28Z045.datum279 hm2) ⟨92696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149111

namespace Row149112
local instance : Fact (Nat.Prime 1199491) := ⟨Elkies28.K28Z045.datum294.prime⟩
noncomputable def split : SplitData 1199491 where
  t0 := Elkies28.K28Z045.datum294.translatedRoot
  t1 := Elkies28.K28Z045.datum295.translatedRoot
  t2 := Elkies28.K28Z045.datum296.translatedRoot
  exponent := Elkies28.K28Z045.datum294.exponent
  root0 := Elkies28.K28Z045.datum294.root
  root1 := Elkies28.K28Z045.datum295.root
  root2 := Elkies28.K28Z045.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92711, by decide⟩ ⟨92712, by decide⟩ ⟨92713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149112) = [(92711, 2), (92712, 2), (92713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum294 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum295 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum296 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum294 (mem463 Elkies28.K28Z045.datum294 hm0) ⟨92711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum295 (mem463 Elkies28.K28Z045.datum295 hm1) ⟨92712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum296 (mem463 Elkies28.K28Z045.datum296 hm2) ⟨92713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149112

namespace Row149113
local instance : Fact (Nat.Prime 1199591) := ⟨Elkies28.K28Z045.datum301.prime⟩
noncomputable def split : SplitData 1199591 where
  t0 := Elkies28.K28Z045.datum301.translatedRoot
  t1 := Elkies28.K28Z045.datum302.translatedRoot
  t2 := Elkies28.K28Z045.datum303.translatedRoot
  exponent := Elkies28.K28Z045.datum301.exponent
  root0 := Elkies28.K28Z045.datum301.root
  root1 := Elkies28.K28Z045.datum302.root
  root2 := Elkies28.K28Z045.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92718, by decide⟩ ⟨92719, by decide⟩ ⟨92720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149113) = [(92718, 2), (92719, 2), (92720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum301 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum302 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum303 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum301 (mem463 Elkies28.K28Z045.datum301 hm0) ⟨92718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum302 (mem463 Elkies28.K28Z045.datum302 hm1) ⟨92719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum303 (mem463 Elkies28.K28Z045.datum303 hm2) ⟨92720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149113

namespace Row149114
local instance : Fact (Nat.Prime 1199699) := ⟨Elkies28.K28Z045.datum309.prime⟩
noncomputable def split : SplitData 1199699 where
  t0 := Elkies28.K28Z045.datum309.translatedRoot
  t1 := Elkies28.K28Z045.datum310.translatedRoot
  t2 := Elkies28.K28Z045.datum311.translatedRoot
  exponent := Elkies28.K28Z045.datum309.exponent
  root0 := Elkies28.K28Z045.datum309.root
  root1 := Elkies28.K28Z045.datum310.root
  root2 := Elkies28.K28Z045.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92726, by decide⟩ ⟨92727, by decide⟩ ⟨92728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149114) = [(92726, 2), (92727, 2), (92728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum309 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum310 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum311 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum309 (mem463 Elkies28.K28Z045.datum309 hm0) ⟨92726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum310 (mem463 Elkies28.K28Z045.datum310 hm1) ⟨92727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum311 (mem463 Elkies28.K28Z045.datum311 hm2) ⟨92728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149114

namespace Row149115
local instance : Fact (Nat.Prime 1199789) := ⟨Elkies28.K28Z045.datum315.prime⟩
noncomputable def split : SplitData 1199789 where
  t0 := Elkies28.K28Z045.datum315.translatedRoot
  t1 := Elkies28.K28Z045.datum316.translatedRoot
  t2 := Elkies28.K28Z045.datum317.translatedRoot
  exponent := Elkies28.K28Z045.datum315.exponent
  root0 := Elkies28.K28Z045.datum315.root
  root1 := Elkies28.K28Z045.datum316.root
  root2 := Elkies28.K28Z045.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92732, by decide⟩ ⟨92733, by decide⟩ ⟨92734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149115) = [(92732, 2), (92733, 2), (92734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum315 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum316 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum317 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum315 (mem463 Elkies28.K28Z045.datum315 hm0) ⟨92732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum316 (mem463 Elkies28.K28Z045.datum316 hm1) ⟨92733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum317 (mem463 Elkies28.K28Z045.datum317 hm2) ⟨92734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149115

namespace Row149116
local instance : Fact (Nat.Prime 1199923) := ⟨Elkies28.K28Z045.datum323.prime⟩
noncomputable def split : SplitData 1199923 where
  t0 := Elkies28.K28Z045.datum323.translatedRoot
  t1 := Elkies28.K28Z045.datum324.translatedRoot
  t2 := Elkies28.K28Z045.datum325.translatedRoot
  exponent := Elkies28.K28Z045.datum323.exponent
  root0 := Elkies28.K28Z045.datum323.root
  root1 := Elkies28.K28Z045.datum324.root
  root2 := Elkies28.K28Z045.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92740, by decide⟩ ⟨92741, by decide⟩ ⟨92742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149116) = [(92740, 2), (92741, 2), (92742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum323 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum324 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum325 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum323 (mem463 Elkies28.K28Z045.datum323 hm0) ⟨92740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum324 (mem463 Elkies28.K28Z045.datum324 hm1) ⟨92741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum325 (mem463 Elkies28.K28Z045.datum325 hm2) ⟨92742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149116

namespace Row149117
local instance : Fact (Nat.Prime 1200007) := ⟨Elkies28.K28Z045.datum330.prime⟩
noncomputable def split : SplitData 1200007 where
  t0 := Elkies28.K28Z045.datum330.translatedRoot
  t1 := Elkies28.K28Z045.datum331.translatedRoot
  t2 := Elkies28.K28Z045.datum332.translatedRoot
  exponent := Elkies28.K28Z045.datum330.exponent
  root0 := Elkies28.K28Z045.datum330.root
  root1 := Elkies28.K28Z045.datum331.root
  root2 := Elkies28.K28Z045.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92747, by decide⟩ ⟨92748, by decide⟩ ⟨92749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149117) = [(92747, 2), (92748, 2), (92749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum330 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum331 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum332 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum330 (mem463 Elkies28.K28Z045.datum330 hm0) ⟨92747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum331 (mem463 Elkies28.K28Z045.datum331 hm1) ⟨92748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum332 (mem463 Elkies28.K28Z045.datum332 hm2) ⟨92749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149117

namespace Row149118
local instance : Fact (Nat.Prime 1200307) := ⟨Elkies28.K28Z045.datum339.prime⟩
noncomputable def split : SplitData 1200307 where
  t0 := Elkies28.K28Z045.datum339.translatedRoot
  t1 := Elkies28.K28Z045.datum340.translatedRoot
  t2 := Elkies28.K28Z045.datum341.translatedRoot
  exponent := Elkies28.K28Z045.datum339.exponent
  root0 := Elkies28.K28Z045.datum339.root
  root1 := Elkies28.K28Z045.datum340.root
  root2 := Elkies28.K28Z045.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92756, by decide⟩ ⟨92757, by decide⟩ ⟨92758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149118) = [(92756, 2), (92757, 2), (92758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum339 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum340 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum341 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum339 (mem463 Elkies28.K28Z045.datum339 hm0) ⟨92756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum340 (mem463 Elkies28.K28Z045.datum340 hm1) ⟨92757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum341 (mem463 Elkies28.K28Z045.datum341 hm2) ⟨92758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149118

namespace Row149119
local instance : Fact (Nat.Prime 1200313) := ⟨Elkies28.K28Z045.datum342.prime⟩
noncomputable def split : SplitData 1200313 where
  t0 := Elkies28.K28Z045.datum342.translatedRoot
  t1 := Elkies28.K28Z045.datum343.translatedRoot
  t2 := Elkies28.K28Z045.datum344.translatedRoot
  exponent := Elkies28.K28Z045.datum342.exponent
  root0 := Elkies28.K28Z045.datum342.root
  root1 := Elkies28.K28Z045.datum343.root
  root2 := Elkies28.K28Z045.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92759, by decide⟩ ⟨92760, by decide⟩ ⟨92761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149119) = [(92759, 2), (92760, 2), (92761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum342 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum343 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum344 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum342 (mem463 Elkies28.K28Z045.datum342 hm0) ⟨92759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum343 (mem463 Elkies28.K28Z045.datum343 hm1) ⟨92760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum344 (mem463 Elkies28.K28Z045.datum344 hm2) ⟨92761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149119

namespace Row149120
local instance : Fact (Nat.Prime 1200361) := ⟨Elkies28.K28Z045.datum346.prime⟩
noncomputable def split : SplitData 1200361 where
  t0 := Elkies28.K28Z045.datum346.translatedRoot
  t1 := Elkies28.K28Z045.datum347.translatedRoot
  t2 := Elkies28.K28Z045.datum348.translatedRoot
  exponent := Elkies28.K28Z045.datum346.exponent
  root0 := Elkies28.K28Z045.datum346.root
  root1 := Elkies28.K28Z045.datum347.root
  root2 := Elkies28.K28Z045.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92763, by decide⟩ ⟨92764, by decide⟩ ⟨92765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149120) = [(92763, 2), (92764, 2), (92765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum346 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum347 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum348 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum346 (mem463 Elkies28.K28Z045.datum346 hm0) ⟨92763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum347 (mem463 Elkies28.K28Z045.datum347 hm1) ⟨92764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum348 (mem463 Elkies28.K28Z045.datum348 hm2) ⟨92765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149120

namespace Row149121
local instance : Fact (Nat.Prime 1200377) := ⟨Elkies28.K28Z045.datum349.prime⟩
noncomputable def split : SplitData 1200377 where
  t0 := Elkies28.K28Z045.datum349.translatedRoot
  t1 := Elkies28.K28Z045.datum350.translatedRoot
  t2 := Elkies28.K28Z045.datum351.translatedRoot
  exponent := Elkies28.K28Z045.datum349.exponent
  root0 := Elkies28.K28Z045.datum349.root
  root1 := Elkies28.K28Z045.datum350.root
  root2 := Elkies28.K28Z045.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92766, by decide⟩ ⟨92767, by decide⟩ ⟨92768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149121) = [(92766, 2), (92767, 2), (92768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum349 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum350 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum351 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum349 (mem463 Elkies28.K28Z045.datum349 hm0) ⟨92766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum350 (mem463 Elkies28.K28Z045.datum350 hm1) ⟨92767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum351 (mem463 Elkies28.K28Z045.datum351 hm2) ⟨92768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149121

namespace Row149122
local instance : Fact (Nat.Prime 1200383) := ⟨Elkies28.K28Z045.datum352.prime⟩
noncomputable def split : SplitData 1200383 where
  t0 := Elkies28.K28Z045.datum352.translatedRoot
  t1 := Elkies28.K28Z045.datum353.translatedRoot
  t2 := Elkies28.K28Z045.datum354.translatedRoot
  exponent := Elkies28.K28Z045.datum352.exponent
  root0 := Elkies28.K28Z045.datum352.root
  root1 := Elkies28.K28Z045.datum353.root
  root2 := Elkies28.K28Z045.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92769, by decide⟩ ⟨92770, by decide⟩ ⟨92771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149122) = [(92769, 2), (92770, 2), (92771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum352 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum353 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum354 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum352 (mem463 Elkies28.K28Z045.datum352 hm0) ⟨92769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum353 (mem463 Elkies28.K28Z045.datum353 hm1) ⟨92770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum354 (mem463 Elkies28.K28Z045.datum354 hm2) ⟨92771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149122

namespace Row149123
local instance : Fact (Nat.Prime 1200509) := ⟨Elkies28.K28Z045.datum357.prime⟩
noncomputable def split : SplitData 1200509 where
  t0 := Elkies28.K28Z045.datum357.translatedRoot
  t1 := Elkies28.K28Z045.datum358.translatedRoot
  t2 := Elkies28.K28Z045.datum359.translatedRoot
  exponent := Elkies28.K28Z045.datum357.exponent
  root0 := Elkies28.K28Z045.datum357.root
  root1 := Elkies28.K28Z045.datum358.root
  root2 := Elkies28.K28Z045.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92774, by decide⟩ ⟨92775, by decide⟩ ⟨92776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149123) = [(92774, 2), (92775, 2), (92776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum357 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum358 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum359 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum357 (mem463 Elkies28.K28Z045.datum357 hm0) ⟨92774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum358 (mem463 Elkies28.K28Z045.datum358 hm1) ⟨92775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum359 (mem463 Elkies28.K28Z045.datum359 hm2) ⟨92776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149123

namespace Row149124
local instance : Fact (Nat.Prime 1200611) := ⟨Elkies28.K28Z045.datum362.prime⟩
noncomputable def split : SplitData 1200611 where
  t0 := Elkies28.K28Z045.datum362.translatedRoot
  t1 := Elkies28.K28Z045.datum363.translatedRoot
  t2 := Elkies28.K28Z045.datum364.translatedRoot
  exponent := Elkies28.K28Z045.datum362.exponent
  root0 := Elkies28.K28Z045.datum362.root
  root1 := Elkies28.K28Z045.datum363.root
  root2 := Elkies28.K28Z045.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92779, by decide⟩ ⟨92780, by decide⟩ ⟨92781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149124) = [(92779, 2), (92780, 2), (92781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum362 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum363 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum364 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum362 (mem463 Elkies28.K28Z045.datum362 hm0) ⟨92779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum363 (mem463 Elkies28.K28Z045.datum363 hm1) ⟨92780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum364 (mem463 Elkies28.K28Z045.datum364 hm2) ⟨92781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149124

namespace Row149125
local instance : Fact (Nat.Prime 1200739) := ⟨Elkies28.K28Z045.datum369.prime⟩
noncomputable def split : SplitData 1200739 where
  t0 := Elkies28.K28Z045.datum369.translatedRoot
  t1 := Elkies28.K28Z045.datum370.translatedRoot
  t2 := Elkies28.K28Z045.datum371.translatedRoot
  exponent := Elkies28.K28Z045.datum369.exponent
  root0 := Elkies28.K28Z045.datum369.root
  root1 := Elkies28.K28Z045.datum370.root
  root2 := Elkies28.K28Z045.datum371.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92786, by decide⟩ ⟨92787, by decide⟩ ⟨92788, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149125) = [(92786, 2), (92787, 2), (92788, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum369 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum370 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum371 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum369 (mem463 Elkies28.K28Z045.datum369 hm0) ⟨92786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum370 (mem463 Elkies28.K28Z045.datum370 hm1) ⟨92787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum371 (mem463 Elkies28.K28Z045.datum371 hm2) ⟨92788, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149125

namespace Row149126
local instance : Fact (Nat.Prime 1200799) := ⟨Elkies28.K28Z045.datum374.prime⟩
noncomputable def split : SplitData 1200799 where
  t0 := Elkies28.K28Z045.datum374.translatedRoot
  t1 := Elkies28.K28Z045.datum375.translatedRoot
  t2 := Elkies28.K28Z045.datum376.translatedRoot
  exponent := Elkies28.K28Z045.datum374.exponent
  root0 := Elkies28.K28Z045.datum374.root
  root1 := Elkies28.K28Z045.datum375.root
  root2 := Elkies28.K28Z045.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92791, by decide⟩ ⟨92792, by decide⟩ ⟨92793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149126) = [(92791, 2), (92792, 2), (92793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum374 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum375 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum376 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum374 (mem463 Elkies28.K28Z045.datum374 hm0) ⟨92791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum375 (mem463 Elkies28.K28Z045.datum375 hm1) ⟨92792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum376 (mem463 Elkies28.K28Z045.datum376 hm2) ⟨92793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149126

namespace Row149127
local instance : Fact (Nat.Prime 1200833) := ⟨Elkies28.K28Z045.datum379.prime⟩
noncomputable def split : SplitData 1200833 where
  t0 := Elkies28.K28Z045.datum379.translatedRoot
  t1 := Elkies28.K28Z045.datum380.translatedRoot
  t2 := Elkies28.K28Z045.datum381.translatedRoot
  exponent := Elkies28.K28Z045.datum379.exponent
  root0 := Elkies28.K28Z045.datum379.root
  root1 := Elkies28.K28Z045.datum380.root
  root2 := Elkies28.K28Z045.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92796, by decide⟩ ⟨92797, by decide⟩ ⟨92798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149127) = [(92796, 2), (92797, 2), (92798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum379 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum380 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum381 ∈ Elkies28.K28C463.rawData := by simp [Elkies28.K28C463.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum379 (mem463 Elkies28.K28Z045.datum379 hm0) ⟨92796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum380 (mem463 Elkies28.K28Z045.datum380 hm1) ⟨92797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum381 (mem463 Elkies28.K28Z045.datum381 hm2) ⟨92798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149127

namespace Row149128
local instance : Fact (Nat.Prime 1201003) := ⟨Elkies28.K28Z045.datum389.prime⟩
noncomputable def split : SplitData 1201003 where
  t0 := Elkies28.K28Z045.datum389.translatedRoot
  t1 := Elkies28.K28Z045.datum390.translatedRoot
  t2 := Elkies28.K28Z045.datum391.translatedRoot
  exponent := Elkies28.K28Z045.datum389.exponent
  root0 := Elkies28.K28Z045.datum389.root
  root1 := Elkies28.K28Z045.datum390.root
  root2 := Elkies28.K28Z045.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92806, by decide⟩ ⟨92807, by decide⟩ ⟨92808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149128) = [(92806, 2), (92807, 2), (92808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum389 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum390 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum391 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum389 (mem464 Elkies28.K28Z045.datum389 hm0) ⟨92806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum390 (mem464 Elkies28.K28Z045.datum390 hm1) ⟨92807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum391 (mem464 Elkies28.K28Z045.datum391 hm2) ⟨92808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149128

namespace Row149129
local instance : Fact (Nat.Prime 1201049) := ⟨Elkies28.K28Z045.datum396.prime⟩
noncomputable def split : SplitData 1201049 where
  t0 := Elkies28.K28Z045.datum396.translatedRoot
  t1 := Elkies28.K28Z045.datum397.translatedRoot
  t2 := Elkies28.K28Z045.datum398.translatedRoot
  exponent := Elkies28.K28Z045.datum396.exponent
  root0 := Elkies28.K28Z045.datum396.root
  root1 := Elkies28.K28Z045.datum397.root
  root2 := Elkies28.K28Z045.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92813, by decide⟩ ⟨92814, by decide⟩ ⟨92815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149129) = [(92813, 2), (92814, 2), (92815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum396 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum397 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum398 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum396 (mem464 Elkies28.K28Z045.datum396 hm0) ⟨92813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum397 (mem464 Elkies28.K28Z045.datum397 hm1) ⟨92814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum398 (mem464 Elkies28.K28Z045.datum398 hm2) ⟨92815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149129

namespace Row149130
local instance : Fact (Nat.Prime 1201073) := ⟨Elkies28.K28Z045.datum400.prime⟩
noncomputable def split : SplitData 1201073 where
  t0 := Elkies28.K28Z045.datum400.translatedRoot
  t1 := Elkies28.K28Z045.datum401.translatedRoot
  t2 := Elkies28.K28Z045.datum402.translatedRoot
  exponent := Elkies28.K28Z045.datum400.exponent
  root0 := Elkies28.K28Z045.datum400.root
  root1 := Elkies28.K28Z045.datum401.root
  root2 := Elkies28.K28Z045.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92817, by decide⟩ ⟨92818, by decide⟩ ⟨92819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149130) = [(92817, 2), (92818, 2), (92819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum400 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum401 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum402 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum400 (mem464 Elkies28.K28Z045.datum400 hm0) ⟨92817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum401 (mem464 Elkies28.K28Z045.datum401 hm1) ⟨92818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum402 (mem464 Elkies28.K28Z045.datum402 hm2) ⟨92819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149130

namespace Row149131
local instance : Fact (Nat.Prime 1201183) := ⟨Elkies28.K28Z045.datum409.prime⟩
noncomputable def split : SplitData 1201183 where
  t0 := Elkies28.K28Z045.datum409.translatedRoot
  t1 := Elkies28.K28Z045.datum410.translatedRoot
  t2 := Elkies28.K28Z045.datum411.translatedRoot
  exponent := Elkies28.K28Z045.datum409.exponent
  root0 := Elkies28.K28Z045.datum409.root
  root1 := Elkies28.K28Z045.datum410.root
  root2 := Elkies28.K28Z045.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92826, by decide⟩ ⟨92827, by decide⟩ ⟨92828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149131) = [(92826, 2), (92827, 2), (92828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum409 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum410 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum411 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum409 (mem464 Elkies28.K28Z045.datum409 hm0) ⟨92826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum410 (mem464 Elkies28.K28Z045.datum410 hm1) ⟨92827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum411 (mem464 Elkies28.K28Z045.datum411 hm2) ⟨92828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149131

namespace Row149132
local instance : Fact (Nat.Prime 1201201) := ⟨Elkies28.K28Z045.datum412.prime⟩
noncomputable def split : SplitData 1201201 where
  t0 := Elkies28.K28Z045.datum412.translatedRoot
  t1 := Elkies28.K28Z045.datum413.translatedRoot
  t2 := Elkies28.K28Z045.datum414.translatedRoot
  exponent := Elkies28.K28Z045.datum412.exponent
  root0 := Elkies28.K28Z045.datum412.root
  root1 := Elkies28.K28Z045.datum413.root
  root2 := Elkies28.K28Z045.datum414.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92829, by decide⟩ ⟨92830, by decide⟩ ⟨92831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149132) = [(92829, 2), (92830, 2), (92831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum412 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum413 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum414 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum412 (mem464 Elkies28.K28Z045.datum412 hm0) ⟨92829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum413 (mem464 Elkies28.K28Z045.datum413 hm1) ⟨92830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum414 (mem464 Elkies28.K28Z045.datum414 hm2) ⟨92831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149132

namespace Row149133
local instance : Fact (Nat.Prime 1201217) := ⟨Elkies28.K28Z045.datum415.prime⟩
noncomputable def split : SplitData 1201217 where
  t0 := Elkies28.K28Z045.datum415.translatedRoot
  t1 := Elkies28.K28Z045.datum416.translatedRoot
  t2 := Elkies28.K28Z045.datum417.translatedRoot
  exponent := Elkies28.K28Z045.datum415.exponent
  root0 := Elkies28.K28Z045.datum415.root
  root1 := Elkies28.K28Z045.datum416.root
  root2 := Elkies28.K28Z045.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92832, by decide⟩ ⟨92833, by decide⟩ ⟨92834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149133) = [(92832, 2), (92833, 2), (92834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum415 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum416 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum417 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum415 (mem464 Elkies28.K28Z045.datum415 hm0) ⟨92832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum416 (mem464 Elkies28.K28Z045.datum416 hm1) ⟨92833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum417 (mem464 Elkies28.K28Z045.datum417 hm2) ⟨92834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149133

namespace Row149134
local instance : Fact (Nat.Prime 1201229) := ⟨Elkies28.K28Z045.datum418.prime⟩
noncomputable def split : SplitData 1201229 where
  t0 := Elkies28.K28Z045.datum418.translatedRoot
  t1 := Elkies28.K28Z045.datum419.translatedRoot
  t2 := Elkies28.K28Z045.datum420.translatedRoot
  exponent := Elkies28.K28Z045.datum418.exponent
  root0 := Elkies28.K28Z045.datum418.root
  root1 := Elkies28.K28Z045.datum419.root
  root2 := Elkies28.K28Z045.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92835, by decide⟩ ⟨92836, by decide⟩ ⟨92837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149134) = [(92835, 2), (92836, 2), (92837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum418 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum419 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum420 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum418 (mem464 Elkies28.K28Z045.datum418 hm0) ⟨92835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum419 (mem464 Elkies28.K28Z045.datum419 hm1) ⟨92836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum420 (mem464 Elkies28.K28Z045.datum420 hm2) ⟨92837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149134

namespace Row149135
local instance : Fact (Nat.Prime 1201241) := ⟨Elkies28.K28Z045.datum421.prime⟩
noncomputable def split : SplitData 1201241 where
  t0 := Elkies28.K28Z045.datum421.translatedRoot
  t1 := Elkies28.K28Z045.datum422.translatedRoot
  t2 := Elkies28.K28Z045.datum423.translatedRoot
  exponent := Elkies28.K28Z045.datum421.exponent
  root0 := Elkies28.K28Z045.datum421.root
  root1 := Elkies28.K28Z045.datum422.root
  root2 := Elkies28.K28Z045.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92838, by decide⟩ ⟨92839, by decide⟩ ⟨92840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149135) = [(92838, 2), (92839, 2), (92840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum421 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum422 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum423 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum421 (mem464 Elkies28.K28Z045.datum421 hm0) ⟨92838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum422 (mem464 Elkies28.K28Z045.datum422 hm1) ⟨92839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum423 (mem464 Elkies28.K28Z045.datum423 hm2) ⟨92840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149135

namespace Row149136
local instance : Fact (Nat.Prime 1201261) := ⟨Elkies28.K28Z045.datum425.prime⟩
noncomputable def split : SplitData 1201261 where
  t0 := Elkies28.K28Z045.datum425.translatedRoot
  t1 := Elkies28.K28Z045.datum426.translatedRoot
  t2 := Elkies28.K28Z045.datum427.translatedRoot
  exponent := Elkies28.K28Z045.datum425.exponent
  root0 := Elkies28.K28Z045.datum425.root
  root1 := Elkies28.K28Z045.datum426.root
  root2 := Elkies28.K28Z045.datum427.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92842, by decide⟩ ⟨92843, by decide⟩ ⟨92844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149136) = [(92842, 2), (92843, 2), (92844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum425 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum426 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum427 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum425 (mem464 Elkies28.K28Z045.datum425 hm0) ⟨92842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum426 (mem464 Elkies28.K28Z045.datum426 hm1) ⟨92843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum427 (mem464 Elkies28.K28Z045.datum427 hm2) ⟨92844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149136

namespace Row149137
local instance : Fact (Nat.Prime 1201283) := ⟨Elkies28.K28Z045.datum428.prime⟩
noncomputable def split : SplitData 1201283 where
  t0 := Elkies28.K28Z045.datum428.translatedRoot
  t1 := Elkies28.K28Z045.datum429.translatedRoot
  t2 := Elkies28.K28Z045.datum430.translatedRoot
  exponent := Elkies28.K28Z045.datum428.exponent
  root0 := Elkies28.K28Z045.datum428.root
  root1 := Elkies28.K28Z045.datum429.root
  root2 := Elkies28.K28Z045.datum430.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92845, by decide⟩ ⟨92846, by decide⟩ ⟨92847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149137) = [(92845, 2), (92846, 2), (92847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum428 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum429 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum430 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum428 (mem464 Elkies28.K28Z045.datum428 hm0) ⟨92845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum429 (mem464 Elkies28.K28Z045.datum429 hm1) ⟨92846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum430 (mem464 Elkies28.K28Z045.datum430 hm2) ⟨92847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149137

namespace Row149138
local instance : Fact (Nat.Prime 1201307) := ⟨Elkies28.K28Z045.datum431.prime⟩
noncomputable def split : SplitData 1201307 where
  t0 := Elkies28.K28Z045.datum431.translatedRoot
  t1 := Elkies28.K28Z045.datum432.translatedRoot
  t2 := Elkies28.K28Z045.datum433.translatedRoot
  exponent := Elkies28.K28Z045.datum431.exponent
  root0 := Elkies28.K28Z045.datum431.root
  root1 := Elkies28.K28Z045.datum432.root
  root2 := Elkies28.K28Z045.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92848, by decide⟩ ⟨92849, by decide⟩ ⟨92850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149138) = [(92848, 2), (92849, 2), (92850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum431 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum432 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum433 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum431 (mem464 Elkies28.K28Z045.datum431 hm0) ⟨92848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum432 (mem464 Elkies28.K28Z045.datum432 hm1) ⟨92849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum433 (mem464 Elkies28.K28Z045.datum433 hm2) ⟨92850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149138

namespace Row149139
local instance : Fact (Nat.Prime 1201381) := ⟨Elkies28.K28Z045.datum437.prime⟩
noncomputable def split : SplitData 1201381 where
  t0 := Elkies28.K28Z045.datum437.translatedRoot
  t1 := Elkies28.K28Z045.datum438.translatedRoot
  t2 := Elkies28.K28Z045.datum439.translatedRoot
  exponent := Elkies28.K28Z045.datum437.exponent
  root0 := Elkies28.K28Z045.datum437.root
  root1 := Elkies28.K28Z045.datum438.root
  root2 := Elkies28.K28Z045.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92854, by decide⟩ ⟨92855, by decide⟩ ⟨92856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149139) = [(92854, 2), (92855, 2), (92856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum437 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum438 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum439 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum437 (mem464 Elkies28.K28Z045.datum437 hm0) ⟨92854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum438 (mem464 Elkies28.K28Z045.datum438 hm1) ⟨92855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum439 (mem464 Elkies28.K28Z045.datum439 hm2) ⟨92856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149139

namespace Row149140
local instance : Fact (Nat.Prime 1201469) := ⟨Elkies28.K28Z045.datum441.prime⟩
noncomputable def split : SplitData 1201469 where
  t0 := Elkies28.K28Z045.datum441.translatedRoot
  t1 := Elkies28.K28Z045.datum442.translatedRoot
  t2 := Elkies28.K28Z045.datum443.translatedRoot
  exponent := Elkies28.K28Z045.datum441.exponent
  root0 := Elkies28.K28Z045.datum441.root
  root1 := Elkies28.K28Z045.datum442.root
  root2 := Elkies28.K28Z045.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92858, by decide⟩ ⟨92859, by decide⟩ ⟨92860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149140) = [(92858, 2), (92859, 2), (92860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum441 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum442 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum443 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum441 (mem464 Elkies28.K28Z045.datum441 hm0) ⟨92858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum442 (mem464 Elkies28.K28Z045.datum442 hm1) ⟨92859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum443 (mem464 Elkies28.K28Z045.datum443 hm2) ⟨92860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149140

namespace Row149141
local instance : Fact (Nat.Prime 1201489) := ⟨Elkies28.K28Z045.datum444.prime⟩
noncomputable def split : SplitData 1201489 where
  t0 := Elkies28.K28Z045.datum444.translatedRoot
  t1 := Elkies28.K28Z045.datum445.translatedRoot
  t2 := Elkies28.K28Z045.datum446.translatedRoot
  exponent := Elkies28.K28Z045.datum444.exponent
  root0 := Elkies28.K28Z045.datum444.root
  root1 := Elkies28.K28Z045.datum445.root
  root2 := Elkies28.K28Z045.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92861, by decide⟩ ⟨92862, by decide⟩ ⟨92863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149141) = [(92861, 2), (92862, 2), (92863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum444 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum445 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum446 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum444 (mem464 Elkies28.K28Z045.datum444 hm0) ⟨92861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum445 (mem464 Elkies28.K28Z045.datum445 hm1) ⟨92862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum446 (mem464 Elkies28.K28Z045.datum446 hm2) ⟨92863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149141

namespace Row149142
local instance : Fact (Nat.Prime 1201583) := ⟨Elkies28.K28Z045.datum452.prime⟩
noncomputable def split : SplitData 1201583 where
  t0 := Elkies28.K28Z045.datum452.translatedRoot
  t1 := Elkies28.K28Z045.datum453.translatedRoot
  t2 := Elkies28.K28Z045.datum454.translatedRoot
  exponent := Elkies28.K28Z045.datum452.exponent
  root0 := Elkies28.K28Z045.datum452.root
  root1 := Elkies28.K28Z045.datum453.root
  root2 := Elkies28.K28Z045.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92869, by decide⟩ ⟨92870, by decide⟩ ⟨92871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149142) = [(92869, 2), (92870, 2), (92871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum452 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum453 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum454 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum452 (mem464 Elkies28.K28Z045.datum452 hm0) ⟨92869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum453 (mem464 Elkies28.K28Z045.datum453 hm1) ⟨92870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum454 (mem464 Elkies28.K28Z045.datum454 hm2) ⟨92871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149142

namespace Row149143
local instance : Fact (Nat.Prime 1201703) := ⟨Elkies28.K28Z045.datum458.prime⟩
noncomputable def split : SplitData 1201703 where
  t0 := Elkies28.K28Z045.datum458.translatedRoot
  t1 := Elkies28.K28Z045.datum459.translatedRoot
  t2 := Elkies28.K28Z045.datum460.translatedRoot
  exponent := Elkies28.K28Z045.datum458.exponent
  root0 := Elkies28.K28Z045.datum458.root
  root1 := Elkies28.K28Z045.datum459.root
  root2 := Elkies28.K28Z045.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92875, by decide⟩ ⟨92876, by decide⟩ ⟨92877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149143) = [(92875, 2), (92876, 2), (92877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum458 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum459 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum460 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum458 (mem464 Elkies28.K28Z045.datum458 hm0) ⟨92875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum459 (mem464 Elkies28.K28Z045.datum459 hm1) ⟨92876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum460 (mem464 Elkies28.K28Z045.datum460 hm2) ⟨92877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149143

namespace Row149144
local instance : Fact (Nat.Prime 1201919) := ⟨Elkies28.K28Z045.datum465.prime⟩
noncomputable def split : SplitData 1201919 where
  t0 := Elkies28.K28Z045.datum465.translatedRoot
  t1 := Elkies28.K28Z045.datum466.translatedRoot
  t2 := Elkies28.K28Z045.datum467.translatedRoot
  exponent := Elkies28.K28Z045.datum465.exponent
  root0 := Elkies28.K28Z045.datum465.root
  root1 := Elkies28.K28Z045.datum466.root
  root2 := Elkies28.K28Z045.datum467.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92882, by decide⟩ ⟨92883, by decide⟩ ⟨92884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149144) = [(92882, 2), (92883, 2), (92884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum465 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum466 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum467 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum465 (mem464 Elkies28.K28Z045.datum465 hm0) ⟨92882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum466 (mem464 Elkies28.K28Z045.datum466 hm1) ⟨92883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum467 (mem464 Elkies28.K28Z045.datum467 hm2) ⟨92884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149144

namespace Row149145
local instance : Fact (Nat.Prime 1202027) := ⟨Elkies28.K28Z045.datum470.prime⟩
noncomputable def split : SplitData 1202027 where
  t0 := Elkies28.K28Z045.datum470.translatedRoot
  t1 := Elkies28.K28Z045.datum471.translatedRoot
  t2 := Elkies28.K28Z045.datum472.translatedRoot
  exponent := Elkies28.K28Z045.datum470.exponent
  root0 := Elkies28.K28Z045.datum470.root
  root1 := Elkies28.K28Z045.datum471.root
  root2 := Elkies28.K28Z045.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92887, by decide⟩ ⟨92888, by decide⟩ ⟨92889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149145) = [(92887, 2), (92888, 2), (92889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum470 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum471 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum472 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum470 (mem464 Elkies28.K28Z045.datum470 hm0) ⟨92887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum471 (mem464 Elkies28.K28Z045.datum471 hm1) ⟨92888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum472 (mem464 Elkies28.K28Z045.datum472 hm2) ⟨92889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149145

namespace Row149146
local instance : Fact (Nat.Prime 1202081) := ⟨Elkies28.K28Z045.datum476.prime⟩
noncomputable def split : SplitData 1202081 where
  t0 := Elkies28.K28Z045.datum476.translatedRoot
  t1 := Elkies28.K28Z045.datum477.translatedRoot
  t2 := Elkies28.K28Z045.datum478.translatedRoot
  exponent := Elkies28.K28Z045.datum476.exponent
  root0 := Elkies28.K28Z045.datum476.root
  root1 := Elkies28.K28Z045.datum477.root
  root2 := Elkies28.K28Z045.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92893, by decide⟩ ⟨92894, by decide⟩ ⟨92895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149146) = [(92893, 2), (92894, 2), (92895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum476 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum477 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum478 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum476 (mem464 Elkies28.K28Z045.datum476 hm0) ⟨92893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum477 (mem464 Elkies28.K28Z045.datum477 hm1) ⟨92894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum478 (mem464 Elkies28.K28Z045.datum478 hm2) ⟨92895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149146

namespace Row149147
local instance : Fact (Nat.Prime 1202099) := ⟨Elkies28.K28Z045.datum479.prime⟩
noncomputable def split : SplitData 1202099 where
  t0 := Elkies28.K28Z045.datum479.translatedRoot
  t1 := Elkies28.K28Z045.datum480.translatedRoot
  t2 := Elkies28.K28Z045.datum481.translatedRoot
  exponent := Elkies28.K28Z045.datum479.exponent
  root0 := Elkies28.K28Z045.datum479.root
  root1 := Elkies28.K28Z045.datum480.root
  root2 := Elkies28.K28Z045.datum481.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92896, by decide⟩ ⟨92897, by decide⟩ ⟨92898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149147) = [(92896, 2), (92897, 2), (92898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum479 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum480 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z045.datum481 ∈ Elkies28.K28C464.rawData := by simp [Elkies28.K28C464.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z045.datum479 (mem464 Elkies28.K28Z045.datum479 hm0) ⟨92896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum480 (mem464 Elkies28.K28Z045.datum480 hm1) ⟨92897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z045.datum481 (mem464 Elkies28.K28Z045.datum481 hm2) ⟨92898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149147

def part000 : List (Fin 149155) := [rowFin 149048, rowFin 149049, rowFin 149050, rowFin 149051, rowFin 149052, rowFin 149053, rowFin 149054, rowFin 149055, rowFin 149056, rowFin 149057]

def part001 : List (Fin 149155) := [rowFin 149058, rowFin 149059, rowFin 149060, rowFin 149061, rowFin 149062, rowFin 149063, rowFin 149064, rowFin 149065, rowFin 149066, rowFin 149067]

def part002 : List (Fin 149155) := [rowFin 149068, rowFin 149069, rowFin 149070, rowFin 149071, rowFin 149072, rowFin 149073, rowFin 149074, rowFin 149075, rowFin 149076, rowFin 149077]

def part003 : List (Fin 149155) := [rowFin 149078, rowFin 149079, rowFin 149080, rowFin 149081, rowFin 149082, rowFin 149083, rowFin 149084, rowFin 149085, rowFin 149086, rowFin 149087]

def part004 : List (Fin 149155) := [rowFin 149088, rowFin 149089, rowFin 149090, rowFin 149091, rowFin 149092, rowFin 149093, rowFin 149094, rowFin 149095, rowFin 149096, rowFin 149097]

def part005 : List (Fin 149155) := [rowFin 149098, rowFin 149099, rowFin 149100, rowFin 149101, rowFin 149102, rowFin 149103, rowFin 149104, rowFin 149105, rowFin 149106, rowFin 149107]

def part006 : List (Fin 149155) := [rowFin 149108, rowFin 149109, rowFin 149110, rowFin 149111, rowFin 149112, rowFin 149113, rowFin 149114, rowFin 149115, rowFin 149116, rowFin 149117]

def part007 : List (Fin 149155) := [rowFin 149118, rowFin 149119, rowFin 149120, rowFin 149121, rowFin 149122, rowFin 149123, rowFin 149124, rowFin 149125, rowFin 149126, rowFin 149127]

def part008 : List (Fin 149155) := [rowFin 149128, rowFin 149129, rowFin 149130, rowFin 149131, rowFin 149132, rowFin 149133, rowFin 149134, rowFin 149135, rowFin 149136, rowFin 149137]

def part009 : List (Fin 149155) := [rowFin 149138, rowFin 149139, rowFin 149140, rowFin 149141, rowFin 149142, rowFin 149143, rowFin 149144, rowFin 149145, rowFin 149146, rowFin 149147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149048.done (And.intro Row149049.done (And.intro Row149050.done (And.intro Row149051.done (And.intro Row149052.done (And.intro Row149053.done (And.intro Row149054.done (And.intro Row149055.done (And.intro Row149056.done (Row149057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149058.done (And.intro Row149059.done (And.intro Row149060.done (And.intro Row149061.done (And.intro Row149062.done (And.intro Row149063.done (And.intro Row149064.done (And.intro Row149065.done (And.intro Row149066.done (Row149067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149068.done (And.intro Row149069.done (And.intro Row149070.done (And.intro Row149071.done (And.intro Row149072.done (And.intro Row149073.done (And.intro Row149074.done (And.intro Row149075.done (And.intro Row149076.done (Row149077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149078.done (And.intro Row149079.done (And.intro Row149080.done (And.intro Row149081.done (And.intro Row149082.done (And.intro Row149083.done (And.intro Row149084.done (And.intro Row149085.done (And.intro Row149086.done (Row149087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149088.done (And.intro Row149089.done (And.intro Row149090.done (And.intro Row149091.done (And.intro Row149092.done (And.intro Row149093.done (And.intro Row149094.done (And.intro Row149095.done (And.intro Row149096.done (Row149097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149098.done (And.intro Row149099.done (And.intro Row149100.done (And.intro Row149101.done (And.intro Row149102.done (And.intro Row149103.done (And.intro Row149104.done (And.intro Row149105.done (And.intro Row149106.done (Row149107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149108.done (And.intro Row149109.done (And.intro Row149110.done (And.intro Row149111.done (And.intro Row149112.done (And.intro Row149113.done (And.intro Row149114.done (And.intro Row149115.done (And.intro Row149116.done (Row149117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149118.done (And.intro Row149119.done (And.intro Row149120.done (And.intro Row149121.done (And.intro Row149122.done (And.intro Row149123.done (And.intro Row149124.done (And.intro Row149125.done (And.intro Row149126.done (Row149127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149128.done (And.intro Row149129.done (And.intro Row149130.done (And.intro Row149131.done (And.intro Row149132.done (And.intro Row149133.done (And.intro Row149134.done (And.intro Row149135.done (And.intro Row149136.done (Row149137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149138.done (And.intro Row149139.done (And.intro Row149140.done (And.intro Row149141.done (And.intro Row149142.done (And.intro Row149143.done (And.intro Row149144.done (And.intro Row149145.done (And.intro Row149146.done (Row149147.done)))))))))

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
end Elkies28.ScalarShards.G155
