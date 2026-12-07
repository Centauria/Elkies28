import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z036
import roots.K28Z037

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G142
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem421 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C421.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem422 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C422.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem423 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C423.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N052.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))

private lemma mem424 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C424.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))

namespace Row147748
local instance : Fact (Nat.Prime 1081231) := ⟨Elkies28.K28Z036.datum926.prime⟩
noncomputable def split : SplitData 1081231 where
  t0 := Elkies28.K28Z036.datum926.translatedRoot
  t1 := Elkies28.K28Z036.datum927.translatedRoot
  t2 := Elkies28.K28Z036.datum928.translatedRoot
  exponent := Elkies28.K28Z036.datum926.exponent
  root0 := Elkies28.K28Z036.datum926.root
  root1 := Elkies28.K28Z036.datum927.root
  root2 := Elkies28.K28Z036.datum928.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84343, by decide⟩ ⟨84344, by decide⟩ ⟨84345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147748) = [(84343, 2), (84344, 2), (84345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum926 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum927 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum928 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum926 (mem421 Elkies28.K28Z036.datum926 hm0) ⟨84343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum927 (mem421 Elkies28.K28Z036.datum927 hm1) ⟨84344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum928 (mem421 Elkies28.K28Z036.datum928 hm2) ⟨84345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147748

namespace Row147749
local instance : Fact (Nat.Prime 1081303) := ⟨Elkies28.K28Z036.datum932.prime⟩
noncomputable def split : SplitData 1081303 where
  t0 := Elkies28.K28Z036.datum932.translatedRoot
  t1 := Elkies28.K28Z036.datum933.translatedRoot
  t2 := Elkies28.K28Z036.datum934.translatedRoot
  exponent := Elkies28.K28Z036.datum932.exponent
  root0 := Elkies28.K28Z036.datum932.root
  root1 := Elkies28.K28Z036.datum933.root
  root2 := Elkies28.K28Z036.datum934.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84349, by decide⟩ ⟨84350, by decide⟩ ⟨84351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147749) = [(84349, 2), (84350, 2), (84351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum932 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum933 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum934 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum932 (mem421 Elkies28.K28Z036.datum932 hm0) ⟨84349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum933 (mem421 Elkies28.K28Z036.datum933 hm1) ⟨84350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum934 (mem421 Elkies28.K28Z036.datum934 hm2) ⟨84351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147749

namespace Row147750
local instance : Fact (Nat.Prime 1081307) := ⟨Elkies28.K28Z036.datum935.prime⟩
noncomputable def split : SplitData 1081307 where
  t0 := Elkies28.K28Z036.datum935.translatedRoot
  t1 := Elkies28.K28Z036.datum936.translatedRoot
  t2 := Elkies28.K28Z036.datum937.translatedRoot
  exponent := Elkies28.K28Z036.datum935.exponent
  root0 := Elkies28.K28Z036.datum935.root
  root1 := Elkies28.K28Z036.datum936.root
  root2 := Elkies28.K28Z036.datum937.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84352, by decide⟩ ⟨84353, by decide⟩ ⟨84354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147750) = [(84352, 2), (84353, 2), (84354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum935 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum936 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum937 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum935 (mem421 Elkies28.K28Z036.datum935 hm0) ⟨84352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum936 (mem421 Elkies28.K28Z036.datum936 hm1) ⟨84353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum937 (mem421 Elkies28.K28Z036.datum937 hm2) ⟨84354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147750

namespace Row147751
local instance : Fact (Nat.Prime 1081369) := ⟨Elkies28.K28Z036.datum941.prime⟩
noncomputable def split : SplitData 1081369 where
  t0 := Elkies28.K28Z036.datum941.translatedRoot
  t1 := Elkies28.K28Z036.datum942.translatedRoot
  t2 := Elkies28.K28Z036.datum943.translatedRoot
  exponent := Elkies28.K28Z036.datum941.exponent
  root0 := Elkies28.K28Z036.datum941.root
  root1 := Elkies28.K28Z036.datum942.root
  root2 := Elkies28.K28Z036.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84358, by decide⟩ ⟨84359, by decide⟩ ⟨84360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147751) = [(84358, 2), (84359, 2), (84360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum941 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum942 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum943 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum941 (mem421 Elkies28.K28Z036.datum941 hm0) ⟨84358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum942 (mem421 Elkies28.K28Z036.datum942 hm1) ⟨84359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum943 (mem421 Elkies28.K28Z036.datum943 hm2) ⟨84360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147751

namespace Row147752
local instance : Fact (Nat.Prime 1081417) := ⟨Elkies28.K28Z036.datum944.prime⟩
noncomputable def split : SplitData 1081417 where
  t0 := Elkies28.K28Z036.datum944.translatedRoot
  t1 := Elkies28.K28Z036.datum945.translatedRoot
  t2 := Elkies28.K28Z036.datum946.translatedRoot
  exponent := Elkies28.K28Z036.datum944.exponent
  root0 := Elkies28.K28Z036.datum944.root
  root1 := Elkies28.K28Z036.datum945.root
  root2 := Elkies28.K28Z036.datum946.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84361, by decide⟩ ⟨84362, by decide⟩ ⟨84363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147752) = [(84361, 2), (84362, 2), (84363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum944 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum945 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum946 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum944 (mem421 Elkies28.K28Z036.datum944 hm0) ⟨84361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum945 (mem421 Elkies28.K28Z036.datum945 hm1) ⟨84362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum946 (mem421 Elkies28.K28Z036.datum946 hm2) ⟨84363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147752

namespace Row147753
local instance : Fact (Nat.Prime 1081429) := ⟨Elkies28.K28Z036.datum947.prime⟩
noncomputable def split : SplitData 1081429 where
  t0 := Elkies28.K28Z036.datum947.translatedRoot
  t1 := Elkies28.K28Z036.datum948.translatedRoot
  t2 := Elkies28.K28Z036.datum949.translatedRoot
  exponent := Elkies28.K28Z036.datum947.exponent
  root0 := Elkies28.K28Z036.datum947.root
  root1 := Elkies28.K28Z036.datum948.root
  root2 := Elkies28.K28Z036.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84364, by decide⟩ ⟨84365, by decide⟩ ⟨84366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147753) = [(84364, 2), (84365, 2), (84366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum947 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum948 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum949 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum947 (mem421 Elkies28.K28Z036.datum947 hm0) ⟨84364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum948 (mem421 Elkies28.K28Z036.datum948 hm1) ⟨84365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum949 (mem421 Elkies28.K28Z036.datum949 hm2) ⟨84366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147753

namespace Row147754
local instance : Fact (Nat.Prime 1081441) := ⟨Elkies28.K28Z036.datum950.prime⟩
noncomputable def split : SplitData 1081441 where
  t0 := Elkies28.K28Z036.datum950.translatedRoot
  t1 := Elkies28.K28Z036.datum951.translatedRoot
  t2 := Elkies28.K28Z036.datum952.translatedRoot
  exponent := Elkies28.K28Z036.datum950.exponent
  root0 := Elkies28.K28Z036.datum950.root
  root1 := Elkies28.K28Z036.datum951.root
  root2 := Elkies28.K28Z036.datum952.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84367, by decide⟩ ⟨84368, by decide⟩ ⟨84369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147754) = [(84367, 2), (84368, 2), (84369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum950 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum951 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum952 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum950 (mem421 Elkies28.K28Z036.datum950 hm0) ⟨84367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum951 (mem421 Elkies28.K28Z036.datum951 hm1) ⟨84368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum952 (mem421 Elkies28.K28Z036.datum952 hm2) ⟨84369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147754

namespace Row147755
local instance : Fact (Nat.Prime 1081757) := ⟨Elkies28.K28Z036.datum959.prime⟩
noncomputable def split : SplitData 1081757 where
  t0 := Elkies28.K28Z036.datum959.translatedRoot
  t1 := Elkies28.K28Z036.datum960.translatedRoot
  t2 := Elkies28.K28Z036.datum961.translatedRoot
  exponent := Elkies28.K28Z036.datum959.exponent
  root0 := Elkies28.K28Z036.datum959.root
  root1 := Elkies28.K28Z036.datum960.root
  root2 := Elkies28.K28Z036.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84376, by decide⟩ ⟨84377, by decide⟩ ⟨84378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147755) = [(84376, 2), (84377, 2), (84378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum959 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum960 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum961 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum959 (mem421 Elkies28.K28Z036.datum959 hm0) ⟨84376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum960 (mem421 Elkies28.K28Z036.datum960 hm1) ⟨84377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum961 (mem421 Elkies28.K28Z036.datum961 hm2) ⟨84378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147755

namespace Row147756
local instance : Fact (Nat.Prime 1081763) := ⟨Elkies28.K28Z036.datum962.prime⟩
noncomputable def split : SplitData 1081763 where
  t0 := Elkies28.K28Z036.datum962.translatedRoot
  t1 := Elkies28.K28Z036.datum963.translatedRoot
  t2 := Elkies28.K28Z036.datum964.translatedRoot
  exponent := Elkies28.K28Z036.datum962.exponent
  root0 := Elkies28.K28Z036.datum962.root
  root1 := Elkies28.K28Z036.datum963.root
  root2 := Elkies28.K28Z036.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84379, by decide⟩ ⟨84380, by decide⟩ ⟨84381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147756) = [(84379, 2), (84380, 2), (84381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum962 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum963 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum964 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum962 (mem421 Elkies28.K28Z036.datum962 hm0) ⟨84379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum963 (mem421 Elkies28.K28Z036.datum963 hm1) ⟨84380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum964 (mem421 Elkies28.K28Z036.datum964 hm2) ⟨84381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147756

namespace Row147757
local instance : Fact (Nat.Prime 1081859) := ⟨Elkies28.K28Z036.datum972.prime⟩
noncomputable def split : SplitData 1081859 where
  t0 := Elkies28.K28Z036.datum972.translatedRoot
  t1 := Elkies28.K28Z036.datum973.translatedRoot
  t2 := Elkies28.K28Z036.datum974.translatedRoot
  exponent := Elkies28.K28Z036.datum972.exponent
  root0 := Elkies28.K28Z036.datum972.root
  root1 := Elkies28.K28Z036.datum973.root
  root2 := Elkies28.K28Z036.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84389, by decide⟩ ⟨84390, by decide⟩ ⟨84391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147757) = [(84389, 2), (84390, 2), (84391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum972 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum973 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum974 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum972 (mem421 Elkies28.K28Z036.datum972 hm0) ⟨84389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum973 (mem421 Elkies28.K28Z036.datum973 hm1) ⟨84390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum974 (mem421 Elkies28.K28Z036.datum974 hm2) ⟨84391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147757

namespace Row147758
local instance : Fact (Nat.Prime 1082017) := ⟨Elkies28.K28Z036.datum978.prime⟩
noncomputable def split : SplitData 1082017 where
  t0 := Elkies28.K28Z036.datum978.translatedRoot
  t1 := Elkies28.K28Z036.datum979.translatedRoot
  t2 := Elkies28.K28Z036.datum980.translatedRoot
  exponent := Elkies28.K28Z036.datum978.exponent
  root0 := Elkies28.K28Z036.datum978.root
  root1 := Elkies28.K28Z036.datum979.root
  root2 := Elkies28.K28Z036.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84395, by decide⟩ ⟨84396, by decide⟩ ⟨84397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147758) = [(84395, 2), (84396, 2), (84397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum978 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum979 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum980 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum978 (mem421 Elkies28.K28Z036.datum978 hm0) ⟨84395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum979 (mem421 Elkies28.K28Z036.datum979 hm1) ⟨84396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum980 (mem421 Elkies28.K28Z036.datum980 hm2) ⟨84397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147758

namespace Row147759
local instance : Fact (Nat.Prime 1082047) := ⟨Elkies28.K28Z036.datum982.prime⟩
noncomputable def split : SplitData 1082047 where
  t0 := Elkies28.K28Z036.datum982.translatedRoot
  t1 := Elkies28.K28Z036.datum983.translatedRoot
  t2 := Elkies28.K28Z036.datum984.translatedRoot
  exponent := Elkies28.K28Z036.datum982.exponent
  root0 := Elkies28.K28Z036.datum982.root
  root1 := Elkies28.K28Z036.datum983.root
  root2 := Elkies28.K28Z036.datum984.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84399, by decide⟩ ⟨84400, by decide⟩ ⟨84401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147759) = [(84399, 2), (84400, 2), (84401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum982 ∈ Elkies28.K28C421.rawData := by simp [Elkies28.K28C421.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum983 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum984 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum982 (mem421 Elkies28.K28Z036.datum982 hm0) ⟨84399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum983 (mem422 Elkies28.K28Z036.datum983 hm1) ⟨84400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum984 (mem422 Elkies28.K28Z036.datum984 hm2) ⟨84401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147759

namespace Row147760
local instance : Fact (Nat.Prime 1082189) := ⟨Elkies28.K28Z036.datum992.prime⟩
noncomputable def split : SplitData 1082189 where
  t0 := Elkies28.K28Z036.datum992.translatedRoot
  t1 := Elkies28.K28Z036.datum993.translatedRoot
  t2 := Elkies28.K28Z036.datum994.translatedRoot
  exponent := Elkies28.K28Z036.datum992.exponent
  root0 := Elkies28.K28Z036.datum992.root
  root1 := Elkies28.K28Z036.datum993.root
  root2 := Elkies28.K28Z036.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84409, by decide⟩ ⟨84410, by decide⟩ ⟨84411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147760) = [(84409, 2), (84410, 2), (84411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum992 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum993 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum994 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum992 (mem422 Elkies28.K28Z036.datum992 hm0) ⟨84409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum993 (mem422 Elkies28.K28Z036.datum993 hm1) ⟨84410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum994 (mem422 Elkies28.K28Z036.datum994 hm2) ⟨84411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147760

namespace Row147761
local instance : Fact (Nat.Prime 1082317) := ⟨Elkies28.K28Z036.datum998.prime⟩
noncomputable def split : SplitData 1082317 where
  t0 := Elkies28.K28Z036.datum998.translatedRoot
  t1 := Elkies28.K28Z036.datum999.translatedRoot
  t2 := Elkies28.K28Z037.datum000.translatedRoot
  exponent := Elkies28.K28Z036.datum998.exponent
  root0 := Elkies28.K28Z036.datum998.root
  root1 := Elkies28.K28Z036.datum999.root
  root2 := Elkies28.K28Z037.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84415, by decide⟩ ⟨84416, by decide⟩ ⟨84417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147761) = [(84415, 2), (84416, 2), (84417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum998 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum999 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum000 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z036.datum998 (mem422 Elkies28.K28Z036.datum998 hm0) ⟨84415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z036.datum999 (mem422 Elkies28.K28Z036.datum999 hm1) ⟨84416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum000 (mem422 Elkies28.K28Z037.datum000 hm2) ⟨84417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147761

namespace Row147762
local instance : Fact (Nat.Prime 1082369) := ⟨Elkies28.K28Z037.datum002.prime⟩
noncomputable def split : SplitData 1082369 where
  t0 := Elkies28.K28Z037.datum002.translatedRoot
  t1 := Elkies28.K28Z037.datum003.translatedRoot
  t2 := Elkies28.K28Z037.datum004.translatedRoot
  exponent := Elkies28.K28Z037.datum002.exponent
  root0 := Elkies28.K28Z037.datum002.root
  root1 := Elkies28.K28Z037.datum003.root
  root2 := Elkies28.K28Z037.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84419, by decide⟩ ⟨84420, by decide⟩ ⟨84421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147762) = [(84419, 2), (84420, 2), (84421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum002 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum003 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum004 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum002 (mem422 Elkies28.K28Z037.datum002 hm0) ⟨84419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum003 (mem422 Elkies28.K28Z037.datum003 hm1) ⟨84420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum004 (mem422 Elkies28.K28Z037.datum004 hm2) ⟨84421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147762

namespace Row147763
local instance : Fact (Nat.Prime 1082491) := ⟨Elkies28.K28Z037.datum009.prime⟩
noncomputable def split : SplitData 1082491 where
  t0 := Elkies28.K28Z037.datum009.translatedRoot
  t1 := Elkies28.K28Z037.datum010.translatedRoot
  t2 := Elkies28.K28Z037.datum011.translatedRoot
  exponent := Elkies28.K28Z037.datum009.exponent
  root0 := Elkies28.K28Z037.datum009.root
  root1 := Elkies28.K28Z037.datum010.root
  root2 := Elkies28.K28Z037.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84426, by decide⟩ ⟨84427, by decide⟩ ⟨84428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147763) = [(84426, 2), (84427, 2), (84428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum009 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum010 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum011 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum009 (mem422 Elkies28.K28Z037.datum009 hm0) ⟨84426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum010 (mem422 Elkies28.K28Z037.datum010 hm1) ⟨84427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum011 (mem422 Elkies28.K28Z037.datum011 hm2) ⟨84428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147763

namespace Row147764
local instance : Fact (Nat.Prime 1082593) := ⟨Elkies28.K28Z037.datum015.prime⟩
noncomputable def split : SplitData 1082593 where
  t0 := Elkies28.K28Z037.datum015.translatedRoot
  t1 := Elkies28.K28Z037.datum016.translatedRoot
  t2 := Elkies28.K28Z037.datum017.translatedRoot
  exponent := Elkies28.K28Z037.datum015.exponent
  root0 := Elkies28.K28Z037.datum015.root
  root1 := Elkies28.K28Z037.datum016.root
  root2 := Elkies28.K28Z037.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84432, by decide⟩ ⟨84433, by decide⟩ ⟨84434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147764) = [(84432, 2), (84433, 2), (84434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum015 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum016 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum017 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum015 (mem422 Elkies28.K28Z037.datum015 hm0) ⟨84432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum016 (mem422 Elkies28.K28Z037.datum016 hm1) ⟨84433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum017 (mem422 Elkies28.K28Z037.datum017 hm2) ⟨84434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147764

namespace Row147765
local instance : Fact (Nat.Prime 1082989) := ⟨Elkies28.K28Z037.datum029.prime⟩
noncomputable def split : SplitData 1082989 where
  t0 := Elkies28.K28Z037.datum029.translatedRoot
  t1 := Elkies28.K28Z037.datum030.translatedRoot
  t2 := Elkies28.K28Z037.datum031.translatedRoot
  exponent := Elkies28.K28Z037.datum029.exponent
  root0 := Elkies28.K28Z037.datum029.root
  root1 := Elkies28.K28Z037.datum030.root
  root2 := Elkies28.K28Z037.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84446, by decide⟩ ⟨84447, by decide⟩ ⟨84448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147765) = [(84446, 2), (84447, 2), (84448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum029 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum030 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum031 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum029 (mem422 Elkies28.K28Z037.datum029 hm0) ⟨84446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum030 (mem422 Elkies28.K28Z037.datum030 hm1) ⟨84447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum031 (mem422 Elkies28.K28Z037.datum031 hm2) ⟨84448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147765

namespace Row147766
local instance : Fact (Nat.Prime 1083007) := ⟨Elkies28.K28Z037.datum032.prime⟩
noncomputable def split : SplitData 1083007 where
  t0 := Elkies28.K28Z037.datum032.translatedRoot
  t1 := Elkies28.K28Z037.datum033.translatedRoot
  t2 := Elkies28.K28Z037.datum034.translatedRoot
  exponent := Elkies28.K28Z037.datum032.exponent
  root0 := Elkies28.K28Z037.datum032.root
  root1 := Elkies28.K28Z037.datum033.root
  root2 := Elkies28.K28Z037.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84449, by decide⟩ ⟨84450, by decide⟩ ⟨84451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147766) = [(84449, 2), (84450, 2), (84451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum032 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum033 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum034 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum032 (mem422 Elkies28.K28Z037.datum032 hm0) ⟨84449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum033 (mem422 Elkies28.K28Z037.datum033 hm1) ⟨84450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum034 (mem422 Elkies28.K28Z037.datum034 hm2) ⟨84451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147766

namespace Row147767
local instance : Fact (Nat.Prime 1083107) := ⟨Elkies28.K28Z037.datum039.prime⟩
noncomputable def split : SplitData 1083107 where
  t0 := Elkies28.K28Z037.datum039.translatedRoot
  t1 := Elkies28.K28Z037.datum040.translatedRoot
  t2 := Elkies28.K28Z037.datum041.translatedRoot
  exponent := Elkies28.K28Z037.datum039.exponent
  root0 := Elkies28.K28Z037.datum039.root
  root1 := Elkies28.K28Z037.datum040.root
  root2 := Elkies28.K28Z037.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84456, by decide⟩ ⟨84457, by decide⟩ ⟨84458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147767) = [(84456, 2), (84457, 2), (84458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum039 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum040 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum041 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum039 (mem422 Elkies28.K28Z037.datum039 hm0) ⟨84456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum040 (mem422 Elkies28.K28Z037.datum040 hm1) ⟨84457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum041 (mem422 Elkies28.K28Z037.datum041 hm2) ⟨84458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147767

namespace Row147768
local instance : Fact (Nat.Prime 1083151) := ⟨Elkies28.K28Z037.datum043.prime⟩
noncomputable def split : SplitData 1083151 where
  t0 := Elkies28.K28Z037.datum043.translatedRoot
  t1 := Elkies28.K28Z037.datum044.translatedRoot
  t2 := Elkies28.K28Z037.datum045.translatedRoot
  exponent := Elkies28.K28Z037.datum043.exponent
  root0 := Elkies28.K28Z037.datum043.root
  root1 := Elkies28.K28Z037.datum044.root
  root2 := Elkies28.K28Z037.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84460, by decide⟩ ⟨84461, by decide⟩ ⟨84462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147768) = [(84460, 2), (84461, 2), (84462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum043 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum044 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum045 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum043 (mem422 Elkies28.K28Z037.datum043 hm0) ⟨84460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum044 (mem422 Elkies28.K28Z037.datum044 hm1) ⟨84461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum045 (mem422 Elkies28.K28Z037.datum045 hm2) ⟨84462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147768

namespace Row147769
local instance : Fact (Nat.Prime 1083241) := ⟨Elkies28.K28Z037.datum047.prime⟩
noncomputable def split : SplitData 1083241 where
  t0 := Elkies28.K28Z037.datum047.translatedRoot
  t1 := Elkies28.K28Z037.datum048.translatedRoot
  t2 := Elkies28.K28Z037.datum049.translatedRoot
  exponent := Elkies28.K28Z037.datum047.exponent
  root0 := Elkies28.K28Z037.datum047.root
  root1 := Elkies28.K28Z037.datum048.root
  root2 := Elkies28.K28Z037.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84464, by decide⟩ ⟨84465, by decide⟩ ⟨84466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147769) = [(84464, 2), (84465, 2), (84466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum047 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum048 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum049 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum047 (mem422 Elkies28.K28Z037.datum047 hm0) ⟨84464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum048 (mem422 Elkies28.K28Z037.datum048 hm1) ⟨84465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum049 (mem422 Elkies28.K28Z037.datum049 hm2) ⟨84466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147769

namespace Row147770
local instance : Fact (Nat.Prime 1083283) := ⟨Elkies28.K28Z037.datum051.prime⟩
noncomputable def split : SplitData 1083283 where
  t0 := Elkies28.K28Z037.datum051.translatedRoot
  t1 := Elkies28.K28Z037.datum052.translatedRoot
  t2 := Elkies28.K28Z037.datum053.translatedRoot
  exponent := Elkies28.K28Z037.datum051.exponent
  root0 := Elkies28.K28Z037.datum051.root
  root1 := Elkies28.K28Z037.datum052.root
  root2 := Elkies28.K28Z037.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84468, by decide⟩ ⟨84469, by decide⟩ ⟨84470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147770) = [(84468, 2), (84469, 2), (84470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum051 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum052 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum053 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum051 (mem422 Elkies28.K28Z037.datum051 hm0) ⟨84468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum052 (mem422 Elkies28.K28Z037.datum052 hm1) ⟨84469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum053 (mem422 Elkies28.K28Z037.datum053 hm2) ⟨84470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147770

namespace Row147771
local instance : Fact (Nat.Prime 1083287) := ⟨Elkies28.K28Z037.datum054.prime⟩
noncomputable def split : SplitData 1083287 where
  t0 := Elkies28.K28Z037.datum054.translatedRoot
  t1 := Elkies28.K28Z037.datum055.translatedRoot
  t2 := Elkies28.K28Z037.datum056.translatedRoot
  exponent := Elkies28.K28Z037.datum054.exponent
  root0 := Elkies28.K28Z037.datum054.root
  root1 := Elkies28.K28Z037.datum055.root
  root2 := Elkies28.K28Z037.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84471, by decide⟩ ⟨84472, by decide⟩ ⟨84473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147771) = [(84471, 2), (84472, 2), (84473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum054 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum055 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum056 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum054 (mem422 Elkies28.K28Z037.datum054 hm0) ⟨84471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum055 (mem422 Elkies28.K28Z037.datum055 hm1) ⟨84472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum056 (mem422 Elkies28.K28Z037.datum056 hm2) ⟨84473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147771

namespace Row147772
local instance : Fact (Nat.Prime 1083301) := ⟨Elkies28.K28Z037.datum057.prime⟩
noncomputable def split : SplitData 1083301 where
  t0 := Elkies28.K28Z037.datum057.translatedRoot
  t1 := Elkies28.K28Z037.datum058.translatedRoot
  t2 := Elkies28.K28Z037.datum059.translatedRoot
  exponent := Elkies28.K28Z037.datum057.exponent
  root0 := Elkies28.K28Z037.datum057.root
  root1 := Elkies28.K28Z037.datum058.root
  root2 := Elkies28.K28Z037.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84474, by decide⟩ ⟨84475, by decide⟩ ⟨84476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147772) = [(84474, 2), (84475, 2), (84476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum057 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum058 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum059 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum057 (mem422 Elkies28.K28Z037.datum057 hm0) ⟨84474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum058 (mem422 Elkies28.K28Z037.datum058 hm1) ⟨84475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum059 (mem422 Elkies28.K28Z037.datum059 hm2) ⟨84476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147772

namespace Row147773
local instance : Fact (Nat.Prime 1083317) := ⟨Elkies28.K28Z037.datum061.prime⟩
noncomputable def split : SplitData 1083317 where
  t0 := Elkies28.K28Z037.datum061.translatedRoot
  t1 := Elkies28.K28Z037.datum062.translatedRoot
  t2 := Elkies28.K28Z037.datum063.translatedRoot
  exponent := Elkies28.K28Z037.datum061.exponent
  root0 := Elkies28.K28Z037.datum061.root
  root1 := Elkies28.K28Z037.datum062.root
  root2 := Elkies28.K28Z037.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84478, by decide⟩ ⟨84479, by decide⟩ ⟨84480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147773) = [(84478, 2), (84479, 2), (84480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum061 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum062 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum063 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum061 (mem422 Elkies28.K28Z037.datum061 hm0) ⟨84478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum062 (mem422 Elkies28.K28Z037.datum062 hm1) ⟨84479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum063 (mem422 Elkies28.K28Z037.datum063 hm2) ⟨84480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147773

namespace Row147774
local instance : Fact (Nat.Prime 1083371) := ⟨Elkies28.K28Z037.datum067.prime⟩
noncomputable def split : SplitData 1083371 where
  t0 := Elkies28.K28Z037.datum067.translatedRoot
  t1 := Elkies28.K28Z037.datum068.translatedRoot
  t2 := Elkies28.K28Z037.datum069.translatedRoot
  exponent := Elkies28.K28Z037.datum067.exponent
  root0 := Elkies28.K28Z037.datum067.root
  root1 := Elkies28.K28Z037.datum068.root
  root2 := Elkies28.K28Z037.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84484, by decide⟩ ⟨84485, by decide⟩ ⟨84486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147774) = [(84484, 2), (84485, 2), (84486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum067 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum068 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum069 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum067 (mem422 Elkies28.K28Z037.datum067 hm0) ⟨84484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum068 (mem422 Elkies28.K28Z037.datum068 hm1) ⟨84485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum069 (mem422 Elkies28.K28Z037.datum069 hm2) ⟨84486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147774

namespace Row147775
local instance : Fact (Nat.Prime 1083443) := ⟨Elkies28.K28Z037.datum072.prime⟩
noncomputable def split : SplitData 1083443 where
  t0 := Elkies28.K28Z037.datum072.translatedRoot
  t1 := Elkies28.K28Z037.datum073.translatedRoot
  t2 := Elkies28.K28Z037.datum074.translatedRoot
  exponent := Elkies28.K28Z037.datum072.exponent
  root0 := Elkies28.K28Z037.datum072.root
  root1 := Elkies28.K28Z037.datum073.root
  root2 := Elkies28.K28Z037.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84489, by decide⟩ ⟨84490, by decide⟩ ⟨84491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147775) = [(84489, 2), (84490, 2), (84491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum072 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum073 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum074 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum072 (mem422 Elkies28.K28Z037.datum072 hm0) ⟨84489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum073 (mem422 Elkies28.K28Z037.datum073 hm1) ⟨84490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum074 (mem422 Elkies28.K28Z037.datum074 hm2) ⟨84491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147775

namespace Row147776
local instance : Fact (Nat.Prime 1083473) := ⟨Elkies28.K28Z037.datum077.prime⟩
noncomputable def split : SplitData 1083473 where
  t0 := Elkies28.K28Z037.datum077.translatedRoot
  t1 := Elkies28.K28Z037.datum078.translatedRoot
  t2 := Elkies28.K28Z037.datum079.translatedRoot
  exponent := Elkies28.K28Z037.datum077.exponent
  root0 := Elkies28.K28Z037.datum077.root
  root1 := Elkies28.K28Z037.datum078.root
  root2 := Elkies28.K28Z037.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84494, by decide⟩ ⟨84495, by decide⟩ ⟨84496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147776) = [(84494, 2), (84495, 2), (84496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum077 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum078 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum079 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum077 (mem422 Elkies28.K28Z037.datum077 hm0) ⟨84494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum078 (mem422 Elkies28.K28Z037.datum078 hm1) ⟨84495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum079 (mem422 Elkies28.K28Z037.datum079 hm2) ⟨84496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147776

namespace Row147777
local instance : Fact (Nat.Prime 1083571) := ⟨Elkies28.K28Z037.datum082.prime⟩
noncomputable def split : SplitData 1083571 where
  t0 := Elkies28.K28Z037.datum082.translatedRoot
  t1 := Elkies28.K28Z037.datum083.translatedRoot
  t2 := Elkies28.K28Z037.datum084.translatedRoot
  exponent := Elkies28.K28Z037.datum082.exponent
  root0 := Elkies28.K28Z037.datum082.root
  root1 := Elkies28.K28Z037.datum083.root
  root2 := Elkies28.K28Z037.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84499, by decide⟩ ⟨84500, by decide⟩ ⟨84501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147777) = [(84499, 2), (84500, 2), (84501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum082 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum083 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum084 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum082 (mem422 Elkies28.K28Z037.datum082 hm0) ⟨84499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum083 (mem422 Elkies28.K28Z037.datum083 hm1) ⟨84500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum084 (mem422 Elkies28.K28Z037.datum084 hm2) ⟨84501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147777

namespace Row147778
local instance : Fact (Nat.Prime 1083601) := ⟨Elkies28.K28Z037.datum086.prime⟩
noncomputable def split : SplitData 1083601 where
  t0 := Elkies28.K28Z037.datum086.translatedRoot
  t1 := Elkies28.K28Z037.datum087.translatedRoot
  t2 := Elkies28.K28Z037.datum088.translatedRoot
  exponent := Elkies28.K28Z037.datum086.exponent
  root0 := Elkies28.K28Z037.datum086.root
  root1 := Elkies28.K28Z037.datum087.root
  root2 := Elkies28.K28Z037.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84503, by decide⟩ ⟨84504, by decide⟩ ⟨84505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147778) = [(84503, 2), (84504, 2), (84505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum086 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum087 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum088 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum086 (mem422 Elkies28.K28Z037.datum086 hm0) ⟨84503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum087 (mem422 Elkies28.K28Z037.datum087 hm1) ⟨84504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum088 (mem422 Elkies28.K28Z037.datum088 hm2) ⟨84505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147778

namespace Row147779
local instance : Fact (Nat.Prime 1083827) := ⟨Elkies28.K28Z037.datum094.prime⟩
noncomputable def split : SplitData 1083827 where
  t0 := Elkies28.K28Z037.datum094.translatedRoot
  t1 := Elkies28.K28Z037.datum095.translatedRoot
  t2 := Elkies28.K28Z037.datum096.translatedRoot
  exponent := Elkies28.K28Z037.datum094.exponent
  root0 := Elkies28.K28Z037.datum094.root
  root1 := Elkies28.K28Z037.datum095.root
  root2 := Elkies28.K28Z037.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84511, by decide⟩ ⟨84512, by decide⟩ ⟨84513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147779) = [(84511, 2), (84512, 2), (84513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum094 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum095 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum096 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum094 (mem422 Elkies28.K28Z037.datum094 hm0) ⟨84511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum095 (mem422 Elkies28.K28Z037.datum095 hm1) ⟨84512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum096 (mem422 Elkies28.K28Z037.datum096 hm2) ⟨84513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147779

namespace Row147780
local instance : Fact (Nat.Prime 1083899) := ⟨Elkies28.K28Z037.datum101.prime⟩
noncomputable def split : SplitData 1083899 where
  t0 := Elkies28.K28Z037.datum101.translatedRoot
  t1 := Elkies28.K28Z037.datum102.translatedRoot
  t2 := Elkies28.K28Z037.datum103.translatedRoot
  exponent := Elkies28.K28Z037.datum101.exponent
  root0 := Elkies28.K28Z037.datum101.root
  root1 := Elkies28.K28Z037.datum102.root
  root2 := Elkies28.K28Z037.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84518, by decide⟩ ⟨84519, by decide⟩ ⟨84520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147780) = [(84518, 2), (84519, 2), (84520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum101 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum102 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum103 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum101 (mem422 Elkies28.K28Z037.datum101 hm0) ⟨84518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum102 (mem422 Elkies28.K28Z037.datum102 hm1) ⟨84519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum103 (mem422 Elkies28.K28Z037.datum103 hm2) ⟨84520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147780

namespace Row147781
local instance : Fact (Nat.Prime 1083983) := ⟨Elkies28.K28Z037.datum108.prime⟩
noncomputable def split : SplitData 1083983 where
  t0 := Elkies28.K28Z037.datum108.translatedRoot
  t1 := Elkies28.K28Z037.datum109.translatedRoot
  t2 := Elkies28.K28Z037.datum110.translatedRoot
  exponent := Elkies28.K28Z037.datum108.exponent
  root0 := Elkies28.K28Z037.datum108.root
  root1 := Elkies28.K28Z037.datum109.root
  root2 := Elkies28.K28Z037.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84525, by decide⟩ ⟨84526, by decide⟩ ⟨84527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147781) = [(84525, 2), (84526, 2), (84527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum108 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum109 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum110 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum108 (mem422 Elkies28.K28Z037.datum108 hm0) ⟨84525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum109 (mem422 Elkies28.K28Z037.datum109 hm1) ⟨84526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum110 (mem422 Elkies28.K28Z037.datum110 hm2) ⟨84527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147781

namespace Row147782
local instance : Fact (Nat.Prime 1084157) := ⟨Elkies28.K28Z037.datum119.prime⟩
noncomputable def split : SplitData 1084157 where
  t0 := Elkies28.K28Z037.datum119.translatedRoot
  t1 := Elkies28.K28Z037.datum120.translatedRoot
  t2 := Elkies28.K28Z037.datum121.translatedRoot
  exponent := Elkies28.K28Z037.datum119.exponent
  root0 := Elkies28.K28Z037.datum119.root
  root1 := Elkies28.K28Z037.datum120.root
  root2 := Elkies28.K28Z037.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84536, by decide⟩ ⟨84537, by decide⟩ ⟨84538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147782) = [(84536, 2), (84537, 2), (84538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum119 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum120 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum121 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum119 (mem422 Elkies28.K28Z037.datum119 hm0) ⟨84536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum120 (mem422 Elkies28.K28Z037.datum120 hm1) ⟨84537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum121 (mem422 Elkies28.K28Z037.datum121 hm2) ⟨84538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147782

namespace Row147783
local instance : Fact (Nat.Prime 1084267) := ⟨Elkies28.K28Z037.datum127.prime⟩
noncomputable def split : SplitData 1084267 where
  t0 := Elkies28.K28Z037.datum127.translatedRoot
  t1 := Elkies28.K28Z037.datum128.translatedRoot
  t2 := Elkies28.K28Z037.datum129.translatedRoot
  exponent := Elkies28.K28Z037.datum127.exponent
  root0 := Elkies28.K28Z037.datum127.root
  root1 := Elkies28.K28Z037.datum128.root
  root2 := Elkies28.K28Z037.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84544, by decide⟩ ⟨84545, by decide⟩ ⟨84546, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147783) = [(84544, 2), (84545, 2), (84546, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum127 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum128 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum129 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum127 (mem422 Elkies28.K28Z037.datum127 hm0) ⟨84544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum128 (mem422 Elkies28.K28Z037.datum128 hm1) ⟨84545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum129 (mem422 Elkies28.K28Z037.datum129 hm2) ⟨84546, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147783

namespace Row147784
local instance : Fact (Nat.Prime 1084297) := ⟨Elkies28.K28Z037.datum130.prime⟩
noncomputable def split : SplitData 1084297 where
  t0 := Elkies28.K28Z037.datum130.translatedRoot
  t1 := Elkies28.K28Z037.datum131.translatedRoot
  t2 := Elkies28.K28Z037.datum132.translatedRoot
  exponent := Elkies28.K28Z037.datum130.exponent
  root0 := Elkies28.K28Z037.datum130.root
  root1 := Elkies28.K28Z037.datum131.root
  root2 := Elkies28.K28Z037.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84547, by decide⟩ ⟨84548, by decide⟩ ⟨84549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147784) = [(84547, 2), (84548, 2), (84549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum130 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum131 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum132 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum130 (mem422 Elkies28.K28Z037.datum130 hm0) ⟨84547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum131 (mem422 Elkies28.K28Z037.datum131 hm1) ⟨84548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum132 (mem422 Elkies28.K28Z037.datum132 hm2) ⟨84549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147784

namespace Row147785
local instance : Fact (Nat.Prime 1084373) := ⟨Elkies28.K28Z037.datum135.prime⟩
noncomputable def split : SplitData 1084373 where
  t0 := Elkies28.K28Z037.datum135.translatedRoot
  t1 := Elkies28.K28Z037.datum136.translatedRoot
  t2 := Elkies28.K28Z037.datum137.translatedRoot
  exponent := Elkies28.K28Z037.datum135.exponent
  root0 := Elkies28.K28Z037.datum135.root
  root1 := Elkies28.K28Z037.datum136.root
  root2 := Elkies28.K28Z037.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84552, by decide⟩ ⟨84553, by decide⟩ ⟨84554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147785) = [(84552, 2), (84553, 2), (84554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum135 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum136 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum137 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum135 (mem422 Elkies28.K28Z037.datum135 hm0) ⟨84552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum136 (mem422 Elkies28.K28Z037.datum136 hm1) ⟨84553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum137 (mem422 Elkies28.K28Z037.datum137 hm2) ⟨84554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147785

namespace Row147786
local instance : Fact (Nat.Prime 1084403) := ⟨Elkies28.K28Z037.datum138.prime⟩
noncomputable def split : SplitData 1084403 where
  t0 := Elkies28.K28Z037.datum138.translatedRoot
  t1 := Elkies28.K28Z037.datum139.translatedRoot
  t2 := Elkies28.K28Z037.datum140.translatedRoot
  exponent := Elkies28.K28Z037.datum138.exponent
  root0 := Elkies28.K28Z037.datum138.root
  root1 := Elkies28.K28Z037.datum139.root
  root2 := Elkies28.K28Z037.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84555, by decide⟩ ⟨84556, by decide⟩ ⟨84557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147786) = [(84555, 2), (84556, 2), (84557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum138 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum139 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum140 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum138 (mem422 Elkies28.K28Z037.datum138 hm0) ⟨84555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum139 (mem422 Elkies28.K28Z037.datum139 hm1) ⟨84556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum140 (mem422 Elkies28.K28Z037.datum140 hm2) ⟨84557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147786

namespace Row147787
local instance : Fact (Nat.Prime 1084423) := ⟨Elkies28.K28Z037.datum141.prime⟩
noncomputable def split : SplitData 1084423 where
  t0 := Elkies28.K28Z037.datum141.translatedRoot
  t1 := Elkies28.K28Z037.datum142.translatedRoot
  t2 := Elkies28.K28Z037.datum143.translatedRoot
  exponent := Elkies28.K28Z037.datum141.exponent
  root0 := Elkies28.K28Z037.datum141.root
  root1 := Elkies28.K28Z037.datum142.root
  root2 := Elkies28.K28Z037.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84558, by decide⟩ ⟨84559, by decide⟩ ⟨84560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147787) = [(84558, 2), (84559, 2), (84560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum141 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum142 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum143 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum141 (mem422 Elkies28.K28Z037.datum141 hm0) ⟨84558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum142 (mem422 Elkies28.K28Z037.datum142 hm1) ⟨84559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum143 (mem422 Elkies28.K28Z037.datum143 hm2) ⟨84560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147787

namespace Row147788
local instance : Fact (Nat.Prime 1084451) := ⟨Elkies28.K28Z037.datum145.prime⟩
noncomputable def split : SplitData 1084451 where
  t0 := Elkies28.K28Z037.datum145.translatedRoot
  t1 := Elkies28.K28Z037.datum146.translatedRoot
  t2 := Elkies28.K28Z037.datum147.translatedRoot
  exponent := Elkies28.K28Z037.datum145.exponent
  root0 := Elkies28.K28Z037.datum145.root
  root1 := Elkies28.K28Z037.datum146.root
  root2 := Elkies28.K28Z037.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84562, by decide⟩ ⟨84563, by decide⟩ ⟨84564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147788) = [(84562, 2), (84563, 2), (84564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum145 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum146 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum147 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum145 (mem422 Elkies28.K28Z037.datum145 hm0) ⟨84562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum146 (mem422 Elkies28.K28Z037.datum146 hm1) ⟨84563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum147 (mem422 Elkies28.K28Z037.datum147 hm2) ⟨84564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147788

namespace Row147789
local instance : Fact (Nat.Prime 1084471) := ⟨Elkies28.K28Z037.datum149.prime⟩
noncomputable def split : SplitData 1084471 where
  t0 := Elkies28.K28Z037.datum149.translatedRoot
  t1 := Elkies28.K28Z037.datum150.translatedRoot
  t2 := Elkies28.K28Z037.datum151.translatedRoot
  exponent := Elkies28.K28Z037.datum149.exponent
  root0 := Elkies28.K28Z037.datum149.root
  root1 := Elkies28.K28Z037.datum150.root
  root2 := Elkies28.K28Z037.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84566, by decide⟩ ⟨84567, by decide⟩ ⟨84568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147789) = [(84566, 2), (84567, 2), (84568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum149 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum150 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum151 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum149 (mem422 Elkies28.K28Z037.datum149 hm0) ⟨84566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum150 (mem422 Elkies28.K28Z037.datum150 hm1) ⟨84567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum151 (mem422 Elkies28.K28Z037.datum151 hm2) ⟨84568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147789

namespace Row147790
local instance : Fact (Nat.Prime 1084477) := ⟨Elkies28.K28Z037.datum152.prime⟩
noncomputable def split : SplitData 1084477 where
  t0 := Elkies28.K28Z037.datum152.translatedRoot
  t1 := Elkies28.K28Z037.datum153.translatedRoot
  t2 := Elkies28.K28Z037.datum154.translatedRoot
  exponent := Elkies28.K28Z037.datum152.exponent
  root0 := Elkies28.K28Z037.datum152.root
  root1 := Elkies28.K28Z037.datum153.root
  root2 := Elkies28.K28Z037.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84569, by decide⟩ ⟨84570, by decide⟩ ⟨84571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147790) = [(84569, 2), (84570, 2), (84571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum152 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum153 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum154 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum152 (mem422 Elkies28.K28Z037.datum152 hm0) ⟨84569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum153 (mem422 Elkies28.K28Z037.datum153 hm1) ⟨84570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum154 (mem422 Elkies28.K28Z037.datum154 hm2) ⟨84571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147790

namespace Row147791
local instance : Fact (Nat.Prime 1084613) := ⟨Elkies28.K28Z037.datum160.prime⟩
noncomputable def split : SplitData 1084613 where
  t0 := Elkies28.K28Z037.datum160.translatedRoot
  t1 := Elkies28.K28Z037.datum161.translatedRoot
  t2 := Elkies28.K28Z037.datum162.translatedRoot
  exponent := Elkies28.K28Z037.datum160.exponent
  root0 := Elkies28.K28Z037.datum160.root
  root1 := Elkies28.K28Z037.datum161.root
  root2 := Elkies28.K28Z037.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84577, by decide⟩ ⟨84578, by decide⟩ ⟨84579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147791) = [(84577, 2), (84578, 2), (84579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum160 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum161 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum162 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum160 (mem422 Elkies28.K28Z037.datum160 hm0) ⟨84577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum161 (mem422 Elkies28.K28Z037.datum161 hm1) ⟨84578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum162 (mem422 Elkies28.K28Z037.datum162 hm2) ⟨84579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147791

namespace Row147792
local instance : Fact (Nat.Prime 1084621) := ⟨Elkies28.K28Z037.datum163.prime⟩
noncomputable def split : SplitData 1084621 where
  t0 := Elkies28.K28Z037.datum163.translatedRoot
  t1 := Elkies28.K28Z037.datum164.translatedRoot
  t2 := Elkies28.K28Z037.datum165.translatedRoot
  exponent := Elkies28.K28Z037.datum163.exponent
  root0 := Elkies28.K28Z037.datum163.root
  root1 := Elkies28.K28Z037.datum164.root
  root2 := Elkies28.K28Z037.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84580, by decide⟩ ⟨84581, by decide⟩ ⟨84582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147792) = [(84580, 2), (84581, 2), (84582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum163 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum164 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum165 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum163 (mem422 Elkies28.K28Z037.datum163 hm0) ⟨84580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum164 (mem422 Elkies28.K28Z037.datum164 hm1) ⟨84581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum165 (mem422 Elkies28.K28Z037.datum165 hm2) ⟨84582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147792

namespace Row147793
local instance : Fact (Nat.Prime 1084711) := ⟨Elkies28.K28Z037.datum170.prime⟩
noncomputable def split : SplitData 1084711 where
  t0 := Elkies28.K28Z037.datum170.translatedRoot
  t1 := Elkies28.K28Z037.datum171.translatedRoot
  t2 := Elkies28.K28Z037.datum172.translatedRoot
  exponent := Elkies28.K28Z037.datum170.exponent
  root0 := Elkies28.K28Z037.datum170.root
  root1 := Elkies28.K28Z037.datum171.root
  root2 := Elkies28.K28Z037.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84587, by decide⟩ ⟨84588, by decide⟩ ⟨84589, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147793) = [(84587, 2), (84588, 2), (84589, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum170 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum171 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum172 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum170 (mem422 Elkies28.K28Z037.datum170 hm0) ⟨84587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum171 (mem422 Elkies28.K28Z037.datum171 hm1) ⟨84588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum172 (mem422 Elkies28.K28Z037.datum172 hm2) ⟨84589, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147793

namespace Row147794
local instance : Fact (Nat.Prime 1084771) := ⟨Elkies28.K28Z037.datum174.prime⟩
noncomputable def split : SplitData 1084771 where
  t0 := Elkies28.K28Z037.datum174.translatedRoot
  t1 := Elkies28.K28Z037.datum175.translatedRoot
  t2 := Elkies28.K28Z037.datum176.translatedRoot
  exponent := Elkies28.K28Z037.datum174.exponent
  root0 := Elkies28.K28Z037.datum174.root
  root1 := Elkies28.K28Z037.datum175.root
  root2 := Elkies28.K28Z037.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84591, by decide⟩ ⟨84592, by decide⟩ ⟨84593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147794) = [(84591, 2), (84592, 2), (84593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum174 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum175 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum176 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum174 (mem422 Elkies28.K28Z037.datum174 hm0) ⟨84591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum175 (mem422 Elkies28.K28Z037.datum175 hm1) ⟨84592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum176 (mem422 Elkies28.K28Z037.datum176 hm2) ⟨84593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147794

namespace Row147795
local instance : Fact (Nat.Prime 1084829) := ⟨Elkies28.K28Z037.datum180.prime⟩
noncomputable def split : SplitData 1084829 where
  t0 := Elkies28.K28Z037.datum180.translatedRoot
  t1 := Elkies28.K28Z037.datum181.translatedRoot
  t2 := Elkies28.K28Z037.datum182.translatedRoot
  exponent := Elkies28.K28Z037.datum180.exponent
  root0 := Elkies28.K28Z037.datum180.root
  root1 := Elkies28.K28Z037.datum181.root
  root2 := Elkies28.K28Z037.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84597, by decide⟩ ⟨84598, by decide⟩ ⟨84599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147795) = [(84597, 2), (84598, 2), (84599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum180 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum181 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum182 ∈ Elkies28.K28C422.rawData := by simp [Elkies28.K28C422.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum180 (mem422 Elkies28.K28Z037.datum180 hm0) ⟨84597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum181 (mem422 Elkies28.K28Z037.datum181 hm1) ⟨84598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum182 (mem422 Elkies28.K28Z037.datum182 hm2) ⟨84599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147795

namespace Row147796
local instance : Fact (Nat.Prime 1084943) := ⟨Elkies28.K28Z037.datum187.prime⟩
noncomputable def split : SplitData 1084943 where
  t0 := Elkies28.K28Z037.datum187.translatedRoot
  t1 := Elkies28.K28Z037.datum188.translatedRoot
  t2 := Elkies28.K28Z037.datum189.translatedRoot
  exponent := Elkies28.K28Z037.datum187.exponent
  root0 := Elkies28.K28Z037.datum187.root
  root1 := Elkies28.K28Z037.datum188.root
  root2 := Elkies28.K28Z037.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84604, by decide⟩ ⟨84605, by decide⟩ ⟨84606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147796) = [(84604, 2), (84605, 2), (84606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum187 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum188 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum189 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum187 (mem423 Elkies28.K28Z037.datum187 hm0) ⟨84604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum188 (mem423 Elkies28.K28Z037.datum188 hm1) ⟨84605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum189 (mem423 Elkies28.K28Z037.datum189 hm2) ⟨84606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147796

namespace Row147797
local instance : Fact (Nat.Prime 1084981) := ⟨Elkies28.K28Z037.datum191.prime⟩
noncomputable def split : SplitData 1084981 where
  t0 := Elkies28.K28Z037.datum191.translatedRoot
  t1 := Elkies28.K28Z037.datum192.translatedRoot
  t2 := Elkies28.K28Z037.datum193.translatedRoot
  exponent := Elkies28.K28Z037.datum191.exponent
  root0 := Elkies28.K28Z037.datum191.root
  root1 := Elkies28.K28Z037.datum192.root
  root2 := Elkies28.K28Z037.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84608, by decide⟩ ⟨84609, by decide⟩ ⟨84610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147797) = [(84608, 2), (84609, 2), (84610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum191 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum192 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum193 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum191 (mem423 Elkies28.K28Z037.datum191 hm0) ⟨84608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum192 (mem423 Elkies28.K28Z037.datum192 hm1) ⟨84609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum193 (mem423 Elkies28.K28Z037.datum193 hm2) ⟨84610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147797

namespace Row147798
local instance : Fact (Nat.Prime 1085141) := ⟨Elkies28.K28Z037.datum204.prime⟩
noncomputable def split : SplitData 1085141 where
  t0 := Elkies28.K28Z037.datum204.translatedRoot
  t1 := Elkies28.K28Z037.datum205.translatedRoot
  t2 := Elkies28.K28Z037.datum206.translatedRoot
  exponent := Elkies28.K28Z037.datum204.exponent
  root0 := Elkies28.K28Z037.datum204.root
  root1 := Elkies28.K28Z037.datum205.root
  root2 := Elkies28.K28Z037.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84621, by decide⟩ ⟨84622, by decide⟩ ⟨84623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147798) = [(84621, 2), (84622, 2), (84623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum204 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum205 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum206 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum204 (mem423 Elkies28.K28Z037.datum204 hm0) ⟨84621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum205 (mem423 Elkies28.K28Z037.datum205 hm1) ⟨84622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum206 (mem423 Elkies28.K28Z037.datum206 hm2) ⟨84623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147798

namespace Row147799
local instance : Fact (Nat.Prime 1085269) := ⟨Elkies28.K28Z037.datum210.prime⟩
noncomputable def split : SplitData 1085269 where
  t0 := Elkies28.K28Z037.datum210.translatedRoot
  t1 := Elkies28.K28Z037.datum211.translatedRoot
  t2 := Elkies28.K28Z037.datum212.translatedRoot
  exponent := Elkies28.K28Z037.datum210.exponent
  root0 := Elkies28.K28Z037.datum210.root
  root1 := Elkies28.K28Z037.datum211.root
  root2 := Elkies28.K28Z037.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84627, by decide⟩ ⟨84628, by decide⟩ ⟨84629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147799) = [(84627, 2), (84628, 2), (84629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum210 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum211 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum212 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum210 (mem423 Elkies28.K28Z037.datum210 hm0) ⟨84627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum211 (mem423 Elkies28.K28Z037.datum211 hm1) ⟨84628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum212 (mem423 Elkies28.K28Z037.datum212 hm2) ⟨84629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147799

namespace Row147800
local instance : Fact (Nat.Prime 1085353) := ⟨Elkies28.K28Z037.datum213.prime⟩
noncomputable def split : SplitData 1085353 where
  t0 := Elkies28.K28Z037.datum213.translatedRoot
  t1 := Elkies28.K28Z037.datum214.translatedRoot
  t2 := Elkies28.K28Z037.datum215.translatedRoot
  exponent := Elkies28.K28Z037.datum213.exponent
  root0 := Elkies28.K28Z037.datum213.root
  root1 := Elkies28.K28Z037.datum214.root
  root2 := Elkies28.K28Z037.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84630, by decide⟩ ⟨84631, by decide⟩ ⟨84632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147800) = [(84630, 2), (84631, 2), (84632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum213 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum214 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum215 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum213 (mem423 Elkies28.K28Z037.datum213 hm0) ⟨84630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum214 (mem423 Elkies28.K28Z037.datum214 hm1) ⟨84631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum215 (mem423 Elkies28.K28Z037.datum215 hm2) ⟨84632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147800

namespace Row147801
local instance : Fact (Nat.Prime 1085389) := ⟨Elkies28.K28Z037.datum217.prime⟩
noncomputable def split : SplitData 1085389 where
  t0 := Elkies28.K28Z037.datum217.translatedRoot
  t1 := Elkies28.K28Z037.datum218.translatedRoot
  t2 := Elkies28.K28Z037.datum219.translatedRoot
  exponent := Elkies28.K28Z037.datum217.exponent
  root0 := Elkies28.K28Z037.datum217.root
  root1 := Elkies28.K28Z037.datum218.root
  root2 := Elkies28.K28Z037.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84634, by decide⟩ ⟨84635, by decide⟩ ⟨84636, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147801) = [(84634, 2), (84635, 2), (84636, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum217 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum218 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum219 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum217 (mem423 Elkies28.K28Z037.datum217 hm0) ⟨84634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum218 (mem423 Elkies28.K28Z037.datum218 hm1) ⟨84635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum219 (mem423 Elkies28.K28Z037.datum219 hm2) ⟨84636, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147801

namespace Row147802
local instance : Fact (Nat.Prime 1085429) := ⟨Elkies28.K28Z037.datum221.prime⟩
noncomputable def split : SplitData 1085429 where
  t0 := Elkies28.K28Z037.datum221.translatedRoot
  t1 := Elkies28.K28Z037.datum222.translatedRoot
  t2 := Elkies28.K28Z037.datum223.translatedRoot
  exponent := Elkies28.K28Z037.datum221.exponent
  root0 := Elkies28.K28Z037.datum221.root
  root1 := Elkies28.K28Z037.datum222.root
  root2 := Elkies28.K28Z037.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84638, by decide⟩ ⟨84639, by decide⟩ ⟨84640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147802) = [(84638, 2), (84639, 2), (84640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum221 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum222 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum223 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum221 (mem423 Elkies28.K28Z037.datum221 hm0) ⟨84638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum222 (mem423 Elkies28.K28Z037.datum222 hm1) ⟨84639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum223 (mem423 Elkies28.K28Z037.datum223 hm2) ⟨84640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147802

namespace Row147803
local instance : Fact (Nat.Prime 1085587) := ⟨Elkies28.K28Z037.datum229.prime⟩
noncomputable def split : SplitData 1085587 where
  t0 := Elkies28.K28Z037.datum229.translatedRoot
  t1 := Elkies28.K28Z037.datum230.translatedRoot
  t2 := Elkies28.K28Z037.datum231.translatedRoot
  exponent := Elkies28.K28Z037.datum229.exponent
  root0 := Elkies28.K28Z037.datum229.root
  root1 := Elkies28.K28Z037.datum230.root
  root2 := Elkies28.K28Z037.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84646, by decide⟩ ⟨84647, by decide⟩ ⟨84648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147803) = [(84646, 2), (84647, 2), (84648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum229 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum230 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum231 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum229 (mem423 Elkies28.K28Z037.datum229 hm0) ⟨84646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum230 (mem423 Elkies28.K28Z037.datum230 hm1) ⟨84647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum231 (mem423 Elkies28.K28Z037.datum231 hm2) ⟨84648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147803

namespace Row147804
local instance : Fact (Nat.Prime 1085663) := ⟨Elkies28.K28Z037.datum235.prime⟩
noncomputable def split : SplitData 1085663 where
  t0 := Elkies28.K28Z037.datum235.translatedRoot
  t1 := Elkies28.K28Z037.datum236.translatedRoot
  t2 := Elkies28.K28Z037.datum237.translatedRoot
  exponent := Elkies28.K28Z037.datum235.exponent
  root0 := Elkies28.K28Z037.datum235.root
  root1 := Elkies28.K28Z037.datum236.root
  root2 := Elkies28.K28Z037.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84652, by decide⟩ ⟨84653, by decide⟩ ⟨84654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147804) = [(84652, 2), (84653, 2), (84654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum235 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum236 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum237 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum235 (mem423 Elkies28.K28Z037.datum235 hm0) ⟨84652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum236 (mem423 Elkies28.K28Z037.datum236 hm1) ⟨84653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum237 (mem423 Elkies28.K28Z037.datum237 hm2) ⟨84654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147804

namespace Row147805
local instance : Fact (Nat.Prime 1085767) := ⟨Elkies28.K28Z037.datum243.prime⟩
noncomputable def split : SplitData 1085767 where
  t0 := Elkies28.K28Z037.datum243.translatedRoot
  t1 := Elkies28.K28Z037.datum244.translatedRoot
  t2 := Elkies28.K28Z037.datum245.translatedRoot
  exponent := Elkies28.K28Z037.datum243.exponent
  root0 := Elkies28.K28Z037.datum243.root
  root1 := Elkies28.K28Z037.datum244.root
  root2 := Elkies28.K28Z037.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84660, by decide⟩ ⟨84661, by decide⟩ ⟨84662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147805) = [(84660, 2), (84661, 2), (84662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum243 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum244 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum245 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum243 (mem423 Elkies28.K28Z037.datum243 hm0) ⟨84660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum244 (mem423 Elkies28.K28Z037.datum244 hm1) ⟨84661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum245 (mem423 Elkies28.K28Z037.datum245 hm2) ⟨84662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147805

namespace Row147806
local instance : Fact (Nat.Prime 1085779) := ⟨Elkies28.K28Z037.datum247.prime⟩
noncomputable def split : SplitData 1085779 where
  t0 := Elkies28.K28Z037.datum247.translatedRoot
  t1 := Elkies28.K28Z037.datum248.translatedRoot
  t2 := Elkies28.K28Z037.datum249.translatedRoot
  exponent := Elkies28.K28Z037.datum247.exponent
  root0 := Elkies28.K28Z037.datum247.root
  root1 := Elkies28.K28Z037.datum248.root
  root2 := Elkies28.K28Z037.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84664, by decide⟩ ⟨84665, by decide⟩ ⟨84666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147806) = [(84664, 2), (84665, 2), (84666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum247 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum248 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum249 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum247 (mem423 Elkies28.K28Z037.datum247 hm0) ⟨84664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum248 (mem423 Elkies28.K28Z037.datum248 hm1) ⟨84665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum249 (mem423 Elkies28.K28Z037.datum249 hm2) ⟨84666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147806

namespace Row147807
local instance : Fact (Nat.Prime 1085971) := ⟨Elkies28.K28Z037.datum259.prime⟩
noncomputable def split : SplitData 1085971 where
  t0 := Elkies28.K28Z037.datum259.translatedRoot
  t1 := Elkies28.K28Z037.datum260.translatedRoot
  t2 := Elkies28.K28Z037.datum261.translatedRoot
  exponent := Elkies28.K28Z037.datum259.exponent
  root0 := Elkies28.K28Z037.datum259.root
  root1 := Elkies28.K28Z037.datum260.root
  root2 := Elkies28.K28Z037.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84676, by decide⟩ ⟨84677, by decide⟩ ⟨84678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147807) = [(84676, 2), (84677, 2), (84678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum259 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum260 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum261 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum259 (mem423 Elkies28.K28Z037.datum259 hm0) ⟨84676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum260 (mem423 Elkies28.K28Z037.datum260 hm1) ⟨84677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum261 (mem423 Elkies28.K28Z037.datum261 hm2) ⟨84678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147807

namespace Row147808
local instance : Fact (Nat.Prime 1086031) := ⟨Elkies28.K28Z037.datum263.prime⟩
noncomputable def split : SplitData 1086031 where
  t0 := Elkies28.K28Z037.datum263.translatedRoot
  t1 := Elkies28.K28Z037.datum264.translatedRoot
  t2 := Elkies28.K28Z037.datum265.translatedRoot
  exponent := Elkies28.K28Z037.datum263.exponent
  root0 := Elkies28.K28Z037.datum263.root
  root1 := Elkies28.K28Z037.datum264.root
  root2 := Elkies28.K28Z037.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84680, by decide⟩ ⟨84681, by decide⟩ ⟨84682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147808) = [(84680, 2), (84681, 2), (84682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum263 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum264 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum265 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum263 (mem423 Elkies28.K28Z037.datum263 hm0) ⟨84680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum264 (mem423 Elkies28.K28Z037.datum264 hm1) ⟨84681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum265 (mem423 Elkies28.K28Z037.datum265 hm2) ⟨84682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147808

namespace Row147809
local instance : Fact (Nat.Prime 1086047) := ⟨Elkies28.K28Z037.datum266.prime⟩
noncomputable def split : SplitData 1086047 where
  t0 := Elkies28.K28Z037.datum266.translatedRoot
  t1 := Elkies28.K28Z037.datum267.translatedRoot
  t2 := Elkies28.K28Z037.datum268.translatedRoot
  exponent := Elkies28.K28Z037.datum266.exponent
  root0 := Elkies28.K28Z037.datum266.root
  root1 := Elkies28.K28Z037.datum267.root
  root2 := Elkies28.K28Z037.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84683, by decide⟩ ⟨84684, by decide⟩ ⟨84685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147809) = [(84683, 2), (84684, 2), (84685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum266 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum267 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum268 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum266 (mem423 Elkies28.K28Z037.datum266 hm0) ⟨84683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum267 (mem423 Elkies28.K28Z037.datum267 hm1) ⟨84684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum268 (mem423 Elkies28.K28Z037.datum268 hm2) ⟨84685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147809

namespace Row147810
local instance : Fact (Nat.Prime 1086203) := ⟨Elkies28.K28Z037.datum279.prime⟩
noncomputable def split : SplitData 1086203 where
  t0 := Elkies28.K28Z037.datum279.translatedRoot
  t1 := Elkies28.K28Z037.datum280.translatedRoot
  t2 := Elkies28.K28Z037.datum281.translatedRoot
  exponent := Elkies28.K28Z037.datum279.exponent
  root0 := Elkies28.K28Z037.datum279.root
  root1 := Elkies28.K28Z037.datum280.root
  root2 := Elkies28.K28Z037.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84696, by decide⟩ ⟨84697, by decide⟩ ⟨84698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147810) = [(84696, 2), (84697, 2), (84698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum279 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum280 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum281 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum279 (mem423 Elkies28.K28Z037.datum279 hm0) ⟨84696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum280 (mem423 Elkies28.K28Z037.datum280 hm1) ⟨84697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum281 (mem423 Elkies28.K28Z037.datum281 hm2) ⟨84698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147810

namespace Row147811
local instance : Fact (Nat.Prime 1086257) := ⟨Elkies28.K28Z037.datum283.prime⟩
noncomputable def split : SplitData 1086257 where
  t0 := Elkies28.K28Z037.datum283.translatedRoot
  t1 := Elkies28.K28Z037.datum284.translatedRoot
  t2 := Elkies28.K28Z037.datum285.translatedRoot
  exponent := Elkies28.K28Z037.datum283.exponent
  root0 := Elkies28.K28Z037.datum283.root
  root1 := Elkies28.K28Z037.datum284.root
  root2 := Elkies28.K28Z037.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84700, by decide⟩ ⟨84701, by decide⟩ ⟨84702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147811) = [(84700, 2), (84701, 2), (84702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum283 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum284 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum285 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum283 (mem423 Elkies28.K28Z037.datum283 hm0) ⟨84700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum284 (mem423 Elkies28.K28Z037.datum284 hm1) ⟨84701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum285 (mem423 Elkies28.K28Z037.datum285 hm2) ⟨84702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147811

namespace Row147812
local instance : Fact (Nat.Prime 1086353) := ⟨Elkies28.K28Z037.datum291.prime⟩
noncomputable def split : SplitData 1086353 where
  t0 := Elkies28.K28Z037.datum291.translatedRoot
  t1 := Elkies28.K28Z037.datum292.translatedRoot
  t2 := Elkies28.K28Z037.datum293.translatedRoot
  exponent := Elkies28.K28Z037.datum291.exponent
  root0 := Elkies28.K28Z037.datum291.root
  root1 := Elkies28.K28Z037.datum292.root
  root2 := Elkies28.K28Z037.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84708, by decide⟩ ⟨84709, by decide⟩ ⟨84710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147812) = [(84708, 2), (84709, 2), (84710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum291 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum292 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum293 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum291 (mem423 Elkies28.K28Z037.datum291 hm0) ⟨84708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum292 (mem423 Elkies28.K28Z037.datum292 hm1) ⟨84709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum293 (mem423 Elkies28.K28Z037.datum293 hm2) ⟨84710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147812

namespace Row147813
local instance : Fact (Nat.Prime 1086361) := ⟨Elkies28.K28Z037.datum294.prime⟩
noncomputable def split : SplitData 1086361 where
  t0 := Elkies28.K28Z037.datum294.translatedRoot
  t1 := Elkies28.K28Z037.datum295.translatedRoot
  t2 := Elkies28.K28Z037.datum296.translatedRoot
  exponent := Elkies28.K28Z037.datum294.exponent
  root0 := Elkies28.K28Z037.datum294.root
  root1 := Elkies28.K28Z037.datum295.root
  root2 := Elkies28.K28Z037.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84711, by decide⟩ ⟨84712, by decide⟩ ⟨84713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147813) = [(84711, 2), (84712, 2), (84713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum294 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum295 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum296 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum294 (mem423 Elkies28.K28Z037.datum294 hm0) ⟨84711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum295 (mem423 Elkies28.K28Z037.datum295 hm1) ⟨84712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum296 (mem423 Elkies28.K28Z037.datum296 hm2) ⟨84713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147813

namespace Row147814
local instance : Fact (Nat.Prime 1086433) := ⟨Elkies28.K28Z037.datum299.prime⟩
noncomputable def split : SplitData 1086433 where
  t0 := Elkies28.K28Z037.datum299.translatedRoot
  t1 := Elkies28.K28Z037.datum300.translatedRoot
  t2 := Elkies28.K28Z037.datum301.translatedRoot
  exponent := Elkies28.K28Z037.datum299.exponent
  root0 := Elkies28.K28Z037.datum299.root
  root1 := Elkies28.K28Z037.datum300.root
  root2 := Elkies28.K28Z037.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84716, by decide⟩ ⟨84717, by decide⟩ ⟨84718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147814) = [(84716, 2), (84717, 2), (84718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum299 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum300 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum301 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum299 (mem423 Elkies28.K28Z037.datum299 hm0) ⟨84716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum300 (mem423 Elkies28.K28Z037.datum300 hm1) ⟨84717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum301 (mem423 Elkies28.K28Z037.datum301 hm2) ⟨84718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147814

namespace Row147815
local instance : Fact (Nat.Prime 1086509) := ⟨Elkies28.K28Z037.datum305.prime⟩
noncomputable def split : SplitData 1086509 where
  t0 := Elkies28.K28Z037.datum305.translatedRoot
  t1 := Elkies28.K28Z037.datum306.translatedRoot
  t2 := Elkies28.K28Z037.datum307.translatedRoot
  exponent := Elkies28.K28Z037.datum305.exponent
  root0 := Elkies28.K28Z037.datum305.root
  root1 := Elkies28.K28Z037.datum306.root
  root2 := Elkies28.K28Z037.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84722, by decide⟩ ⟨84723, by decide⟩ ⟨84724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147815) = [(84722, 2), (84723, 2), (84724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum305 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum306 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum307 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum305 (mem423 Elkies28.K28Z037.datum305 hm0) ⟨84722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum306 (mem423 Elkies28.K28Z037.datum306 hm1) ⟨84723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum307 (mem423 Elkies28.K28Z037.datum307 hm2) ⟨84724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147815

namespace Row147816
local instance : Fact (Nat.Prime 1086511) := ⟨Elkies28.K28Z037.datum308.prime⟩
noncomputable def split : SplitData 1086511 where
  t0 := Elkies28.K28Z037.datum308.translatedRoot
  t1 := Elkies28.K28Z037.datum309.translatedRoot
  t2 := Elkies28.K28Z037.datum310.translatedRoot
  exponent := Elkies28.K28Z037.datum308.exponent
  root0 := Elkies28.K28Z037.datum308.root
  root1 := Elkies28.K28Z037.datum309.root
  root2 := Elkies28.K28Z037.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84725, by decide⟩ ⟨84726, by decide⟩ ⟨84727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147816) = [(84725, 2), (84726, 2), (84727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum308 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum309 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum310 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum308 (mem423 Elkies28.K28Z037.datum308 hm0) ⟨84725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum309 (mem423 Elkies28.K28Z037.datum309 hm1) ⟨84726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum310 (mem423 Elkies28.K28Z037.datum310 hm2) ⟨84727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147816

namespace Row147817
local instance : Fact (Nat.Prime 1086523) := ⟨Elkies28.K28Z037.datum311.prime⟩
noncomputable def split : SplitData 1086523 where
  t0 := Elkies28.K28Z037.datum311.translatedRoot
  t1 := Elkies28.K28Z037.datum312.translatedRoot
  t2 := Elkies28.K28Z037.datum313.translatedRoot
  exponent := Elkies28.K28Z037.datum311.exponent
  root0 := Elkies28.K28Z037.datum311.root
  root1 := Elkies28.K28Z037.datum312.root
  root2 := Elkies28.K28Z037.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84728, by decide⟩ ⟨84729, by decide⟩ ⟨84730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147817) = [(84728, 2), (84729, 2), (84730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum311 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum312 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum313 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum311 (mem423 Elkies28.K28Z037.datum311 hm0) ⟨84728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum312 (mem423 Elkies28.K28Z037.datum312 hm1) ⟨84729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum313 (mem423 Elkies28.K28Z037.datum313 hm2) ⟨84730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147817

namespace Row147818
local instance : Fact (Nat.Prime 1086529) := ⟨Elkies28.K28Z037.datum314.prime⟩
noncomputable def split : SplitData 1086529 where
  t0 := Elkies28.K28Z037.datum314.translatedRoot
  t1 := Elkies28.K28Z037.datum315.translatedRoot
  t2 := Elkies28.K28Z037.datum316.translatedRoot
  exponent := Elkies28.K28Z037.datum314.exponent
  root0 := Elkies28.K28Z037.datum314.root
  root1 := Elkies28.K28Z037.datum315.root
  root2 := Elkies28.K28Z037.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84731, by decide⟩ ⟨84732, by decide⟩ ⟨84733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147818) = [(84731, 2), (84732, 2), (84733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum314 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum315 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum316 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum314 (mem423 Elkies28.K28Z037.datum314 hm0) ⟨84731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum315 (mem423 Elkies28.K28Z037.datum315 hm1) ⟨84732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum316 (mem423 Elkies28.K28Z037.datum316 hm2) ⟨84733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147818

namespace Row147819
local instance : Fact (Nat.Prime 1086607) := ⟨Elkies28.K28Z037.datum320.prime⟩
noncomputable def split : SplitData 1086607 where
  t0 := Elkies28.K28Z037.datum320.translatedRoot
  t1 := Elkies28.K28Z037.datum321.translatedRoot
  t2 := Elkies28.K28Z037.datum322.translatedRoot
  exponent := Elkies28.K28Z037.datum320.exponent
  root0 := Elkies28.K28Z037.datum320.root
  root1 := Elkies28.K28Z037.datum321.root
  root2 := Elkies28.K28Z037.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84737, by decide⟩ ⟨84738, by decide⟩ ⟨84739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147819) = [(84737, 2), (84738, 2), (84739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum320 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum321 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum322 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum320 (mem423 Elkies28.K28Z037.datum320 hm0) ⟨84737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum321 (mem423 Elkies28.K28Z037.datum321 hm1) ⟨84738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum322 (mem423 Elkies28.K28Z037.datum322 hm2) ⟨84739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147819

namespace Row147820
local instance : Fact (Nat.Prime 1086641) := ⟨Elkies28.K28Z037.datum324.prime⟩
noncomputable def split : SplitData 1086641 where
  t0 := Elkies28.K28Z037.datum324.translatedRoot
  t1 := Elkies28.K28Z037.datum325.translatedRoot
  t2 := Elkies28.K28Z037.datum326.translatedRoot
  exponent := Elkies28.K28Z037.datum324.exponent
  root0 := Elkies28.K28Z037.datum324.root
  root1 := Elkies28.K28Z037.datum325.root
  root2 := Elkies28.K28Z037.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84741, by decide⟩ ⟨84742, by decide⟩ ⟨84743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147820) = [(84741, 2), (84742, 2), (84743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum324 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum325 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum326 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum324 (mem423 Elkies28.K28Z037.datum324 hm0) ⟨84741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum325 (mem423 Elkies28.K28Z037.datum325 hm1) ⟨84742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum326 (mem423 Elkies28.K28Z037.datum326 hm2) ⟨84743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147820

namespace Row147821
local instance : Fact (Nat.Prime 1086763) := ⟨Elkies28.K28Z037.datum330.prime⟩
noncomputable def split : SplitData 1086763 where
  t0 := Elkies28.K28Z037.datum330.translatedRoot
  t1 := Elkies28.K28Z037.datum331.translatedRoot
  t2 := Elkies28.K28Z037.datum332.translatedRoot
  exponent := Elkies28.K28Z037.datum330.exponent
  root0 := Elkies28.K28Z037.datum330.root
  root1 := Elkies28.K28Z037.datum331.root
  root2 := Elkies28.K28Z037.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84747, by decide⟩ ⟨84748, by decide⟩ ⟨84749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147821) = [(84747, 2), (84748, 2), (84749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum330 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum331 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum332 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum330 (mem423 Elkies28.K28Z037.datum330 hm0) ⟨84747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum331 (mem423 Elkies28.K28Z037.datum331 hm1) ⟨84748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum332 (mem423 Elkies28.K28Z037.datum332 hm2) ⟨84749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147821

namespace Row147822
local instance : Fact (Nat.Prime 1086817) := ⟨Elkies28.K28Z037.datum336.prime⟩
noncomputable def split : SplitData 1086817 where
  t0 := Elkies28.K28Z037.datum336.translatedRoot
  t1 := Elkies28.K28Z037.datum337.translatedRoot
  t2 := Elkies28.K28Z037.datum338.translatedRoot
  exponent := Elkies28.K28Z037.datum336.exponent
  root0 := Elkies28.K28Z037.datum336.root
  root1 := Elkies28.K28Z037.datum337.root
  root2 := Elkies28.K28Z037.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84753, by decide⟩ ⟨84754, by decide⟩ ⟨84755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147822) = [(84753, 2), (84754, 2), (84755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum336 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum337 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum338 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum336 (mem423 Elkies28.K28Z037.datum336 hm0) ⟨84753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum337 (mem423 Elkies28.K28Z037.datum337 hm1) ⟨84754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum338 (mem423 Elkies28.K28Z037.datum338 hm2) ⟨84755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147822

namespace Row147823
local instance : Fact (Nat.Prime 1086937) := ⟨Elkies28.K28Z037.datum345.prime⟩
noncomputable def split : SplitData 1086937 where
  t0 := Elkies28.K28Z037.datum345.translatedRoot
  t1 := Elkies28.K28Z037.datum346.translatedRoot
  t2 := Elkies28.K28Z037.datum347.translatedRoot
  exponent := Elkies28.K28Z037.datum345.exponent
  root0 := Elkies28.K28Z037.datum345.root
  root1 := Elkies28.K28Z037.datum346.root
  root2 := Elkies28.K28Z037.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84762, by decide⟩ ⟨84763, by decide⟩ ⟨84764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147823) = [(84762, 2), (84763, 2), (84764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum345 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum346 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum347 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum345 (mem423 Elkies28.K28Z037.datum345 hm0) ⟨84762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum346 (mem423 Elkies28.K28Z037.datum346 hm1) ⟨84763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum347 (mem423 Elkies28.K28Z037.datum347 hm2) ⟨84764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147823

namespace Row147824
local instance : Fact (Nat.Prime 1086989) := ⟨Elkies28.K28Z037.datum348.prime⟩
noncomputable def split : SplitData 1086989 where
  t0 := Elkies28.K28Z037.datum348.translatedRoot
  t1 := Elkies28.K28Z037.datum349.translatedRoot
  t2 := Elkies28.K28Z037.datum350.translatedRoot
  exponent := Elkies28.K28Z037.datum348.exponent
  root0 := Elkies28.K28Z037.datum348.root
  root1 := Elkies28.K28Z037.datum349.root
  root2 := Elkies28.K28Z037.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84765, by decide⟩ ⟨84766, by decide⟩ ⟨84767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147824) = [(84765, 2), (84766, 2), (84767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum348 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum349 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum350 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum348 (mem423 Elkies28.K28Z037.datum348 hm0) ⟨84765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum349 (mem423 Elkies28.K28Z037.datum349 hm1) ⟨84766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum350 (mem423 Elkies28.K28Z037.datum350 hm2) ⟨84767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147824

namespace Row147825
local instance : Fact (Nat.Prime 1087241) := ⟨Elkies28.K28Z037.datum356.prime⟩
noncomputable def split : SplitData 1087241 where
  t0 := Elkies28.K28Z037.datum356.translatedRoot
  t1 := Elkies28.K28Z037.datum357.translatedRoot
  t2 := Elkies28.K28Z037.datum358.translatedRoot
  exponent := Elkies28.K28Z037.datum356.exponent
  root0 := Elkies28.K28Z037.datum356.root
  root1 := Elkies28.K28Z037.datum357.root
  root2 := Elkies28.K28Z037.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84773, by decide⟩ ⟨84774, by decide⟩ ⟨84775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147825) = [(84773, 2), (84774, 2), (84775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum356 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum357 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum358 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum356 (mem423 Elkies28.K28Z037.datum356 hm0) ⟨84773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum357 (mem423 Elkies28.K28Z037.datum357 hm1) ⟨84774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum358 (mem423 Elkies28.K28Z037.datum358 hm2) ⟨84775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147825

namespace Row147826
local instance : Fact (Nat.Prime 1087309) := ⟨Elkies28.K28Z037.datum363.prime⟩
noncomputable def split : SplitData 1087309 where
  t0 := Elkies28.K28Z037.datum363.translatedRoot
  t1 := Elkies28.K28Z037.datum364.translatedRoot
  t2 := Elkies28.K28Z037.datum365.translatedRoot
  exponent := Elkies28.K28Z037.datum363.exponent
  root0 := Elkies28.K28Z037.datum363.root
  root1 := Elkies28.K28Z037.datum364.root
  root2 := Elkies28.K28Z037.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84780, by decide⟩ ⟨84781, by decide⟩ ⟨84782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147826) = [(84780, 2), (84781, 2), (84782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum363 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum364 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum365 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum363 (mem423 Elkies28.K28Z037.datum363 hm0) ⟨84780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum364 (mem423 Elkies28.K28Z037.datum364 hm1) ⟨84781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum365 (mem423 Elkies28.K28Z037.datum365 hm2) ⟨84782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147826

namespace Row147827
local instance : Fact (Nat.Prime 1087519) := ⟨Elkies28.K28Z037.datum374.prime⟩
noncomputable def split : SplitData 1087519 where
  t0 := Elkies28.K28Z037.datum374.translatedRoot
  t1 := Elkies28.K28Z037.datum375.translatedRoot
  t2 := Elkies28.K28Z037.datum376.translatedRoot
  exponent := Elkies28.K28Z037.datum374.exponent
  root0 := Elkies28.K28Z037.datum374.root
  root1 := Elkies28.K28Z037.datum375.root
  root2 := Elkies28.K28Z037.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84791, by decide⟩ ⟨84792, by decide⟩ ⟨84793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147827) = [(84791, 2), (84792, 2), (84793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum374 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum375 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum376 ∈ Elkies28.K28C423.rawData := by simp [Elkies28.K28C423.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum374 (mem423 Elkies28.K28Z037.datum374 hm0) ⟨84791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum375 (mem423 Elkies28.K28Z037.datum375 hm1) ⟨84792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum376 (mem423 Elkies28.K28Z037.datum376 hm2) ⟨84793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147827

namespace Row147828
local instance : Fact (Nat.Prime 1087729) := ⟨Elkies28.K28Z037.datum384.prime⟩
noncomputable def split : SplitData 1087729 where
  t0 := Elkies28.K28Z037.datum384.translatedRoot
  t1 := Elkies28.K28Z037.datum385.translatedRoot
  t2 := Elkies28.K28Z037.datum386.translatedRoot
  exponent := Elkies28.K28Z037.datum384.exponent
  root0 := Elkies28.K28Z037.datum384.root
  root1 := Elkies28.K28Z037.datum385.root
  root2 := Elkies28.K28Z037.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84801, by decide⟩ ⟨84802, by decide⟩ ⟨84803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147828) = [(84801, 2), (84802, 2), (84803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum384 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum385 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum386 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum384 (mem424 Elkies28.K28Z037.datum384 hm0) ⟨84801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum385 (mem424 Elkies28.K28Z037.datum385 hm1) ⟨84802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum386 (mem424 Elkies28.K28Z037.datum386 hm2) ⟨84803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147828

namespace Row147829
local instance : Fact (Nat.Prime 1088027) := ⟨Elkies28.K28Z037.datum402.prime⟩
noncomputable def split : SplitData 1088027 where
  t0 := Elkies28.K28Z037.datum402.translatedRoot
  t1 := Elkies28.K28Z037.datum403.translatedRoot
  t2 := Elkies28.K28Z037.datum404.translatedRoot
  exponent := Elkies28.K28Z037.datum402.exponent
  root0 := Elkies28.K28Z037.datum402.root
  root1 := Elkies28.K28Z037.datum403.root
  root2 := Elkies28.K28Z037.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84819, by decide⟩ ⟨84820, by decide⟩ ⟨84821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147829) = [(84819, 2), (84820, 2), (84821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum402 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum403 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum404 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum402 (mem424 Elkies28.K28Z037.datum402 hm0) ⟨84819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum403 (mem424 Elkies28.K28Z037.datum403 hm1) ⟨84820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum404 (mem424 Elkies28.K28Z037.datum404 hm2) ⟨84821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147829

namespace Row147830
local instance : Fact (Nat.Prime 1088039) := ⟨Elkies28.K28Z037.datum405.prime⟩
noncomputable def split : SplitData 1088039 where
  t0 := Elkies28.K28Z037.datum405.translatedRoot
  t1 := Elkies28.K28Z037.datum406.translatedRoot
  t2 := Elkies28.K28Z037.datum407.translatedRoot
  exponent := Elkies28.K28Z037.datum405.exponent
  root0 := Elkies28.K28Z037.datum405.root
  root1 := Elkies28.K28Z037.datum406.root
  root2 := Elkies28.K28Z037.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84822, by decide⟩ ⟨84823, by decide⟩ ⟨84824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147830) = [(84822, 2), (84823, 2), (84824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum405 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum406 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum407 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum405 (mem424 Elkies28.K28Z037.datum405 hm0) ⟨84822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum406 (mem424 Elkies28.K28Z037.datum406 hm1) ⟨84823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum407 (mem424 Elkies28.K28Z037.datum407 hm2) ⟨84824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147830

namespace Row147831
local instance : Fact (Nat.Prime 1088081) := ⟨Elkies28.K28Z037.datum410.prime⟩
noncomputable def split : SplitData 1088081 where
  t0 := Elkies28.K28Z037.datum410.translatedRoot
  t1 := Elkies28.K28Z037.datum411.translatedRoot
  t2 := Elkies28.K28Z037.datum412.translatedRoot
  exponent := Elkies28.K28Z037.datum410.exponent
  root0 := Elkies28.K28Z037.datum410.root
  root1 := Elkies28.K28Z037.datum411.root
  root2 := Elkies28.K28Z037.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84827, by decide⟩ ⟨84828, by decide⟩ ⟨84829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147831) = [(84827, 2), (84828, 2), (84829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum410 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum411 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum412 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum410 (mem424 Elkies28.K28Z037.datum410 hm0) ⟨84827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum411 (mem424 Elkies28.K28Z037.datum411 hm1) ⟨84828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum412 (mem424 Elkies28.K28Z037.datum412 hm2) ⟨84829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147831

namespace Row147832
local instance : Fact (Nat.Prime 1088239) := ⟨Elkies28.K28Z037.datum417.prime⟩
noncomputable def split : SplitData 1088239 where
  t0 := Elkies28.K28Z037.datum417.translatedRoot
  t1 := Elkies28.K28Z037.datum418.translatedRoot
  t2 := Elkies28.K28Z037.datum419.translatedRoot
  exponent := Elkies28.K28Z037.datum417.exponent
  root0 := Elkies28.K28Z037.datum417.root
  root1 := Elkies28.K28Z037.datum418.root
  root2 := Elkies28.K28Z037.datum419.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84834, by decide⟩ ⟨84835, by decide⟩ ⟨84836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147832) = [(84834, 2), (84835, 2), (84836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum417 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum418 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum419 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum417 (mem424 Elkies28.K28Z037.datum417 hm0) ⟨84834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum418 (mem424 Elkies28.K28Z037.datum418 hm1) ⟨84835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum419 (mem424 Elkies28.K28Z037.datum419 hm2) ⟨84836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147832

namespace Row147833
local instance : Fact (Nat.Prime 1088407) := ⟨Elkies28.K28Z037.datum425.prime⟩
noncomputable def split : SplitData 1088407 where
  t0 := Elkies28.K28Z037.datum425.translatedRoot
  t1 := Elkies28.K28Z037.datum426.translatedRoot
  t2 := Elkies28.K28Z037.datum427.translatedRoot
  exponent := Elkies28.K28Z037.datum425.exponent
  root0 := Elkies28.K28Z037.datum425.root
  root1 := Elkies28.K28Z037.datum426.root
  root2 := Elkies28.K28Z037.datum427.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84842, by decide⟩ ⟨84843, by decide⟩ ⟨84844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147833) = [(84842, 2), (84843, 2), (84844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum425 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum426 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum427 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum425 (mem424 Elkies28.K28Z037.datum425 hm0) ⟨84842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum426 (mem424 Elkies28.K28Z037.datum426 hm1) ⟨84843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum427 (mem424 Elkies28.K28Z037.datum427 hm2) ⟨84844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147833

namespace Row147834
local instance : Fact (Nat.Prime 1088431) := ⟨Elkies28.K28Z037.datum428.prime⟩
noncomputable def split : SplitData 1088431 where
  t0 := Elkies28.K28Z037.datum428.translatedRoot
  t1 := Elkies28.K28Z037.datum429.translatedRoot
  t2 := Elkies28.K28Z037.datum430.translatedRoot
  exponent := Elkies28.K28Z037.datum428.exponent
  root0 := Elkies28.K28Z037.datum428.root
  root1 := Elkies28.K28Z037.datum429.root
  root2 := Elkies28.K28Z037.datum430.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84845, by decide⟩ ⟨84846, by decide⟩ ⟨84847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147834) = [(84845, 2), (84846, 2), (84847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum428 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum429 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum430 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum428 (mem424 Elkies28.K28Z037.datum428 hm0) ⟨84845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum429 (mem424 Elkies28.K28Z037.datum429 hm1) ⟨84846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum430 (mem424 Elkies28.K28Z037.datum430 hm2) ⟨84847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147834

namespace Row147835
local instance : Fact (Nat.Prime 1088447) := ⟨Elkies28.K28Z037.datum432.prime⟩
noncomputable def split : SplitData 1088447 where
  t0 := Elkies28.K28Z037.datum432.translatedRoot
  t1 := Elkies28.K28Z037.datum433.translatedRoot
  t2 := Elkies28.K28Z037.datum434.translatedRoot
  exponent := Elkies28.K28Z037.datum432.exponent
  root0 := Elkies28.K28Z037.datum432.root
  root1 := Elkies28.K28Z037.datum433.root
  root2 := Elkies28.K28Z037.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84849, by decide⟩ ⟨84850, by decide⟩ ⟨84851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147835) = [(84849, 2), (84850, 2), (84851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum432 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum433 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum434 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum432 (mem424 Elkies28.K28Z037.datum432 hm0) ⟨84849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum433 (mem424 Elkies28.K28Z037.datum433 hm1) ⟨84850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum434 (mem424 Elkies28.K28Z037.datum434 hm2) ⟨84851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147835

namespace Row147836
local instance : Fact (Nat.Prime 1088569) := ⟨Elkies28.K28Z037.datum441.prime⟩
noncomputable def split : SplitData 1088569 where
  t0 := Elkies28.K28Z037.datum441.translatedRoot
  t1 := Elkies28.K28Z037.datum442.translatedRoot
  t2 := Elkies28.K28Z037.datum443.translatedRoot
  exponent := Elkies28.K28Z037.datum441.exponent
  root0 := Elkies28.K28Z037.datum441.root
  root1 := Elkies28.K28Z037.datum442.root
  root2 := Elkies28.K28Z037.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84858, by decide⟩ ⟨84859, by decide⟩ ⟨84860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147836) = [(84858, 2), (84859, 2), (84860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum441 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum442 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum443 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum441 (mem424 Elkies28.K28Z037.datum441 hm0) ⟨84858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum442 (mem424 Elkies28.K28Z037.datum442 hm1) ⟨84859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum443 (mem424 Elkies28.K28Z037.datum443 hm2) ⟨84860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147836

namespace Row147837
local instance : Fact (Nat.Prime 1088603) := ⟨Elkies28.K28Z037.datum444.prime⟩
noncomputable def split : SplitData 1088603 where
  t0 := Elkies28.K28Z037.datum444.translatedRoot
  t1 := Elkies28.K28Z037.datum445.translatedRoot
  t2 := Elkies28.K28Z037.datum446.translatedRoot
  exponent := Elkies28.K28Z037.datum444.exponent
  root0 := Elkies28.K28Z037.datum444.root
  root1 := Elkies28.K28Z037.datum445.root
  root2 := Elkies28.K28Z037.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84861, by decide⟩ ⟨84862, by decide⟩ ⟨84863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147837) = [(84861, 2), (84862, 2), (84863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum444 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum445 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum446 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum444 (mem424 Elkies28.K28Z037.datum444 hm0) ⟨84861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum445 (mem424 Elkies28.K28Z037.datum445 hm1) ⟨84862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum446 (mem424 Elkies28.K28Z037.datum446 hm2) ⟨84863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147837

namespace Row147838
local instance : Fact (Nat.Prime 1088623) := ⟨Elkies28.K28Z037.datum449.prime⟩
noncomputable def split : SplitData 1088623 where
  t0 := Elkies28.K28Z037.datum449.translatedRoot
  t1 := Elkies28.K28Z037.datum450.translatedRoot
  t2 := Elkies28.K28Z037.datum451.translatedRoot
  exponent := Elkies28.K28Z037.datum449.exponent
  root0 := Elkies28.K28Z037.datum449.root
  root1 := Elkies28.K28Z037.datum450.root
  root2 := Elkies28.K28Z037.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84866, by decide⟩ ⟨84867, by decide⟩ ⟨84868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147838) = [(84866, 2), (84867, 2), (84868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum449 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum450 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum451 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum449 (mem424 Elkies28.K28Z037.datum449 hm0) ⟨84866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum450 (mem424 Elkies28.K28Z037.datum450 hm1) ⟨84867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum451 (mem424 Elkies28.K28Z037.datum451 hm2) ⟨84868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147838

namespace Row147839
local instance : Fact (Nat.Prime 1088669) := ⟨Elkies28.K28Z037.datum454.prime⟩
noncomputable def split : SplitData 1088669 where
  t0 := Elkies28.K28Z037.datum454.translatedRoot
  t1 := Elkies28.K28Z037.datum455.translatedRoot
  t2 := Elkies28.K28Z037.datum456.translatedRoot
  exponent := Elkies28.K28Z037.datum454.exponent
  root0 := Elkies28.K28Z037.datum454.root
  root1 := Elkies28.K28Z037.datum455.root
  root2 := Elkies28.K28Z037.datum456.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84871, by decide⟩ ⟨84872, by decide⟩ ⟨84873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147839) = [(84871, 2), (84872, 2), (84873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum454 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum455 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum456 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum454 (mem424 Elkies28.K28Z037.datum454 hm0) ⟨84871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum455 (mem424 Elkies28.K28Z037.datum455 hm1) ⟨84872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum456 (mem424 Elkies28.K28Z037.datum456 hm2) ⟨84873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147839

namespace Row147840
local instance : Fact (Nat.Prime 1088839) := ⟨Elkies28.K28Z037.datum461.prime⟩
noncomputable def split : SplitData 1088839 where
  t0 := Elkies28.K28Z037.datum461.translatedRoot
  t1 := Elkies28.K28Z037.datum462.translatedRoot
  t2 := Elkies28.K28Z037.datum463.translatedRoot
  exponent := Elkies28.K28Z037.datum461.exponent
  root0 := Elkies28.K28Z037.datum461.root
  root1 := Elkies28.K28Z037.datum462.root
  root2 := Elkies28.K28Z037.datum463.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84878, by decide⟩ ⟨84879, by decide⟩ ⟨84880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147840) = [(84878, 2), (84879, 2), (84880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum461 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum462 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum463 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum461 (mem424 Elkies28.K28Z037.datum461 hm0) ⟨84878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum462 (mem424 Elkies28.K28Z037.datum462 hm1) ⟨84879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum463 (mem424 Elkies28.K28Z037.datum463 hm2) ⟨84880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147840

namespace Row147841
local instance : Fact (Nat.Prime 1088917) := ⟨Elkies28.K28Z037.datum465.prime⟩
noncomputable def split : SplitData 1088917 where
  t0 := Elkies28.K28Z037.datum465.translatedRoot
  t1 := Elkies28.K28Z037.datum466.translatedRoot
  t2 := Elkies28.K28Z037.datum467.translatedRoot
  exponent := Elkies28.K28Z037.datum465.exponent
  root0 := Elkies28.K28Z037.datum465.root
  root1 := Elkies28.K28Z037.datum466.root
  root2 := Elkies28.K28Z037.datum467.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84882, by decide⟩ ⟨84883, by decide⟩ ⟨84884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147841) = [(84882, 2), (84883, 2), (84884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum465 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum466 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum467 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum465 (mem424 Elkies28.K28Z037.datum465 hm0) ⟨84882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum466 (mem424 Elkies28.K28Z037.datum466 hm1) ⟨84883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum467 (mem424 Elkies28.K28Z037.datum467 hm2) ⟨84884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147841

namespace Row147842
local instance : Fact (Nat.Prime 1089047) := ⟨Elkies28.K28Z037.datum472.prime⟩
noncomputable def split : SplitData 1089047 where
  t0 := Elkies28.K28Z037.datum472.translatedRoot
  t1 := Elkies28.K28Z037.datum473.translatedRoot
  t2 := Elkies28.K28Z037.datum474.translatedRoot
  exponent := Elkies28.K28Z037.datum472.exponent
  root0 := Elkies28.K28Z037.datum472.root
  root1 := Elkies28.K28Z037.datum473.root
  root2 := Elkies28.K28Z037.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84889, by decide⟩ ⟨84890, by decide⟩ ⟨84891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147842) = [(84889, 2), (84890, 2), (84891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum472 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum473 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum474 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum472 (mem424 Elkies28.K28Z037.datum472 hm0) ⟨84889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum473 (mem424 Elkies28.K28Z037.datum473 hm1) ⟨84890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum474 (mem424 Elkies28.K28Z037.datum474 hm2) ⟨84891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147842

namespace Row147843
local instance : Fact (Nat.Prime 1089191) := ⟨Elkies28.K28Z037.datum477.prime⟩
noncomputable def split : SplitData 1089191 where
  t0 := Elkies28.K28Z037.datum477.translatedRoot
  t1 := Elkies28.K28Z037.datum478.translatedRoot
  t2 := Elkies28.K28Z037.datum479.translatedRoot
  exponent := Elkies28.K28Z037.datum477.exponent
  root0 := Elkies28.K28Z037.datum477.root
  root1 := Elkies28.K28Z037.datum478.root
  root2 := Elkies28.K28Z037.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84894, by decide⟩ ⟨84895, by decide⟩ ⟨84896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147843) = [(84894, 2), (84895, 2), (84896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum477 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum478 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum479 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum477 (mem424 Elkies28.K28Z037.datum477 hm0) ⟨84894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum478 (mem424 Elkies28.K28Z037.datum478 hm1) ⟨84895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum479 (mem424 Elkies28.K28Z037.datum479 hm2) ⟨84896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147843

namespace Row147844
local instance : Fact (Nat.Prime 1089197) := ⟨Elkies28.K28Z037.datum480.prime⟩
noncomputable def split : SplitData 1089197 where
  t0 := Elkies28.K28Z037.datum480.translatedRoot
  t1 := Elkies28.K28Z037.datum481.translatedRoot
  t2 := Elkies28.K28Z037.datum482.translatedRoot
  exponent := Elkies28.K28Z037.datum480.exponent
  root0 := Elkies28.K28Z037.datum480.root
  root1 := Elkies28.K28Z037.datum481.root
  root2 := Elkies28.K28Z037.datum482.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84897, by decide⟩ ⟨84898, by decide⟩ ⟨84899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147844) = [(84897, 2), (84898, 2), (84899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum480 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum481 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum482 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum480 (mem424 Elkies28.K28Z037.datum480 hm0) ⟨84897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum481 (mem424 Elkies28.K28Z037.datum481 hm1) ⟨84898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum482 (mem424 Elkies28.K28Z037.datum482 hm2) ⟨84899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147844

namespace Row147845
local instance : Fact (Nat.Prime 1089383) := ⟨Elkies28.K28Z037.datum486.prime⟩
noncomputable def split : SplitData 1089383 where
  t0 := Elkies28.K28Z037.datum486.translatedRoot
  t1 := Elkies28.K28Z037.datum487.translatedRoot
  t2 := Elkies28.K28Z037.datum488.translatedRoot
  exponent := Elkies28.K28Z037.datum486.exponent
  root0 := Elkies28.K28Z037.datum486.root
  root1 := Elkies28.K28Z037.datum487.root
  root2 := Elkies28.K28Z037.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84903, by decide⟩ ⟨84904, by decide⟩ ⟨84905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147845) = [(84903, 2), (84904, 2), (84905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum486 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum487 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum488 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum486 (mem424 Elkies28.K28Z037.datum486 hm0) ⟨84903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum487 (mem424 Elkies28.K28Z037.datum487 hm1) ⟨84904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum488 (mem424 Elkies28.K28Z037.datum488 hm2) ⟨84905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147845

namespace Row147846
local instance : Fact (Nat.Prime 1089421) := ⟨Elkies28.K28Z037.datum491.prime⟩
noncomputable def split : SplitData 1089421 where
  t0 := Elkies28.K28Z037.datum491.translatedRoot
  t1 := Elkies28.K28Z037.datum492.translatedRoot
  t2 := Elkies28.K28Z037.datum493.translatedRoot
  exponent := Elkies28.K28Z037.datum491.exponent
  root0 := Elkies28.K28Z037.datum491.root
  root1 := Elkies28.K28Z037.datum492.root
  root2 := Elkies28.K28Z037.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84908, by decide⟩ ⟨84909, by decide⟩ ⟨84910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147846) = [(84908, 2), (84909, 2), (84910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum491 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum492 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum493 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum491 (mem424 Elkies28.K28Z037.datum491 hm0) ⟨84908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum492 (mem424 Elkies28.K28Z037.datum492 hm1) ⟨84909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum493 (mem424 Elkies28.K28Z037.datum493 hm2) ⟨84910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147846

namespace Row147847
local instance : Fact (Nat.Prime 1089481) := ⟨Elkies28.K28Z037.datum498.prime⟩
noncomputable def split : SplitData 1089481 where
  t0 := Elkies28.K28Z037.datum498.translatedRoot
  t1 := Elkies28.K28Z037.datum499.translatedRoot
  t2 := Elkies28.K28Z037.datum500.translatedRoot
  exponent := Elkies28.K28Z037.datum498.exponent
  root0 := Elkies28.K28Z037.datum498.root
  root1 := Elkies28.K28Z037.datum499.root
  root2 := Elkies28.K28Z037.datum500.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84915, by decide⟩ ⟨84916, by decide⟩ ⟨84917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147847) = [(84915, 2), (84916, 2), (84917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum498 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum499 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum500 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum498 (mem424 Elkies28.K28Z037.datum498 hm0) ⟨84915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum499 (mem424 Elkies28.K28Z037.datum499 hm1) ⟨84916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum500 (mem424 Elkies28.K28Z037.datum500 hm2) ⟨84917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147847

def part000 : List (Fin 149155) := [rowFin 147748, rowFin 147749, rowFin 147750, rowFin 147751, rowFin 147752, rowFin 147753, rowFin 147754, rowFin 147755, rowFin 147756, rowFin 147757]

def part001 : List (Fin 149155) := [rowFin 147758, rowFin 147759, rowFin 147760, rowFin 147761, rowFin 147762, rowFin 147763, rowFin 147764, rowFin 147765, rowFin 147766, rowFin 147767]

def part002 : List (Fin 149155) := [rowFin 147768, rowFin 147769, rowFin 147770, rowFin 147771, rowFin 147772, rowFin 147773, rowFin 147774, rowFin 147775, rowFin 147776, rowFin 147777]

def part003 : List (Fin 149155) := [rowFin 147778, rowFin 147779, rowFin 147780, rowFin 147781, rowFin 147782, rowFin 147783, rowFin 147784, rowFin 147785, rowFin 147786, rowFin 147787]

def part004 : List (Fin 149155) := [rowFin 147788, rowFin 147789, rowFin 147790, rowFin 147791, rowFin 147792, rowFin 147793, rowFin 147794, rowFin 147795, rowFin 147796, rowFin 147797]

def part005 : List (Fin 149155) := [rowFin 147798, rowFin 147799, rowFin 147800, rowFin 147801, rowFin 147802, rowFin 147803, rowFin 147804, rowFin 147805, rowFin 147806, rowFin 147807]

def part006 : List (Fin 149155) := [rowFin 147808, rowFin 147809, rowFin 147810, rowFin 147811, rowFin 147812, rowFin 147813, rowFin 147814, rowFin 147815, rowFin 147816, rowFin 147817]

def part007 : List (Fin 149155) := [rowFin 147818, rowFin 147819, rowFin 147820, rowFin 147821, rowFin 147822, rowFin 147823, rowFin 147824, rowFin 147825, rowFin 147826, rowFin 147827]

def part008 : List (Fin 149155) := [rowFin 147828, rowFin 147829, rowFin 147830, rowFin 147831, rowFin 147832, rowFin 147833, rowFin 147834, rowFin 147835, rowFin 147836, rowFin 147837]

def part009 : List (Fin 149155) := [rowFin 147838, rowFin 147839, rowFin 147840, rowFin 147841, rowFin 147842, rowFin 147843, rowFin 147844, rowFin 147845, rowFin 147846, rowFin 147847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147748.done (And.intro Row147749.done (And.intro Row147750.done (And.intro Row147751.done (And.intro Row147752.done (And.intro Row147753.done (And.intro Row147754.done (And.intro Row147755.done (And.intro Row147756.done (Row147757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147758.done (And.intro Row147759.done (And.intro Row147760.done (And.intro Row147761.done (And.intro Row147762.done (And.intro Row147763.done (And.intro Row147764.done (And.intro Row147765.done (And.intro Row147766.done (Row147767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147768.done (And.intro Row147769.done (And.intro Row147770.done (And.intro Row147771.done (And.intro Row147772.done (And.intro Row147773.done (And.intro Row147774.done (And.intro Row147775.done (And.intro Row147776.done (Row147777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147778.done (And.intro Row147779.done (And.intro Row147780.done (And.intro Row147781.done (And.intro Row147782.done (And.intro Row147783.done (And.intro Row147784.done (And.intro Row147785.done (And.intro Row147786.done (Row147787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147788.done (And.intro Row147789.done (And.intro Row147790.done (And.intro Row147791.done (And.intro Row147792.done (And.intro Row147793.done (And.intro Row147794.done (And.intro Row147795.done (And.intro Row147796.done (Row147797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147798.done (And.intro Row147799.done (And.intro Row147800.done (And.intro Row147801.done (And.intro Row147802.done (And.intro Row147803.done (And.intro Row147804.done (And.intro Row147805.done (And.intro Row147806.done (Row147807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147808.done (And.intro Row147809.done (And.intro Row147810.done (And.intro Row147811.done (And.intro Row147812.done (And.intro Row147813.done (And.intro Row147814.done (And.intro Row147815.done (And.intro Row147816.done (Row147817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147818.done (And.intro Row147819.done (And.intro Row147820.done (And.intro Row147821.done (And.intro Row147822.done (And.intro Row147823.done (And.intro Row147824.done (And.intro Row147825.done (And.intro Row147826.done (Row147827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147828.done (And.intro Row147829.done (And.intro Row147830.done (And.intro Row147831.done (And.intro Row147832.done (And.intro Row147833.done (And.intro Row147834.done (And.intro Row147835.done (And.intro Row147836.done (Row147837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147838.done (And.intro Row147839.done (And.intro Row147840.done (And.intro Row147841.done (And.intro Row147842.done (And.intro Row147843.done (And.intro Row147844.done (And.intro Row147845.done (And.intro Row147846.done (Row147847.done)))))))))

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
end Elkies28.ScalarShards.G142
