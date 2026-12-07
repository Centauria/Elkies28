import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R038
import roots.K28R039
import roots.K28R040
import roots.K28R041

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G014
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem038 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C038.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem039 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C039.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))

private lemma mem040 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C040.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

private lemma mem041 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C041.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row134948
local instance : Fact (Nat.Prime 79103) := ⟨Elkies28.K28R038.datum164.prime⟩
noncomputable def split : SplitData 79103 where
  t0 := Elkies28.K28R038.datum164.translatedRoot
  t1 := Elkies28.K28R038.datum165.translatedRoot
  t2 := Elkies28.K28R038.datum166.translatedRoot
  exponent := Elkies28.K28R038.datum164.exponent
  root0 := Elkies28.K28R038.datum164.root
  root1 := Elkies28.K28R038.datum165.root
  root2 := Elkies28.K28R038.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7781, by decide⟩ ⟨7782, by decide⟩ ⟨7783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134948) = [(7781, 2), (7782, 2), (7783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum164 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum165 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum166 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum164 (mem038 Elkies28.K28R038.datum164 hm0) ⟨7781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum165 (mem038 Elkies28.K28R038.datum165 hm1) ⟨7782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum166 (mem038 Elkies28.K28R038.datum166 hm2) ⟨7783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134948

namespace Row134949
local instance : Fact (Nat.Prime 79147) := ⟨Elkies28.K28R038.datum168.prime⟩
noncomputable def split : SplitData 79147 where
  t0 := Elkies28.K28R038.datum168.translatedRoot
  t1 := Elkies28.K28R038.datum169.translatedRoot
  t2 := Elkies28.K28R038.datum170.translatedRoot
  exponent := Elkies28.K28R038.datum168.exponent
  root0 := Elkies28.K28R038.datum168.root
  root1 := Elkies28.K28R038.datum169.root
  root2 := Elkies28.K28R038.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7785, by decide⟩ ⟨7786, by decide⟩ ⟨7787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134949) = [(7785, 2), (7786, 2), (7787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum169 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum170 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum168 (mem038 Elkies28.K28R038.datum168 hm0) ⟨7785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum169 (mem038 Elkies28.K28R038.datum169 hm1) ⟨7786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum170 (mem038 Elkies28.K28R038.datum170 hm2) ⟨7787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134949

namespace Row134950
local instance : Fact (Nat.Prime 79151) := ⟨Elkies28.K28R038.datum171.prime⟩
noncomputable def split : SplitData 79151 where
  t0 := Elkies28.K28R038.datum171.translatedRoot
  t1 := Elkies28.K28R038.datum172.translatedRoot
  t2 := Elkies28.K28R038.datum173.translatedRoot
  exponent := Elkies28.K28R038.datum171.exponent
  root0 := Elkies28.K28R038.datum171.root
  root1 := Elkies28.K28R038.datum172.root
  root2 := Elkies28.K28R038.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7788, by decide⟩ ⟨7789, by decide⟩ ⟨7790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134950) = [(7788, 2), (7789, 2), (7790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum171 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum172 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum173 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum171 (mem038 Elkies28.K28R038.datum171 hm0) ⟨7788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum172 (mem038 Elkies28.K28R038.datum172 hm1) ⟨7789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum173 (mem038 Elkies28.K28R038.datum173 hm2) ⟨7790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134950

namespace Row134951
local instance : Fact (Nat.Prime 79201) := ⟨Elkies28.K28R038.datum176.prime⟩
noncomputable def split : SplitData 79201 where
  t0 := Elkies28.K28R038.datum176.translatedRoot
  t1 := Elkies28.K28R038.datum177.translatedRoot
  t2 := Elkies28.K28R038.datum178.translatedRoot
  exponent := Elkies28.K28R038.datum176.exponent
  root0 := Elkies28.K28R038.datum176.root
  root1 := Elkies28.K28R038.datum177.root
  root2 := Elkies28.K28R038.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7793, by decide⟩ ⟨7794, by decide⟩ ⟨7795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134951) = [(7793, 2), (7794, 2), (7795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum176 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum177 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum178 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum176 (mem038 Elkies28.K28R038.datum176 hm0) ⟨7793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum177 (mem038 Elkies28.K28R038.datum177 hm1) ⟨7794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum178 (mem038 Elkies28.K28R038.datum178 hm2) ⟨7795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134951

namespace Row134952
local instance : Fact (Nat.Prime 79279) := ⟨Elkies28.K28R038.datum182.prime⟩
noncomputable def split : SplitData 79279 where
  t0 := Elkies28.K28R038.datum182.translatedRoot
  t1 := Elkies28.K28R038.datum183.translatedRoot
  t2 := Elkies28.K28R038.datum184.translatedRoot
  exponent := Elkies28.K28R038.datum182.exponent
  root0 := Elkies28.K28R038.datum182.root
  root1 := Elkies28.K28R038.datum183.root
  root2 := Elkies28.K28R038.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7799, by decide⟩ ⟨7800, by decide⟩ ⟨7801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134952) = [(7799, 2), (7800, 2), (7801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum182 ∈ Elkies28.K28C038.rawData := by simp [Elkies28.K28C038.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum183 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum184 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum182 (mem038 Elkies28.K28R038.datum182 hm0) ⟨7799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum183 (mem039 Elkies28.K28R038.datum183 hm1) ⟨7800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum184 (mem039 Elkies28.K28R038.datum184 hm2) ⟨7801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134952

namespace Row134953
local instance : Fact (Nat.Prime 79319) := ⟨Elkies28.K28R038.datum187.prime⟩
noncomputable def split : SplitData 79319 where
  t0 := Elkies28.K28R038.datum187.translatedRoot
  t1 := Elkies28.K28R038.datum188.translatedRoot
  t2 := Elkies28.K28R038.datum189.translatedRoot
  exponent := Elkies28.K28R038.datum187.exponent
  root0 := Elkies28.K28R038.datum187.root
  root1 := Elkies28.K28R038.datum188.root
  root2 := Elkies28.K28R038.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7804, by decide⟩ ⟨7805, by decide⟩ ⟨7806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134953) = [(7804, 2), (7805, 2), (7806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum187 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum188 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum189 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum187 (mem039 Elkies28.K28R038.datum187 hm0) ⟨7804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum188 (mem039 Elkies28.K28R038.datum188 hm1) ⟨7805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum189 (mem039 Elkies28.K28R038.datum189 hm2) ⟨7806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134953

namespace Row134954
local instance : Fact (Nat.Prime 79333) := ⟨Elkies28.K28R038.datum190.prime⟩
noncomputable def split : SplitData 79333 where
  t0 := Elkies28.K28R038.datum190.translatedRoot
  t1 := Elkies28.K28R038.datum191.translatedRoot
  t2 := Elkies28.K28R038.datum192.translatedRoot
  exponent := Elkies28.K28R038.datum190.exponent
  root0 := Elkies28.K28R038.datum190.root
  root1 := Elkies28.K28R038.datum191.root
  root2 := Elkies28.K28R038.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7807, by decide⟩ ⟨7808, by decide⟩ ⟨7809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134954) = [(7807, 2), (7808, 2), (7809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum190 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum191 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum192 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum190 (mem039 Elkies28.K28R038.datum190 hm0) ⟨7807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum191 (mem039 Elkies28.K28R038.datum191 hm1) ⟨7808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum192 (mem039 Elkies28.K28R038.datum192 hm2) ⟨7809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134954

namespace Row134955
local instance : Fact (Nat.Prime 79337) := ⟨Elkies28.K28R038.datum193.prime⟩
noncomputable def split : SplitData 79337 where
  t0 := Elkies28.K28R038.datum193.translatedRoot
  t1 := Elkies28.K28R038.datum194.translatedRoot
  t2 := Elkies28.K28R038.datum195.translatedRoot
  exponent := Elkies28.K28R038.datum193.exponent
  root0 := Elkies28.K28R038.datum193.root
  root1 := Elkies28.K28R038.datum194.root
  root2 := Elkies28.K28R038.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7810, by decide⟩ ⟨7811, by decide⟩ ⟨7812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134955) = [(7810, 2), (7811, 2), (7812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum193 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum194 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum195 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum193 (mem039 Elkies28.K28R038.datum193 hm0) ⟨7810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum194 (mem039 Elkies28.K28R038.datum194 hm1) ⟨7811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R038.datum195 (mem039 Elkies28.K28R038.datum195 hm2) ⟨7812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134955

namespace Row134956
local instance : Fact (Nat.Prime 79393) := ⟨Elkies28.K28R038.datum199.prime⟩
noncomputable def split : SplitData 79393 where
  t0 := Elkies28.K28R038.datum199.translatedRoot
  t1 := Elkies28.K28R039.datum000.translatedRoot
  t2 := Elkies28.K28R039.datum001.translatedRoot
  exponent := Elkies28.K28R038.datum199.exponent
  root0 := Elkies28.K28R038.datum199.root
  root1 := Elkies28.K28R039.datum000.root
  root2 := Elkies28.K28R039.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7816, by decide⟩ ⟨7817, by decide⟩ ⟨7818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134956) = [(7816, 2), (7817, 2), (7818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum199 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum000 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum001 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R038.datum199 (mem039 Elkies28.K28R038.datum199 hm0) ⟨7816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum000 (mem039 Elkies28.K28R039.datum000 hm1) ⟨7817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum001 (mem039 Elkies28.K28R039.datum001 hm2) ⟨7818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134956

namespace Row134957
local instance : Fact (Nat.Prime 79427) := ⟨Elkies28.K28R039.datum002.prime⟩
noncomputable def split : SplitData 79427 where
  t0 := Elkies28.K28R039.datum002.translatedRoot
  t1 := Elkies28.K28R039.datum003.translatedRoot
  t2 := Elkies28.K28R039.datum004.translatedRoot
  exponent := Elkies28.K28R039.datum002.exponent
  root0 := Elkies28.K28R039.datum002.root
  root1 := Elkies28.K28R039.datum003.root
  root2 := Elkies28.K28R039.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7819, by decide⟩ ⟨7820, by decide⟩ ⟨7821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134957) = [(7819, 2), (7820, 2), (7821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum002 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum003 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum004 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum002 (mem039 Elkies28.K28R039.datum002 hm0) ⟨7819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum003 (mem039 Elkies28.K28R039.datum003 hm1) ⟨7820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum004 (mem039 Elkies28.K28R039.datum004 hm2) ⟨7821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134957

namespace Row134958
local instance : Fact (Nat.Prime 79433) := ⟨Elkies28.K28R039.datum005.prime⟩
noncomputable def split : SplitData 79433 where
  t0 := Elkies28.K28R039.datum005.translatedRoot
  t1 := Elkies28.K28R039.datum006.translatedRoot
  t2 := Elkies28.K28R039.datum007.translatedRoot
  exponent := Elkies28.K28R039.datum005.exponent
  root0 := Elkies28.K28R039.datum005.root
  root1 := Elkies28.K28R039.datum006.root
  root2 := Elkies28.K28R039.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7822, by decide⟩ ⟨7823, by decide⟩ ⟨7824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134958) = [(7822, 2), (7823, 2), (7824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum005 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum006 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum007 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum005 (mem039 Elkies28.K28R039.datum005 hm0) ⟨7822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum006 (mem039 Elkies28.K28R039.datum006 hm1) ⟨7823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum007 (mem039 Elkies28.K28R039.datum007 hm2) ⟨7824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134958

namespace Row134959
local instance : Fact (Nat.Prime 79589) := ⟨Elkies28.K28R039.datum012.prime⟩
noncomputable def split : SplitData 79589 where
  t0 := Elkies28.K28R039.datum012.translatedRoot
  t1 := Elkies28.K28R039.datum013.translatedRoot
  t2 := Elkies28.K28R039.datum014.translatedRoot
  exponent := Elkies28.K28R039.datum012.exponent
  root0 := Elkies28.K28R039.datum012.root
  root1 := Elkies28.K28R039.datum013.root
  root2 := Elkies28.K28R039.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7829, by decide⟩ ⟨7830, by decide⟩ ⟨7831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134959) = [(7829, 2), (7830, 2), (7831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum012 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum013 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum014 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum012 (mem039 Elkies28.K28R039.datum012 hm0) ⟨7829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum013 (mem039 Elkies28.K28R039.datum013 hm1) ⟨7830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum014 (mem039 Elkies28.K28R039.datum014 hm2) ⟨7831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134959

namespace Row134960
local instance : Fact (Nat.Prime 79621) := ⟨Elkies28.K28R039.datum017.prime⟩
noncomputable def split : SplitData 79621 where
  t0 := Elkies28.K28R039.datum017.translatedRoot
  t1 := Elkies28.K28R039.datum018.translatedRoot
  t2 := Elkies28.K28R039.datum019.translatedRoot
  exponent := Elkies28.K28R039.datum017.exponent
  root0 := Elkies28.K28R039.datum017.root
  root1 := Elkies28.K28R039.datum018.root
  root2 := Elkies28.K28R039.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7834, by decide⟩ ⟨7835, by decide⟩ ⟨7836, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134960) = [(7834, 2), (7835, 2), (7836, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum017 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum018 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum019 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum017 (mem039 Elkies28.K28R039.datum017 hm0) ⟨7834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum018 (mem039 Elkies28.K28R039.datum018 hm1) ⟨7835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum019 (mem039 Elkies28.K28R039.datum019 hm2) ⟨7836, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134960

namespace Row134961
local instance : Fact (Nat.Prime 79631) := ⟨Elkies28.K28R039.datum021.prime⟩
noncomputable def split : SplitData 79631 where
  t0 := Elkies28.K28R039.datum021.translatedRoot
  t1 := Elkies28.K28R039.datum022.translatedRoot
  t2 := Elkies28.K28R039.datum023.translatedRoot
  exponent := Elkies28.K28R039.datum021.exponent
  root0 := Elkies28.K28R039.datum021.root
  root1 := Elkies28.K28R039.datum022.root
  root2 := Elkies28.K28R039.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7838, by decide⟩ ⟨7839, by decide⟩ ⟨7840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134961) = [(7838, 2), (7839, 2), (7840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum021 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum022 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum023 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum021 (mem039 Elkies28.K28R039.datum021 hm0) ⟨7838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum022 (mem039 Elkies28.K28R039.datum022 hm1) ⟨7839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum023 (mem039 Elkies28.K28R039.datum023 hm2) ⟨7840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134961

namespace Row134962
local instance : Fact (Nat.Prime 79669) := ⟨Elkies28.K28R039.datum025.prime⟩
noncomputable def split : SplitData 79669 where
  t0 := Elkies28.K28R039.datum025.translatedRoot
  t1 := Elkies28.K28R039.datum026.translatedRoot
  t2 := Elkies28.K28R039.datum027.translatedRoot
  exponent := Elkies28.K28R039.datum025.exponent
  root0 := Elkies28.K28R039.datum025.root
  root1 := Elkies28.K28R039.datum026.root
  root2 := Elkies28.K28R039.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7842, by decide⟩ ⟨7843, by decide⟩ ⟨7844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134962) = [(7842, 2), (7843, 2), (7844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum025 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum026 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum027 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum025 (mem039 Elkies28.K28R039.datum025 hm0) ⟨7842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum026 (mem039 Elkies28.K28R039.datum026 hm1) ⟨7843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum027 (mem039 Elkies28.K28R039.datum027 hm2) ⟨7844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134962

namespace Row134963
local instance : Fact (Nat.Prime 79691) := ⟨Elkies28.K28R039.datum029.prime⟩
noncomputable def split : SplitData 79691 where
  t0 := Elkies28.K28R039.datum029.translatedRoot
  t1 := Elkies28.K28R039.datum030.translatedRoot
  t2 := Elkies28.K28R039.datum031.translatedRoot
  exponent := Elkies28.K28R039.datum029.exponent
  root0 := Elkies28.K28R039.datum029.root
  root1 := Elkies28.K28R039.datum030.root
  root2 := Elkies28.K28R039.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7846, by decide⟩ ⟨7847, by decide⟩ ⟨7848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134963) = [(7846, 2), (7847, 2), (7848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum029 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum030 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum031 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum029 (mem039 Elkies28.K28R039.datum029 hm0) ⟨7846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum030 (mem039 Elkies28.K28R039.datum030 hm1) ⟨7847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum031 (mem039 Elkies28.K28R039.datum031 hm2) ⟨7848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134963

namespace Row134964
local instance : Fact (Nat.Prime 79769) := ⟨Elkies28.K28R039.datum034.prime⟩
noncomputable def split : SplitData 79769 where
  t0 := Elkies28.K28R039.datum034.translatedRoot
  t1 := Elkies28.K28R039.datum035.translatedRoot
  t2 := Elkies28.K28R039.datum036.translatedRoot
  exponent := Elkies28.K28R039.datum034.exponent
  root0 := Elkies28.K28R039.datum034.root
  root1 := Elkies28.K28R039.datum035.root
  root2 := Elkies28.K28R039.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7851, by decide⟩ ⟨7852, by decide⟩ ⟨7853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134964) = [(7851, 2), (7852, 2), (7853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum034 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum035 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum036 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum034 (mem039 Elkies28.K28R039.datum034 hm0) ⟨7851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum035 (mem039 Elkies28.K28R039.datum035 hm1) ⟨7852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum036 (mem039 Elkies28.K28R039.datum036 hm2) ⟨7853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134964

namespace Row134965
local instance : Fact (Nat.Prime 79813) := ⟨Elkies28.K28R039.datum038.prime⟩
noncomputable def split : SplitData 79813 where
  t0 := Elkies28.K28R039.datum038.translatedRoot
  t1 := Elkies28.K28R039.datum039.translatedRoot
  t2 := Elkies28.K28R039.datum040.translatedRoot
  exponent := Elkies28.K28R039.datum038.exponent
  root0 := Elkies28.K28R039.datum038.root
  root1 := Elkies28.K28R039.datum039.root
  root2 := Elkies28.K28R039.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7855, by decide⟩ ⟨7856, by decide⟩ ⟨7857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134965) = [(7855, 2), (7856, 2), (7857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum038 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum039 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum040 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum038 (mem039 Elkies28.K28R039.datum038 hm0) ⟨7855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum039 (mem039 Elkies28.K28R039.datum039 hm1) ⟨7856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum040 (mem039 Elkies28.K28R039.datum040 hm2) ⟨7857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134965

namespace Row134966
local instance : Fact (Nat.Prime 79861) := ⟨Elkies28.K28R039.datum044.prime⟩
noncomputable def split : SplitData 79861 where
  t0 := Elkies28.K28R039.datum044.translatedRoot
  t1 := Elkies28.K28R039.datum045.translatedRoot
  t2 := Elkies28.K28R039.datum046.translatedRoot
  exponent := Elkies28.K28R039.datum044.exponent
  root0 := Elkies28.K28R039.datum044.root
  root1 := Elkies28.K28R039.datum045.root
  root2 := Elkies28.K28R039.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7861, by decide⟩ ⟨7862, by decide⟩ ⟨7863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134966) = [(7861, 2), (7862, 2), (7863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum044 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum045 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum046 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum044 (mem039 Elkies28.K28R039.datum044 hm0) ⟨7861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum045 (mem039 Elkies28.K28R039.datum045 hm1) ⟨7862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum046 (mem039 Elkies28.K28R039.datum046 hm2) ⟨7863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134966

namespace Row134967
local instance : Fact (Nat.Prime 79873) := ⟨Elkies28.K28R039.datum048.prime⟩
noncomputable def split : SplitData 79873 where
  t0 := Elkies28.K28R039.datum048.translatedRoot
  t1 := Elkies28.K28R039.datum049.translatedRoot
  t2 := Elkies28.K28R039.datum050.translatedRoot
  exponent := Elkies28.K28R039.datum048.exponent
  root0 := Elkies28.K28R039.datum048.root
  root1 := Elkies28.K28R039.datum049.root
  root2 := Elkies28.K28R039.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7865, by decide⟩ ⟨7866, by decide⟩ ⟨7867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134967) = [(7865, 2), (7866, 2), (7867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum048 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum049 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum050 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum048 (mem039 Elkies28.K28R039.datum048 hm0) ⟨7865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum049 (mem039 Elkies28.K28R039.datum049 hm1) ⟨7866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum050 (mem039 Elkies28.K28R039.datum050 hm2) ⟨7867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134967

namespace Row134968
local instance : Fact (Nat.Prime 79901) := ⟨Elkies28.K28R039.datum051.prime⟩
noncomputable def split : SplitData 79901 where
  t0 := Elkies28.K28R039.datum051.translatedRoot
  t1 := Elkies28.K28R039.datum052.translatedRoot
  t2 := Elkies28.K28R039.datum053.translatedRoot
  exponent := Elkies28.K28R039.datum051.exponent
  root0 := Elkies28.K28R039.datum051.root
  root1 := Elkies28.K28R039.datum052.root
  root2 := Elkies28.K28R039.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7868, by decide⟩ ⟨7869, by decide⟩ ⟨7870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134968) = [(7868, 2), (7869, 2), (7870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum051 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum052 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum053 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum051 (mem039 Elkies28.K28R039.datum051 hm0) ⟨7868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum052 (mem039 Elkies28.K28R039.datum052 hm1) ⟨7869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum053 (mem039 Elkies28.K28R039.datum053 hm2) ⟨7870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134968

namespace Row134969
local instance : Fact (Nat.Prime 80039) := ⟨Elkies28.K28R039.datum061.prime⟩
noncomputable def split : SplitData 80039 where
  t0 := Elkies28.K28R039.datum061.translatedRoot
  t1 := Elkies28.K28R039.datum062.translatedRoot
  t2 := Elkies28.K28R039.datum063.translatedRoot
  exponent := Elkies28.K28R039.datum061.exponent
  root0 := Elkies28.K28R039.datum061.root
  root1 := Elkies28.K28R039.datum062.root
  root2 := Elkies28.K28R039.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7878, by decide⟩ ⟨7879, by decide⟩ ⟨7880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134969) = [(7878, 2), (7879, 2), (7880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum061 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum062 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum063 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum061 (mem039 Elkies28.K28R039.datum061 hm0) ⟨7878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum062 (mem039 Elkies28.K28R039.datum062 hm1) ⟨7879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum063 (mem039 Elkies28.K28R039.datum063 hm2) ⟨7880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134969

namespace Row134970
local instance : Fact (Nat.Prime 80051) := ⟨Elkies28.K28R039.datum064.prime⟩
noncomputable def split : SplitData 80051 where
  t0 := Elkies28.K28R039.datum064.translatedRoot
  t1 := Elkies28.K28R039.datum065.translatedRoot
  t2 := Elkies28.K28R039.datum066.translatedRoot
  exponent := Elkies28.K28R039.datum064.exponent
  root0 := Elkies28.K28R039.datum064.root
  root1 := Elkies28.K28R039.datum065.root
  root2 := Elkies28.K28R039.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7881, by decide⟩ ⟨7882, by decide⟩ ⟨7883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134970) = [(7881, 2), (7882, 2), (7883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum064 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum065 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum066 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum064 (mem039 Elkies28.K28R039.datum064 hm0) ⟨7881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum065 (mem039 Elkies28.K28R039.datum065 hm1) ⟨7882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum066 (mem039 Elkies28.K28R039.datum066 hm2) ⟨7883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134970

namespace Row134971
local instance : Fact (Nat.Prime 80167) := ⟨Elkies28.K28R039.datum070.prime⟩
noncomputable def split : SplitData 80167 where
  t0 := Elkies28.K28R039.datum070.translatedRoot
  t1 := Elkies28.K28R039.datum071.translatedRoot
  t2 := Elkies28.K28R039.datum072.translatedRoot
  exponent := Elkies28.K28R039.datum070.exponent
  root0 := Elkies28.K28R039.datum070.root
  root1 := Elkies28.K28R039.datum071.root
  root2 := Elkies28.K28R039.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7887, by decide⟩ ⟨7888, by decide⟩ ⟨7889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134971) = [(7887, 2), (7888, 2), (7889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum070 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum071 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum072 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum070 (mem039 Elkies28.K28R039.datum070 hm0) ⟨7887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum071 (mem039 Elkies28.K28R039.datum071 hm1) ⟨7888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum072 (mem039 Elkies28.K28R039.datum072 hm2) ⟨7889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134971

namespace Row134972
local instance : Fact (Nat.Prime 80191) := ⟨Elkies28.K28R039.datum074.prime⟩
noncomputable def split : SplitData 80191 where
  t0 := Elkies28.K28R039.datum074.translatedRoot
  t1 := Elkies28.K28R039.datum075.translatedRoot
  t2 := Elkies28.K28R039.datum076.translatedRoot
  exponent := Elkies28.K28R039.datum074.exponent
  root0 := Elkies28.K28R039.datum074.root
  root1 := Elkies28.K28R039.datum075.root
  root2 := Elkies28.K28R039.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7891, by decide⟩ ⟨7892, by decide⟩ ⟨7893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134972) = [(7891, 2), (7892, 2), (7893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum074 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum075 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum076 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum074 (mem039 Elkies28.K28R039.datum074 hm0) ⟨7891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum075 (mem039 Elkies28.K28R039.datum075 hm1) ⟨7892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum076 (mem039 Elkies28.K28R039.datum076 hm2) ⟨7893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134972

namespace Row134973
local instance : Fact (Nat.Prime 80317) := ⟨Elkies28.K28R039.datum083.prime⟩
noncomputable def split : SplitData 80317 where
  t0 := Elkies28.K28R039.datum083.translatedRoot
  t1 := Elkies28.K28R039.datum084.translatedRoot
  t2 := Elkies28.K28R039.datum085.translatedRoot
  exponent := Elkies28.K28R039.datum083.exponent
  root0 := Elkies28.K28R039.datum083.root
  root1 := Elkies28.K28R039.datum084.root
  root2 := Elkies28.K28R039.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7900, by decide⟩ ⟨7901, by decide⟩ ⟨7902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134973) = [(7900, 2), (7901, 2), (7902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum083 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum084 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum085 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum083 (mem039 Elkies28.K28R039.datum083 hm0) ⟨7900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum084 (mem039 Elkies28.K28R039.datum084 hm1) ⟨7901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum085 (mem039 Elkies28.K28R039.datum085 hm2) ⟨7902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134973

namespace Row134974
local instance : Fact (Nat.Prime 80341) := ⟨Elkies28.K28R039.datum087.prime⟩
noncomputable def split : SplitData 80341 where
  t0 := Elkies28.K28R039.datum087.translatedRoot
  t1 := Elkies28.K28R039.datum088.translatedRoot
  t2 := Elkies28.K28R039.datum089.translatedRoot
  exponent := Elkies28.K28R039.datum087.exponent
  root0 := Elkies28.K28R039.datum087.root
  root1 := Elkies28.K28R039.datum088.root
  root2 := Elkies28.K28R039.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7904, by decide⟩ ⟨7905, by decide⟩ ⟨7906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134974) = [(7904, 2), (7905, 2), (7906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum087 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum088 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum089 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum087 (mem039 Elkies28.K28R039.datum087 hm0) ⟨7904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum088 (mem039 Elkies28.K28R039.datum088 hm1) ⟨7905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum089 (mem039 Elkies28.K28R039.datum089 hm2) ⟨7906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134974

namespace Row134975
local instance : Fact (Nat.Prime 80369) := ⟨Elkies28.K28R039.datum092.prime⟩
noncomputable def split : SplitData 80369 where
  t0 := Elkies28.K28R039.datum092.translatedRoot
  t1 := Elkies28.K28R039.datum093.translatedRoot
  t2 := Elkies28.K28R039.datum094.translatedRoot
  exponent := Elkies28.K28R039.datum092.exponent
  root0 := Elkies28.K28R039.datum092.root
  root1 := Elkies28.K28R039.datum093.root
  root2 := Elkies28.K28R039.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7909, by decide⟩ ⟨7910, by decide⟩ ⟨7911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134975) = [(7909, 2), (7910, 2), (7911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum092 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum093 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum094 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum092 (mem039 Elkies28.K28R039.datum092 hm0) ⟨7909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum093 (mem039 Elkies28.K28R039.datum093 hm1) ⟨7910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum094 (mem039 Elkies28.K28R039.datum094 hm2) ⟨7911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134975

namespace Row134976
local instance : Fact (Nat.Prime 80447) := ⟨Elkies28.K28R039.datum098.prime⟩
noncomputable def split : SplitData 80447 where
  t0 := Elkies28.K28R039.datum098.translatedRoot
  t1 := Elkies28.K28R039.datum099.translatedRoot
  t2 := Elkies28.K28R039.datum100.translatedRoot
  exponent := Elkies28.K28R039.datum098.exponent
  root0 := Elkies28.K28R039.datum098.root
  root1 := Elkies28.K28R039.datum099.root
  root2 := Elkies28.K28R039.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7915, by decide⟩ ⟨7916, by decide⟩ ⟨7917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134976) = [(7915, 2), (7916, 2), (7917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum098 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum099 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum100 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum098 (mem039 Elkies28.K28R039.datum098 hm0) ⟨7915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum099 (mem039 Elkies28.K28R039.datum099 hm1) ⟨7916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum100 (mem039 Elkies28.K28R039.datum100 hm2) ⟨7917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134976

namespace Row134977
local instance : Fact (Nat.Prime 80489) := ⟨Elkies28.K28R039.datum101.prime⟩
noncomputable def split : SplitData 80489 where
  t0 := Elkies28.K28R039.datum101.translatedRoot
  t1 := Elkies28.K28R039.datum102.translatedRoot
  t2 := Elkies28.K28R039.datum103.translatedRoot
  exponent := Elkies28.K28R039.datum101.exponent
  root0 := Elkies28.K28R039.datum101.root
  root1 := Elkies28.K28R039.datum102.root
  root2 := Elkies28.K28R039.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7918, by decide⟩ ⟨7919, by decide⟩ ⟨7920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134977) = [(7918, 2), (7919, 2), (7920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum101 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum102 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum103 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum101 (mem039 Elkies28.K28R039.datum101 hm0) ⟨7918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum102 (mem039 Elkies28.K28R039.datum102 hm1) ⟨7919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum103 (mem039 Elkies28.K28R039.datum103 hm2) ⟨7920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134977

namespace Row134978
local instance : Fact (Nat.Prime 80513) := ⟨Elkies28.K28R039.datum105.prime⟩
noncomputable def split : SplitData 80513 where
  t0 := Elkies28.K28R039.datum105.translatedRoot
  t1 := Elkies28.K28R039.datum106.translatedRoot
  t2 := Elkies28.K28R039.datum107.translatedRoot
  exponent := Elkies28.K28R039.datum105.exponent
  root0 := Elkies28.K28R039.datum105.root
  root1 := Elkies28.K28R039.datum106.root
  root2 := Elkies28.K28R039.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7922, by decide⟩ ⟨7923, by decide⟩ ⟨7924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134978) = [(7922, 2), (7923, 2), (7924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum105 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum106 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum107 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum105 (mem039 Elkies28.K28R039.datum105 hm0) ⟨7922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum106 (mem039 Elkies28.K28R039.datum106 hm1) ⟨7923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum107 (mem039 Elkies28.K28R039.datum107 hm2) ⟨7924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134978

namespace Row134979
local instance : Fact (Nat.Prime 80557) := ⟨Elkies28.K28R039.datum109.prime⟩
noncomputable def split : SplitData 80557 where
  t0 := Elkies28.K28R039.datum109.translatedRoot
  t1 := Elkies28.K28R039.datum110.translatedRoot
  t2 := Elkies28.K28R039.datum111.translatedRoot
  exponent := Elkies28.K28R039.datum109.exponent
  root0 := Elkies28.K28R039.datum109.root
  root1 := Elkies28.K28R039.datum110.root
  root2 := Elkies28.K28R039.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7926, by decide⟩ ⟨7927, by decide⟩ ⟨7928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134979) = [(7926, 2), (7927, 2), (7928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum109 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum110 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum111 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum109 (mem039 Elkies28.K28R039.datum109 hm0) ⟨7926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum110 (mem039 Elkies28.K28R039.datum110 hm1) ⟨7927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum111 (mem039 Elkies28.K28R039.datum111 hm2) ⟨7928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134979

namespace Row134980
local instance : Fact (Nat.Prime 80599) := ⟨Elkies28.K28R039.datum113.prime⟩
noncomputable def split : SplitData 80599 where
  t0 := Elkies28.K28R039.datum113.translatedRoot
  t1 := Elkies28.K28R039.datum114.translatedRoot
  t2 := Elkies28.K28R039.datum115.translatedRoot
  exponent := Elkies28.K28R039.datum113.exponent
  root0 := Elkies28.K28R039.datum113.root
  root1 := Elkies28.K28R039.datum114.root
  root2 := Elkies28.K28R039.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7930, by decide⟩ ⟨7931, by decide⟩ ⟨7932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134980) = [(7930, 2), (7931, 2), (7932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum113 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum114 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum115 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum113 (mem039 Elkies28.K28R039.datum113 hm0) ⟨7930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum114 (mem039 Elkies28.K28R039.datum114 hm1) ⟨7931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum115 (mem039 Elkies28.K28R039.datum115 hm2) ⟨7932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134980

namespace Row134981
local instance : Fact (Nat.Prime 80621) := ⟨Elkies28.K28R039.datum117.prime⟩
noncomputable def split : SplitData 80621 where
  t0 := Elkies28.K28R039.datum117.translatedRoot
  t1 := Elkies28.K28R039.datum118.translatedRoot
  t2 := Elkies28.K28R039.datum119.translatedRoot
  exponent := Elkies28.K28R039.datum117.exponent
  root0 := Elkies28.K28R039.datum117.root
  root1 := Elkies28.K28R039.datum118.root
  root2 := Elkies28.K28R039.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7934, by decide⟩ ⟨7935, by decide⟩ ⟨7936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134981) = [(7934, 2), (7935, 2), (7936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum117 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum118 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum119 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum117 (mem039 Elkies28.K28R039.datum117 hm0) ⟨7934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum118 (mem039 Elkies28.K28R039.datum118 hm1) ⟨7935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum119 (mem039 Elkies28.K28R039.datum119 hm2) ⟨7936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134981

namespace Row134982
local instance : Fact (Nat.Prime 80657) := ⟨Elkies28.K28R039.datum122.prime⟩
noncomputable def split : SplitData 80657 where
  t0 := Elkies28.K28R039.datum122.translatedRoot
  t1 := Elkies28.K28R039.datum123.translatedRoot
  t2 := Elkies28.K28R039.datum124.translatedRoot
  exponent := Elkies28.K28R039.datum122.exponent
  root0 := Elkies28.K28R039.datum122.root
  root1 := Elkies28.K28R039.datum123.root
  root2 := Elkies28.K28R039.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7939, by decide⟩ ⟨7940, by decide⟩ ⟨7941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134982) = [(7939, 2), (7940, 2), (7941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum122 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum123 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum124 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum122 (mem039 Elkies28.K28R039.datum122 hm0) ⟨7939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum123 (mem039 Elkies28.K28R039.datum123 hm1) ⟨7940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum124 (mem039 Elkies28.K28R039.datum124 hm2) ⟨7941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134982

namespace Row134983
local instance : Fact (Nat.Prime 80683) := ⟨Elkies28.K28R039.datum129.prime⟩
noncomputable def split : SplitData 80683 where
  t0 := Elkies28.K28R039.datum129.translatedRoot
  t1 := Elkies28.K28R039.datum130.translatedRoot
  t2 := Elkies28.K28R039.datum131.translatedRoot
  exponent := Elkies28.K28R039.datum129.exponent
  root0 := Elkies28.K28R039.datum129.root
  root1 := Elkies28.K28R039.datum130.root
  root2 := Elkies28.K28R039.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7946, by decide⟩ ⟨7947, by decide⟩ ⟨7948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134983) = [(7946, 2), (7947, 2), (7948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum129 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum130 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum131 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum129 (mem039 Elkies28.K28R039.datum129 hm0) ⟨7946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum130 (mem039 Elkies28.K28R039.datum130 hm1) ⟨7947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum131 (mem039 Elkies28.K28R039.datum131 hm2) ⟨7948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134983

namespace Row134984
local instance : Fact (Nat.Prime 80749) := ⟨Elkies28.K28R039.datum134.prime⟩
noncomputable def split : SplitData 80749 where
  t0 := Elkies28.K28R039.datum134.translatedRoot
  t1 := Elkies28.K28R039.datum135.translatedRoot
  t2 := Elkies28.K28R039.datum136.translatedRoot
  exponent := Elkies28.K28R039.datum134.exponent
  root0 := Elkies28.K28R039.datum134.root
  root1 := Elkies28.K28R039.datum135.root
  root2 := Elkies28.K28R039.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7951, by decide⟩ ⟨7952, by decide⟩ ⟨7953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134984) = [(7951, 2), (7952, 2), (7953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum134 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum135 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum136 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum134 (mem039 Elkies28.K28R039.datum134 hm0) ⟨7951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum135 (mem039 Elkies28.K28R039.datum135 hm1) ⟨7952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum136 (mem039 Elkies28.K28R039.datum136 hm2) ⟨7953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134984

namespace Row134985
local instance : Fact (Nat.Prime 80761) := ⟨Elkies28.K28R039.datum137.prime⟩
noncomputable def split : SplitData 80761 where
  t0 := Elkies28.K28R039.datum137.translatedRoot
  t1 := Elkies28.K28R039.datum138.translatedRoot
  t2 := Elkies28.K28R039.datum139.translatedRoot
  exponent := Elkies28.K28R039.datum137.exponent
  root0 := Elkies28.K28R039.datum137.root
  root1 := Elkies28.K28R039.datum138.root
  root2 := Elkies28.K28R039.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7954, by decide⟩ ⟨7955, by decide⟩ ⟨7956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134985) = [(7954, 2), (7955, 2), (7956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum137 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum138 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum139 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum137 (mem039 Elkies28.K28R039.datum137 hm0) ⟨7954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum138 (mem039 Elkies28.K28R039.datum138 hm1) ⟨7955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum139 (mem039 Elkies28.K28R039.datum139 hm2) ⟨7956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134985

namespace Row134986
local instance : Fact (Nat.Prime 80809) := ⟨Elkies28.K28R039.datum142.prime⟩
noncomputable def split : SplitData 80809 where
  t0 := Elkies28.K28R039.datum142.translatedRoot
  t1 := Elkies28.K28R039.datum143.translatedRoot
  t2 := Elkies28.K28R039.datum144.translatedRoot
  exponent := Elkies28.K28R039.datum142.exponent
  root0 := Elkies28.K28R039.datum142.root
  root1 := Elkies28.K28R039.datum143.root
  root2 := Elkies28.K28R039.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7959, by decide⟩ ⟨7960, by decide⟩ ⟨7961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134986) = [(7959, 2), (7960, 2), (7961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum142 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum143 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum144 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum142 (mem039 Elkies28.K28R039.datum142 hm0) ⟨7959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum143 (mem039 Elkies28.K28R039.datum143 hm1) ⟨7960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum144 (mem039 Elkies28.K28R039.datum144 hm2) ⟨7961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134986

namespace Row134987
local instance : Fact (Nat.Prime 80911) := ⟨Elkies28.K28R039.datum150.prime⟩
noncomputable def split : SplitData 80911 where
  t0 := Elkies28.K28R039.datum150.translatedRoot
  t1 := Elkies28.K28R039.datum151.translatedRoot
  t2 := Elkies28.K28R039.datum152.translatedRoot
  exponent := Elkies28.K28R039.datum150.exponent
  root0 := Elkies28.K28R039.datum150.root
  root1 := Elkies28.K28R039.datum151.root
  root2 := Elkies28.K28R039.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7967, by decide⟩ ⟨7968, by decide⟩ ⟨7969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134987) = [(7967, 2), (7968, 2), (7969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum150 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum151 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum152 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum150 (mem039 Elkies28.K28R039.datum150 hm0) ⟨7967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum151 (mem039 Elkies28.K28R039.datum151 hm1) ⟨7968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum152 (mem039 Elkies28.K28R039.datum152 hm2) ⟨7969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134987

namespace Row134988
local instance : Fact (Nat.Prime 80923) := ⟨Elkies28.K28R039.datum154.prime⟩
noncomputable def split : SplitData 80923 where
  t0 := Elkies28.K28R039.datum154.translatedRoot
  t1 := Elkies28.K28R039.datum155.translatedRoot
  t2 := Elkies28.K28R039.datum156.translatedRoot
  exponent := Elkies28.K28R039.datum154.exponent
  root0 := Elkies28.K28R039.datum154.root
  root1 := Elkies28.K28R039.datum155.root
  root2 := Elkies28.K28R039.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7971, by decide⟩ ⟨7972, by decide⟩ ⟨7973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134988) = [(7971, 2), (7972, 2), (7973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum154 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum155 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum156 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum154 (mem039 Elkies28.K28R039.datum154 hm0) ⟨7971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum155 (mem039 Elkies28.K28R039.datum155 hm1) ⟨7972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum156 (mem039 Elkies28.K28R039.datum156 hm2) ⟨7973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134988

namespace Row134989
local instance : Fact (Nat.Prime 80929) := ⟨Elkies28.K28R039.datum157.prime⟩
noncomputable def split : SplitData 80929 where
  t0 := Elkies28.K28R039.datum157.translatedRoot
  t1 := Elkies28.K28R039.datum158.translatedRoot
  t2 := Elkies28.K28R039.datum159.translatedRoot
  exponent := Elkies28.K28R039.datum157.exponent
  root0 := Elkies28.K28R039.datum157.root
  root1 := Elkies28.K28R039.datum158.root
  root2 := Elkies28.K28R039.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7974, by decide⟩ ⟨7975, by decide⟩ ⟨7976, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134989) = [(7974, 2), (7975, 2), (7976, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum157 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum158 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum159 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum157 (mem039 Elkies28.K28R039.datum157 hm0) ⟨7974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum158 (mem039 Elkies28.K28R039.datum158 hm1) ⟨7975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum159 (mem039 Elkies28.K28R039.datum159 hm2) ⟨7976, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134989

namespace Row134990
local instance : Fact (Nat.Prime 80933) := ⟨Elkies28.K28R039.datum160.prime⟩
noncomputable def split : SplitData 80933 where
  t0 := Elkies28.K28R039.datum160.translatedRoot
  t1 := Elkies28.K28R039.datum161.translatedRoot
  t2 := Elkies28.K28R039.datum162.translatedRoot
  exponent := Elkies28.K28R039.datum160.exponent
  root0 := Elkies28.K28R039.datum160.root
  root1 := Elkies28.K28R039.datum161.root
  root2 := Elkies28.K28R039.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7977, by decide⟩ ⟨7978, by decide⟩ ⟨7979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134990) = [(7977, 2), (7978, 2), (7979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum160 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum161 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum162 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum160 (mem039 Elkies28.K28R039.datum160 hm0) ⟨7977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum161 (mem039 Elkies28.K28R039.datum161 hm1) ⟨7978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum162 (mem039 Elkies28.K28R039.datum162 hm2) ⟨7979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134990

namespace Row134991
local instance : Fact (Nat.Prime 81001) := ⟨Elkies28.K28R039.datum165.prime⟩
noncomputable def split : SplitData 81001 where
  t0 := Elkies28.K28R039.datum165.translatedRoot
  t1 := Elkies28.K28R039.datum166.translatedRoot
  t2 := Elkies28.K28R039.datum167.translatedRoot
  exponent := Elkies28.K28R039.datum165.exponent
  root0 := Elkies28.K28R039.datum165.root
  root1 := Elkies28.K28R039.datum166.root
  root2 := Elkies28.K28R039.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7982, by decide⟩ ⟨7983, by decide⟩ ⟨7984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134991) = [(7982, 2), (7983, 2), (7984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum165 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum166 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum167 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum165 (mem039 Elkies28.K28R039.datum165 hm0) ⟨7982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum166 (mem039 Elkies28.K28R039.datum166 hm1) ⟨7983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum167 (mem039 Elkies28.K28R039.datum167 hm2) ⟨7984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134991

namespace Row134992
local instance : Fact (Nat.Prime 81019) := ⟨Elkies28.K28R039.datum170.prime⟩
noncomputable def split : SplitData 81019 where
  t0 := Elkies28.K28R039.datum170.translatedRoot
  t1 := Elkies28.K28R039.datum171.translatedRoot
  t2 := Elkies28.K28R039.datum172.translatedRoot
  exponent := Elkies28.K28R039.datum170.exponent
  root0 := Elkies28.K28R039.datum170.root
  root1 := Elkies28.K28R039.datum171.root
  root2 := Elkies28.K28R039.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7987, by decide⟩ ⟨7988, by decide⟩ ⟨7989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134992) = [(7987, 2), (7988, 2), (7989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum170 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum171 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum172 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum170 (mem039 Elkies28.K28R039.datum170 hm0) ⟨7987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum171 (mem039 Elkies28.K28R039.datum171 hm1) ⟨7988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum172 (mem039 Elkies28.K28R039.datum172 hm2) ⟨7989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134992

namespace Row134993
local instance : Fact (Nat.Prime 81041) := ⟨Elkies28.K28R039.datum175.prime⟩
noncomputable def split : SplitData 81041 where
  t0 := Elkies28.K28R039.datum175.translatedRoot
  t1 := Elkies28.K28R039.datum176.translatedRoot
  t2 := Elkies28.K28R039.datum177.translatedRoot
  exponent := Elkies28.K28R039.datum175.exponent
  root0 := Elkies28.K28R039.datum175.root
  root1 := Elkies28.K28R039.datum176.root
  root2 := Elkies28.K28R039.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7992, by decide⟩ ⟨7993, by decide⟩ ⟨7994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134993) = [(7992, 2), (7993, 2), (7994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum175 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum176 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum177 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum175 (mem039 Elkies28.K28R039.datum175 hm0) ⟨7992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum176 (mem039 Elkies28.K28R039.datum176 hm1) ⟨7993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum177 (mem039 Elkies28.K28R039.datum177 hm2) ⟨7994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134993

namespace Row134994
local instance : Fact (Nat.Prime 81071) := ⟨Elkies28.K28R039.datum181.prime⟩
noncomputable def split : SplitData 81071 where
  t0 := Elkies28.K28R039.datum181.translatedRoot
  t1 := Elkies28.K28R039.datum182.translatedRoot
  t2 := Elkies28.K28R039.datum183.translatedRoot
  exponent := Elkies28.K28R039.datum181.exponent
  root0 := Elkies28.K28R039.datum181.root
  root1 := Elkies28.K28R039.datum182.root
  root2 := Elkies28.K28R039.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨7998, by decide⟩ ⟨7999, by decide⟩ ⟨8000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134994) = [(7998, 2), (7999, 2), (8000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum181 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum182 ∈ Elkies28.K28C039.rawData := by simp [Elkies28.K28C039.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum183 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum181 (mem039 Elkies28.K28R039.datum181 hm0) ⟨7998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum182 (mem039 Elkies28.K28R039.datum182 hm1) ⟨7999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum183 (mem040 Elkies28.K28R039.datum183 hm2) ⟨8000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134994

namespace Row134995
local instance : Fact (Nat.Prime 81283) := ⟨Elkies28.K28R039.datum195.prime⟩
noncomputable def split : SplitData 81283 where
  t0 := Elkies28.K28R039.datum195.translatedRoot
  t1 := Elkies28.K28R039.datum196.translatedRoot
  t2 := Elkies28.K28R039.datum197.translatedRoot
  exponent := Elkies28.K28R039.datum195.exponent
  root0 := Elkies28.K28R039.datum195.root
  root1 := Elkies28.K28R039.datum196.root
  root2 := Elkies28.K28R039.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8012, by decide⟩ ⟨8013, by decide⟩ ⟨8014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134995) = [(8012, 2), (8013, 2), (8014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum195 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum196 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R039.datum197 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R039.datum195 (mem040 Elkies28.K28R039.datum195 hm0) ⟨8012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum196 (mem040 Elkies28.K28R039.datum196 hm1) ⟨8013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R039.datum197 (mem040 Elkies28.K28R039.datum197 hm2) ⟨8014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134995

namespace Row134996
local instance : Fact (Nat.Prime 81343) := ⟨Elkies28.K28R040.datum000.prime⟩
noncomputable def split : SplitData 81343 where
  t0 := Elkies28.K28R040.datum000.translatedRoot
  t1 := Elkies28.K28R040.datum001.translatedRoot
  t2 := Elkies28.K28R040.datum002.translatedRoot
  exponent := Elkies28.K28R040.datum000.exponent
  root0 := Elkies28.K28R040.datum000.root
  root1 := Elkies28.K28R040.datum001.root
  root2 := Elkies28.K28R040.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8017, by decide⟩ ⟨8018, by decide⟩ ⟨8019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134996) = [(8017, 2), (8018, 2), (8019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum000 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum001 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum002 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum000 (mem040 Elkies28.K28R040.datum000 hm0) ⟨8017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum001 (mem040 Elkies28.K28R040.datum001 hm1) ⟨8018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum002 (mem040 Elkies28.K28R040.datum002 hm2) ⟨8019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134996

namespace Row134997
local instance : Fact (Nat.Prime 81509) := ⟨Elkies28.K28R040.datum011.prime⟩
noncomputable def split : SplitData 81509 where
  t0 := Elkies28.K28R040.datum011.translatedRoot
  t1 := Elkies28.K28R040.datum012.translatedRoot
  t2 := Elkies28.K28R040.datum013.translatedRoot
  exponent := Elkies28.K28R040.datum011.exponent
  root0 := Elkies28.K28R040.datum011.root
  root1 := Elkies28.K28R040.datum012.root
  root2 := Elkies28.K28R040.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8028, by decide⟩ ⟨8029, by decide⟩ ⟨8030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134997) = [(8028, 2), (8029, 2), (8030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum011 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum012 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum013 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum011 (mem040 Elkies28.K28R040.datum011 hm0) ⟨8028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum012 (mem040 Elkies28.K28R040.datum012 hm1) ⟨8029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum013 (mem040 Elkies28.K28R040.datum013 hm2) ⟨8030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134997

namespace Row134998
local instance : Fact (Nat.Prime 81533) := ⟨Elkies28.K28R040.datum016.prime⟩
noncomputable def split : SplitData 81533 where
  t0 := Elkies28.K28R040.datum016.translatedRoot
  t1 := Elkies28.K28R040.datum017.translatedRoot
  t2 := Elkies28.K28R040.datum018.translatedRoot
  exponent := Elkies28.K28R040.datum016.exponent
  root0 := Elkies28.K28R040.datum016.root
  root1 := Elkies28.K28R040.datum017.root
  root2 := Elkies28.K28R040.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8033, by decide⟩ ⟨8034, by decide⟩ ⟨8035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134998) = [(8033, 2), (8034, 2), (8035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum016 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum017 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum018 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum016 (mem040 Elkies28.K28R040.datum016 hm0) ⟨8033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum017 (mem040 Elkies28.K28R040.datum017 hm1) ⟨8034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum018 (mem040 Elkies28.K28R040.datum018 hm2) ⟨8035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134998

namespace Row134999
local instance : Fact (Nat.Prime 81703) := ⟨Elkies28.K28R040.datum026.prime⟩
noncomputable def split : SplitData 81703 where
  t0 := Elkies28.K28R040.datum026.translatedRoot
  t1 := Elkies28.K28R040.datum027.translatedRoot
  t2 := Elkies28.K28R040.datum028.translatedRoot
  exponent := Elkies28.K28R040.datum026.exponent
  root0 := Elkies28.K28R040.datum026.root
  root1 := Elkies28.K28R040.datum027.root
  root2 := Elkies28.K28R040.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8043, by decide⟩ ⟨8044, by decide⟩ ⟨8045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134999) = [(8043, 2), (8044, 2), (8045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum026 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum027 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum028 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum026 (mem040 Elkies28.K28R040.datum026 hm0) ⟨8043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum027 (mem040 Elkies28.K28R040.datum027 hm1) ⟨8044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum028 (mem040 Elkies28.K28R040.datum028 hm2) ⟨8045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134999

namespace Row135000
local instance : Fact (Nat.Prime 81899) := ⟨Elkies28.K28R040.datum033.prime⟩
noncomputable def split : SplitData 81899 where
  t0 := Elkies28.K28R040.datum033.translatedRoot
  t1 := Elkies28.K28R040.datum034.translatedRoot
  t2 := Elkies28.K28R040.datum035.translatedRoot
  exponent := Elkies28.K28R040.datum033.exponent
  root0 := Elkies28.K28R040.datum033.root
  root1 := Elkies28.K28R040.datum034.root
  root2 := Elkies28.K28R040.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8050, by decide⟩ ⟨8051, by decide⟩ ⟨8052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135000) = [(8050, 2), (8051, 2), (8052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum033 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum034 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum035 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum033 (mem040 Elkies28.K28R040.datum033 hm0) ⟨8050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum034 (mem040 Elkies28.K28R040.datum034 hm1) ⟨8051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum035 (mem040 Elkies28.K28R040.datum035 hm2) ⟨8052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135000

namespace Row135001
local instance : Fact (Nat.Prime 81931) := ⟨Elkies28.K28R040.datum038.prime⟩
noncomputable def split : SplitData 81931 where
  t0 := Elkies28.K28R040.datum038.translatedRoot
  t1 := Elkies28.K28R040.datum039.translatedRoot
  t2 := Elkies28.K28R040.datum040.translatedRoot
  exponent := Elkies28.K28R040.datum038.exponent
  root0 := Elkies28.K28R040.datum038.root
  root1 := Elkies28.K28R040.datum039.root
  root2 := Elkies28.K28R040.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8055, by decide⟩ ⟨8056, by decide⟩ ⟨8057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135001) = [(8055, 2), (8056, 2), (8057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum038 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum039 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum040 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum038 (mem040 Elkies28.K28R040.datum038 hm0) ⟨8055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum039 (mem040 Elkies28.K28R040.datum039 hm1) ⟨8056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum040 (mem040 Elkies28.K28R040.datum040 hm2) ⟨8057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135001

namespace Row135002
local instance : Fact (Nat.Prime 81953) := ⟨Elkies28.K28R040.datum043.prime⟩
noncomputable def split : SplitData 81953 where
  t0 := Elkies28.K28R040.datum043.translatedRoot
  t1 := Elkies28.K28R040.datum044.translatedRoot
  t2 := Elkies28.K28R040.datum045.translatedRoot
  exponent := Elkies28.K28R040.datum043.exponent
  root0 := Elkies28.K28R040.datum043.root
  root1 := Elkies28.K28R040.datum044.root
  root2 := Elkies28.K28R040.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8060, by decide⟩ ⟨8061, by decide⟩ ⟨8062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135002) = [(8060, 2), (8061, 2), (8062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum043 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum044 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum045 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum043 (mem040 Elkies28.K28R040.datum043 hm0) ⟨8060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum044 (mem040 Elkies28.K28R040.datum044 hm1) ⟨8061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum045 (mem040 Elkies28.K28R040.datum045 hm2) ⟨8062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135002

namespace Row135003
local instance : Fact (Nat.Prime 81973) := ⟨Elkies28.K28R040.datum047.prime⟩
noncomputable def split : SplitData 81973 where
  t0 := Elkies28.K28R040.datum047.translatedRoot
  t1 := Elkies28.K28R040.datum048.translatedRoot
  t2 := Elkies28.K28R040.datum049.translatedRoot
  exponent := Elkies28.K28R040.datum047.exponent
  root0 := Elkies28.K28R040.datum047.root
  root1 := Elkies28.K28R040.datum048.root
  root2 := Elkies28.K28R040.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8064, by decide⟩ ⟨8065, by decide⟩ ⟨8066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135003) = [(8064, 2), (8065, 2), (8066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum047 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum048 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum049 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum047 (mem040 Elkies28.K28R040.datum047 hm0) ⟨8064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum048 (mem040 Elkies28.K28R040.datum048 hm1) ⟨8065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum049 (mem040 Elkies28.K28R040.datum049 hm2) ⟨8066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135003

namespace Row135004
local instance : Fact (Nat.Prime 82007) := ⟨Elkies28.K28R040.datum050.prime⟩
noncomputable def split : SplitData 82007 where
  t0 := Elkies28.K28R040.datum050.translatedRoot
  t1 := Elkies28.K28R040.datum051.translatedRoot
  t2 := Elkies28.K28R040.datum052.translatedRoot
  exponent := Elkies28.K28R040.datum050.exponent
  root0 := Elkies28.K28R040.datum050.root
  root1 := Elkies28.K28R040.datum051.root
  root2 := Elkies28.K28R040.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8067, by decide⟩ ⟨8068, by decide⟩ ⟨8069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135004) = [(8067, 2), (8068, 2), (8069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum050 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum051 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum052 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum050 (mem040 Elkies28.K28R040.datum050 hm0) ⟨8067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum051 (mem040 Elkies28.K28R040.datum051 hm1) ⟨8068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum052 (mem040 Elkies28.K28R040.datum052 hm2) ⟨8069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135004

namespace Row135005
local instance : Fact (Nat.Prime 82009) := ⟨Elkies28.K28R040.datum053.prime⟩
noncomputable def split : SplitData 82009 where
  t0 := Elkies28.K28R040.datum053.translatedRoot
  t1 := Elkies28.K28R040.datum054.translatedRoot
  t2 := Elkies28.K28R040.datum055.translatedRoot
  exponent := Elkies28.K28R040.datum053.exponent
  root0 := Elkies28.K28R040.datum053.root
  root1 := Elkies28.K28R040.datum054.root
  root2 := Elkies28.K28R040.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8070, by decide⟩ ⟨8071, by decide⟩ ⟨8072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135005) = [(8070, 2), (8071, 2), (8072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum053 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum054 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum055 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum053 (mem040 Elkies28.K28R040.datum053 hm0) ⟨8070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum054 (mem040 Elkies28.K28R040.datum054 hm1) ⟨8071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum055 (mem040 Elkies28.K28R040.datum055 hm2) ⟨8072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135005

namespace Row135006
local instance : Fact (Nat.Prime 82129) := ⟨Elkies28.K28R040.datum058.prime⟩
noncomputable def split : SplitData 82129 where
  t0 := Elkies28.K28R040.datum058.translatedRoot
  t1 := Elkies28.K28R040.datum059.translatedRoot
  t2 := Elkies28.K28R040.datum060.translatedRoot
  exponent := Elkies28.K28R040.datum058.exponent
  root0 := Elkies28.K28R040.datum058.root
  root1 := Elkies28.K28R040.datum059.root
  root2 := Elkies28.K28R040.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8075, by decide⟩ ⟨8076, by decide⟩ ⟨8077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135006) = [(8075, 2), (8076, 2), (8077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum058 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum059 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum060 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum058 (mem040 Elkies28.K28R040.datum058 hm0) ⟨8075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum059 (mem040 Elkies28.K28R040.datum059 hm1) ⟨8076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum060 (mem040 Elkies28.K28R040.datum060 hm2) ⟨8077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135006

namespace Row135007
local instance : Fact (Nat.Prime 82139) := ⟨Elkies28.K28R040.datum061.prime⟩
noncomputable def split : SplitData 82139 where
  t0 := Elkies28.K28R040.datum061.translatedRoot
  t1 := Elkies28.K28R040.datum062.translatedRoot
  t2 := Elkies28.K28R040.datum063.translatedRoot
  exponent := Elkies28.K28R040.datum061.exponent
  root0 := Elkies28.K28R040.datum061.root
  root1 := Elkies28.K28R040.datum062.root
  root2 := Elkies28.K28R040.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8078, by decide⟩ ⟨8079, by decide⟩ ⟨8080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135007) = [(8078, 2), (8079, 2), (8080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum061 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum062 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum063 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum061 (mem040 Elkies28.K28R040.datum061 hm0) ⟨8078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum062 (mem040 Elkies28.K28R040.datum062 hm1) ⟨8079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum063 (mem040 Elkies28.K28R040.datum063 hm2) ⟨8080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135007

namespace Row135008
local instance : Fact (Nat.Prime 82189) := ⟨Elkies28.K28R040.datum066.prime⟩
noncomputable def split : SplitData 82189 where
  t0 := Elkies28.K28R040.datum066.translatedRoot
  t1 := Elkies28.K28R040.datum067.translatedRoot
  t2 := Elkies28.K28R040.datum068.translatedRoot
  exponent := Elkies28.K28R040.datum066.exponent
  root0 := Elkies28.K28R040.datum066.root
  root1 := Elkies28.K28R040.datum067.root
  root2 := Elkies28.K28R040.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8083, by decide⟩ ⟨8084, by decide⟩ ⟨8085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135008) = [(8083, 2), (8084, 2), (8085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum066 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum067 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum068 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum066 (mem040 Elkies28.K28R040.datum066 hm0) ⟨8083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum067 (mem040 Elkies28.K28R040.datum067 hm1) ⟨8084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum068 (mem040 Elkies28.K28R040.datum068 hm2) ⟨8085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135008

namespace Row135009
local instance : Fact (Nat.Prime 82549) := ⟨Elkies28.K28R040.datum087.prime⟩
noncomputable def split : SplitData 82549 where
  t0 := Elkies28.K28R040.datum087.translatedRoot
  t1 := Elkies28.K28R040.datum088.translatedRoot
  t2 := Elkies28.K28R040.datum089.translatedRoot
  exponent := Elkies28.K28R040.datum087.exponent
  root0 := Elkies28.K28R040.datum087.root
  root1 := Elkies28.K28R040.datum088.root
  root2 := Elkies28.K28R040.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8104, by decide⟩ ⟨8105, by decide⟩ ⟨8106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135009) = [(8104, 2), (8105, 2), (8106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum087 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum088 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum089 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum087 (mem040 Elkies28.K28R040.datum087 hm0) ⟨8104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum088 (mem040 Elkies28.K28R040.datum088 hm1) ⟨8105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum089 (mem040 Elkies28.K28R040.datum089 hm2) ⟨8106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135009

namespace Row135010
local instance : Fact (Nat.Prime 82699) := ⟨Elkies28.K28R040.datum096.prime⟩
noncomputable def split : SplitData 82699 where
  t0 := Elkies28.K28R040.datum096.translatedRoot
  t1 := Elkies28.K28R040.datum097.translatedRoot
  t2 := Elkies28.K28R040.datum098.translatedRoot
  exponent := Elkies28.K28R040.datum096.exponent
  root0 := Elkies28.K28R040.datum096.root
  root1 := Elkies28.K28R040.datum097.root
  root2 := Elkies28.K28R040.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8113, by decide⟩ ⟨8114, by decide⟩ ⟨8115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135010) = [(8113, 2), (8114, 2), (8115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum096 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum097 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum098 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum096 (mem040 Elkies28.K28R040.datum096 hm0) ⟨8113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum097 (mem040 Elkies28.K28R040.datum097 hm1) ⟨8114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum098 (mem040 Elkies28.K28R040.datum098 hm2) ⟨8115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135010

namespace Row135011
local instance : Fact (Nat.Prime 82723) := ⟨Elkies28.K28R040.datum100.prime⟩
noncomputable def split : SplitData 82723 where
  t0 := Elkies28.K28R040.datum100.translatedRoot
  t1 := Elkies28.K28R040.datum101.translatedRoot
  t2 := Elkies28.K28R040.datum102.translatedRoot
  exponent := Elkies28.K28R040.datum100.exponent
  root0 := Elkies28.K28R040.datum100.root
  root1 := Elkies28.K28R040.datum101.root
  root2 := Elkies28.K28R040.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8117, by decide⟩ ⟨8118, by decide⟩ ⟨8119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135011) = [(8117, 2), (8118, 2), (8119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum100 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum101 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum102 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum100 (mem040 Elkies28.K28R040.datum100 hm0) ⟨8117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum101 (mem040 Elkies28.K28R040.datum101 hm1) ⟨8118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum102 (mem040 Elkies28.K28R040.datum102 hm2) ⟨8119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135011

namespace Row135012
local instance : Fact (Nat.Prime 82781) := ⟨Elkies28.K28R040.datum106.prime⟩
noncomputable def split : SplitData 82781 where
  t0 := Elkies28.K28R040.datum106.translatedRoot
  t1 := Elkies28.K28R040.datum107.translatedRoot
  t2 := Elkies28.K28R040.datum108.translatedRoot
  exponent := Elkies28.K28R040.datum106.exponent
  root0 := Elkies28.K28R040.datum106.root
  root1 := Elkies28.K28R040.datum107.root
  root2 := Elkies28.K28R040.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8123, by decide⟩ ⟨8124, by decide⟩ ⟨8125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135012) = [(8123, 2), (8124, 2), (8125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum106 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum107 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum108 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum106 (mem040 Elkies28.K28R040.datum106 hm0) ⟨8123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum107 (mem040 Elkies28.K28R040.datum107 hm1) ⟨8124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum108 (mem040 Elkies28.K28R040.datum108 hm2) ⟨8125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135012

namespace Row135013
local instance : Fact (Nat.Prime 82793) := ⟨Elkies28.K28R040.datum109.prime⟩
noncomputable def split : SplitData 82793 where
  t0 := Elkies28.K28R040.datum109.translatedRoot
  t1 := Elkies28.K28R040.datum110.translatedRoot
  t2 := Elkies28.K28R040.datum111.translatedRoot
  exponent := Elkies28.K28R040.datum109.exponent
  root0 := Elkies28.K28R040.datum109.root
  root1 := Elkies28.K28R040.datum110.root
  root2 := Elkies28.K28R040.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8126, by decide⟩ ⟨8127, by decide⟩ ⟨8128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135013) = [(8126, 2), (8127, 2), (8128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum109 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum110 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum111 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum109 (mem040 Elkies28.K28R040.datum109 hm0) ⟨8126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum110 (mem040 Elkies28.K28R040.datum110 hm1) ⟨8127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum111 (mem040 Elkies28.K28R040.datum111 hm2) ⟨8128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135013

namespace Row135014
local instance : Fact (Nat.Prime 82913) := ⟨Elkies28.K28R040.datum115.prime⟩
noncomputable def split : SplitData 82913 where
  t0 := Elkies28.K28R040.datum115.translatedRoot
  t1 := Elkies28.K28R040.datum116.translatedRoot
  t2 := Elkies28.K28R040.datum117.translatedRoot
  exponent := Elkies28.K28R040.datum115.exponent
  root0 := Elkies28.K28R040.datum115.root
  root1 := Elkies28.K28R040.datum116.root
  root2 := Elkies28.K28R040.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8132, by decide⟩ ⟨8133, by decide⟩ ⟨8134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135014) = [(8132, 2), (8133, 2), (8134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum115 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum116 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum117 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum115 (mem040 Elkies28.K28R040.datum115 hm0) ⟨8132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum116 (mem040 Elkies28.K28R040.datum116 hm1) ⟨8133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum117 (mem040 Elkies28.K28R040.datum117 hm2) ⟨8134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135014

namespace Row135015
local instance : Fact (Nat.Prime 82997) := ⟨Elkies28.K28R040.datum120.prime⟩
noncomputable def split : SplitData 82997 where
  t0 := Elkies28.K28R040.datum120.translatedRoot
  t1 := Elkies28.K28R040.datum121.translatedRoot
  t2 := Elkies28.K28R040.datum122.translatedRoot
  exponent := Elkies28.K28R040.datum120.exponent
  root0 := Elkies28.K28R040.datum120.root
  root1 := Elkies28.K28R040.datum121.root
  root2 := Elkies28.K28R040.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8137, by decide⟩ ⟨8138, by decide⟩ ⟨8139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135015) = [(8137, 2), (8138, 2), (8139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum120 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum121 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum122 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum120 (mem040 Elkies28.K28R040.datum120 hm0) ⟨8137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum121 (mem040 Elkies28.K28R040.datum121 hm1) ⟨8138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum122 (mem040 Elkies28.K28R040.datum122 hm2) ⟨8139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135015

namespace Row135016
local instance : Fact (Nat.Prime 83077) := ⟨Elkies28.K28R040.datum128.prime⟩
noncomputable def split : SplitData 83077 where
  t0 := Elkies28.K28R040.datum128.translatedRoot
  t1 := Elkies28.K28R040.datum129.translatedRoot
  t2 := Elkies28.K28R040.datum130.translatedRoot
  exponent := Elkies28.K28R040.datum128.exponent
  root0 := Elkies28.K28R040.datum128.root
  root1 := Elkies28.K28R040.datum129.root
  root2 := Elkies28.K28R040.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8145, by decide⟩ ⟨8146, by decide⟩ ⟨8147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135016) = [(8145, 2), (8146, 2), (8147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum128 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum129 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum130 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum128 (mem040 Elkies28.K28R040.datum128 hm0) ⟨8145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum129 (mem040 Elkies28.K28R040.datum129 hm1) ⟨8146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum130 (mem040 Elkies28.K28R040.datum130 hm2) ⟨8147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135016

namespace Row135017
local instance : Fact (Nat.Prime 83357) := ⟨Elkies28.K28R040.datum143.prime⟩
noncomputable def split : SplitData 83357 where
  t0 := Elkies28.K28R040.datum143.translatedRoot
  t1 := Elkies28.K28R040.datum144.translatedRoot
  t2 := Elkies28.K28R040.datum145.translatedRoot
  exponent := Elkies28.K28R040.datum143.exponent
  root0 := Elkies28.K28R040.datum143.root
  root1 := Elkies28.K28R040.datum144.root
  root2 := Elkies28.K28R040.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8160, by decide⟩ ⟨8161, by decide⟩ ⟨8162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135017) = [(8160, 2), (8161, 2), (8162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum143 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum144 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum145 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum143 (mem040 Elkies28.K28R040.datum143 hm0) ⟨8160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum144 (mem040 Elkies28.K28R040.datum144 hm1) ⟨8161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum145 (mem040 Elkies28.K28R040.datum145 hm2) ⟨8162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135017

namespace Row135018
local instance : Fact (Nat.Prime 83431) := ⟨Elkies28.K28R040.datum150.prime⟩
noncomputable def split : SplitData 83431 where
  t0 := Elkies28.K28R040.datum150.translatedRoot
  t1 := Elkies28.K28R040.datum151.translatedRoot
  t2 := Elkies28.K28R040.datum152.translatedRoot
  exponent := Elkies28.K28R040.datum150.exponent
  root0 := Elkies28.K28R040.datum150.root
  root1 := Elkies28.K28R040.datum151.root
  root2 := Elkies28.K28R040.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8167, by decide⟩ ⟨8168, by decide⟩ ⟨8169, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135018) = [(8167, 2), (8168, 2), (8169, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum150 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum151 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum152 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum150 (mem040 Elkies28.K28R040.datum150 hm0) ⟨8167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum151 (mem040 Elkies28.K28R040.datum151 hm1) ⟨8168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum152 (mem040 Elkies28.K28R040.datum152 hm2) ⟨8169, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135018

namespace Row135019
local instance : Fact (Nat.Prime 83437) := ⟨Elkies28.K28R040.datum153.prime⟩
noncomputable def split : SplitData 83437 where
  t0 := Elkies28.K28R040.datum153.translatedRoot
  t1 := Elkies28.K28R040.datum154.translatedRoot
  t2 := Elkies28.K28R040.datum155.translatedRoot
  exponent := Elkies28.K28R040.datum153.exponent
  root0 := Elkies28.K28R040.datum153.root
  root1 := Elkies28.K28R040.datum154.root
  root2 := Elkies28.K28R040.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8170, by decide⟩ ⟨8171, by decide⟩ ⟨8172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135019) = [(8170, 2), (8171, 2), (8172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum153 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum154 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum155 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum153 (mem040 Elkies28.K28R040.datum153 hm0) ⟨8170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum154 (mem040 Elkies28.K28R040.datum154 hm1) ⟨8171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum155 (mem040 Elkies28.K28R040.datum155 hm2) ⟨8172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135019

namespace Row135020
local instance : Fact (Nat.Prime 83449) := ⟨Elkies28.K28R040.datum156.prime⟩
noncomputable def split : SplitData 83449 where
  t0 := Elkies28.K28R040.datum156.translatedRoot
  t1 := Elkies28.K28R040.datum157.translatedRoot
  t2 := Elkies28.K28R040.datum158.translatedRoot
  exponent := Elkies28.K28R040.datum156.exponent
  root0 := Elkies28.K28R040.datum156.root
  root1 := Elkies28.K28R040.datum157.root
  root2 := Elkies28.K28R040.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8173, by decide⟩ ⟨8174, by decide⟩ ⟨8175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135020) = [(8173, 2), (8174, 2), (8175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum156 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum157 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum158 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum156 (mem040 Elkies28.K28R040.datum156 hm0) ⟨8173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum157 (mem040 Elkies28.K28R040.datum157 hm1) ⟨8174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum158 (mem040 Elkies28.K28R040.datum158 hm2) ⟨8175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135020

namespace Row135021
local instance : Fact (Nat.Prime 83563) := ⟨Elkies28.K28R040.datum164.prime⟩
noncomputable def split : SplitData 83563 where
  t0 := Elkies28.K28R040.datum164.translatedRoot
  t1 := Elkies28.K28R040.datum165.translatedRoot
  t2 := Elkies28.K28R040.datum166.translatedRoot
  exponent := Elkies28.K28R040.datum164.exponent
  root0 := Elkies28.K28R040.datum164.root
  root1 := Elkies28.K28R040.datum165.root
  root2 := Elkies28.K28R040.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8181, by decide⟩ ⟨8182, by decide⟩ ⟨8183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135021) = [(8181, 2), (8182, 2), (8183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum164 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum165 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum166 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum164 (mem040 Elkies28.K28R040.datum164 hm0) ⟨8181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum165 (mem040 Elkies28.K28R040.datum165 hm1) ⟨8182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum166 (mem040 Elkies28.K28R040.datum166 hm2) ⟨8183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135021

namespace Row135022
local instance : Fact (Nat.Prime 83617) := ⟨Elkies28.K28R040.datum170.prime⟩
noncomputable def split : SplitData 83617 where
  t0 := Elkies28.K28R040.datum170.translatedRoot
  t1 := Elkies28.K28R040.datum171.translatedRoot
  t2 := Elkies28.K28R040.datum172.translatedRoot
  exponent := Elkies28.K28R040.datum170.exponent
  root0 := Elkies28.K28R040.datum170.root
  root1 := Elkies28.K28R040.datum171.root
  root2 := Elkies28.K28R040.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8187, by decide⟩ ⟨8188, by decide⟩ ⟨8189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135022) = [(8187, 2), (8188, 2), (8189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum170 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum171 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum172 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum170 (mem040 Elkies28.K28R040.datum170 hm0) ⟨8187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum171 (mem040 Elkies28.K28R040.datum171 hm1) ⟨8188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum172 (mem040 Elkies28.K28R040.datum172 hm2) ⟨8189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135022

namespace Row135023
local instance : Fact (Nat.Prime 83639) := ⟨Elkies28.K28R040.datum174.prime⟩
noncomputable def split : SplitData 83639 where
  t0 := Elkies28.K28R040.datum174.translatedRoot
  t1 := Elkies28.K28R040.datum175.translatedRoot
  t2 := Elkies28.K28R040.datum176.translatedRoot
  exponent := Elkies28.K28R040.datum174.exponent
  root0 := Elkies28.K28R040.datum174.root
  root1 := Elkies28.K28R040.datum175.root
  root2 := Elkies28.K28R040.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8191, by decide⟩ ⟨8192, by decide⟩ ⟨8193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135023) = [(8191, 2), (8192, 2), (8193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum174 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum175 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum176 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum174 (mem040 Elkies28.K28R040.datum174 hm0) ⟨8191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum175 (mem040 Elkies28.K28R040.datum175 hm1) ⟨8192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum176 (mem040 Elkies28.K28R040.datum176 hm2) ⟨8193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135023

namespace Row135024
local instance : Fact (Nat.Prime 83717) := ⟨Elkies28.K28R040.datum181.prime⟩
noncomputable def split : SplitData 83717 where
  t0 := Elkies28.K28R040.datum181.translatedRoot
  t1 := Elkies28.K28R040.datum182.translatedRoot
  t2 := Elkies28.K28R040.datum183.translatedRoot
  exponent := Elkies28.K28R040.datum181.exponent
  root0 := Elkies28.K28R040.datum181.root
  root1 := Elkies28.K28R040.datum182.root
  root2 := Elkies28.K28R040.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8198, by decide⟩ ⟨8199, by decide⟩ ⟨8200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135024) = [(8198, 2), (8199, 2), (8200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum181 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum182 ∈ Elkies28.K28C040.rawData := by simp [Elkies28.K28C040.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum183 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum181 (mem040 Elkies28.K28R040.datum181 hm0) ⟨8198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum182 (mem040 Elkies28.K28R040.datum182 hm1) ⟨8199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum183 (mem041 Elkies28.K28R040.datum183 hm2) ⟨8200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135024

namespace Row135025
local instance : Fact (Nat.Prime 83833) := ⟨Elkies28.K28R040.datum185.prime⟩
noncomputable def split : SplitData 83833 where
  t0 := Elkies28.K28R040.datum185.translatedRoot
  t1 := Elkies28.K28R040.datum186.translatedRoot
  t2 := Elkies28.K28R040.datum187.translatedRoot
  exponent := Elkies28.K28R040.datum185.exponent
  root0 := Elkies28.K28R040.datum185.root
  root1 := Elkies28.K28R040.datum186.root
  root2 := Elkies28.K28R040.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8202, by decide⟩ ⟨8203, by decide⟩ ⟨8204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135025) = [(8202, 2), (8203, 2), (8204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum185 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum186 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum187 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum185 (mem041 Elkies28.K28R040.datum185 hm0) ⟨8202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum186 (mem041 Elkies28.K28R040.datum186 hm1) ⟨8203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum187 (mem041 Elkies28.K28R040.datum187 hm2) ⟨8204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135025

namespace Row135026
local instance : Fact (Nat.Prime 83869) := ⟨Elkies28.K28R040.datum190.prime⟩
noncomputable def split : SplitData 83869 where
  t0 := Elkies28.K28R040.datum190.translatedRoot
  t1 := Elkies28.K28R040.datum191.translatedRoot
  t2 := Elkies28.K28R040.datum192.translatedRoot
  exponent := Elkies28.K28R040.datum190.exponent
  root0 := Elkies28.K28R040.datum190.root
  root1 := Elkies28.K28R040.datum191.root
  root2 := Elkies28.K28R040.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8207, by decide⟩ ⟨8208, by decide⟩ ⟨8209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135026) = [(8207, 2), (8208, 2), (8209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum190 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum191 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum192 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum190 (mem041 Elkies28.K28R040.datum190 hm0) ⟨8207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum191 (mem041 Elkies28.K28R040.datum191 hm1) ⟨8208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum192 (mem041 Elkies28.K28R040.datum192 hm2) ⟨8209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135026

namespace Row135027
local instance : Fact (Nat.Prime 83969) := ⟨Elkies28.K28R040.datum197.prime⟩
noncomputable def split : SplitData 83969 where
  t0 := Elkies28.K28R040.datum197.translatedRoot
  t1 := Elkies28.K28R040.datum198.translatedRoot
  t2 := Elkies28.K28R040.datum199.translatedRoot
  exponent := Elkies28.K28R040.datum197.exponent
  root0 := Elkies28.K28R040.datum197.root
  root1 := Elkies28.K28R040.datum198.root
  root2 := Elkies28.K28R040.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8214, by decide⟩ ⟨8215, by decide⟩ ⟨8216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135027) = [(8214, 2), (8215, 2), (8216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum197 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum198 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum199 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R040.datum197 (mem041 Elkies28.K28R040.datum197 hm0) ⟨8214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum198 (mem041 Elkies28.K28R040.datum198 hm1) ⟨8215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R040.datum199 (mem041 Elkies28.K28R040.datum199 hm2) ⟨8216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135027

namespace Row135028
local instance : Fact (Nat.Prime 83983) := ⟨Elkies28.K28R041.datum000.prime⟩
noncomputable def split : SplitData 83983 where
  t0 := Elkies28.K28R041.datum000.translatedRoot
  t1 := Elkies28.K28R041.datum001.translatedRoot
  t2 := Elkies28.K28R041.datum002.translatedRoot
  exponent := Elkies28.K28R041.datum000.exponent
  root0 := Elkies28.K28R041.datum000.root
  root1 := Elkies28.K28R041.datum001.root
  root2 := Elkies28.K28R041.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8217, by decide⟩ ⟨8218, by decide⟩ ⟨8219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135028) = [(8217, 2), (8218, 2), (8219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum000 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum001 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum002 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum000 (mem041 Elkies28.K28R041.datum000 hm0) ⟨8217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum001 (mem041 Elkies28.K28R041.datum001 hm1) ⟨8218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum002 (mem041 Elkies28.K28R041.datum002 hm2) ⟨8219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135028

namespace Row135029
local instance : Fact (Nat.Prime 84121) := ⟨Elkies28.K28R041.datum005.prime⟩
noncomputable def split : SplitData 84121 where
  t0 := Elkies28.K28R041.datum005.translatedRoot
  t1 := Elkies28.K28R041.datum006.translatedRoot
  t2 := Elkies28.K28R041.datum007.translatedRoot
  exponent := Elkies28.K28R041.datum005.exponent
  root0 := Elkies28.K28R041.datum005.root
  root1 := Elkies28.K28R041.datum006.root
  root2 := Elkies28.K28R041.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8222, by decide⟩ ⟨8223, by decide⟩ ⟨8224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135029) = [(8222, 2), (8223, 2), (8224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum005 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum006 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum007 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum005 (mem041 Elkies28.K28R041.datum005 hm0) ⟨8222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum006 (mem041 Elkies28.K28R041.datum006 hm1) ⟨8223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum007 (mem041 Elkies28.K28R041.datum007 hm2) ⟨8224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135029

namespace Row135030
local instance : Fact (Nat.Prime 84163) := ⟨Elkies28.K28R041.datum009.prime⟩
noncomputable def split : SplitData 84163 where
  t0 := Elkies28.K28R041.datum009.translatedRoot
  t1 := Elkies28.K28R041.datum010.translatedRoot
  t2 := Elkies28.K28R041.datum011.translatedRoot
  exponent := Elkies28.K28R041.datum009.exponent
  root0 := Elkies28.K28R041.datum009.root
  root1 := Elkies28.K28R041.datum010.root
  root2 := Elkies28.K28R041.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8226, by decide⟩ ⟨8227, by decide⟩ ⟨8228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135030) = [(8226, 2), (8227, 2), (8228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum009 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum010 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum011 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum009 (mem041 Elkies28.K28R041.datum009 hm0) ⟨8226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum010 (mem041 Elkies28.K28R041.datum010 hm1) ⟨8227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum011 (mem041 Elkies28.K28R041.datum011 hm2) ⟨8228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135030

namespace Row135031
local instance : Fact (Nat.Prime 84179) := ⟨Elkies28.K28R041.datum012.prime⟩
noncomputable def split : SplitData 84179 where
  t0 := Elkies28.K28R041.datum012.translatedRoot
  t1 := Elkies28.K28R041.datum013.translatedRoot
  t2 := Elkies28.K28R041.datum014.translatedRoot
  exponent := Elkies28.K28R041.datum012.exponent
  root0 := Elkies28.K28R041.datum012.root
  root1 := Elkies28.K28R041.datum013.root
  root2 := Elkies28.K28R041.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8229, by decide⟩ ⟨8230, by decide⟩ ⟨8231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135031) = [(8229, 2), (8230, 2), (8231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum012 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum013 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum014 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum012 (mem041 Elkies28.K28R041.datum012 hm0) ⟨8229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum013 (mem041 Elkies28.K28R041.datum013 hm1) ⟨8230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum014 (mem041 Elkies28.K28R041.datum014 hm2) ⟨8231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135031

namespace Row135032
local instance : Fact (Nat.Prime 84223) := ⟨Elkies28.K28R041.datum016.prime⟩
noncomputable def split : SplitData 84223 where
  t0 := Elkies28.K28R041.datum016.translatedRoot
  t1 := Elkies28.K28R041.datum017.translatedRoot
  t2 := Elkies28.K28R041.datum018.translatedRoot
  exponent := Elkies28.K28R041.datum016.exponent
  root0 := Elkies28.K28R041.datum016.root
  root1 := Elkies28.K28R041.datum017.root
  root2 := Elkies28.K28R041.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8233, by decide⟩ ⟨8234, by decide⟩ ⟨8235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135032) = [(8233, 2), (8234, 2), (8235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum016 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum017 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum018 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum016 (mem041 Elkies28.K28R041.datum016 hm0) ⟨8233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum017 (mem041 Elkies28.K28R041.datum017 hm1) ⟨8234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum018 (mem041 Elkies28.K28R041.datum018 hm2) ⟨8235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135032

namespace Row135033
local instance : Fact (Nat.Prime 84299) := ⟨Elkies28.K28R041.datum020.prime⟩
noncomputable def split : SplitData 84299 where
  t0 := Elkies28.K28R041.datum020.translatedRoot
  t1 := Elkies28.K28R041.datum021.translatedRoot
  t2 := Elkies28.K28R041.datum022.translatedRoot
  exponent := Elkies28.K28R041.datum020.exponent
  root0 := Elkies28.K28R041.datum020.root
  root1 := Elkies28.K28R041.datum021.root
  root2 := Elkies28.K28R041.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8237, by decide⟩ ⟨8238, by decide⟩ ⟨8239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135033) = [(8237, 2), (8238, 2), (8239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum020 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum021 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum022 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum020 (mem041 Elkies28.K28R041.datum020 hm0) ⟨8237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum021 (mem041 Elkies28.K28R041.datum021 hm1) ⟨8238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum022 (mem041 Elkies28.K28R041.datum022 hm2) ⟨8239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135033

namespace Row135034
local instance : Fact (Nat.Prime 84313) := ⟨Elkies28.K28R041.datum023.prime⟩
noncomputable def split : SplitData 84313 where
  t0 := Elkies28.K28R041.datum023.translatedRoot
  t1 := Elkies28.K28R041.datum024.translatedRoot
  t2 := Elkies28.K28R041.datum025.translatedRoot
  exponent := Elkies28.K28R041.datum023.exponent
  root0 := Elkies28.K28R041.datum023.root
  root1 := Elkies28.K28R041.datum024.root
  root2 := Elkies28.K28R041.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8240, by decide⟩ ⟨8241, by decide⟩ ⟨8242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135034) = [(8240, 2), (8241, 2), (8242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum023 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum024 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum025 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum023 (mem041 Elkies28.K28R041.datum023 hm0) ⟨8240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum024 (mem041 Elkies28.K28R041.datum024 hm1) ⟨8241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum025 (mem041 Elkies28.K28R041.datum025 hm2) ⟨8242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135034

namespace Row135035
local instance : Fact (Nat.Prime 84401) := ⟨Elkies28.K28R041.datum031.prime⟩
noncomputable def split : SplitData 84401 where
  t0 := Elkies28.K28R041.datum031.translatedRoot
  t1 := Elkies28.K28R041.datum032.translatedRoot
  t2 := Elkies28.K28R041.datum033.translatedRoot
  exponent := Elkies28.K28R041.datum031.exponent
  root0 := Elkies28.K28R041.datum031.root
  root1 := Elkies28.K28R041.datum032.root
  root2 := Elkies28.K28R041.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8248, by decide⟩ ⟨8249, by decide⟩ ⟨8250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135035) = [(8248, 2), (8249, 2), (8250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum031 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum032 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum033 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum031 (mem041 Elkies28.K28R041.datum031 hm0) ⟨8248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum032 (mem041 Elkies28.K28R041.datum032 hm1) ⟨8249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum033 (mem041 Elkies28.K28R041.datum033 hm2) ⟨8250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135035

namespace Row135036
local instance : Fact (Nat.Prime 84437) := ⟨Elkies28.K28R041.datum035.prime⟩
noncomputable def split : SplitData 84437 where
  t0 := Elkies28.K28R041.datum035.translatedRoot
  t1 := Elkies28.K28R041.datum036.translatedRoot
  t2 := Elkies28.K28R041.datum037.translatedRoot
  exponent := Elkies28.K28R041.datum035.exponent
  root0 := Elkies28.K28R041.datum035.root
  root1 := Elkies28.K28R041.datum036.root
  root2 := Elkies28.K28R041.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8252, by decide⟩ ⟨8253, by decide⟩ ⟨8254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135036) = [(8252, 2), (8253, 2), (8254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum035 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum036 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum037 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum035 (mem041 Elkies28.K28R041.datum035 hm0) ⟨8252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum036 (mem041 Elkies28.K28R041.datum036 hm1) ⟨8253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum037 (mem041 Elkies28.K28R041.datum037 hm2) ⟨8254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135036

namespace Row135037
local instance : Fact (Nat.Prime 84467) := ⟨Elkies28.K28R041.datum041.prime⟩
noncomputable def split : SplitData 84467 where
  t0 := Elkies28.K28R041.datum041.translatedRoot
  t1 := Elkies28.K28R041.datum042.translatedRoot
  t2 := Elkies28.K28R041.datum043.translatedRoot
  exponent := Elkies28.K28R041.datum041.exponent
  root0 := Elkies28.K28R041.datum041.root
  root1 := Elkies28.K28R041.datum042.root
  root2 := Elkies28.K28R041.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8258, by decide⟩ ⟨8259, by decide⟩ ⟨8260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135037) = [(8258, 2), (8259, 2), (8260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum041 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum042 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum043 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum041 (mem041 Elkies28.K28R041.datum041 hm0) ⟨8258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum042 (mem041 Elkies28.K28R041.datum042 hm1) ⟨8259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum043 (mem041 Elkies28.K28R041.datum043 hm2) ⟨8260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135037

namespace Row135038
local instance : Fact (Nat.Prime 84589) := ⟨Elkies28.K28R041.datum050.prime⟩
noncomputable def split : SplitData 84589 where
  t0 := Elkies28.K28R041.datum050.translatedRoot
  t1 := Elkies28.K28R041.datum051.translatedRoot
  t2 := Elkies28.K28R041.datum052.translatedRoot
  exponent := Elkies28.K28R041.datum050.exponent
  root0 := Elkies28.K28R041.datum050.root
  root1 := Elkies28.K28R041.datum051.root
  root2 := Elkies28.K28R041.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8267, by decide⟩ ⟨8268, by decide⟩ ⟨8269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135038) = [(8267, 2), (8268, 2), (8269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum050 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum051 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum052 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum050 (mem041 Elkies28.K28R041.datum050 hm0) ⟨8267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum051 (mem041 Elkies28.K28R041.datum051 hm1) ⟨8268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum052 (mem041 Elkies28.K28R041.datum052 hm2) ⟨8269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135038

namespace Row135039
local instance : Fact (Nat.Prime 84719) := ⟨Elkies28.K28R041.datum059.prime⟩
noncomputable def split : SplitData 84719 where
  t0 := Elkies28.K28R041.datum059.translatedRoot
  t1 := Elkies28.K28R041.datum060.translatedRoot
  t2 := Elkies28.K28R041.datum061.translatedRoot
  exponent := Elkies28.K28R041.datum059.exponent
  root0 := Elkies28.K28R041.datum059.root
  root1 := Elkies28.K28R041.datum060.root
  root2 := Elkies28.K28R041.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8276, by decide⟩ ⟨8277, by decide⟩ ⟨8278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135039) = [(8276, 2), (8277, 2), (8278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum059 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum060 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum061 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum059 (mem041 Elkies28.K28R041.datum059 hm0) ⟨8276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum060 (mem041 Elkies28.K28R041.datum060 hm1) ⟨8277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum061 (mem041 Elkies28.K28R041.datum061 hm2) ⟨8278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135039

namespace Row135040
local instance : Fact (Nat.Prime 84731) := ⟨Elkies28.K28R041.datum062.prime⟩
noncomputable def split : SplitData 84731 where
  t0 := Elkies28.K28R041.datum062.translatedRoot
  t1 := Elkies28.K28R041.datum063.translatedRoot
  t2 := Elkies28.K28R041.datum064.translatedRoot
  exponent := Elkies28.K28R041.datum062.exponent
  root0 := Elkies28.K28R041.datum062.root
  root1 := Elkies28.K28R041.datum063.root
  root2 := Elkies28.K28R041.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8279, by decide⟩ ⟨8280, by decide⟩ ⟨8281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135040) = [(8279, 2), (8280, 2), (8281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum062 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum063 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum064 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum062 (mem041 Elkies28.K28R041.datum062 hm0) ⟨8279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum063 (mem041 Elkies28.K28R041.datum063 hm1) ⟨8280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum064 (mem041 Elkies28.K28R041.datum064 hm2) ⟨8281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135040

namespace Row135041
local instance : Fact (Nat.Prime 84737) := ⟨Elkies28.K28R041.datum065.prime⟩
noncomputable def split : SplitData 84737 where
  t0 := Elkies28.K28R041.datum065.translatedRoot
  t1 := Elkies28.K28R041.datum066.translatedRoot
  t2 := Elkies28.K28R041.datum067.translatedRoot
  exponent := Elkies28.K28R041.datum065.exponent
  root0 := Elkies28.K28R041.datum065.root
  root1 := Elkies28.K28R041.datum066.root
  root2 := Elkies28.K28R041.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8282, by decide⟩ ⟨8283, by decide⟩ ⟨8284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135041) = [(8282, 2), (8283, 2), (8284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum065 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum066 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum067 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum065 (mem041 Elkies28.K28R041.datum065 hm0) ⟨8282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum066 (mem041 Elkies28.K28R041.datum066 hm1) ⟨8283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum067 (mem041 Elkies28.K28R041.datum067 hm2) ⟨8284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135041

namespace Row135042
local instance : Fact (Nat.Prime 84787) := ⟨Elkies28.K28R041.datum069.prime⟩
noncomputable def split : SplitData 84787 where
  t0 := Elkies28.K28R041.datum069.translatedRoot
  t1 := Elkies28.K28R041.datum070.translatedRoot
  t2 := Elkies28.K28R041.datum071.translatedRoot
  exponent := Elkies28.K28R041.datum069.exponent
  root0 := Elkies28.K28R041.datum069.root
  root1 := Elkies28.K28R041.datum070.root
  root2 := Elkies28.K28R041.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8286, by decide⟩ ⟨8287, by decide⟩ ⟨8288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135042) = [(8286, 2), (8287, 2), (8288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum069 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum070 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum071 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum069 (mem041 Elkies28.K28R041.datum069 hm0) ⟨8286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum070 (mem041 Elkies28.K28R041.datum070 hm1) ⟨8287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum071 (mem041 Elkies28.K28R041.datum071 hm2) ⟨8288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135042

namespace Row135043
local instance : Fact (Nat.Prime 84793) := ⟨Elkies28.K28R041.datum072.prime⟩
noncomputable def split : SplitData 84793 where
  t0 := Elkies28.K28R041.datum072.translatedRoot
  t1 := Elkies28.K28R041.datum073.translatedRoot
  t2 := Elkies28.K28R041.datum074.translatedRoot
  exponent := Elkies28.K28R041.datum072.exponent
  root0 := Elkies28.K28R041.datum072.root
  root1 := Elkies28.K28R041.datum073.root
  root2 := Elkies28.K28R041.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8289, by decide⟩ ⟨8290, by decide⟩ ⟨8291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135043) = [(8289, 2), (8290, 2), (8291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum072 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum073 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum074 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum072 (mem041 Elkies28.K28R041.datum072 hm0) ⟨8289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum073 (mem041 Elkies28.K28R041.datum073 hm1) ⟨8290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum074 (mem041 Elkies28.K28R041.datum074 hm2) ⟨8291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135043

namespace Row135044
local instance : Fact (Nat.Prime 84913) := ⟨Elkies28.K28R041.datum081.prime⟩
noncomputable def split : SplitData 84913 where
  t0 := Elkies28.K28R041.datum081.translatedRoot
  t1 := Elkies28.K28R041.datum082.translatedRoot
  t2 := Elkies28.K28R041.datum083.translatedRoot
  exponent := Elkies28.K28R041.datum081.exponent
  root0 := Elkies28.K28R041.datum081.root
  root1 := Elkies28.K28R041.datum082.root
  root2 := Elkies28.K28R041.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8298, by decide⟩ ⟨8299, by decide⟩ ⟨8300, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135044) = [(8298, 2), (8299, 2), (8300, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum081 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum082 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum083 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum081 (mem041 Elkies28.K28R041.datum081 hm0) ⟨8298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum082 (mem041 Elkies28.K28R041.datum082 hm1) ⟨8299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum083 (mem041 Elkies28.K28R041.datum083 hm2) ⟨8300, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135044

namespace Row135045
local instance : Fact (Nat.Prime 84961) := ⟨Elkies28.K28R041.datum084.prime⟩
noncomputable def split : SplitData 84961 where
  t0 := Elkies28.K28R041.datum084.translatedRoot
  t1 := Elkies28.K28R041.datum085.translatedRoot
  t2 := Elkies28.K28R041.datum086.translatedRoot
  exponent := Elkies28.K28R041.datum084.exponent
  root0 := Elkies28.K28R041.datum084.root
  root1 := Elkies28.K28R041.datum085.root
  root2 := Elkies28.K28R041.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8301, by decide⟩ ⟨8302, by decide⟩ ⟨8303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135045) = [(8301, 2), (8302, 2), (8303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum084 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum085 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum086 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum084 (mem041 Elkies28.K28R041.datum084 hm0) ⟨8301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum085 (mem041 Elkies28.K28R041.datum085 hm1) ⟨8302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum086 (mem041 Elkies28.K28R041.datum086 hm2) ⟨8303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135045

namespace Row135046
local instance : Fact (Nat.Prime 84979) := ⟨Elkies28.K28R041.datum089.prime⟩
noncomputable def split : SplitData 84979 where
  t0 := Elkies28.K28R041.datum089.translatedRoot
  t1 := Elkies28.K28R041.datum090.translatedRoot
  t2 := Elkies28.K28R041.datum091.translatedRoot
  exponent := Elkies28.K28R041.datum089.exponent
  root0 := Elkies28.K28R041.datum089.root
  root1 := Elkies28.K28R041.datum090.root
  root2 := Elkies28.K28R041.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8306, by decide⟩ ⟨8307, by decide⟩ ⟨8308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135046) = [(8306, 2), (8307, 2), (8308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum089 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum090 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum091 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum089 (mem041 Elkies28.K28R041.datum089 hm0) ⟨8306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum090 (mem041 Elkies28.K28R041.datum090 hm1) ⟨8307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum091 (mem041 Elkies28.K28R041.datum091 hm2) ⟨8308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135046

namespace Row135047
local instance : Fact (Nat.Prime 85037) := ⟨Elkies28.K28R041.datum093.prime⟩
noncomputable def split : SplitData 85037 where
  t0 := Elkies28.K28R041.datum093.translatedRoot
  t1 := Elkies28.K28R041.datum094.translatedRoot
  t2 := Elkies28.K28R041.datum095.translatedRoot
  exponent := Elkies28.K28R041.datum093.exponent
  root0 := Elkies28.K28R041.datum093.root
  root1 := Elkies28.K28R041.datum094.root
  root2 := Elkies28.K28R041.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8310, by decide⟩ ⟨8311, by decide⟩ ⟨8312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135047) = [(8310, 2), (8311, 2), (8312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum093 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum094 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum095 ∈ Elkies28.K28C041.rawData := by simp [Elkies28.K28C041.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R041.datum093 (mem041 Elkies28.K28R041.datum093 hm0) ⟨8310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum094 (mem041 Elkies28.K28R041.datum094 hm1) ⟨8311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R041.datum095 (mem041 Elkies28.K28R041.datum095 hm2) ⟨8312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135047

def part000 : List (Fin 149155) := [rowFin 134948, rowFin 134949, rowFin 134950, rowFin 134951, rowFin 134952, rowFin 134953, rowFin 134954, rowFin 134955, rowFin 134956, rowFin 134957]

def part001 : List (Fin 149155) := [rowFin 134958, rowFin 134959, rowFin 134960, rowFin 134961, rowFin 134962, rowFin 134963, rowFin 134964, rowFin 134965, rowFin 134966, rowFin 134967]

def part002 : List (Fin 149155) := [rowFin 134968, rowFin 134969, rowFin 134970, rowFin 134971, rowFin 134972, rowFin 134973, rowFin 134974, rowFin 134975, rowFin 134976, rowFin 134977]

def part003 : List (Fin 149155) := [rowFin 134978, rowFin 134979, rowFin 134980, rowFin 134981, rowFin 134982, rowFin 134983, rowFin 134984, rowFin 134985, rowFin 134986, rowFin 134987]

def part004 : List (Fin 149155) := [rowFin 134988, rowFin 134989, rowFin 134990, rowFin 134991, rowFin 134992, rowFin 134993, rowFin 134994, rowFin 134995, rowFin 134996, rowFin 134997]

def part005 : List (Fin 149155) := [rowFin 134998, rowFin 134999, rowFin 135000, rowFin 135001, rowFin 135002, rowFin 135003, rowFin 135004, rowFin 135005, rowFin 135006, rowFin 135007]

def part006 : List (Fin 149155) := [rowFin 135008, rowFin 135009, rowFin 135010, rowFin 135011, rowFin 135012, rowFin 135013, rowFin 135014, rowFin 135015, rowFin 135016, rowFin 135017]

def part007 : List (Fin 149155) := [rowFin 135018, rowFin 135019, rowFin 135020, rowFin 135021, rowFin 135022, rowFin 135023, rowFin 135024, rowFin 135025, rowFin 135026, rowFin 135027]

def part008 : List (Fin 149155) := [rowFin 135028, rowFin 135029, rowFin 135030, rowFin 135031, rowFin 135032, rowFin 135033, rowFin 135034, rowFin 135035, rowFin 135036, rowFin 135037]

def part009 : List (Fin 149155) := [rowFin 135038, rowFin 135039, rowFin 135040, rowFin 135041, rowFin 135042, rowFin 135043, rowFin 135044, rowFin 135045, rowFin 135046, rowFin 135047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134948.done (And.intro Row134949.done (And.intro Row134950.done (And.intro Row134951.done (And.intro Row134952.done (And.intro Row134953.done (And.intro Row134954.done (And.intro Row134955.done (And.intro Row134956.done (Row134957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134958.done (And.intro Row134959.done (And.intro Row134960.done (And.intro Row134961.done (And.intro Row134962.done (And.intro Row134963.done (And.intro Row134964.done (And.intro Row134965.done (And.intro Row134966.done (Row134967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134968.done (And.intro Row134969.done (And.intro Row134970.done (And.intro Row134971.done (And.intro Row134972.done (And.intro Row134973.done (And.intro Row134974.done (And.intro Row134975.done (And.intro Row134976.done (Row134977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134978.done (And.intro Row134979.done (And.intro Row134980.done (And.intro Row134981.done (And.intro Row134982.done (And.intro Row134983.done (And.intro Row134984.done (And.intro Row134985.done (And.intro Row134986.done (Row134987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134988.done (And.intro Row134989.done (And.intro Row134990.done (And.intro Row134991.done (And.intro Row134992.done (And.intro Row134993.done (And.intro Row134994.done (And.intro Row134995.done (And.intro Row134996.done (Row134997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134998.done (And.intro Row134999.done (And.intro Row135000.done (And.intro Row135001.done (And.intro Row135002.done (And.intro Row135003.done (And.intro Row135004.done (And.intro Row135005.done (And.intro Row135006.done (Row135007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135008.done (And.intro Row135009.done (And.intro Row135010.done (And.intro Row135011.done (And.intro Row135012.done (And.intro Row135013.done (And.intro Row135014.done (And.intro Row135015.done (And.intro Row135016.done (Row135017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135018.done (And.intro Row135019.done (And.intro Row135020.done (And.intro Row135021.done (And.intro Row135022.done (And.intro Row135023.done (And.intro Row135024.done (And.intro Row135025.done (And.intro Row135026.done (Row135027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135028.done (And.intro Row135029.done (And.intro Row135030.done (And.intro Row135031.done (And.intro Row135032.done (And.intro Row135033.done (And.intro Row135034.done (And.intro Row135035.done (And.intro Row135036.done (Row135037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135038.done (And.intro Row135039.done (And.intro Row135040.done (And.intro Row135041.done (And.intro Row135042.done (And.intro Row135043.done (And.intro Row135044.done (And.intro Row135045.done (And.intro Row135046.done (Row135047.done)))))))))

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
end Elkies28.ScalarShards.G014
