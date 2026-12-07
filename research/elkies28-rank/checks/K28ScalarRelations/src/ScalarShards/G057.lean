import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q040
import roots.K28Q041

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G057
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem168 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C168.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem169 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C169.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem170 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C170.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem171 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C171.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row139248
local instance : Fact (Nat.Prime 398669) := ⟨Elkies28.K28Q040.datum233.prime⟩
noncomputable def split : SplitData 398669 where
  t0 := Elkies28.K28Q040.datum233.translatedRoot
  t1 := Elkies28.K28Q040.datum234.translatedRoot
  t2 := Elkies28.K28Q040.datum235.translatedRoot
  exponent := Elkies28.K28Q040.datum233.exponent
  root0 := Elkies28.K28Q040.datum233.root
  root1 := Elkies28.K28Q040.datum234.root
  root2 := Elkies28.K28Q040.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33650, by decide⟩ ⟨33651, by decide⟩ ⟨33652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139248) = [(33650, 2), (33651, 2), (33652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum233 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum234 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum235 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum233 (mem168 Elkies28.K28Q040.datum233 hm0) ⟨33650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum234 (mem168 Elkies28.K28Q040.datum234 hm1) ⟨33651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum235 (mem168 Elkies28.K28Q040.datum235 hm2) ⟨33652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139248

namespace Row139249
local instance : Fact (Nat.Prime 398683) := ⟨Elkies28.K28Q040.datum236.prime⟩
noncomputable def split : SplitData 398683 where
  t0 := Elkies28.K28Q040.datum236.translatedRoot
  t1 := Elkies28.K28Q040.datum237.translatedRoot
  t2 := Elkies28.K28Q040.datum238.translatedRoot
  exponent := Elkies28.K28Q040.datum236.exponent
  root0 := Elkies28.K28Q040.datum236.root
  root1 := Elkies28.K28Q040.datum237.root
  root2 := Elkies28.K28Q040.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33653, by decide⟩ ⟨33654, by decide⟩ ⟨33655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139249) = [(33653, 2), (33654, 2), (33655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum236 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum237 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum238 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum236 (mem168 Elkies28.K28Q040.datum236 hm0) ⟨33653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum237 (mem168 Elkies28.K28Q040.datum237 hm1) ⟨33654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum238 (mem168 Elkies28.K28Q040.datum238 hm2) ⟨33655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139249

namespace Row139250
local instance : Fact (Nat.Prime 399031) := ⟨Elkies28.K28Q040.datum250.prime⟩
noncomputable def split : SplitData 399031 where
  t0 := Elkies28.K28Q040.datum250.translatedRoot
  t1 := Elkies28.K28Q040.datum251.translatedRoot
  t2 := Elkies28.K28Q040.datum252.translatedRoot
  exponent := Elkies28.K28Q040.datum250.exponent
  root0 := Elkies28.K28Q040.datum250.root
  root1 := Elkies28.K28Q040.datum251.root
  root2 := Elkies28.K28Q040.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33667, by decide⟩ ⟨33668, by decide⟩ ⟨33669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139250) = [(33667, 2), (33668, 2), (33669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum250 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum251 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum252 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum250 (mem168 Elkies28.K28Q040.datum250 hm0) ⟨33667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum251 (mem168 Elkies28.K28Q040.datum251 hm1) ⟨33668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum252 (mem168 Elkies28.K28Q040.datum252 hm2) ⟨33669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139250

namespace Row139251
local instance : Fact (Nat.Prime 399067) := ⟨Elkies28.K28Q040.datum254.prime⟩
noncomputable def split : SplitData 399067 where
  t0 := Elkies28.K28Q040.datum254.translatedRoot
  t1 := Elkies28.K28Q040.datum255.translatedRoot
  t2 := Elkies28.K28Q040.datum256.translatedRoot
  exponent := Elkies28.K28Q040.datum254.exponent
  root0 := Elkies28.K28Q040.datum254.root
  root1 := Elkies28.K28Q040.datum255.root
  root2 := Elkies28.K28Q040.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33671, by decide⟩ ⟨33672, by decide⟩ ⟨33673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139251) = [(33671, 2), (33672, 2), (33673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum254 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum255 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum256 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum254 (mem168 Elkies28.K28Q040.datum254 hm0) ⟨33671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum255 (mem168 Elkies28.K28Q040.datum255 hm1) ⟨33672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum256 (mem168 Elkies28.K28Q040.datum256 hm2) ⟨33673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139251

namespace Row139252
local instance : Fact (Nat.Prime 399079) := ⟨Elkies28.K28Q040.datum258.prime⟩
noncomputable def split : SplitData 399079 where
  t0 := Elkies28.K28Q040.datum258.translatedRoot
  t1 := Elkies28.K28Q040.datum259.translatedRoot
  t2 := Elkies28.K28Q040.datum260.translatedRoot
  exponent := Elkies28.K28Q040.datum258.exponent
  root0 := Elkies28.K28Q040.datum258.root
  root1 := Elkies28.K28Q040.datum259.root
  root2 := Elkies28.K28Q040.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33675, by decide⟩ ⟨33676, by decide⟩ ⟨33677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139252) = [(33675, 2), (33676, 2), (33677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum258 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum259 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum260 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum258 (mem168 Elkies28.K28Q040.datum258 hm0) ⟨33675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum259 (mem168 Elkies28.K28Q040.datum259 hm1) ⟨33676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum260 (mem168 Elkies28.K28Q040.datum260 hm2) ⟨33677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139252

namespace Row139253
local instance : Fact (Nat.Prime 399227) := ⟨Elkies28.K28Q040.datum269.prime⟩
noncomputable def split : SplitData 399227 where
  t0 := Elkies28.K28Q040.datum269.translatedRoot
  t1 := Elkies28.K28Q040.datum270.translatedRoot
  t2 := Elkies28.K28Q040.datum271.translatedRoot
  exponent := Elkies28.K28Q040.datum269.exponent
  root0 := Elkies28.K28Q040.datum269.root
  root1 := Elkies28.K28Q040.datum270.root
  root2 := Elkies28.K28Q040.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33686, by decide⟩ ⟨33687, by decide⟩ ⟨33688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139253) = [(33686, 2), (33687, 2), (33688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum269 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum270 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum271 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum269 (mem168 Elkies28.K28Q040.datum269 hm0) ⟨33686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum270 (mem168 Elkies28.K28Q040.datum270 hm1) ⟨33687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum271 (mem168 Elkies28.K28Q040.datum271 hm2) ⟨33688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139253

namespace Row139254
local instance : Fact (Nat.Prime 399271) := ⟨Elkies28.K28Q040.datum273.prime⟩
noncomputable def split : SplitData 399271 where
  t0 := Elkies28.K28Q040.datum273.translatedRoot
  t1 := Elkies28.K28Q040.datum274.translatedRoot
  t2 := Elkies28.K28Q040.datum275.translatedRoot
  exponent := Elkies28.K28Q040.datum273.exponent
  root0 := Elkies28.K28Q040.datum273.root
  root1 := Elkies28.K28Q040.datum274.root
  root2 := Elkies28.K28Q040.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33690, by decide⟩ ⟨33691, by decide⟩ ⟨33692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139254) = [(33690, 2), (33691, 2), (33692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum273 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum274 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum275 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum273 (mem168 Elkies28.K28Q040.datum273 hm0) ⟨33690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum274 (mem168 Elkies28.K28Q040.datum274 hm1) ⟨33691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum275 (mem168 Elkies28.K28Q040.datum275 hm2) ⟨33692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139254

namespace Row139255
local instance : Fact (Nat.Prime 399403) := ⟨Elkies28.K28Q040.datum277.prime⟩
noncomputable def split : SplitData 399403 where
  t0 := Elkies28.K28Q040.datum277.translatedRoot
  t1 := Elkies28.K28Q040.datum278.translatedRoot
  t2 := Elkies28.K28Q040.datum279.translatedRoot
  exponent := Elkies28.K28Q040.datum277.exponent
  root0 := Elkies28.K28Q040.datum277.root
  root1 := Elkies28.K28Q040.datum278.root
  root2 := Elkies28.K28Q040.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33694, by decide⟩ ⟨33695, by decide⟩ ⟨33696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139255) = [(33694, 2), (33695, 2), (33696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum277 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum278 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum279 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum277 (mem168 Elkies28.K28Q040.datum277 hm0) ⟨33694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum278 (mem168 Elkies28.K28Q040.datum278 hm1) ⟨33695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum279 (mem168 Elkies28.K28Q040.datum279 hm2) ⟨33696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139255

namespace Row139256
local instance : Fact (Nat.Prime 399613) := ⟨Elkies28.K28Q040.datum290.prime⟩
noncomputable def split : SplitData 399613 where
  t0 := Elkies28.K28Q040.datum290.translatedRoot
  t1 := Elkies28.K28Q040.datum291.translatedRoot
  t2 := Elkies28.K28Q040.datum292.translatedRoot
  exponent := Elkies28.K28Q040.datum290.exponent
  root0 := Elkies28.K28Q040.datum290.root
  root1 := Elkies28.K28Q040.datum291.root
  root2 := Elkies28.K28Q040.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33707, by decide⟩ ⟨33708, by decide⟩ ⟨33709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139256) = [(33707, 2), (33708, 2), (33709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum290 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum291 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum292 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum290 (mem168 Elkies28.K28Q040.datum290 hm0) ⟨33707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum291 (mem168 Elkies28.K28Q040.datum291 hm1) ⟨33708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum292 (mem168 Elkies28.K28Q040.datum292 hm2) ⟨33709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139256

namespace Row139257
local instance : Fact (Nat.Prime 399617) := ⟨Elkies28.K28Q040.datum293.prime⟩
noncomputable def split : SplitData 399617 where
  t0 := Elkies28.K28Q040.datum293.translatedRoot
  t1 := Elkies28.K28Q040.datum294.translatedRoot
  t2 := Elkies28.K28Q040.datum295.translatedRoot
  exponent := Elkies28.K28Q040.datum293.exponent
  root0 := Elkies28.K28Q040.datum293.root
  root1 := Elkies28.K28Q040.datum294.root
  root2 := Elkies28.K28Q040.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33710, by decide⟩ ⟨33711, by decide⟩ ⟨33712, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139257) = [(33710, 2), (33711, 2), (33712, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum293 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum294 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum295 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum293 (mem168 Elkies28.K28Q040.datum293 hm0) ⟨33710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum294 (mem168 Elkies28.K28Q040.datum294 hm1) ⟨33711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum295 (mem168 Elkies28.K28Q040.datum295 hm2) ⟨33712, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139257

namespace Row139258
local instance : Fact (Nat.Prime 399677) := ⟨Elkies28.K28Q040.datum299.prime⟩
noncomputable def split : SplitData 399677 where
  t0 := Elkies28.K28Q040.datum299.translatedRoot
  t1 := Elkies28.K28Q040.datum300.translatedRoot
  t2 := Elkies28.K28Q040.datum301.translatedRoot
  exponent := Elkies28.K28Q040.datum299.exponent
  root0 := Elkies28.K28Q040.datum299.root
  root1 := Elkies28.K28Q040.datum300.root
  root2 := Elkies28.K28Q040.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33716, by decide⟩ ⟨33717, by decide⟩ ⟨33718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139258) = [(33716, 2), (33717, 2), (33718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum299 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum300 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum301 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum299 (mem168 Elkies28.K28Q040.datum299 hm0) ⟨33716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum300 (mem168 Elkies28.K28Q040.datum300 hm1) ⟨33717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum301 (mem168 Elkies28.K28Q040.datum301 hm2) ⟨33718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139258

namespace Row139259
local instance : Fact (Nat.Prime 399727) := ⟨Elkies28.K28Q040.datum304.prime⟩
noncomputable def split : SplitData 399727 where
  t0 := Elkies28.K28Q040.datum304.translatedRoot
  t1 := Elkies28.K28Q040.datum305.translatedRoot
  t2 := Elkies28.K28Q040.datum306.translatedRoot
  exponent := Elkies28.K28Q040.datum304.exponent
  root0 := Elkies28.K28Q040.datum304.root
  root1 := Elkies28.K28Q040.datum305.root
  root2 := Elkies28.K28Q040.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33721, by decide⟩ ⟨33722, by decide⟩ ⟨33723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139259) = [(33721, 2), (33722, 2), (33723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum304 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum305 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum306 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum304 (mem168 Elkies28.K28Q040.datum304 hm0) ⟨33721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum305 (mem168 Elkies28.K28Q040.datum305 hm1) ⟨33722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum306 (mem168 Elkies28.K28Q040.datum306 hm2) ⟨33723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139259

namespace Row139260
local instance : Fact (Nat.Prime 399761) := ⟨Elkies28.K28Q040.datum309.prime⟩
noncomputable def split : SplitData 399761 where
  t0 := Elkies28.K28Q040.datum309.translatedRoot
  t1 := Elkies28.K28Q040.datum310.translatedRoot
  t2 := Elkies28.K28Q040.datum311.translatedRoot
  exponent := Elkies28.K28Q040.datum309.exponent
  root0 := Elkies28.K28Q040.datum309.root
  root1 := Elkies28.K28Q040.datum310.root
  root2 := Elkies28.K28Q040.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33726, by decide⟩ ⟨33727, by decide⟩ ⟨33728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139260) = [(33726, 2), (33727, 2), (33728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum309 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum310 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum311 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum309 (mem168 Elkies28.K28Q040.datum309 hm0) ⟨33726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum310 (mem168 Elkies28.K28Q040.datum310 hm1) ⟨33727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum311 (mem168 Elkies28.K28Q040.datum311 hm2) ⟨33728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139260

namespace Row139261
local instance : Fact (Nat.Prime 399787) := ⟨Elkies28.K28Q040.datum312.prime⟩
noncomputable def split : SplitData 399787 where
  t0 := Elkies28.K28Q040.datum312.translatedRoot
  t1 := Elkies28.K28Q040.datum313.translatedRoot
  t2 := Elkies28.K28Q040.datum314.translatedRoot
  exponent := Elkies28.K28Q040.datum312.exponent
  root0 := Elkies28.K28Q040.datum312.root
  root1 := Elkies28.K28Q040.datum313.root
  root2 := Elkies28.K28Q040.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33729, by decide⟩ ⟨33730, by decide⟩ ⟨33731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139261) = [(33729, 2), (33730, 2), (33731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum312 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum313 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum314 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum312 (mem168 Elkies28.K28Q040.datum312 hm0) ⟨33729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum313 (mem168 Elkies28.K28Q040.datum313 hm1) ⟨33730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum314 (mem168 Elkies28.K28Q040.datum314 hm2) ⟨33731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139261

namespace Row139262
local instance : Fact (Nat.Prime 399793) := ⟨Elkies28.K28Q040.datum315.prime⟩
noncomputable def split : SplitData 399793 where
  t0 := Elkies28.K28Q040.datum315.translatedRoot
  t1 := Elkies28.K28Q040.datum316.translatedRoot
  t2 := Elkies28.K28Q040.datum317.translatedRoot
  exponent := Elkies28.K28Q040.datum315.exponent
  root0 := Elkies28.K28Q040.datum315.root
  root1 := Elkies28.K28Q040.datum316.root
  root2 := Elkies28.K28Q040.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33732, by decide⟩ ⟨33733, by decide⟩ ⟨33734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139262) = [(33732, 2), (33733, 2), (33734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum315 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum316 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum317 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum315 (mem168 Elkies28.K28Q040.datum315 hm0) ⟨33732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum316 (mem168 Elkies28.K28Q040.datum316 hm1) ⟨33733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum317 (mem168 Elkies28.K28Q040.datum317 hm2) ⟨33734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139262

namespace Row139263
local instance : Fact (Nat.Prime 399851) := ⟨Elkies28.K28Q040.datum318.prime⟩
noncomputable def split : SplitData 399851 where
  t0 := Elkies28.K28Q040.datum318.translatedRoot
  t1 := Elkies28.K28Q040.datum319.translatedRoot
  t2 := Elkies28.K28Q040.datum320.translatedRoot
  exponent := Elkies28.K28Q040.datum318.exponent
  root0 := Elkies28.K28Q040.datum318.root
  root1 := Elkies28.K28Q040.datum319.root
  root2 := Elkies28.K28Q040.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33735, by decide⟩ ⟨33736, by decide⟩ ⟨33737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139263) = [(33735, 2), (33736, 2), (33737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum318 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum319 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum320 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum318 (mem168 Elkies28.K28Q040.datum318 hm0) ⟨33735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum319 (mem168 Elkies28.K28Q040.datum319 hm1) ⟨33736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum320 (mem168 Elkies28.K28Q040.datum320 hm2) ⟨33737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139263

namespace Row139264
local instance : Fact (Nat.Prime 399853) := ⟨Elkies28.K28Q040.datum321.prime⟩
noncomputable def split : SplitData 399853 where
  t0 := Elkies28.K28Q040.datum321.translatedRoot
  t1 := Elkies28.K28Q040.datum322.translatedRoot
  t2 := Elkies28.K28Q040.datum323.translatedRoot
  exponent := Elkies28.K28Q040.datum321.exponent
  root0 := Elkies28.K28Q040.datum321.root
  root1 := Elkies28.K28Q040.datum322.root
  root2 := Elkies28.K28Q040.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33738, by decide⟩ ⟨33739, by decide⟩ ⟨33740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139264) = [(33738, 2), (33739, 2), (33740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum321 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum322 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum323 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum321 (mem168 Elkies28.K28Q040.datum321 hm0) ⟨33738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum322 (mem168 Elkies28.K28Q040.datum322 hm1) ⟨33739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum323 (mem168 Elkies28.K28Q040.datum323 hm2) ⟨33740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139264

namespace Row139265
local instance : Fact (Nat.Prime 399913) := ⟨Elkies28.K28Q040.datum327.prime⟩
noncomputable def split : SplitData 399913 where
  t0 := Elkies28.K28Q040.datum327.translatedRoot
  t1 := Elkies28.K28Q040.datum328.translatedRoot
  t2 := Elkies28.K28Q040.datum329.translatedRoot
  exponent := Elkies28.K28Q040.datum327.exponent
  root0 := Elkies28.K28Q040.datum327.root
  root1 := Elkies28.K28Q040.datum328.root
  root2 := Elkies28.K28Q040.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33744, by decide⟩ ⟨33745, by decide⟩ ⟨33746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139265) = [(33744, 2), (33745, 2), (33746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum327 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum328 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum329 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum327 (mem168 Elkies28.K28Q040.datum327 hm0) ⟨33744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum328 (mem168 Elkies28.K28Q040.datum328 hm1) ⟨33745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum329 (mem168 Elkies28.K28Q040.datum329 hm2) ⟨33746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139265

namespace Row139266
local instance : Fact (Nat.Prime 399941) := ⟨Elkies28.K28Q040.datum330.prime⟩
noncomputable def split : SplitData 399941 where
  t0 := Elkies28.K28Q040.datum330.translatedRoot
  t1 := Elkies28.K28Q040.datum331.translatedRoot
  t2 := Elkies28.K28Q040.datum332.translatedRoot
  exponent := Elkies28.K28Q040.datum330.exponent
  root0 := Elkies28.K28Q040.datum330.root
  root1 := Elkies28.K28Q040.datum331.root
  root2 := Elkies28.K28Q040.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33747, by decide⟩ ⟨33748, by decide⟩ ⟨33749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139266) = [(33747, 2), (33748, 2), (33749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum330 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum331 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum332 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum330 (mem168 Elkies28.K28Q040.datum330 hm0) ⟨33747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum331 (mem168 Elkies28.K28Q040.datum331 hm1) ⟨33748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum332 (mem168 Elkies28.K28Q040.datum332 hm2) ⟨33749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139266

namespace Row139267
local instance : Fact (Nat.Prime 399979) := ⟨Elkies28.K28Q040.datum333.prime⟩
noncomputable def split : SplitData 399979 where
  t0 := Elkies28.K28Q040.datum333.translatedRoot
  t1 := Elkies28.K28Q040.datum334.translatedRoot
  t2 := Elkies28.K28Q040.datum335.translatedRoot
  exponent := Elkies28.K28Q040.datum333.exponent
  root0 := Elkies28.K28Q040.datum333.root
  root1 := Elkies28.K28Q040.datum334.root
  root2 := Elkies28.K28Q040.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33750, by decide⟩ ⟨33751, by decide⟩ ⟨33752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139267) = [(33750, 2), (33751, 2), (33752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum333 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum334 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum335 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum333 (mem168 Elkies28.K28Q040.datum333 hm0) ⟨33750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum334 (mem168 Elkies28.K28Q040.datum334 hm1) ⟨33751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum335 (mem168 Elkies28.K28Q040.datum335 hm2) ⟨33752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139267

namespace Row139268
local instance : Fact (Nat.Prime 400031) := ⟨Elkies28.K28Q040.datum337.prime⟩
noncomputable def split : SplitData 400031 where
  t0 := Elkies28.K28Q040.datum337.translatedRoot
  t1 := Elkies28.K28Q040.datum338.translatedRoot
  t2 := Elkies28.K28Q040.datum339.translatedRoot
  exponent := Elkies28.K28Q040.datum337.exponent
  root0 := Elkies28.K28Q040.datum337.root
  root1 := Elkies28.K28Q040.datum338.root
  root2 := Elkies28.K28Q040.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33754, by decide⟩ ⟨33755, by decide⟩ ⟨33756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139268) = [(33754, 2), (33755, 2), (33756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum337 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum338 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum339 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum337 (mem168 Elkies28.K28Q040.datum337 hm0) ⟨33754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum338 (mem168 Elkies28.K28Q040.datum338 hm1) ⟨33755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum339 (mem168 Elkies28.K28Q040.datum339 hm2) ⟨33756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139268

namespace Row139269
local instance : Fact (Nat.Prime 400067) := ⟨Elkies28.K28Q040.datum342.prime⟩
noncomputable def split : SplitData 400067 where
  t0 := Elkies28.K28Q040.datum342.translatedRoot
  t1 := Elkies28.K28Q040.datum343.translatedRoot
  t2 := Elkies28.K28Q040.datum344.translatedRoot
  exponent := Elkies28.K28Q040.datum342.exponent
  root0 := Elkies28.K28Q040.datum342.root
  root1 := Elkies28.K28Q040.datum343.root
  root2 := Elkies28.K28Q040.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33759, by decide⟩ ⟨33760, by decide⟩ ⟨33761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139269) = [(33759, 2), (33760, 2), (33761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum342 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum343 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum344 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum342 (mem168 Elkies28.K28Q040.datum342 hm0) ⟨33759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum343 (mem168 Elkies28.K28Q040.datum343 hm1) ⟨33760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum344 (mem168 Elkies28.K28Q040.datum344 hm2) ⟨33761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139269

namespace Row139270
local instance : Fact (Nat.Prime 400151) := ⟨Elkies28.K28Q040.datum350.prime⟩
noncomputable def split : SplitData 400151 where
  t0 := Elkies28.K28Q040.datum350.translatedRoot
  t1 := Elkies28.K28Q040.datum351.translatedRoot
  t2 := Elkies28.K28Q040.datum352.translatedRoot
  exponent := Elkies28.K28Q040.datum350.exponent
  root0 := Elkies28.K28Q040.datum350.root
  root1 := Elkies28.K28Q040.datum351.root
  root2 := Elkies28.K28Q040.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33767, by decide⟩ ⟨33768, by decide⟩ ⟨33769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139270) = [(33767, 2), (33768, 2), (33769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum350 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum351 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum352 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum350 (mem168 Elkies28.K28Q040.datum350 hm0) ⟨33767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum351 (mem168 Elkies28.K28Q040.datum351 hm1) ⟨33768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum352 (mem168 Elkies28.K28Q040.datum352 hm2) ⟨33769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139270

namespace Row139271
local instance : Fact (Nat.Prime 400217) := ⟨Elkies28.K28Q040.datum355.prime⟩
noncomputable def split : SplitData 400217 where
  t0 := Elkies28.K28Q040.datum355.translatedRoot
  t1 := Elkies28.K28Q040.datum356.translatedRoot
  t2 := Elkies28.K28Q040.datum357.translatedRoot
  exponent := Elkies28.K28Q040.datum355.exponent
  root0 := Elkies28.K28Q040.datum355.root
  root1 := Elkies28.K28Q040.datum356.root
  root2 := Elkies28.K28Q040.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33772, by decide⟩ ⟨33773, by decide⟩ ⟨33774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139271) = [(33772, 2), (33773, 2), (33774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum355 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum356 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum357 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum355 (mem168 Elkies28.K28Q040.datum355 hm0) ⟨33772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum356 (mem168 Elkies28.K28Q040.datum356 hm1) ⟨33773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum357 (mem168 Elkies28.K28Q040.datum357 hm2) ⟨33774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139271

namespace Row139272
local instance : Fact (Nat.Prime 400247) := ⟨Elkies28.K28Q040.datum360.prime⟩
noncomputable def split : SplitData 400247 where
  t0 := Elkies28.K28Q040.datum360.translatedRoot
  t1 := Elkies28.K28Q040.datum361.translatedRoot
  t2 := Elkies28.K28Q040.datum362.translatedRoot
  exponent := Elkies28.K28Q040.datum360.exponent
  root0 := Elkies28.K28Q040.datum360.root
  root1 := Elkies28.K28Q040.datum361.root
  root2 := Elkies28.K28Q040.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33777, by decide⟩ ⟨33778, by decide⟩ ⟨33779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139272) = [(33777, 2), (33778, 2), (33779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum360 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum361 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum362 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum360 (mem168 Elkies28.K28Q040.datum360 hm0) ⟨33777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum361 (mem168 Elkies28.K28Q040.datum361 hm1) ⟨33778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum362 (mem168 Elkies28.K28Q040.datum362 hm2) ⟨33779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139272

namespace Row139273
local instance : Fact (Nat.Prime 400249) := ⟨Elkies28.K28Q040.datum363.prime⟩
noncomputable def split : SplitData 400249 where
  t0 := Elkies28.K28Q040.datum363.translatedRoot
  t1 := Elkies28.K28Q040.datum364.translatedRoot
  t2 := Elkies28.K28Q040.datum365.translatedRoot
  exponent := Elkies28.K28Q040.datum363.exponent
  root0 := Elkies28.K28Q040.datum363.root
  root1 := Elkies28.K28Q040.datum364.root
  root2 := Elkies28.K28Q040.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33780, by decide⟩ ⟨33781, by decide⟩ ⟨33782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139273) = [(33780, 2), (33781, 2), (33782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum363 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum364 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum365 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum363 (mem168 Elkies28.K28Q040.datum363 hm0) ⟨33780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum364 (mem168 Elkies28.K28Q040.datum364 hm1) ⟨33781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum365 (mem168 Elkies28.K28Q040.datum365 hm2) ⟨33782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139273

namespace Row139274
local instance : Fact (Nat.Prime 400261) := ⟨Elkies28.K28Q040.datum366.prime⟩
noncomputable def split : SplitData 400261 where
  t0 := Elkies28.K28Q040.datum366.translatedRoot
  t1 := Elkies28.K28Q040.datum367.translatedRoot
  t2 := Elkies28.K28Q040.datum368.translatedRoot
  exponent := Elkies28.K28Q040.datum366.exponent
  root0 := Elkies28.K28Q040.datum366.root
  root1 := Elkies28.K28Q040.datum367.root
  root2 := Elkies28.K28Q040.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33783, by decide⟩ ⟨33784, by decide⟩ ⟨33785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139274) = [(33783, 2), (33784, 2), (33785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum366 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum367 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum368 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum366 (mem168 Elkies28.K28Q040.datum366 hm0) ⟨33783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum367 (mem168 Elkies28.K28Q040.datum367 hm1) ⟨33784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum368 (mem168 Elkies28.K28Q040.datum368 hm2) ⟨33785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139274

namespace Row139275
local instance : Fact (Nat.Prime 400297) := ⟨Elkies28.K28Q040.datum370.prime⟩
noncomputable def split : SplitData 400297 where
  t0 := Elkies28.K28Q040.datum370.translatedRoot
  t1 := Elkies28.K28Q040.datum371.translatedRoot
  t2 := Elkies28.K28Q040.datum372.translatedRoot
  exponent := Elkies28.K28Q040.datum370.exponent
  root0 := Elkies28.K28Q040.datum370.root
  root1 := Elkies28.K28Q040.datum371.root
  root2 := Elkies28.K28Q040.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33787, by decide⟩ ⟨33788, by decide⟩ ⟨33789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139275) = [(33787, 2), (33788, 2), (33789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum370 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum371 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum372 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum370 (mem168 Elkies28.K28Q040.datum370 hm0) ⟨33787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum371 (mem168 Elkies28.K28Q040.datum371 hm1) ⟨33788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum372 (mem168 Elkies28.K28Q040.datum372 hm2) ⟨33789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139275

namespace Row139276
local instance : Fact (Nat.Prime 400339) := ⟨Elkies28.K28Q040.datum376.prime⟩
noncomputable def split : SplitData 400339 where
  t0 := Elkies28.K28Q040.datum376.translatedRoot
  t1 := Elkies28.K28Q040.datum377.translatedRoot
  t2 := Elkies28.K28Q040.datum378.translatedRoot
  exponent := Elkies28.K28Q040.datum376.exponent
  root0 := Elkies28.K28Q040.datum376.root
  root1 := Elkies28.K28Q040.datum377.root
  root2 := Elkies28.K28Q040.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33793, by decide⟩ ⟨33794, by decide⟩ ⟨33795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139276) = [(33793, 2), (33794, 2), (33795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum376 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum377 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum378 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum376 (mem168 Elkies28.K28Q040.datum376 hm0) ⟨33793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum377 (mem168 Elkies28.K28Q040.datum377 hm1) ⟨33794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum378 (mem168 Elkies28.K28Q040.datum378 hm2) ⟨33795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139276

namespace Row139277
local instance : Fact (Nat.Prime 400391) := ⟨Elkies28.K28Q040.datum380.prime⟩
noncomputable def split : SplitData 400391 where
  t0 := Elkies28.K28Q040.datum380.translatedRoot
  t1 := Elkies28.K28Q040.datum381.translatedRoot
  t2 := Elkies28.K28Q040.datum382.translatedRoot
  exponent := Elkies28.K28Q040.datum380.exponent
  root0 := Elkies28.K28Q040.datum380.root
  root1 := Elkies28.K28Q040.datum381.root
  root2 := Elkies28.K28Q040.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33797, by decide⟩ ⟨33798, by decide⟩ ⟨33799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139277) = [(33797, 2), (33798, 2), (33799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum380 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum381 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum382 ∈ Elkies28.K28C168.rawData := by simp [Elkies28.K28C168.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum380 (mem168 Elkies28.K28Q040.datum380 hm0) ⟨33797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum381 (mem168 Elkies28.K28Q040.datum381 hm1) ⟨33798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum382 (mem168 Elkies28.K28Q040.datum382 hm2) ⟨33799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139277

namespace Row139278
local instance : Fact (Nat.Prime 400429) := ⟨Elkies28.K28Q040.datum383.prime⟩
noncomputable def split : SplitData 400429 where
  t0 := Elkies28.K28Q040.datum383.translatedRoot
  t1 := Elkies28.K28Q040.datum384.translatedRoot
  t2 := Elkies28.K28Q040.datum385.translatedRoot
  exponent := Elkies28.K28Q040.datum383.exponent
  root0 := Elkies28.K28Q040.datum383.root
  root1 := Elkies28.K28Q040.datum384.root
  root2 := Elkies28.K28Q040.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33800, by decide⟩ ⟨33801, by decide⟩ ⟨33802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139278) = [(33800, 2), (33801, 2), (33802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum383 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum384 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum385 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum383 (mem169 Elkies28.K28Q040.datum383 hm0) ⟨33800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum384 (mem169 Elkies28.K28Q040.datum384 hm1) ⟨33801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum385 (mem169 Elkies28.K28Q040.datum385 hm2) ⟨33802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139278

namespace Row139279
local instance : Fact (Nat.Prime 400481) := ⟨Elkies28.K28Q040.datum388.prime⟩
noncomputable def split : SplitData 400481 where
  t0 := Elkies28.K28Q040.datum388.translatedRoot
  t1 := Elkies28.K28Q040.datum389.translatedRoot
  t2 := Elkies28.K28Q040.datum390.translatedRoot
  exponent := Elkies28.K28Q040.datum388.exponent
  root0 := Elkies28.K28Q040.datum388.root
  root1 := Elkies28.K28Q040.datum389.root
  root2 := Elkies28.K28Q040.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33805, by decide⟩ ⟨33806, by decide⟩ ⟨33807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139279) = [(33805, 2), (33806, 2), (33807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum388 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum389 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum390 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum388 (mem169 Elkies28.K28Q040.datum388 hm0) ⟨33805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum389 (mem169 Elkies28.K28Q040.datum389 hm1) ⟨33806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum390 (mem169 Elkies28.K28Q040.datum390 hm2) ⟨33807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139279

namespace Row139280
local instance : Fact (Nat.Prime 400559) := ⟨Elkies28.K28Q040.datum391.prime⟩
noncomputable def split : SplitData 400559 where
  t0 := Elkies28.K28Q040.datum391.translatedRoot
  t1 := Elkies28.K28Q040.datum392.translatedRoot
  t2 := Elkies28.K28Q040.datum393.translatedRoot
  exponent := Elkies28.K28Q040.datum391.exponent
  root0 := Elkies28.K28Q040.datum391.root
  root1 := Elkies28.K28Q040.datum392.root
  root2 := Elkies28.K28Q040.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33808, by decide⟩ ⟨33809, by decide⟩ ⟨33810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139280) = [(33808, 2), (33809, 2), (33810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum391 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum392 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum393 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum391 (mem169 Elkies28.K28Q040.datum391 hm0) ⟨33808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum392 (mem169 Elkies28.K28Q040.datum392 hm1) ⟨33809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q040.datum393 (mem169 Elkies28.K28Q040.datum393 hm2) ⟨33810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139280

namespace Row139281
local instance : Fact (Nat.Prime 400681) := ⟨Elkies28.K28Q040.datum399.prime⟩
noncomputable def split : SplitData 400681 where
  t0 := Elkies28.K28Q040.datum399.translatedRoot
  t1 := Elkies28.K28Q041.datum000.translatedRoot
  t2 := Elkies28.K28Q041.datum001.translatedRoot
  exponent := Elkies28.K28Q040.datum399.exponent
  root0 := Elkies28.K28Q040.datum399.root
  root1 := Elkies28.K28Q041.datum000.root
  root2 := Elkies28.K28Q041.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33816, by decide⟩ ⟨33817, by decide⟩ ⟨33818, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139281) = [(33816, 2), (33817, 2), (33818, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q040.datum399 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum000 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum001 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q040.datum399 (mem169 Elkies28.K28Q040.datum399 hm0) ⟨33816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum000 (mem169 Elkies28.K28Q041.datum000 hm1) ⟨33817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum001 (mem169 Elkies28.K28Q041.datum001 hm2) ⟨33818, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139281

namespace Row139282
local instance : Fact (Nat.Prime 400703) := ⟨Elkies28.K28Q041.datum002.prime⟩
noncomputable def split : SplitData 400703 where
  t0 := Elkies28.K28Q041.datum002.translatedRoot
  t1 := Elkies28.K28Q041.datum003.translatedRoot
  t2 := Elkies28.K28Q041.datum004.translatedRoot
  exponent := Elkies28.K28Q041.datum002.exponent
  root0 := Elkies28.K28Q041.datum002.root
  root1 := Elkies28.K28Q041.datum003.root
  root2 := Elkies28.K28Q041.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33819, by decide⟩ ⟨33820, by decide⟩ ⟨33821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139282) = [(33819, 2), (33820, 2), (33821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum002 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum003 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum004 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum002 (mem169 Elkies28.K28Q041.datum002 hm0) ⟨33819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum003 (mem169 Elkies28.K28Q041.datum003 hm1) ⟨33820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum004 (mem169 Elkies28.K28Q041.datum004 hm2) ⟨33821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139282

namespace Row139283
local instance : Fact (Nat.Prime 400927) := ⟨Elkies28.K28Q041.datum012.prime⟩
noncomputable def split : SplitData 400927 where
  t0 := Elkies28.K28Q041.datum012.translatedRoot
  t1 := Elkies28.K28Q041.datum013.translatedRoot
  t2 := Elkies28.K28Q041.datum014.translatedRoot
  exponent := Elkies28.K28Q041.datum012.exponent
  root0 := Elkies28.K28Q041.datum012.root
  root1 := Elkies28.K28Q041.datum013.root
  root2 := Elkies28.K28Q041.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33829, by decide⟩ ⟨33830, by decide⟩ ⟨33831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139283) = [(33829, 2), (33830, 2), (33831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum012 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum013 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum014 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum012 (mem169 Elkies28.K28Q041.datum012 hm0) ⟨33829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum013 (mem169 Elkies28.K28Q041.datum013 hm1) ⟨33830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum014 (mem169 Elkies28.K28Q041.datum014 hm2) ⟨33831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139283

namespace Row139284
local instance : Fact (Nat.Prime 401209) := ⟨Elkies28.K28Q041.datum028.prime⟩
noncomputable def split : SplitData 401209 where
  t0 := Elkies28.K28Q041.datum028.translatedRoot
  t1 := Elkies28.K28Q041.datum029.translatedRoot
  t2 := Elkies28.K28Q041.datum030.translatedRoot
  exponent := Elkies28.K28Q041.datum028.exponent
  root0 := Elkies28.K28Q041.datum028.root
  root1 := Elkies28.K28Q041.datum029.root
  root2 := Elkies28.K28Q041.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33845, by decide⟩ ⟨33846, by decide⟩ ⟨33847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139284) = [(33845, 2), (33846, 2), (33847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum028 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum029 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum030 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum028 (mem169 Elkies28.K28Q041.datum028 hm0) ⟨33845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum029 (mem169 Elkies28.K28Q041.datum029 hm1) ⟨33846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum030 (mem169 Elkies28.K28Q041.datum030 hm2) ⟨33847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139284

namespace Row139285
local instance : Fact (Nat.Prime 401243) := ⟨Elkies28.K28Q041.datum031.prime⟩
noncomputable def split : SplitData 401243 where
  t0 := Elkies28.K28Q041.datum031.translatedRoot
  t1 := Elkies28.K28Q041.datum032.translatedRoot
  t2 := Elkies28.K28Q041.datum033.translatedRoot
  exponent := Elkies28.K28Q041.datum031.exponent
  root0 := Elkies28.K28Q041.datum031.root
  root1 := Elkies28.K28Q041.datum032.root
  root2 := Elkies28.K28Q041.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33848, by decide⟩ ⟨33849, by decide⟩ ⟨33850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139285) = [(33848, 2), (33849, 2), (33850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum031 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum032 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum033 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum031 (mem169 Elkies28.K28Q041.datum031 hm0) ⟨33848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum032 (mem169 Elkies28.K28Q041.datum032 hm1) ⟨33849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum033 (mem169 Elkies28.K28Q041.datum033 hm2) ⟨33850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139285

namespace Row139286
local instance : Fact (Nat.Prime 401347) := ⟨Elkies28.K28Q041.datum038.prime⟩
noncomputable def split : SplitData 401347 where
  t0 := Elkies28.K28Q041.datum038.translatedRoot
  t1 := Elkies28.K28Q041.datum039.translatedRoot
  t2 := Elkies28.K28Q041.datum040.translatedRoot
  exponent := Elkies28.K28Q041.datum038.exponent
  root0 := Elkies28.K28Q041.datum038.root
  root1 := Elkies28.K28Q041.datum039.root
  root2 := Elkies28.K28Q041.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33855, by decide⟩ ⟨33856, by decide⟩ ⟨33857, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139286) = [(33855, 2), (33856, 2), (33857, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum038 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum039 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum040 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum038 (mem169 Elkies28.K28Q041.datum038 hm0) ⟨33855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum039 (mem169 Elkies28.K28Q041.datum039 hm1) ⟨33856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum040 (mem169 Elkies28.K28Q041.datum040 hm2) ⟨33857, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139286

namespace Row139287
local instance : Fact (Nat.Prime 401519) := ⟨Elkies28.K28Q041.datum046.prime⟩
noncomputable def split : SplitData 401519 where
  t0 := Elkies28.K28Q041.datum046.translatedRoot
  t1 := Elkies28.K28Q041.datum047.translatedRoot
  t2 := Elkies28.K28Q041.datum048.translatedRoot
  exponent := Elkies28.K28Q041.datum046.exponent
  root0 := Elkies28.K28Q041.datum046.root
  root1 := Elkies28.K28Q041.datum047.root
  root2 := Elkies28.K28Q041.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33863, by decide⟩ ⟨33864, by decide⟩ ⟨33865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139287) = [(33863, 2), (33864, 2), (33865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum046 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum047 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum048 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum046 (mem169 Elkies28.K28Q041.datum046 hm0) ⟨33863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum047 (mem169 Elkies28.K28Q041.datum047 hm1) ⟨33864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum048 (mem169 Elkies28.K28Q041.datum048 hm2) ⟨33865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139287

namespace Row139288
local instance : Fact (Nat.Prime 401537) := ⟨Elkies28.K28Q041.datum049.prime⟩
noncomputable def split : SplitData 401537 where
  t0 := Elkies28.K28Q041.datum049.translatedRoot
  t1 := Elkies28.K28Q041.datum050.translatedRoot
  t2 := Elkies28.K28Q041.datum051.translatedRoot
  exponent := Elkies28.K28Q041.datum049.exponent
  root0 := Elkies28.K28Q041.datum049.root
  root1 := Elkies28.K28Q041.datum050.root
  root2 := Elkies28.K28Q041.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33866, by decide⟩ ⟨33867, by decide⟩ ⟨33868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139288) = [(33866, 2), (33867, 2), (33868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum050 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum051 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum049 (mem169 Elkies28.K28Q041.datum049 hm0) ⟨33866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum050 (mem169 Elkies28.K28Q041.datum050 hm1) ⟨33867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum051 (mem169 Elkies28.K28Q041.datum051 hm2) ⟨33868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139288

namespace Row139289
local instance : Fact (Nat.Prime 401587) := ⟨Elkies28.K28Q041.datum054.prime⟩
noncomputable def split : SplitData 401587 where
  t0 := Elkies28.K28Q041.datum054.translatedRoot
  t1 := Elkies28.K28Q041.datum055.translatedRoot
  t2 := Elkies28.K28Q041.datum056.translatedRoot
  exponent := Elkies28.K28Q041.datum054.exponent
  root0 := Elkies28.K28Q041.datum054.root
  root1 := Elkies28.K28Q041.datum055.root
  root2 := Elkies28.K28Q041.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33871, by decide⟩ ⟨33872, by decide⟩ ⟨33873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139289) = [(33871, 2), (33872, 2), (33873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum054 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum055 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum056 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum054 (mem169 Elkies28.K28Q041.datum054 hm0) ⟨33871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum055 (mem169 Elkies28.K28Q041.datum055 hm1) ⟨33872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum056 (mem169 Elkies28.K28Q041.datum056 hm2) ⟨33873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139289

namespace Row139290
local instance : Fact (Nat.Prime 401903) := ⟨Elkies28.K28Q041.datum065.prime⟩
noncomputable def split : SplitData 401903 where
  t0 := Elkies28.K28Q041.datum065.translatedRoot
  t1 := Elkies28.K28Q041.datum066.translatedRoot
  t2 := Elkies28.K28Q041.datum067.translatedRoot
  exponent := Elkies28.K28Q041.datum065.exponent
  root0 := Elkies28.K28Q041.datum065.root
  root1 := Elkies28.K28Q041.datum066.root
  root2 := Elkies28.K28Q041.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33882, by decide⟩ ⟨33883, by decide⟩ ⟨33884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139290) = [(33882, 2), (33883, 2), (33884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum065 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum066 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum067 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum065 (mem169 Elkies28.K28Q041.datum065 hm0) ⟨33882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum066 (mem169 Elkies28.K28Q041.datum066 hm1) ⟨33883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum067 (mem169 Elkies28.K28Q041.datum067 hm2) ⟨33884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139290

namespace Row139291
local instance : Fact (Nat.Prime 401939) := ⟨Elkies28.K28Q041.datum068.prime⟩
noncomputable def split : SplitData 401939 where
  t0 := Elkies28.K28Q041.datum068.translatedRoot
  t1 := Elkies28.K28Q041.datum069.translatedRoot
  t2 := Elkies28.K28Q041.datum070.translatedRoot
  exponent := Elkies28.K28Q041.datum068.exponent
  root0 := Elkies28.K28Q041.datum068.root
  root1 := Elkies28.K28Q041.datum069.root
  root2 := Elkies28.K28Q041.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33885, by decide⟩ ⟨33886, by decide⟩ ⟨33887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139291) = [(33885, 2), (33886, 2), (33887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum068 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum069 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum070 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum068 (mem169 Elkies28.K28Q041.datum068 hm0) ⟨33885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum069 (mem169 Elkies28.K28Q041.datum069 hm1) ⟨33886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum070 (mem169 Elkies28.K28Q041.datum070 hm2) ⟨33887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139291

namespace Row139292
local instance : Fact (Nat.Prime 401959) := ⟨Elkies28.K28Q041.datum072.prime⟩
noncomputable def split : SplitData 401959 where
  t0 := Elkies28.K28Q041.datum072.translatedRoot
  t1 := Elkies28.K28Q041.datum073.translatedRoot
  t2 := Elkies28.K28Q041.datum074.translatedRoot
  exponent := Elkies28.K28Q041.datum072.exponent
  root0 := Elkies28.K28Q041.datum072.root
  root1 := Elkies28.K28Q041.datum073.root
  root2 := Elkies28.K28Q041.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33889, by decide⟩ ⟨33890, by decide⟩ ⟨33891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139292) = [(33889, 2), (33890, 2), (33891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum072 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum073 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum074 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum072 (mem169 Elkies28.K28Q041.datum072 hm0) ⟨33889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum073 (mem169 Elkies28.K28Q041.datum073 hm1) ⟨33890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum074 (mem169 Elkies28.K28Q041.datum074 hm2) ⟨33891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139292

namespace Row139293
local instance : Fact (Nat.Prime 402043) := ⟨Elkies28.K28Q041.datum078.prime⟩
noncomputable def split : SplitData 402043 where
  t0 := Elkies28.K28Q041.datum078.translatedRoot
  t1 := Elkies28.K28Q041.datum079.translatedRoot
  t2 := Elkies28.K28Q041.datum080.translatedRoot
  exponent := Elkies28.K28Q041.datum078.exponent
  root0 := Elkies28.K28Q041.datum078.root
  root1 := Elkies28.K28Q041.datum079.root
  root2 := Elkies28.K28Q041.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33895, by decide⟩ ⟨33896, by decide⟩ ⟨33897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139293) = [(33895, 2), (33896, 2), (33897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum078 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum079 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum080 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum078 (mem169 Elkies28.K28Q041.datum078 hm0) ⟨33895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum079 (mem169 Elkies28.K28Q041.datum079 hm1) ⟨33896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum080 (mem169 Elkies28.K28Q041.datum080 hm2) ⟨33897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139293

namespace Row139294
local instance : Fact (Nat.Prime 402089) := ⟨Elkies28.K28Q041.datum084.prime⟩
noncomputable def split : SplitData 402089 where
  t0 := Elkies28.K28Q041.datum084.translatedRoot
  t1 := Elkies28.K28Q041.datum085.translatedRoot
  t2 := Elkies28.K28Q041.datum086.translatedRoot
  exponent := Elkies28.K28Q041.datum084.exponent
  root0 := Elkies28.K28Q041.datum084.root
  root1 := Elkies28.K28Q041.datum085.root
  root2 := Elkies28.K28Q041.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33901, by decide⟩ ⟨33902, by decide⟩ ⟨33903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139294) = [(33901, 2), (33902, 2), (33903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum084 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum085 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum086 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum084 (mem169 Elkies28.K28Q041.datum084 hm0) ⟨33901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum085 (mem169 Elkies28.K28Q041.datum085 hm1) ⟨33902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum086 (mem169 Elkies28.K28Q041.datum086 hm2) ⟨33903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139294

namespace Row139295
local instance : Fact (Nat.Prime 402091) := ⟨Elkies28.K28Q041.datum087.prime⟩
noncomputable def split : SplitData 402091 where
  t0 := Elkies28.K28Q041.datum087.translatedRoot
  t1 := Elkies28.K28Q041.datum088.translatedRoot
  t2 := Elkies28.K28Q041.datum089.translatedRoot
  exponent := Elkies28.K28Q041.datum087.exponent
  root0 := Elkies28.K28Q041.datum087.root
  root1 := Elkies28.K28Q041.datum088.root
  root2 := Elkies28.K28Q041.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33904, by decide⟩ ⟨33905, by decide⟩ ⟨33906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139295) = [(33904, 2), (33905, 2), (33906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum087 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum088 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum089 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum087 (mem169 Elkies28.K28Q041.datum087 hm0) ⟨33904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum088 (mem169 Elkies28.K28Q041.datum088 hm1) ⟨33905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum089 (mem169 Elkies28.K28Q041.datum089 hm2) ⟨33906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139295

namespace Row139296
local instance : Fact (Nat.Prime 402137) := ⟨Elkies28.K28Q041.datum091.prime⟩
noncomputable def split : SplitData 402137 where
  t0 := Elkies28.K28Q041.datum091.translatedRoot
  t1 := Elkies28.K28Q041.datum092.translatedRoot
  t2 := Elkies28.K28Q041.datum093.translatedRoot
  exponent := Elkies28.K28Q041.datum091.exponent
  root0 := Elkies28.K28Q041.datum091.root
  root1 := Elkies28.K28Q041.datum092.root
  root2 := Elkies28.K28Q041.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33908, by decide⟩ ⟨33909, by decide⟩ ⟨33910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139296) = [(33908, 2), (33909, 2), (33910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum091 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum092 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum093 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum091 (mem169 Elkies28.K28Q041.datum091 hm0) ⟨33908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum092 (mem169 Elkies28.K28Q041.datum092 hm1) ⟨33909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum093 (mem169 Elkies28.K28Q041.datum093 hm2) ⟨33910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139296

namespace Row139297
local instance : Fact (Nat.Prime 402221) := ⟨Elkies28.K28Q041.datum095.prime⟩
noncomputable def split : SplitData 402221 where
  t0 := Elkies28.K28Q041.datum095.translatedRoot
  t1 := Elkies28.K28Q041.datum096.translatedRoot
  t2 := Elkies28.K28Q041.datum097.translatedRoot
  exponent := Elkies28.K28Q041.datum095.exponent
  root0 := Elkies28.K28Q041.datum095.root
  root1 := Elkies28.K28Q041.datum096.root
  root2 := Elkies28.K28Q041.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33912, by decide⟩ ⟨33913, by decide⟩ ⟨33914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139297) = [(33912, 2), (33913, 2), (33914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum095 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum096 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum097 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum095 (mem169 Elkies28.K28Q041.datum095 hm0) ⟨33912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum096 (mem169 Elkies28.K28Q041.datum096 hm1) ⟨33913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum097 (mem169 Elkies28.K28Q041.datum097 hm2) ⟨33914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139297

namespace Row139298
local instance : Fact (Nat.Prime 402223) := ⟨Elkies28.K28Q041.datum098.prime⟩
noncomputable def split : SplitData 402223 where
  t0 := Elkies28.K28Q041.datum098.translatedRoot
  t1 := Elkies28.K28Q041.datum099.translatedRoot
  t2 := Elkies28.K28Q041.datum100.translatedRoot
  exponent := Elkies28.K28Q041.datum098.exponent
  root0 := Elkies28.K28Q041.datum098.root
  root1 := Elkies28.K28Q041.datum099.root
  root2 := Elkies28.K28Q041.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33915, by decide⟩ ⟨33916, by decide⟩ ⟨33917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139298) = [(33915, 2), (33916, 2), (33917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum098 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum099 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum100 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum098 (mem169 Elkies28.K28Q041.datum098 hm0) ⟨33915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum099 (mem169 Elkies28.K28Q041.datum099 hm1) ⟨33916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum100 (mem169 Elkies28.K28Q041.datum100 hm2) ⟨33917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139298

namespace Row139299
local instance : Fact (Nat.Prime 402331) := ⟨Elkies28.K28Q041.datum105.prime⟩
noncomputable def split : SplitData 402331 where
  t0 := Elkies28.K28Q041.datum105.translatedRoot
  t1 := Elkies28.K28Q041.datum106.translatedRoot
  t2 := Elkies28.K28Q041.datum107.translatedRoot
  exponent := Elkies28.K28Q041.datum105.exponent
  root0 := Elkies28.K28Q041.datum105.root
  root1 := Elkies28.K28Q041.datum106.root
  root2 := Elkies28.K28Q041.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33922, by decide⟩ ⟨33923, by decide⟩ ⟨33924, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139299) = [(33922, 2), (33923, 2), (33924, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum105 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum106 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum107 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum105 (mem169 Elkies28.K28Q041.datum105 hm0) ⟨33922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum106 (mem169 Elkies28.K28Q041.datum106 hm1) ⟨33923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum107 (mem169 Elkies28.K28Q041.datum107 hm2) ⟨33924, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139299

namespace Row139300
local instance : Fact (Nat.Prime 402383) := ⟨Elkies28.K28Q041.datum110.prime⟩
noncomputable def split : SplitData 402383 where
  t0 := Elkies28.K28Q041.datum110.translatedRoot
  t1 := Elkies28.K28Q041.datum111.translatedRoot
  t2 := Elkies28.K28Q041.datum112.translatedRoot
  exponent := Elkies28.K28Q041.datum110.exponent
  root0 := Elkies28.K28Q041.datum110.root
  root1 := Elkies28.K28Q041.datum111.root
  root2 := Elkies28.K28Q041.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33927, by decide⟩ ⟨33928, by decide⟩ ⟨33929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139300) = [(33927, 2), (33928, 2), (33929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum110 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum111 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum112 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum110 (mem169 Elkies28.K28Q041.datum110 hm0) ⟨33927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum111 (mem169 Elkies28.K28Q041.datum111 hm1) ⟨33928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum112 (mem169 Elkies28.K28Q041.datum112 hm2) ⟨33929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139300

namespace Row139301
local instance : Fact (Nat.Prime 402541) := ⟨Elkies28.K28Q041.datum120.prime⟩
noncomputable def split : SplitData 402541 where
  t0 := Elkies28.K28Q041.datum120.translatedRoot
  t1 := Elkies28.K28Q041.datum121.translatedRoot
  t2 := Elkies28.K28Q041.datum122.translatedRoot
  exponent := Elkies28.K28Q041.datum120.exponent
  root0 := Elkies28.K28Q041.datum120.root
  root1 := Elkies28.K28Q041.datum121.root
  root2 := Elkies28.K28Q041.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33937, by decide⟩ ⟨33938, by decide⟩ ⟨33939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139301) = [(33937, 2), (33938, 2), (33939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum120 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum121 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum122 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum120 (mem169 Elkies28.K28Q041.datum120 hm0) ⟨33937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum121 (mem169 Elkies28.K28Q041.datum121 hm1) ⟨33938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum122 (mem169 Elkies28.K28Q041.datum122 hm2) ⟨33939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139301

namespace Row139302
local instance : Fact (Nat.Prime 402631) := ⟨Elkies28.K28Q041.datum125.prime⟩
noncomputable def split : SplitData 402631 where
  t0 := Elkies28.K28Q041.datum125.translatedRoot
  t1 := Elkies28.K28Q041.datum126.translatedRoot
  t2 := Elkies28.K28Q041.datum127.translatedRoot
  exponent := Elkies28.K28Q041.datum125.exponent
  root0 := Elkies28.K28Q041.datum125.root
  root1 := Elkies28.K28Q041.datum126.root
  root2 := Elkies28.K28Q041.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33942, by decide⟩ ⟨33943, by decide⟩ ⟨33944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139302) = [(33942, 2), (33943, 2), (33944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum125 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum126 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum127 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum125 (mem169 Elkies28.K28Q041.datum125 hm0) ⟨33942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum126 (mem169 Elkies28.K28Q041.datum126 hm1) ⟨33943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum127 (mem169 Elkies28.K28Q041.datum127 hm2) ⟨33944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139302

namespace Row139303
local instance : Fact (Nat.Prime 402763) := ⟨Elkies28.K28Q041.datum131.prime⟩
noncomputable def split : SplitData 402763 where
  t0 := Elkies28.K28Q041.datum131.translatedRoot
  t1 := Elkies28.K28Q041.datum132.translatedRoot
  t2 := Elkies28.K28Q041.datum133.translatedRoot
  exponent := Elkies28.K28Q041.datum131.exponent
  root0 := Elkies28.K28Q041.datum131.root
  root1 := Elkies28.K28Q041.datum132.root
  root2 := Elkies28.K28Q041.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33948, by decide⟩ ⟨33949, by decide⟩ ⟨33950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139303) = [(33948, 2), (33949, 2), (33950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum131 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum132 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum133 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum131 (mem169 Elkies28.K28Q041.datum131 hm0) ⟨33948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum132 (mem169 Elkies28.K28Q041.datum132 hm1) ⟨33949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum133 (mem169 Elkies28.K28Q041.datum133 hm2) ⟨33950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139303

namespace Row139304
local instance : Fact (Nat.Prime 402869) := ⟨Elkies28.K28Q041.datum138.prime⟩
noncomputable def split : SplitData 402869 where
  t0 := Elkies28.K28Q041.datum138.translatedRoot
  t1 := Elkies28.K28Q041.datum139.translatedRoot
  t2 := Elkies28.K28Q041.datum140.translatedRoot
  exponent := Elkies28.K28Q041.datum138.exponent
  root0 := Elkies28.K28Q041.datum138.root
  root1 := Elkies28.K28Q041.datum139.root
  root2 := Elkies28.K28Q041.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33955, by decide⟩ ⟨33956, by decide⟩ ⟨33957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139304) = [(33955, 2), (33956, 2), (33957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum138 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum139 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum140 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum138 (mem169 Elkies28.K28Q041.datum138 hm0) ⟨33955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum139 (mem169 Elkies28.K28Q041.datum139 hm1) ⟨33956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum140 (mem169 Elkies28.K28Q041.datum140 hm2) ⟨33957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139304

namespace Row139305
local instance : Fact (Nat.Prime 402947) := ⟨Elkies28.K28Q041.datum144.prime⟩
noncomputable def split : SplitData 402947 where
  t0 := Elkies28.K28Q041.datum144.translatedRoot
  t1 := Elkies28.K28Q041.datum145.translatedRoot
  t2 := Elkies28.K28Q041.datum146.translatedRoot
  exponent := Elkies28.K28Q041.datum144.exponent
  root0 := Elkies28.K28Q041.datum144.root
  root1 := Elkies28.K28Q041.datum145.root
  root2 := Elkies28.K28Q041.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33961, by decide⟩ ⟨33962, by decide⟩ ⟨33963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139305) = [(33961, 2), (33962, 2), (33963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum144 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum145 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum146 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum144 (mem169 Elkies28.K28Q041.datum144 hm0) ⟨33961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum145 (mem169 Elkies28.K28Q041.datum145 hm1) ⟨33962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum146 (mem169 Elkies28.K28Q041.datum146 hm2) ⟨33963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139305

namespace Row139306
local instance : Fact (Nat.Prime 403267) := ⟨Elkies28.K28Q041.datum160.prime⟩
noncomputable def split : SplitData 403267 where
  t0 := Elkies28.K28Q041.datum160.translatedRoot
  t1 := Elkies28.K28Q041.datum161.translatedRoot
  t2 := Elkies28.K28Q041.datum162.translatedRoot
  exponent := Elkies28.K28Q041.datum160.exponent
  root0 := Elkies28.K28Q041.datum160.root
  root1 := Elkies28.K28Q041.datum161.root
  root2 := Elkies28.K28Q041.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33977, by decide⟩ ⟨33978, by decide⟩ ⟨33979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139306) = [(33977, 2), (33978, 2), (33979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum160 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum161 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum162 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum160 (mem169 Elkies28.K28Q041.datum160 hm0) ⟨33977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum161 (mem169 Elkies28.K28Q041.datum161 hm1) ⟨33978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum162 (mem169 Elkies28.K28Q041.datum162 hm2) ⟨33979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139306

namespace Row139307
local instance : Fact (Nat.Prime 403309) := ⟨Elkies28.K28Q041.datum164.prime⟩
noncomputable def split : SplitData 403309 where
  t0 := Elkies28.K28Q041.datum164.translatedRoot
  t1 := Elkies28.K28Q041.datum165.translatedRoot
  t2 := Elkies28.K28Q041.datum166.translatedRoot
  exponent := Elkies28.K28Q041.datum164.exponent
  root0 := Elkies28.K28Q041.datum164.root
  root1 := Elkies28.K28Q041.datum165.root
  root2 := Elkies28.K28Q041.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33981, by decide⟩ ⟨33982, by decide⟩ ⟨33983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139307) = [(33981, 2), (33982, 2), (33983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum164 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum165 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum166 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum164 (mem169 Elkies28.K28Q041.datum164 hm0) ⟨33981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum165 (mem169 Elkies28.K28Q041.datum165 hm1) ⟨33982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum166 (mem169 Elkies28.K28Q041.datum166 hm2) ⟨33983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139307

namespace Row139308
local instance : Fact (Nat.Prime 403549) := ⟨Elkies28.K28Q041.datum174.prime⟩
noncomputable def split : SplitData 403549 where
  t0 := Elkies28.K28Q041.datum174.translatedRoot
  t1 := Elkies28.K28Q041.datum175.translatedRoot
  t2 := Elkies28.K28Q041.datum176.translatedRoot
  exponent := Elkies28.K28Q041.datum174.exponent
  root0 := Elkies28.K28Q041.datum174.root
  root1 := Elkies28.K28Q041.datum175.root
  root2 := Elkies28.K28Q041.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33991, by decide⟩ ⟨33992, by decide⟩ ⟨33993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139308) = [(33991, 2), (33992, 2), (33993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum174 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum175 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum176 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum174 (mem169 Elkies28.K28Q041.datum174 hm0) ⟨33991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum175 (mem169 Elkies28.K28Q041.datum175 hm1) ⟨33992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum176 (mem169 Elkies28.K28Q041.datum176 hm2) ⟨33993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139308

namespace Row139309
local instance : Fact (Nat.Prime 403553) := ⟨Elkies28.K28Q041.datum177.prime⟩
noncomputable def split : SplitData 403553 where
  t0 := Elkies28.K28Q041.datum177.translatedRoot
  t1 := Elkies28.K28Q041.datum178.translatedRoot
  t2 := Elkies28.K28Q041.datum179.translatedRoot
  exponent := Elkies28.K28Q041.datum177.exponent
  root0 := Elkies28.K28Q041.datum177.root
  root1 := Elkies28.K28Q041.datum178.root
  root2 := Elkies28.K28Q041.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33994, by decide⟩ ⟨33995, by decide⟩ ⟨33996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139309) = [(33994, 2), (33995, 2), (33996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum177 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum178 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum179 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum177 (mem169 Elkies28.K28Q041.datum177 hm0) ⟨33994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum178 (mem169 Elkies28.K28Q041.datum178 hm1) ⟨33995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum179 (mem169 Elkies28.K28Q041.datum179 hm2) ⟨33996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139309

namespace Row139310
local instance : Fact (Nat.Prime 403591) := ⟨Elkies28.K28Q041.datum180.prime⟩
noncomputable def split : SplitData 403591 where
  t0 := Elkies28.K28Q041.datum180.translatedRoot
  t1 := Elkies28.K28Q041.datum181.translatedRoot
  t2 := Elkies28.K28Q041.datum182.translatedRoot
  exponent := Elkies28.K28Q041.datum180.exponent
  root0 := Elkies28.K28Q041.datum180.root
  root1 := Elkies28.K28Q041.datum181.root
  root2 := Elkies28.K28Q041.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨33997, by decide⟩ ⟨33998, by decide⟩ ⟨33999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139310) = [(33997, 2), (33998, 2), (33999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum180 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum181 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum182 ∈ Elkies28.K28C169.rawData := by simp [Elkies28.K28C169.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum180 (mem169 Elkies28.K28Q041.datum180 hm0) ⟨33997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum181 (mem169 Elkies28.K28Q041.datum181 hm1) ⟨33998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum182 (mem169 Elkies28.K28Q041.datum182 hm2) ⟨33999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139310

namespace Row139311
local instance : Fact (Nat.Prime 403607) := ⟨Elkies28.K28Q041.datum183.prime⟩
noncomputable def split : SplitData 403607 where
  t0 := Elkies28.K28Q041.datum183.translatedRoot
  t1 := Elkies28.K28Q041.datum184.translatedRoot
  t2 := Elkies28.K28Q041.datum185.translatedRoot
  exponent := Elkies28.K28Q041.datum183.exponent
  root0 := Elkies28.K28Q041.datum183.root
  root1 := Elkies28.K28Q041.datum184.root
  root2 := Elkies28.K28Q041.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34000, by decide⟩ ⟨34001, by decide⟩ ⟨34002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139311) = [(34000, 2), (34001, 2), (34002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum183 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum184 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum185 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum183 (mem170 Elkies28.K28Q041.datum183 hm0) ⟨34000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum184 (mem170 Elkies28.K28Q041.datum184 hm1) ⟨34001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum185 (mem170 Elkies28.K28Q041.datum185 hm2) ⟨34002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139311

namespace Row139312
local instance : Fact (Nat.Prime 403757) := ⟨Elkies28.K28Q041.datum192.prime⟩
noncomputable def split : SplitData 403757 where
  t0 := Elkies28.K28Q041.datum192.translatedRoot
  t1 := Elkies28.K28Q041.datum193.translatedRoot
  t2 := Elkies28.K28Q041.datum194.translatedRoot
  exponent := Elkies28.K28Q041.datum192.exponent
  root0 := Elkies28.K28Q041.datum192.root
  root1 := Elkies28.K28Q041.datum193.root
  root2 := Elkies28.K28Q041.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34009, by decide⟩ ⟨34010, by decide⟩ ⟨34011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139312) = [(34009, 2), (34010, 2), (34011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum192 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum193 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum194 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum192 (mem170 Elkies28.K28Q041.datum192 hm0) ⟨34009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum193 (mem170 Elkies28.K28Q041.datum193 hm1) ⟨34010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum194 (mem170 Elkies28.K28Q041.datum194 hm2) ⟨34011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139312

namespace Row139313
local instance : Fact (Nat.Prime 403889) := ⟨Elkies28.K28Q041.datum201.prime⟩
noncomputable def split : SplitData 403889 where
  t0 := Elkies28.K28Q041.datum201.translatedRoot
  t1 := Elkies28.K28Q041.datum202.translatedRoot
  t2 := Elkies28.K28Q041.datum203.translatedRoot
  exponent := Elkies28.K28Q041.datum201.exponent
  root0 := Elkies28.K28Q041.datum201.root
  root1 := Elkies28.K28Q041.datum202.root
  root2 := Elkies28.K28Q041.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34018, by decide⟩ ⟨34019, by decide⟩ ⟨34020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139313) = [(34018, 2), (34019, 2), (34020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum201 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum202 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum203 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum201 (mem170 Elkies28.K28Q041.datum201 hm0) ⟨34018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum202 (mem170 Elkies28.K28Q041.datum202 hm1) ⟨34019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum203 (mem170 Elkies28.K28Q041.datum203 hm2) ⟨34020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139313

namespace Row139314
local instance : Fact (Nat.Prime 403933) := ⟨Elkies28.K28Q041.datum204.prime⟩
noncomputable def split : SplitData 403933 where
  t0 := Elkies28.K28Q041.datum204.translatedRoot
  t1 := Elkies28.K28Q041.datum205.translatedRoot
  t2 := Elkies28.K28Q041.datum206.translatedRoot
  exponent := Elkies28.K28Q041.datum204.exponent
  root0 := Elkies28.K28Q041.datum204.root
  root1 := Elkies28.K28Q041.datum205.root
  root2 := Elkies28.K28Q041.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34021, by decide⟩ ⟨34022, by decide⟩ ⟨34023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139314) = [(34021, 2), (34022, 2), (34023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum204 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum205 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum206 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum204 (mem170 Elkies28.K28Q041.datum204 hm0) ⟨34021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum205 (mem170 Elkies28.K28Q041.datum205 hm1) ⟨34022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum206 (mem170 Elkies28.K28Q041.datum206 hm2) ⟨34023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139314

namespace Row139315
local instance : Fact (Nat.Prime 404029) := ⟨Elkies28.K28Q041.datum213.prime⟩
noncomputable def split : SplitData 404029 where
  t0 := Elkies28.K28Q041.datum213.translatedRoot
  t1 := Elkies28.K28Q041.datum214.translatedRoot
  t2 := Elkies28.K28Q041.datum215.translatedRoot
  exponent := Elkies28.K28Q041.datum213.exponent
  root0 := Elkies28.K28Q041.datum213.root
  root1 := Elkies28.K28Q041.datum214.root
  root2 := Elkies28.K28Q041.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34030, by decide⟩ ⟨34031, by decide⟩ ⟨34032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139315) = [(34030, 2), (34031, 2), (34032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum213 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum214 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum215 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum213 (mem170 Elkies28.K28Q041.datum213 hm0) ⟨34030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum214 (mem170 Elkies28.K28Q041.datum214 hm1) ⟨34031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum215 (mem170 Elkies28.K28Q041.datum215 hm2) ⟨34032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139315

namespace Row139316
local instance : Fact (Nat.Prime 404177) := ⟨Elkies28.K28Q041.datum220.prime⟩
noncomputable def split : SplitData 404177 where
  t0 := Elkies28.K28Q041.datum220.translatedRoot
  t1 := Elkies28.K28Q041.datum221.translatedRoot
  t2 := Elkies28.K28Q041.datum222.translatedRoot
  exponent := Elkies28.K28Q041.datum220.exponent
  root0 := Elkies28.K28Q041.datum220.root
  root1 := Elkies28.K28Q041.datum221.root
  root2 := Elkies28.K28Q041.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34037, by decide⟩ ⟨34038, by decide⟩ ⟨34039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139316) = [(34037, 2), (34038, 2), (34039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum220 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum221 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum222 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum220 (mem170 Elkies28.K28Q041.datum220 hm0) ⟨34037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum221 (mem170 Elkies28.K28Q041.datum221 hm1) ⟨34038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum222 (mem170 Elkies28.K28Q041.datum222 hm2) ⟨34039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139316

namespace Row139317
local instance : Fact (Nat.Prime 404189) := ⟨Elkies28.K28Q041.datum223.prime⟩
noncomputable def split : SplitData 404189 where
  t0 := Elkies28.K28Q041.datum223.translatedRoot
  t1 := Elkies28.K28Q041.datum224.translatedRoot
  t2 := Elkies28.K28Q041.datum225.translatedRoot
  exponent := Elkies28.K28Q041.datum223.exponent
  root0 := Elkies28.K28Q041.datum223.root
  root1 := Elkies28.K28Q041.datum224.root
  root2 := Elkies28.K28Q041.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34040, by decide⟩ ⟨34041, by decide⟩ ⟨34042, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139317) = [(34040, 2), (34041, 2), (34042, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum223 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum224 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum225 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum223 (mem170 Elkies28.K28Q041.datum223 hm0) ⟨34040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum224 (mem170 Elkies28.K28Q041.datum224 hm1) ⟨34041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum225 (mem170 Elkies28.K28Q041.datum225 hm2) ⟨34042, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139317

namespace Row139318
local instance : Fact (Nat.Prime 404249) := ⟨Elkies28.K28Q041.datum228.prime⟩
noncomputable def split : SplitData 404249 where
  t0 := Elkies28.K28Q041.datum228.translatedRoot
  t1 := Elkies28.K28Q041.datum229.translatedRoot
  t2 := Elkies28.K28Q041.datum230.translatedRoot
  exponent := Elkies28.K28Q041.datum228.exponent
  root0 := Elkies28.K28Q041.datum228.root
  root1 := Elkies28.K28Q041.datum229.root
  root2 := Elkies28.K28Q041.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34045, by decide⟩ ⟨34046, by decide⟩ ⟨34047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139318) = [(34045, 2), (34046, 2), (34047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum228 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum229 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum230 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum228 (mem170 Elkies28.K28Q041.datum228 hm0) ⟨34045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum229 (mem170 Elkies28.K28Q041.datum229 hm1) ⟨34046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum230 (mem170 Elkies28.K28Q041.datum230 hm2) ⟨34047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139318

namespace Row139319
local instance : Fact (Nat.Prime 404309) := ⟨Elkies28.K28Q041.datum234.prime⟩
noncomputable def split : SplitData 404309 where
  t0 := Elkies28.K28Q041.datum234.translatedRoot
  t1 := Elkies28.K28Q041.datum235.translatedRoot
  t2 := Elkies28.K28Q041.datum236.translatedRoot
  exponent := Elkies28.K28Q041.datum234.exponent
  root0 := Elkies28.K28Q041.datum234.root
  root1 := Elkies28.K28Q041.datum235.root
  root2 := Elkies28.K28Q041.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34051, by decide⟩ ⟨34052, by decide⟩ ⟨34053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139319) = [(34051, 2), (34052, 2), (34053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum234 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum235 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum236 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum234 (mem170 Elkies28.K28Q041.datum234 hm0) ⟨34051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum235 (mem170 Elkies28.K28Q041.datum235 hm1) ⟨34052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum236 (mem170 Elkies28.K28Q041.datum236 hm2) ⟨34053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139319

namespace Row139320
local instance : Fact (Nat.Prime 404357) := ⟨Elkies28.K28Q041.datum238.prime⟩
noncomputable def split : SplitData 404357 where
  t0 := Elkies28.K28Q041.datum238.translatedRoot
  t1 := Elkies28.K28Q041.datum239.translatedRoot
  t2 := Elkies28.K28Q041.datum240.translatedRoot
  exponent := Elkies28.K28Q041.datum238.exponent
  root0 := Elkies28.K28Q041.datum238.root
  root1 := Elkies28.K28Q041.datum239.root
  root2 := Elkies28.K28Q041.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34055, by decide⟩ ⟨34056, by decide⟩ ⟨34057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139320) = [(34055, 2), (34056, 2), (34057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum238 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum239 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum240 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum238 (mem170 Elkies28.K28Q041.datum238 hm0) ⟨34055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum239 (mem170 Elkies28.K28Q041.datum239 hm1) ⟨34056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum240 (mem170 Elkies28.K28Q041.datum240 hm2) ⟨34057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139320

namespace Row139321
local instance : Fact (Nat.Prime 404489) := ⟨Elkies28.K28Q041.datum245.prime⟩
noncomputable def split : SplitData 404489 where
  t0 := Elkies28.K28Q041.datum245.translatedRoot
  t1 := Elkies28.K28Q041.datum246.translatedRoot
  t2 := Elkies28.K28Q041.datum247.translatedRoot
  exponent := Elkies28.K28Q041.datum245.exponent
  root0 := Elkies28.K28Q041.datum245.root
  root1 := Elkies28.K28Q041.datum246.root
  root2 := Elkies28.K28Q041.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34062, by decide⟩ ⟨34063, by decide⟩ ⟨34064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139321) = [(34062, 2), (34063, 2), (34064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum245 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum246 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum247 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum245 (mem170 Elkies28.K28Q041.datum245 hm0) ⟨34062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum246 (mem170 Elkies28.K28Q041.datum246 hm1) ⟨34063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum247 (mem170 Elkies28.K28Q041.datum247 hm2) ⟨34064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139321

namespace Row139322
local instance : Fact (Nat.Prime 404513) := ⟨Elkies28.K28Q041.datum249.prime⟩
noncomputable def split : SplitData 404513 where
  t0 := Elkies28.K28Q041.datum249.translatedRoot
  t1 := Elkies28.K28Q041.datum250.translatedRoot
  t2 := Elkies28.K28Q041.datum251.translatedRoot
  exponent := Elkies28.K28Q041.datum249.exponent
  root0 := Elkies28.K28Q041.datum249.root
  root1 := Elkies28.K28Q041.datum250.root
  root2 := Elkies28.K28Q041.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34066, by decide⟩ ⟨34067, by decide⟩ ⟨34068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139322) = [(34066, 2), (34067, 2), (34068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum249 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum250 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum251 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum249 (mem170 Elkies28.K28Q041.datum249 hm0) ⟨34066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum250 (mem170 Elkies28.K28Q041.datum250 hm1) ⟨34067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum251 (mem170 Elkies28.K28Q041.datum251 hm2) ⟨34068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139322

namespace Row139323
local instance : Fact (Nat.Prime 404533) := ⟨Elkies28.K28Q041.datum253.prime⟩
noncomputable def split : SplitData 404533 where
  t0 := Elkies28.K28Q041.datum253.translatedRoot
  t1 := Elkies28.K28Q041.datum254.translatedRoot
  t2 := Elkies28.K28Q041.datum255.translatedRoot
  exponent := Elkies28.K28Q041.datum253.exponent
  root0 := Elkies28.K28Q041.datum253.root
  root1 := Elkies28.K28Q041.datum254.root
  root2 := Elkies28.K28Q041.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34070, by decide⟩ ⟨34071, by decide⟩ ⟨34072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139323) = [(34070, 2), (34071, 2), (34072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum253 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum254 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum255 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum253 (mem170 Elkies28.K28Q041.datum253 hm0) ⟨34070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum254 (mem170 Elkies28.K28Q041.datum254 hm1) ⟨34071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum255 (mem170 Elkies28.K28Q041.datum255 hm2) ⟨34072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139323

namespace Row139324
local instance : Fact (Nat.Prime 404539) := ⟨Elkies28.K28Q041.datum256.prime⟩
noncomputable def split : SplitData 404539 where
  t0 := Elkies28.K28Q041.datum256.translatedRoot
  t1 := Elkies28.K28Q041.datum257.translatedRoot
  t2 := Elkies28.K28Q041.datum258.translatedRoot
  exponent := Elkies28.K28Q041.datum256.exponent
  root0 := Elkies28.K28Q041.datum256.root
  root1 := Elkies28.K28Q041.datum257.root
  root2 := Elkies28.K28Q041.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34073, by decide⟩ ⟨34074, by decide⟩ ⟨34075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139324) = [(34073, 2), (34074, 2), (34075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum256 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum257 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum258 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum256 (mem170 Elkies28.K28Q041.datum256 hm0) ⟨34073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum257 (mem170 Elkies28.K28Q041.datum257 hm1) ⟨34074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum258 (mem170 Elkies28.K28Q041.datum258 hm2) ⟨34075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139324

namespace Row139325
local instance : Fact (Nat.Prime 404671) := ⟨Elkies28.K28Q041.datum260.prime⟩
noncomputable def split : SplitData 404671 where
  t0 := Elkies28.K28Q041.datum260.translatedRoot
  t1 := Elkies28.K28Q041.datum261.translatedRoot
  t2 := Elkies28.K28Q041.datum262.translatedRoot
  exponent := Elkies28.K28Q041.datum260.exponent
  root0 := Elkies28.K28Q041.datum260.root
  root1 := Elkies28.K28Q041.datum261.root
  root2 := Elkies28.K28Q041.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34077, by decide⟩ ⟨34078, by decide⟩ ⟨34079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139325) = [(34077, 2), (34078, 2), (34079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum260 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum261 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum262 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum260 (mem170 Elkies28.K28Q041.datum260 hm0) ⟨34077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum261 (mem170 Elkies28.K28Q041.datum261 hm1) ⟨34078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum262 (mem170 Elkies28.K28Q041.datum262 hm2) ⟨34079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139325

namespace Row139326
local instance : Fact (Nat.Prime 404779) := ⟨Elkies28.K28Q041.datum264.prime⟩
noncomputable def split : SplitData 404779 where
  t0 := Elkies28.K28Q041.datum264.translatedRoot
  t1 := Elkies28.K28Q041.datum265.translatedRoot
  t2 := Elkies28.K28Q041.datum266.translatedRoot
  exponent := Elkies28.K28Q041.datum264.exponent
  root0 := Elkies28.K28Q041.datum264.root
  root1 := Elkies28.K28Q041.datum265.root
  root2 := Elkies28.K28Q041.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34081, by decide⟩ ⟨34082, by decide⟩ ⟨34083, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139326) = [(34081, 2), (34082, 2), (34083, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum264 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum265 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum266 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum264 (mem170 Elkies28.K28Q041.datum264 hm0) ⟨34081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum265 (mem170 Elkies28.K28Q041.datum265 hm1) ⟨34082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum266 (mem170 Elkies28.K28Q041.datum266 hm2) ⟨34083, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139326

namespace Row139327
local instance : Fact (Nat.Prime 404959) := ⟨Elkies28.K28Q041.datum273.prime⟩
noncomputable def split : SplitData 404959 where
  t0 := Elkies28.K28Q041.datum273.translatedRoot
  t1 := Elkies28.K28Q041.datum274.translatedRoot
  t2 := Elkies28.K28Q041.datum275.translatedRoot
  exponent := Elkies28.K28Q041.datum273.exponent
  root0 := Elkies28.K28Q041.datum273.root
  root1 := Elkies28.K28Q041.datum274.root
  root2 := Elkies28.K28Q041.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34090, by decide⟩ ⟨34091, by decide⟩ ⟨34092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139327) = [(34090, 2), (34091, 2), (34092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum273 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum274 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum275 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum273 (mem170 Elkies28.K28Q041.datum273 hm0) ⟨34090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum274 (mem170 Elkies28.K28Q041.datum274 hm1) ⟨34091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum275 (mem170 Elkies28.K28Q041.datum275 hm2) ⟨34092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139327

namespace Row139328
local instance : Fact (Nat.Prime 404981) := ⟨Elkies28.K28Q041.datum277.prime⟩
noncomputable def split : SplitData 404981 where
  t0 := Elkies28.K28Q041.datum277.translatedRoot
  t1 := Elkies28.K28Q041.datum278.translatedRoot
  t2 := Elkies28.K28Q041.datum279.translatedRoot
  exponent := Elkies28.K28Q041.datum277.exponent
  root0 := Elkies28.K28Q041.datum277.root
  root1 := Elkies28.K28Q041.datum278.root
  root2 := Elkies28.K28Q041.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34094, by decide⟩ ⟨34095, by decide⟩ ⟨34096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139328) = [(34094, 2), (34095, 2), (34096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum277 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum278 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum279 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum277 (mem170 Elkies28.K28Q041.datum277 hm0) ⟨34094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum278 (mem170 Elkies28.K28Q041.datum278 hm1) ⟨34095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum279 (mem170 Elkies28.K28Q041.datum279 hm2) ⟨34096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139328

namespace Row139329
local instance : Fact (Nat.Prime 405073) := ⟨Elkies28.K28Q041.datum285.prime⟩
noncomputable def split : SplitData 405073 where
  t0 := Elkies28.K28Q041.datum285.translatedRoot
  t1 := Elkies28.K28Q041.datum286.translatedRoot
  t2 := Elkies28.K28Q041.datum287.translatedRoot
  exponent := Elkies28.K28Q041.datum285.exponent
  root0 := Elkies28.K28Q041.datum285.root
  root1 := Elkies28.K28Q041.datum286.root
  root2 := Elkies28.K28Q041.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34102, by decide⟩ ⟨34103, by decide⟩ ⟨34104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139329) = [(34102, 2), (34103, 2), (34104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum285 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum286 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum287 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum285 (mem170 Elkies28.K28Q041.datum285 hm0) ⟨34102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum286 (mem170 Elkies28.K28Q041.datum286 hm1) ⟨34103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum287 (mem170 Elkies28.K28Q041.datum287 hm2) ⟨34104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139329

namespace Row139330
local instance : Fact (Nat.Prime 405211) := ⟨Elkies28.K28Q041.datum292.prime⟩
noncomputable def split : SplitData 405211 where
  t0 := Elkies28.K28Q041.datum292.translatedRoot
  t1 := Elkies28.K28Q041.datum293.translatedRoot
  t2 := Elkies28.K28Q041.datum294.translatedRoot
  exponent := Elkies28.K28Q041.datum292.exponent
  root0 := Elkies28.K28Q041.datum292.root
  root1 := Elkies28.K28Q041.datum293.root
  root2 := Elkies28.K28Q041.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34109, by decide⟩ ⟨34110, by decide⟩ ⟨34111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139330) = [(34109, 2), (34110, 2), (34111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum292 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum293 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum294 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum292 (mem170 Elkies28.K28Q041.datum292 hm0) ⟨34109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum293 (mem170 Elkies28.K28Q041.datum293 hm1) ⟨34110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum294 (mem170 Elkies28.K28Q041.datum294 hm2) ⟨34111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139330

namespace Row139331
local instance : Fact (Nat.Prime 405487) := ⟨Elkies28.K28Q041.datum308.prime⟩
noncomputable def split : SplitData 405487 where
  t0 := Elkies28.K28Q041.datum308.translatedRoot
  t1 := Elkies28.K28Q041.datum309.translatedRoot
  t2 := Elkies28.K28Q041.datum310.translatedRoot
  exponent := Elkies28.K28Q041.datum308.exponent
  root0 := Elkies28.K28Q041.datum308.root
  root1 := Elkies28.K28Q041.datum309.root
  root2 := Elkies28.K28Q041.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34125, by decide⟩ ⟨34126, by decide⟩ ⟨34127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139331) = [(34125, 2), (34126, 2), (34127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum308 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum309 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum310 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum308 (mem170 Elkies28.K28Q041.datum308 hm0) ⟨34125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum309 (mem170 Elkies28.K28Q041.datum309 hm1) ⟨34126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum310 (mem170 Elkies28.K28Q041.datum310 hm2) ⟨34127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139331

namespace Row139332
local instance : Fact (Nat.Prime 405599) := ⟨Elkies28.K28Q041.datum315.prime⟩
noncomputable def split : SplitData 405599 where
  t0 := Elkies28.K28Q041.datum315.translatedRoot
  t1 := Elkies28.K28Q041.datum316.translatedRoot
  t2 := Elkies28.K28Q041.datum317.translatedRoot
  exponent := Elkies28.K28Q041.datum315.exponent
  root0 := Elkies28.K28Q041.datum315.root
  root1 := Elkies28.K28Q041.datum316.root
  root2 := Elkies28.K28Q041.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34132, by decide⟩ ⟨34133, by decide⟩ ⟨34134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139332) = [(34132, 2), (34133, 2), (34134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum315 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum316 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum317 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum315 (mem170 Elkies28.K28Q041.datum315 hm0) ⟨34132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum316 (mem170 Elkies28.K28Q041.datum316 hm1) ⟨34133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum317 (mem170 Elkies28.K28Q041.datum317 hm2) ⟨34134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139332

namespace Row139333
local instance : Fact (Nat.Prime 405611) := ⟨Elkies28.K28Q041.datum318.prime⟩
noncomputable def split : SplitData 405611 where
  t0 := Elkies28.K28Q041.datum318.translatedRoot
  t1 := Elkies28.K28Q041.datum319.translatedRoot
  t2 := Elkies28.K28Q041.datum320.translatedRoot
  exponent := Elkies28.K28Q041.datum318.exponent
  root0 := Elkies28.K28Q041.datum318.root
  root1 := Elkies28.K28Q041.datum319.root
  root2 := Elkies28.K28Q041.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34135, by decide⟩ ⟨34136, by decide⟩ ⟨34137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139333) = [(34135, 2), (34136, 2), (34137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum318 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum319 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum320 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum318 (mem170 Elkies28.K28Q041.datum318 hm0) ⟨34135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum319 (mem170 Elkies28.K28Q041.datum319 hm1) ⟨34136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum320 (mem170 Elkies28.K28Q041.datum320 hm2) ⟨34137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139333

namespace Row139334
local instance : Fact (Nat.Prime 405677) := ⟨Elkies28.K28Q041.datum324.prime⟩
noncomputable def split : SplitData 405677 where
  t0 := Elkies28.K28Q041.datum324.translatedRoot
  t1 := Elkies28.K28Q041.datum325.translatedRoot
  t2 := Elkies28.K28Q041.datum326.translatedRoot
  exponent := Elkies28.K28Q041.datum324.exponent
  root0 := Elkies28.K28Q041.datum324.root
  root1 := Elkies28.K28Q041.datum325.root
  root2 := Elkies28.K28Q041.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34141, by decide⟩ ⟨34142, by decide⟩ ⟨34143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139334) = [(34141, 2), (34142, 2), (34143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum324 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum325 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum326 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum324 (mem170 Elkies28.K28Q041.datum324 hm0) ⟨34141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum325 (mem170 Elkies28.K28Q041.datum325 hm1) ⟨34142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum326 (mem170 Elkies28.K28Q041.datum326 hm2) ⟨34143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139334

namespace Row139335
local instance : Fact (Nat.Prime 405679) := ⟨Elkies28.K28Q041.datum327.prime⟩
noncomputable def split : SplitData 405679 where
  t0 := Elkies28.K28Q041.datum327.translatedRoot
  t1 := Elkies28.K28Q041.datum328.translatedRoot
  t2 := Elkies28.K28Q041.datum329.translatedRoot
  exponent := Elkies28.K28Q041.datum327.exponent
  root0 := Elkies28.K28Q041.datum327.root
  root1 := Elkies28.K28Q041.datum328.root
  root2 := Elkies28.K28Q041.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34144, by decide⟩ ⟨34145, by decide⟩ ⟨34146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139335) = [(34144, 2), (34145, 2), (34146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum327 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum328 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum329 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum327 (mem170 Elkies28.K28Q041.datum327 hm0) ⟨34144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum328 (mem170 Elkies28.K28Q041.datum328 hm1) ⟨34145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum329 (mem170 Elkies28.K28Q041.datum329 hm2) ⟨34146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139335

namespace Row139336
local instance : Fact (Nat.Prime 405701) := ⟨Elkies28.K28Q041.datum332.prime⟩
noncomputable def split : SplitData 405701 where
  t0 := Elkies28.K28Q041.datum332.translatedRoot
  t1 := Elkies28.K28Q041.datum333.translatedRoot
  t2 := Elkies28.K28Q041.datum334.translatedRoot
  exponent := Elkies28.K28Q041.datum332.exponent
  root0 := Elkies28.K28Q041.datum332.root
  root1 := Elkies28.K28Q041.datum333.root
  root2 := Elkies28.K28Q041.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34149, by decide⟩ ⟨34150, by decide⟩ ⟨34151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139336) = [(34149, 2), (34150, 2), (34151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum332 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum333 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum334 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum332 (mem170 Elkies28.K28Q041.datum332 hm0) ⟨34149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum333 (mem170 Elkies28.K28Q041.datum333 hm1) ⟨34150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum334 (mem170 Elkies28.K28Q041.datum334 hm2) ⟨34151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139336

namespace Row139337
local instance : Fact (Nat.Prime 405703) := ⟨Elkies28.K28Q041.datum335.prime⟩
noncomputable def split : SplitData 405703 where
  t0 := Elkies28.K28Q041.datum335.translatedRoot
  t1 := Elkies28.K28Q041.datum336.translatedRoot
  t2 := Elkies28.K28Q041.datum337.translatedRoot
  exponent := Elkies28.K28Q041.datum335.exponent
  root0 := Elkies28.K28Q041.datum335.root
  root1 := Elkies28.K28Q041.datum336.root
  root2 := Elkies28.K28Q041.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34152, by decide⟩ ⟨34153, by decide⟩ ⟨34154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139337) = [(34152, 2), (34153, 2), (34154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum335 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum336 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum337 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum335 (mem170 Elkies28.K28Q041.datum335 hm0) ⟨34152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum336 (mem170 Elkies28.K28Q041.datum336 hm1) ⟨34153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum337 (mem170 Elkies28.K28Q041.datum337 hm2) ⟨34154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139337

namespace Row139338
local instance : Fact (Nat.Prime 405709) := ⟨Elkies28.K28Q041.datum338.prime⟩
noncomputable def split : SplitData 405709 where
  t0 := Elkies28.K28Q041.datum338.translatedRoot
  t1 := Elkies28.K28Q041.datum339.translatedRoot
  t2 := Elkies28.K28Q041.datum340.translatedRoot
  exponent := Elkies28.K28Q041.datum338.exponent
  root0 := Elkies28.K28Q041.datum338.root
  root1 := Elkies28.K28Q041.datum339.root
  root2 := Elkies28.K28Q041.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34155, by decide⟩ ⟨34156, by decide⟩ ⟨34157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139338) = [(34155, 2), (34156, 2), (34157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum338 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum339 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum340 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum338 (mem170 Elkies28.K28Q041.datum338 hm0) ⟨34155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum339 (mem170 Elkies28.K28Q041.datum339 hm1) ⟨34156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum340 (mem170 Elkies28.K28Q041.datum340 hm2) ⟨34157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139338

namespace Row139339
local instance : Fact (Nat.Prime 405799) := ⟨Elkies28.K28Q041.datum343.prime⟩
noncomputable def split : SplitData 405799 where
  t0 := Elkies28.K28Q041.datum343.translatedRoot
  t1 := Elkies28.K28Q041.datum344.translatedRoot
  t2 := Elkies28.K28Q041.datum345.translatedRoot
  exponent := Elkies28.K28Q041.datum343.exponent
  root0 := Elkies28.K28Q041.datum343.root
  root1 := Elkies28.K28Q041.datum344.root
  root2 := Elkies28.K28Q041.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34160, by decide⟩ ⟨34161, by decide⟩ ⟨34162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139339) = [(34160, 2), (34161, 2), (34162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum343 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum344 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum345 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum343 (mem170 Elkies28.K28Q041.datum343 hm0) ⟨34160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum344 (mem170 Elkies28.K28Q041.datum344 hm1) ⟨34161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum345 (mem170 Elkies28.K28Q041.datum345 hm2) ⟨34162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139339

namespace Row139340
local instance : Fact (Nat.Prime 405871) := ⟨Elkies28.K28Q041.datum347.prime⟩
noncomputable def split : SplitData 405871 where
  t0 := Elkies28.K28Q041.datum347.translatedRoot
  t1 := Elkies28.K28Q041.datum348.translatedRoot
  t2 := Elkies28.K28Q041.datum349.translatedRoot
  exponent := Elkies28.K28Q041.datum347.exponent
  root0 := Elkies28.K28Q041.datum347.root
  root1 := Elkies28.K28Q041.datum348.root
  root2 := Elkies28.K28Q041.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34164, by decide⟩ ⟨34165, by decide⟩ ⟨34166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139340) = [(34164, 2), (34165, 2), (34166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum347 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum348 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum349 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum347 (mem170 Elkies28.K28Q041.datum347 hm0) ⟨34164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum348 (mem170 Elkies28.K28Q041.datum348 hm1) ⟨34165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum349 (mem170 Elkies28.K28Q041.datum349 hm2) ⟨34166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139340

namespace Row139341
local instance : Fact (Nat.Prime 405901) := ⟨Elkies28.K28Q041.datum351.prime⟩
noncomputable def split : SplitData 405901 where
  t0 := Elkies28.K28Q041.datum351.translatedRoot
  t1 := Elkies28.K28Q041.datum352.translatedRoot
  t2 := Elkies28.K28Q041.datum353.translatedRoot
  exponent := Elkies28.K28Q041.datum351.exponent
  root0 := Elkies28.K28Q041.datum351.root
  root1 := Elkies28.K28Q041.datum352.root
  root2 := Elkies28.K28Q041.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34168, by decide⟩ ⟨34169, by decide⟩ ⟨34170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139341) = [(34168, 2), (34169, 2), (34170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum351 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum352 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum353 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum351 (mem170 Elkies28.K28Q041.datum351 hm0) ⟨34168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum352 (mem170 Elkies28.K28Q041.datum352 hm1) ⟨34169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum353 (mem170 Elkies28.K28Q041.datum353 hm2) ⟨34170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139341

namespace Row139342
local instance : Fact (Nat.Prime 406013) := ⟨Elkies28.K28Q041.datum359.prime⟩
noncomputable def split : SplitData 406013 where
  t0 := Elkies28.K28Q041.datum359.translatedRoot
  t1 := Elkies28.K28Q041.datum360.translatedRoot
  t2 := Elkies28.K28Q041.datum361.translatedRoot
  exponent := Elkies28.K28Q041.datum359.exponent
  root0 := Elkies28.K28Q041.datum359.root
  root1 := Elkies28.K28Q041.datum360.root
  root2 := Elkies28.K28Q041.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34176, by decide⟩ ⟨34177, by decide⟩ ⟨34178, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139342) = [(34176, 2), (34177, 2), (34178, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum359 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum360 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum361 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum359 (mem170 Elkies28.K28Q041.datum359 hm0) ⟨34176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum360 (mem170 Elkies28.K28Q041.datum360 hm1) ⟨34177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum361 (mem170 Elkies28.K28Q041.datum361 hm2) ⟨34178, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139342

namespace Row139343
local instance : Fact (Nat.Prime 406073) := ⟨Elkies28.K28Q041.datum364.prime⟩
noncomputable def split : SplitData 406073 where
  t0 := Elkies28.K28Q041.datum364.translatedRoot
  t1 := Elkies28.K28Q041.datum365.translatedRoot
  t2 := Elkies28.K28Q041.datum366.translatedRoot
  exponent := Elkies28.K28Q041.datum364.exponent
  root0 := Elkies28.K28Q041.datum364.root
  root1 := Elkies28.K28Q041.datum365.root
  root2 := Elkies28.K28Q041.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34181, by decide⟩ ⟨34182, by decide⟩ ⟨34183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139343) = [(34181, 2), (34182, 2), (34183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum364 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum365 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum366 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum364 (mem170 Elkies28.K28Q041.datum364 hm0) ⟨34181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum365 (mem170 Elkies28.K28Q041.datum365 hm1) ⟨34182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum366 (mem170 Elkies28.K28Q041.datum366 hm2) ⟨34183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139343

namespace Row139344
local instance : Fact (Nat.Prime 406171) := ⟨Elkies28.K28Q041.datum371.prime⟩
noncomputable def split : SplitData 406171 where
  t0 := Elkies28.K28Q041.datum371.translatedRoot
  t1 := Elkies28.K28Q041.datum372.translatedRoot
  t2 := Elkies28.K28Q041.datum373.translatedRoot
  exponent := Elkies28.K28Q041.datum371.exponent
  root0 := Elkies28.K28Q041.datum371.root
  root1 := Elkies28.K28Q041.datum372.root
  root2 := Elkies28.K28Q041.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34188, by decide⟩ ⟨34189, by decide⟩ ⟨34190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139344) = [(34188, 2), (34189, 2), (34190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum371 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum372 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum373 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum371 (mem170 Elkies28.K28Q041.datum371 hm0) ⟨34188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum372 (mem170 Elkies28.K28Q041.datum372 hm1) ⟨34189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum373 (mem170 Elkies28.K28Q041.datum373 hm2) ⟨34190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139344

namespace Row139345
local instance : Fact (Nat.Prime 406183) := ⟨Elkies28.K28Q041.datum374.prime⟩
noncomputable def split : SplitData 406183 where
  t0 := Elkies28.K28Q041.datum374.translatedRoot
  t1 := Elkies28.K28Q041.datum375.translatedRoot
  t2 := Elkies28.K28Q041.datum376.translatedRoot
  exponent := Elkies28.K28Q041.datum374.exponent
  root0 := Elkies28.K28Q041.datum374.root
  root1 := Elkies28.K28Q041.datum375.root
  root2 := Elkies28.K28Q041.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34191, by decide⟩ ⟨34192, by decide⟩ ⟨34193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139345) = [(34191, 2), (34192, 2), (34193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum374 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum375 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum376 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum374 (mem170 Elkies28.K28Q041.datum374 hm0) ⟨34191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum375 (mem170 Elkies28.K28Q041.datum375 hm1) ⟨34192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum376 (mem170 Elkies28.K28Q041.datum376 hm2) ⟨34193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139345

namespace Row139346
local instance : Fact (Nat.Prime 406247) := ⟨Elkies28.K28Q041.datum378.prime⟩
noncomputable def split : SplitData 406247 where
  t0 := Elkies28.K28Q041.datum378.translatedRoot
  t1 := Elkies28.K28Q041.datum379.translatedRoot
  t2 := Elkies28.K28Q041.datum380.translatedRoot
  exponent := Elkies28.K28Q041.datum378.exponent
  root0 := Elkies28.K28Q041.datum378.root
  root1 := Elkies28.K28Q041.datum379.root
  root2 := Elkies28.K28Q041.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34195, by decide⟩ ⟨34196, by decide⟩ ⟨34197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139346) = [(34195, 2), (34196, 2), (34197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum378 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum379 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum380 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum378 (mem170 Elkies28.K28Q041.datum378 hm0) ⟨34195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum379 (mem170 Elkies28.K28Q041.datum379 hm1) ⟨34196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum380 (mem170 Elkies28.K28Q041.datum380 hm2) ⟨34197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139346

namespace Row139347
local instance : Fact (Nat.Prime 406253) := ⟨Elkies28.K28Q041.datum381.prime⟩
noncomputable def split : SplitData 406253 where
  t0 := Elkies28.K28Q041.datum381.translatedRoot
  t1 := Elkies28.K28Q041.datum382.translatedRoot
  t2 := Elkies28.K28Q041.datum383.translatedRoot
  exponent := Elkies28.K28Q041.datum381.exponent
  root0 := Elkies28.K28Q041.datum381.root
  root1 := Elkies28.K28Q041.datum382.root
  root2 := Elkies28.K28Q041.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34198, by decide⟩ ⟨34199, by decide⟩ ⟨34200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139347) = [(34198, 2), (34199, 2), (34200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum381 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum382 ∈ Elkies28.K28C170.rawData := by simp [Elkies28.K28C170.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum383 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum381 (mem170 Elkies28.K28Q041.datum381 hm0) ⟨34198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum382 (mem170 Elkies28.K28Q041.datum382 hm1) ⟨34199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum383 (mem171 Elkies28.K28Q041.datum383 hm2) ⟨34200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139347

def part000 : List (Fin 149155) := [rowFin 139248, rowFin 139249, rowFin 139250, rowFin 139251, rowFin 139252, rowFin 139253, rowFin 139254, rowFin 139255, rowFin 139256, rowFin 139257]

def part001 : List (Fin 149155) := [rowFin 139258, rowFin 139259, rowFin 139260, rowFin 139261, rowFin 139262, rowFin 139263, rowFin 139264, rowFin 139265, rowFin 139266, rowFin 139267]

def part002 : List (Fin 149155) := [rowFin 139268, rowFin 139269, rowFin 139270, rowFin 139271, rowFin 139272, rowFin 139273, rowFin 139274, rowFin 139275, rowFin 139276, rowFin 139277]

def part003 : List (Fin 149155) := [rowFin 139278, rowFin 139279, rowFin 139280, rowFin 139281, rowFin 139282, rowFin 139283, rowFin 139284, rowFin 139285, rowFin 139286, rowFin 139287]

def part004 : List (Fin 149155) := [rowFin 139288, rowFin 139289, rowFin 139290, rowFin 139291, rowFin 139292, rowFin 139293, rowFin 139294, rowFin 139295, rowFin 139296, rowFin 139297]

def part005 : List (Fin 149155) := [rowFin 139298, rowFin 139299, rowFin 139300, rowFin 139301, rowFin 139302, rowFin 139303, rowFin 139304, rowFin 139305, rowFin 139306, rowFin 139307]

def part006 : List (Fin 149155) := [rowFin 139308, rowFin 139309, rowFin 139310, rowFin 139311, rowFin 139312, rowFin 139313, rowFin 139314, rowFin 139315, rowFin 139316, rowFin 139317]

def part007 : List (Fin 149155) := [rowFin 139318, rowFin 139319, rowFin 139320, rowFin 139321, rowFin 139322, rowFin 139323, rowFin 139324, rowFin 139325, rowFin 139326, rowFin 139327]

def part008 : List (Fin 149155) := [rowFin 139328, rowFin 139329, rowFin 139330, rowFin 139331, rowFin 139332, rowFin 139333, rowFin 139334, rowFin 139335, rowFin 139336, rowFin 139337]

def part009 : List (Fin 149155) := [rowFin 139338, rowFin 139339, rowFin 139340, rowFin 139341, rowFin 139342, rowFin 139343, rowFin 139344, rowFin 139345, rowFin 139346, rowFin 139347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139248.done (And.intro Row139249.done (And.intro Row139250.done (And.intro Row139251.done (And.intro Row139252.done (And.intro Row139253.done (And.intro Row139254.done (And.intro Row139255.done (And.intro Row139256.done (Row139257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139258.done (And.intro Row139259.done (And.intro Row139260.done (And.intro Row139261.done (And.intro Row139262.done (And.intro Row139263.done (And.intro Row139264.done (And.intro Row139265.done (And.intro Row139266.done (Row139267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139268.done (And.intro Row139269.done (And.intro Row139270.done (And.intro Row139271.done (And.intro Row139272.done (And.intro Row139273.done (And.intro Row139274.done (And.intro Row139275.done (And.intro Row139276.done (Row139277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139278.done (And.intro Row139279.done (And.intro Row139280.done (And.intro Row139281.done (And.intro Row139282.done (And.intro Row139283.done (And.intro Row139284.done (And.intro Row139285.done (And.intro Row139286.done (Row139287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139288.done (And.intro Row139289.done (And.intro Row139290.done (And.intro Row139291.done (And.intro Row139292.done (And.intro Row139293.done (And.intro Row139294.done (And.intro Row139295.done (And.intro Row139296.done (Row139297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139298.done (And.intro Row139299.done (And.intro Row139300.done (And.intro Row139301.done (And.intro Row139302.done (And.intro Row139303.done (And.intro Row139304.done (And.intro Row139305.done (And.intro Row139306.done (Row139307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139308.done (And.intro Row139309.done (And.intro Row139310.done (And.intro Row139311.done (And.intro Row139312.done (And.intro Row139313.done (And.intro Row139314.done (And.intro Row139315.done (And.intro Row139316.done (Row139317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139318.done (And.intro Row139319.done (And.intro Row139320.done (And.intro Row139321.done (And.intro Row139322.done (And.intro Row139323.done (And.intro Row139324.done (And.intro Row139325.done (And.intro Row139326.done (Row139327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139328.done (And.intro Row139329.done (And.intro Row139330.done (And.intro Row139331.done (And.intro Row139332.done (And.intro Row139333.done (And.intro Row139334.done (And.intro Row139335.done (And.intro Row139336.done (Row139337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139338.done (And.intro Row139339.done (And.intro Row139340.done (And.intro Row139341.done (And.intro Row139342.done (And.intro Row139343.done (And.intro Row139344.done (And.intro Row139345.done (And.intro Row139346.done (Row139347.done)))))))))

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
end Elkies28.ScalarShards.G057
