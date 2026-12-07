import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z044

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G154
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem458 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C458.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem459 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C459.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem460 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C460.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem461 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C461.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N057.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))

namespace Row148948
local instance : Fact (Nat.Prime 1184429) := ⟨Elkies28.K28Z044.datum250.prime⟩
noncomputable def split : SplitData 1184429 where
  t0 := Elkies28.K28Z044.datum250.translatedRoot
  t1 := Elkies28.K28Z044.datum251.translatedRoot
  t2 := Elkies28.K28Z044.datum252.translatedRoot
  exponent := Elkies28.K28Z044.datum250.exponent
  root0 := Elkies28.K28Z044.datum250.root
  root1 := Elkies28.K28Z044.datum251.root
  root2 := Elkies28.K28Z044.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91667, by decide⟩ ⟨91668, by decide⟩ ⟨91669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148948) = [(91667, 2), (91668, 2), (91669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum250 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum251 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum252 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum250 (mem458 Elkies28.K28Z044.datum250 hm0) ⟨91667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum251 (mem458 Elkies28.K28Z044.datum251 hm1) ⟨91668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum252 (mem458 Elkies28.K28Z044.datum252 hm2) ⟨91669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148948

namespace Row148949
local instance : Fact (Nat.Prime 1184527) := ⟨Elkies28.K28Z044.datum259.prime⟩
noncomputable def split : SplitData 1184527 where
  t0 := Elkies28.K28Z044.datum259.translatedRoot
  t1 := Elkies28.K28Z044.datum260.translatedRoot
  t2 := Elkies28.K28Z044.datum261.translatedRoot
  exponent := Elkies28.K28Z044.datum259.exponent
  root0 := Elkies28.K28Z044.datum259.root
  root1 := Elkies28.K28Z044.datum260.root
  root2 := Elkies28.K28Z044.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91676, by decide⟩ ⟨91677, by decide⟩ ⟨91678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148949) = [(91676, 2), (91677, 2), (91678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum259 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum260 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum261 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum259 (mem458 Elkies28.K28Z044.datum259 hm0) ⟨91676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum260 (mem458 Elkies28.K28Z044.datum260 hm1) ⟨91677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum261 (mem458 Elkies28.K28Z044.datum261 hm2) ⟨91678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148949

namespace Row148950
local instance : Fact (Nat.Prime 1184867) := ⟨Elkies28.K28Z044.datum274.prime⟩
noncomputable def split : SplitData 1184867 where
  t0 := Elkies28.K28Z044.datum274.translatedRoot
  t1 := Elkies28.K28Z044.datum275.translatedRoot
  t2 := Elkies28.K28Z044.datum276.translatedRoot
  exponent := Elkies28.K28Z044.datum274.exponent
  root0 := Elkies28.K28Z044.datum274.root
  root1 := Elkies28.K28Z044.datum275.root
  root2 := Elkies28.K28Z044.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91691, by decide⟩ ⟨91692, by decide⟩ ⟨91693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148950) = [(91691, 2), (91692, 2), (91693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum274 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum275 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum276 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum274 (mem458 Elkies28.K28Z044.datum274 hm0) ⟨91691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum275 (mem458 Elkies28.K28Z044.datum275 hm1) ⟨91692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum276 (mem458 Elkies28.K28Z044.datum276 hm2) ⟨91693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148950

namespace Row148951
local instance : Fact (Nat.Prime 1184881) := ⟨Elkies28.K28Z044.datum277.prime⟩
noncomputable def split : SplitData 1184881 where
  t0 := Elkies28.K28Z044.datum277.translatedRoot
  t1 := Elkies28.K28Z044.datum278.translatedRoot
  t2 := Elkies28.K28Z044.datum279.translatedRoot
  exponent := Elkies28.K28Z044.datum277.exponent
  root0 := Elkies28.K28Z044.datum277.root
  root1 := Elkies28.K28Z044.datum278.root
  root2 := Elkies28.K28Z044.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91694, by decide⟩ ⟨91695, by decide⟩ ⟨91696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148951) = [(91694, 2), (91695, 2), (91696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum277 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum278 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum279 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum277 (mem458 Elkies28.K28Z044.datum277 hm0) ⟨91694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum278 (mem458 Elkies28.K28Z044.datum278 hm1) ⟨91695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum279 (mem458 Elkies28.K28Z044.datum279 hm2) ⟨91696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148951

namespace Row148952
local instance : Fact (Nat.Prime 1185071) := ⟨Elkies28.K28Z044.datum291.prime⟩
noncomputable def split : SplitData 1185071 where
  t0 := Elkies28.K28Z044.datum291.translatedRoot
  t1 := Elkies28.K28Z044.datum292.translatedRoot
  t2 := Elkies28.K28Z044.datum293.translatedRoot
  exponent := Elkies28.K28Z044.datum291.exponent
  root0 := Elkies28.K28Z044.datum291.root
  root1 := Elkies28.K28Z044.datum292.root
  root2 := Elkies28.K28Z044.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91708, by decide⟩ ⟨91709, by decide⟩ ⟨91710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148952) = [(91708, 2), (91709, 2), (91710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum291 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum292 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum293 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum291 (mem458 Elkies28.K28Z044.datum291 hm0) ⟨91708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum292 (mem458 Elkies28.K28Z044.datum292 hm1) ⟨91709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum293 (mem458 Elkies28.K28Z044.datum293 hm2) ⟨91710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148952

namespace Row148953
local instance : Fact (Nat.Prime 1185103) := ⟨Elkies28.K28Z044.datum296.prime⟩
noncomputable def split : SplitData 1185103 where
  t0 := Elkies28.K28Z044.datum296.translatedRoot
  t1 := Elkies28.K28Z044.datum297.translatedRoot
  t2 := Elkies28.K28Z044.datum298.translatedRoot
  exponent := Elkies28.K28Z044.datum296.exponent
  root0 := Elkies28.K28Z044.datum296.root
  root1 := Elkies28.K28Z044.datum297.root
  root2 := Elkies28.K28Z044.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91713, by decide⟩ ⟨91714, by decide⟩ ⟨91715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148953) = [(91713, 2), (91714, 2), (91715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum296 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum297 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum298 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum296 (mem458 Elkies28.K28Z044.datum296 hm0) ⟨91713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum297 (mem458 Elkies28.K28Z044.datum297 hm1) ⟨91714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum298 (mem458 Elkies28.K28Z044.datum298 hm2) ⟨91715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148953

namespace Row148954
local instance : Fact (Nat.Prime 1185313) := ⟨Elkies28.K28Z044.datum307.prime⟩
noncomputable def split : SplitData 1185313 where
  t0 := Elkies28.K28Z044.datum307.translatedRoot
  t1 := Elkies28.K28Z044.datum308.translatedRoot
  t2 := Elkies28.K28Z044.datum309.translatedRoot
  exponent := Elkies28.K28Z044.datum307.exponent
  root0 := Elkies28.K28Z044.datum307.root
  root1 := Elkies28.K28Z044.datum308.root
  root2 := Elkies28.K28Z044.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91724, by decide⟩ ⟨91725, by decide⟩ ⟨91726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148954) = [(91724, 2), (91725, 2), (91726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum307 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum308 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum309 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum307 (mem458 Elkies28.K28Z044.datum307 hm0) ⟨91724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum308 (mem458 Elkies28.K28Z044.datum308 hm1) ⟨91725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum309 (mem458 Elkies28.K28Z044.datum309 hm2) ⟨91726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148954

namespace Row148955
local instance : Fact (Nat.Prime 1185337) := ⟨Elkies28.K28Z044.datum311.prime⟩
noncomputable def split : SplitData 1185337 where
  t0 := Elkies28.K28Z044.datum311.translatedRoot
  t1 := Elkies28.K28Z044.datum312.translatedRoot
  t2 := Elkies28.K28Z044.datum313.translatedRoot
  exponent := Elkies28.K28Z044.datum311.exponent
  root0 := Elkies28.K28Z044.datum311.root
  root1 := Elkies28.K28Z044.datum312.root
  root2 := Elkies28.K28Z044.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91728, by decide⟩ ⟨91729, by decide⟩ ⟨91730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148955) = [(91728, 2), (91729, 2), (91730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum311 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum312 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum313 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum311 (mem458 Elkies28.K28Z044.datum311 hm0) ⟨91728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum312 (mem458 Elkies28.K28Z044.datum312 hm1) ⟨91729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum313 (mem458 Elkies28.K28Z044.datum313 hm2) ⟨91730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148955

namespace Row148956
local instance : Fact (Nat.Prime 1185493) := ⟨Elkies28.K28Z044.datum320.prime⟩
noncomputable def split : SplitData 1185493 where
  t0 := Elkies28.K28Z044.datum320.translatedRoot
  t1 := Elkies28.K28Z044.datum321.translatedRoot
  t2 := Elkies28.K28Z044.datum322.translatedRoot
  exponent := Elkies28.K28Z044.datum320.exponent
  root0 := Elkies28.K28Z044.datum320.root
  root1 := Elkies28.K28Z044.datum321.root
  root2 := Elkies28.K28Z044.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91737, by decide⟩ ⟨91738, by decide⟩ ⟨91739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148956) = [(91737, 2), (91738, 2), (91739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum320 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum321 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum322 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum320 (mem458 Elkies28.K28Z044.datum320 hm0) ⟨91737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum321 (mem458 Elkies28.K28Z044.datum321 hm1) ⟨91738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum322 (mem458 Elkies28.K28Z044.datum322 hm2) ⟨91739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148956

namespace Row148957
local instance : Fact (Nat.Prime 1185637) := ⟨Elkies28.K28Z044.datum328.prime⟩
noncomputable def split : SplitData 1185637 where
  t0 := Elkies28.K28Z044.datum328.translatedRoot
  t1 := Elkies28.K28Z044.datum329.translatedRoot
  t2 := Elkies28.K28Z044.datum330.translatedRoot
  exponent := Elkies28.K28Z044.datum328.exponent
  root0 := Elkies28.K28Z044.datum328.root
  root1 := Elkies28.K28Z044.datum329.root
  root2 := Elkies28.K28Z044.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91745, by decide⟩ ⟨91746, by decide⟩ ⟨91747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148957) = [(91745, 2), (91746, 2), (91747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum328 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum329 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum330 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum328 (mem458 Elkies28.K28Z044.datum328 hm0) ⟨91745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum329 (mem458 Elkies28.K28Z044.datum329 hm1) ⟨91746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum330 (mem458 Elkies28.K28Z044.datum330 hm2) ⟨91747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148957

namespace Row148958
local instance : Fact (Nat.Prime 1185661) := ⟨Elkies28.K28Z044.datum333.prime⟩
noncomputable def split : SplitData 1185661 where
  t0 := Elkies28.K28Z044.datum333.translatedRoot
  t1 := Elkies28.K28Z044.datum334.translatedRoot
  t2 := Elkies28.K28Z044.datum335.translatedRoot
  exponent := Elkies28.K28Z044.datum333.exponent
  root0 := Elkies28.K28Z044.datum333.root
  root1 := Elkies28.K28Z044.datum334.root
  root2 := Elkies28.K28Z044.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91750, by decide⟩ ⟨91751, by decide⟩ ⟨91752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148958) = [(91750, 2), (91751, 2), (91752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum333 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum334 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum335 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum333 (mem458 Elkies28.K28Z044.datum333 hm0) ⟨91750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum334 (mem458 Elkies28.K28Z044.datum334 hm1) ⟨91751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum335 (mem458 Elkies28.K28Z044.datum335 hm2) ⟨91752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148958

namespace Row148959
local instance : Fact (Nat.Prime 1185677) := ⟨Elkies28.K28Z044.datum336.prime⟩
noncomputable def split : SplitData 1185677 where
  t0 := Elkies28.K28Z044.datum336.translatedRoot
  t1 := Elkies28.K28Z044.datum337.translatedRoot
  t2 := Elkies28.K28Z044.datum338.translatedRoot
  exponent := Elkies28.K28Z044.datum336.exponent
  root0 := Elkies28.K28Z044.datum336.root
  root1 := Elkies28.K28Z044.datum337.root
  root2 := Elkies28.K28Z044.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91753, by decide⟩ ⟨91754, by decide⟩ ⟨91755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148959) = [(91753, 2), (91754, 2), (91755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum336 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum337 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum338 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum336 (mem458 Elkies28.K28Z044.datum336 hm0) ⟨91753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum337 (mem458 Elkies28.K28Z044.datum337 hm1) ⟨91754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum338 (mem458 Elkies28.K28Z044.datum338 hm2) ⟨91755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148959

namespace Row148960
local instance : Fact (Nat.Prime 1185683) := ⟨Elkies28.K28Z044.datum339.prime⟩
noncomputable def split : SplitData 1185683 where
  t0 := Elkies28.K28Z044.datum339.translatedRoot
  t1 := Elkies28.K28Z044.datum340.translatedRoot
  t2 := Elkies28.K28Z044.datum341.translatedRoot
  exponent := Elkies28.K28Z044.datum339.exponent
  root0 := Elkies28.K28Z044.datum339.root
  root1 := Elkies28.K28Z044.datum340.root
  root2 := Elkies28.K28Z044.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91756, by decide⟩ ⟨91757, by decide⟩ ⟨91758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148960) = [(91756, 2), (91757, 2), (91758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum339 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum340 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum341 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum339 (mem458 Elkies28.K28Z044.datum339 hm0) ⟨91756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum340 (mem458 Elkies28.K28Z044.datum340 hm1) ⟨91757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum341 (mem458 Elkies28.K28Z044.datum341 hm2) ⟨91758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148960

namespace Row148961
local instance : Fact (Nat.Prime 1185703) := ⟨Elkies28.K28Z044.datum343.prime⟩
noncomputable def split : SplitData 1185703 where
  t0 := Elkies28.K28Z044.datum343.translatedRoot
  t1 := Elkies28.K28Z044.datum344.translatedRoot
  t2 := Elkies28.K28Z044.datum345.translatedRoot
  exponent := Elkies28.K28Z044.datum343.exponent
  root0 := Elkies28.K28Z044.datum343.root
  root1 := Elkies28.K28Z044.datum344.root
  root2 := Elkies28.K28Z044.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91760, by decide⟩ ⟨91761, by decide⟩ ⟨91762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148961) = [(91760, 2), (91761, 2), (91762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum343 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum344 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum345 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum343 (mem458 Elkies28.K28Z044.datum343 hm0) ⟨91760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum344 (mem458 Elkies28.K28Z044.datum344 hm1) ⟨91761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum345 (mem458 Elkies28.K28Z044.datum345 hm2) ⟨91762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148961

namespace Row148962
local instance : Fact (Nat.Prime 1185883) := ⟨Elkies28.K28Z044.datum354.prime⟩
noncomputable def split : SplitData 1185883 where
  t0 := Elkies28.K28Z044.datum354.translatedRoot
  t1 := Elkies28.K28Z044.datum355.translatedRoot
  t2 := Elkies28.K28Z044.datum356.translatedRoot
  exponent := Elkies28.K28Z044.datum354.exponent
  root0 := Elkies28.K28Z044.datum354.root
  root1 := Elkies28.K28Z044.datum355.root
  root2 := Elkies28.K28Z044.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91771, by decide⟩ ⟨91772, by decide⟩ ⟨91773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148962) = [(91771, 2), (91772, 2), (91773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum354 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum355 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum356 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum354 (mem458 Elkies28.K28Z044.datum354 hm0) ⟨91771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum355 (mem458 Elkies28.K28Z044.datum355 hm1) ⟨91772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum356 (mem458 Elkies28.K28Z044.datum356 hm2) ⟨91773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148962

namespace Row148963
local instance : Fact (Nat.Prime 1185889) := ⟨Elkies28.K28Z044.datum357.prime⟩
noncomputable def split : SplitData 1185889 where
  t0 := Elkies28.K28Z044.datum357.translatedRoot
  t1 := Elkies28.K28Z044.datum358.translatedRoot
  t2 := Elkies28.K28Z044.datum359.translatedRoot
  exponent := Elkies28.K28Z044.datum357.exponent
  root0 := Elkies28.K28Z044.datum357.root
  root1 := Elkies28.K28Z044.datum358.root
  root2 := Elkies28.K28Z044.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91774, by decide⟩ ⟨91775, by decide⟩ ⟨91776, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148963) = [(91774, 2), (91775, 2), (91776, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum357 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum358 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum359 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum357 (mem458 Elkies28.K28Z044.datum357 hm0) ⟨91774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum358 (mem458 Elkies28.K28Z044.datum358 hm1) ⟨91775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum359 (mem458 Elkies28.K28Z044.datum359 hm2) ⟨91776, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148963

namespace Row148964
local instance : Fact (Nat.Prime 1185893) := ⟨Elkies28.K28Z044.datum360.prime⟩
noncomputable def split : SplitData 1185893 where
  t0 := Elkies28.K28Z044.datum360.translatedRoot
  t1 := Elkies28.K28Z044.datum361.translatedRoot
  t2 := Elkies28.K28Z044.datum362.translatedRoot
  exponent := Elkies28.K28Z044.datum360.exponent
  root0 := Elkies28.K28Z044.datum360.root
  root1 := Elkies28.K28Z044.datum361.root
  root2 := Elkies28.K28Z044.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91777, by decide⟩ ⟨91778, by decide⟩ ⟨91779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148964) = [(91777, 2), (91778, 2), (91779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum360 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum361 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum362 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum360 (mem458 Elkies28.K28Z044.datum360 hm0) ⟨91777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum361 (mem458 Elkies28.K28Z044.datum361 hm1) ⟨91778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum362 (mem458 Elkies28.K28Z044.datum362 hm2) ⟨91779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148964

namespace Row148965
local instance : Fact (Nat.Prime 1185907) := ⟨Elkies28.K28Z044.datum363.prime⟩
noncomputable def split : SplitData 1185907 where
  t0 := Elkies28.K28Z044.datum363.translatedRoot
  t1 := Elkies28.K28Z044.datum364.translatedRoot
  t2 := Elkies28.K28Z044.datum365.translatedRoot
  exponent := Elkies28.K28Z044.datum363.exponent
  root0 := Elkies28.K28Z044.datum363.root
  root1 := Elkies28.K28Z044.datum364.root
  root2 := Elkies28.K28Z044.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91780, by decide⟩ ⟨91781, by decide⟩ ⟨91782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148965) = [(91780, 2), (91781, 2), (91782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum363 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum364 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum365 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum363 (mem458 Elkies28.K28Z044.datum363 hm0) ⟨91780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum364 (mem458 Elkies28.K28Z044.datum364 hm1) ⟨91781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum365 (mem458 Elkies28.K28Z044.datum365 hm2) ⟨91782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148965

namespace Row148966
local instance : Fact (Nat.Prime 1185929) := ⟨Elkies28.K28Z044.datum366.prime⟩
noncomputable def split : SplitData 1185929 where
  t0 := Elkies28.K28Z044.datum366.translatedRoot
  t1 := Elkies28.K28Z044.datum367.translatedRoot
  t2 := Elkies28.K28Z044.datum368.translatedRoot
  exponent := Elkies28.K28Z044.datum366.exponent
  root0 := Elkies28.K28Z044.datum366.root
  root1 := Elkies28.K28Z044.datum367.root
  root2 := Elkies28.K28Z044.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91783, by decide⟩ ⟨91784, by decide⟩ ⟨91785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148966) = [(91783, 2), (91784, 2), (91785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum366 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum367 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum368 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum366 (mem458 Elkies28.K28Z044.datum366 hm0) ⟨91783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum367 (mem458 Elkies28.K28Z044.datum367 hm1) ⟨91784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum368 (mem458 Elkies28.K28Z044.datum368 hm2) ⟨91785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148966

namespace Row148967
local instance : Fact (Nat.Prime 1186067) := ⟨Elkies28.K28Z044.datum374.prime⟩
noncomputable def split : SplitData 1186067 where
  t0 := Elkies28.K28Z044.datum374.translatedRoot
  t1 := Elkies28.K28Z044.datum375.translatedRoot
  t2 := Elkies28.K28Z044.datum376.translatedRoot
  exponent := Elkies28.K28Z044.datum374.exponent
  root0 := Elkies28.K28Z044.datum374.root
  root1 := Elkies28.K28Z044.datum375.root
  root2 := Elkies28.K28Z044.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91791, by decide⟩ ⟨91792, by decide⟩ ⟨91793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148967) = [(91791, 2), (91792, 2), (91793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum374 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum375 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum376 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum374 (mem458 Elkies28.K28Z044.datum374 hm0) ⟨91791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum375 (mem458 Elkies28.K28Z044.datum375 hm1) ⟨91792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum376 (mem458 Elkies28.K28Z044.datum376 hm2) ⟨91793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148967

namespace Row148968
local instance : Fact (Nat.Prime 1186169) := ⟨Elkies28.K28Z044.datum381.prime⟩
noncomputable def split : SplitData 1186169 where
  t0 := Elkies28.K28Z044.datum381.translatedRoot
  t1 := Elkies28.K28Z044.datum382.translatedRoot
  t2 := Elkies28.K28Z044.datum383.translatedRoot
  exponent := Elkies28.K28Z044.datum381.exponent
  root0 := Elkies28.K28Z044.datum381.root
  root1 := Elkies28.K28Z044.datum382.root
  root2 := Elkies28.K28Z044.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91798, by decide⟩ ⟨91799, by decide⟩ ⟨91800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148968) = [(91798, 2), (91799, 2), (91800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum381 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum382 ∈ Elkies28.K28C458.rawData := by simp [Elkies28.K28C458.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum383 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum381 (mem458 Elkies28.K28Z044.datum381 hm0) ⟨91798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum382 (mem458 Elkies28.K28Z044.datum382 hm1) ⟨91799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum383 (mem459 Elkies28.K28Z044.datum383 hm2) ⟨91800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148968

namespace Row148969
local instance : Fact (Nat.Prime 1186231) := ⟨Elkies28.K28Z044.datum384.prime⟩
noncomputable def split : SplitData 1186231 where
  t0 := Elkies28.K28Z044.datum384.translatedRoot
  t1 := Elkies28.K28Z044.datum385.translatedRoot
  t2 := Elkies28.K28Z044.datum386.translatedRoot
  exponent := Elkies28.K28Z044.datum384.exponent
  root0 := Elkies28.K28Z044.datum384.root
  root1 := Elkies28.K28Z044.datum385.root
  root2 := Elkies28.K28Z044.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91801, by decide⟩ ⟨91802, by decide⟩ ⟨91803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148969) = [(91801, 2), (91802, 2), (91803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum384 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum385 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum386 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum384 (mem459 Elkies28.K28Z044.datum384 hm0) ⟨91801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum385 (mem459 Elkies28.K28Z044.datum385 hm1) ⟨91802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum386 (mem459 Elkies28.K28Z044.datum386 hm2) ⟨91803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148969

namespace Row148970
local instance : Fact (Nat.Prime 1186249) := ⟨Elkies28.K28Z044.datum387.prime⟩
noncomputable def split : SplitData 1186249 where
  t0 := Elkies28.K28Z044.datum387.translatedRoot
  t1 := Elkies28.K28Z044.datum388.translatedRoot
  t2 := Elkies28.K28Z044.datum389.translatedRoot
  exponent := Elkies28.K28Z044.datum387.exponent
  root0 := Elkies28.K28Z044.datum387.root
  root1 := Elkies28.K28Z044.datum388.root
  root2 := Elkies28.K28Z044.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91804, by decide⟩ ⟨91805, by decide⟩ ⟨91806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148970) = [(91804, 2), (91805, 2), (91806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum387 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum388 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum389 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum387 (mem459 Elkies28.K28Z044.datum387 hm0) ⟨91804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum388 (mem459 Elkies28.K28Z044.datum388 hm1) ⟨91805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum389 (mem459 Elkies28.K28Z044.datum389 hm2) ⟨91806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148970

namespace Row148971
local instance : Fact (Nat.Prime 1186291) := ⟨Elkies28.K28Z044.datum391.prime⟩
noncomputable def split : SplitData 1186291 where
  t0 := Elkies28.K28Z044.datum391.translatedRoot
  t1 := Elkies28.K28Z044.datum392.translatedRoot
  t2 := Elkies28.K28Z044.datum393.translatedRoot
  exponent := Elkies28.K28Z044.datum391.exponent
  root0 := Elkies28.K28Z044.datum391.root
  root1 := Elkies28.K28Z044.datum392.root
  root2 := Elkies28.K28Z044.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91808, by decide⟩ ⟨91809, by decide⟩ ⟨91810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148971) = [(91808, 2), (91809, 2), (91810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum391 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum392 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum393 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum391 (mem459 Elkies28.K28Z044.datum391 hm0) ⟨91808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum392 (mem459 Elkies28.K28Z044.datum392 hm1) ⟨91809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum393 (mem459 Elkies28.K28Z044.datum393 hm2) ⟨91810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148971

namespace Row148972
local instance : Fact (Nat.Prime 1186403) := ⟨Elkies28.K28Z044.datum397.prime⟩
noncomputable def split : SplitData 1186403 where
  t0 := Elkies28.K28Z044.datum397.translatedRoot
  t1 := Elkies28.K28Z044.datum398.translatedRoot
  t2 := Elkies28.K28Z044.datum399.translatedRoot
  exponent := Elkies28.K28Z044.datum397.exponent
  root0 := Elkies28.K28Z044.datum397.root
  root1 := Elkies28.K28Z044.datum398.root
  root2 := Elkies28.K28Z044.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91814, by decide⟩ ⟨91815, by decide⟩ ⟨91816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148972) = [(91814, 2), (91815, 2), (91816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum397 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum398 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum399 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum397 (mem459 Elkies28.K28Z044.datum397 hm0) ⟨91814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum398 (mem459 Elkies28.K28Z044.datum398 hm1) ⟨91815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum399 (mem459 Elkies28.K28Z044.datum399 hm2) ⟨91816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148972

namespace Row148973
local instance : Fact (Nat.Prime 1186517) := ⟨Elkies28.K28Z044.datum404.prime⟩
noncomputable def split : SplitData 1186517 where
  t0 := Elkies28.K28Z044.datum404.translatedRoot
  t1 := Elkies28.K28Z044.datum405.translatedRoot
  t2 := Elkies28.K28Z044.datum406.translatedRoot
  exponent := Elkies28.K28Z044.datum404.exponent
  root0 := Elkies28.K28Z044.datum404.root
  root1 := Elkies28.K28Z044.datum405.root
  root2 := Elkies28.K28Z044.datum406.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91821, by decide⟩ ⟨91822, by decide⟩ ⟨91823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148973) = [(91821, 2), (91822, 2), (91823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum404 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum405 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum406 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum404 (mem459 Elkies28.K28Z044.datum404 hm0) ⟨91821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum405 (mem459 Elkies28.K28Z044.datum405 hm1) ⟨91822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum406 (mem459 Elkies28.K28Z044.datum406 hm2) ⟨91823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148973

namespace Row148974
local instance : Fact (Nat.Prime 1186519) := ⟨Elkies28.K28Z044.datum407.prime⟩
noncomputable def split : SplitData 1186519 where
  t0 := Elkies28.K28Z044.datum407.translatedRoot
  t1 := Elkies28.K28Z044.datum408.translatedRoot
  t2 := Elkies28.K28Z044.datum409.translatedRoot
  exponent := Elkies28.K28Z044.datum407.exponent
  root0 := Elkies28.K28Z044.datum407.root
  root1 := Elkies28.K28Z044.datum408.root
  root2 := Elkies28.K28Z044.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91824, by decide⟩ ⟨91825, by decide⟩ ⟨91826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148974) = [(91824, 2), (91825, 2), (91826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum407 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum408 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum409 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum407 (mem459 Elkies28.K28Z044.datum407 hm0) ⟨91824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum408 (mem459 Elkies28.K28Z044.datum408 hm1) ⟨91825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum409 (mem459 Elkies28.K28Z044.datum409 hm2) ⟨91826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148974

namespace Row148975
local instance : Fact (Nat.Prime 1186621) := ⟨Elkies28.K28Z044.datum412.prime⟩
noncomputable def split : SplitData 1186621 where
  t0 := Elkies28.K28Z044.datum412.translatedRoot
  t1 := Elkies28.K28Z044.datum413.translatedRoot
  t2 := Elkies28.K28Z044.datum414.translatedRoot
  exponent := Elkies28.K28Z044.datum412.exponent
  root0 := Elkies28.K28Z044.datum412.root
  root1 := Elkies28.K28Z044.datum413.root
  root2 := Elkies28.K28Z044.datum414.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91829, by decide⟩ ⟨91830, by decide⟩ ⟨91831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148975) = [(91829, 2), (91830, 2), (91831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum412 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum413 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum414 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum412 (mem459 Elkies28.K28Z044.datum412 hm0) ⟨91829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum413 (mem459 Elkies28.K28Z044.datum413 hm1) ⟨91830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum414 (mem459 Elkies28.K28Z044.datum414 hm2) ⟨91831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148975

namespace Row148976
local instance : Fact (Nat.Prime 1186751) := ⟨Elkies28.K28Z044.datum420.prime⟩
noncomputable def split : SplitData 1186751 where
  t0 := Elkies28.K28Z044.datum420.translatedRoot
  t1 := Elkies28.K28Z044.datum421.translatedRoot
  t2 := Elkies28.K28Z044.datum422.translatedRoot
  exponent := Elkies28.K28Z044.datum420.exponent
  root0 := Elkies28.K28Z044.datum420.root
  root1 := Elkies28.K28Z044.datum421.root
  root2 := Elkies28.K28Z044.datum422.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91837, by decide⟩ ⟨91838, by decide⟩ ⟨91839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148976) = [(91837, 2), (91838, 2), (91839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum420 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum421 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum422 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum420 (mem459 Elkies28.K28Z044.datum420 hm0) ⟨91837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum421 (mem459 Elkies28.K28Z044.datum421 hm1) ⟨91838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum422 (mem459 Elkies28.K28Z044.datum422 hm2) ⟨91839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148976

namespace Row148977
local instance : Fact (Nat.Prime 1186769) := ⟨Elkies28.K28Z044.datum423.prime⟩
noncomputable def split : SplitData 1186769 where
  t0 := Elkies28.K28Z044.datum423.translatedRoot
  t1 := Elkies28.K28Z044.datum424.translatedRoot
  t2 := Elkies28.K28Z044.datum425.translatedRoot
  exponent := Elkies28.K28Z044.datum423.exponent
  root0 := Elkies28.K28Z044.datum423.root
  root1 := Elkies28.K28Z044.datum424.root
  root2 := Elkies28.K28Z044.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91840, by decide⟩ ⟨91841, by decide⟩ ⟨91842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148977) = [(91840, 2), (91841, 2), (91842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum423 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum424 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum425 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum423 (mem459 Elkies28.K28Z044.datum423 hm0) ⟨91840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum424 (mem459 Elkies28.K28Z044.datum424 hm1) ⟨91841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum425 (mem459 Elkies28.K28Z044.datum425 hm2) ⟨91842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148977

namespace Row148978
local instance : Fact (Nat.Prime 1186811) := ⟨Elkies28.K28Z044.datum428.prime⟩
noncomputable def split : SplitData 1186811 where
  t0 := Elkies28.K28Z044.datum428.translatedRoot
  t1 := Elkies28.K28Z044.datum429.translatedRoot
  t2 := Elkies28.K28Z044.datum430.translatedRoot
  exponent := Elkies28.K28Z044.datum428.exponent
  root0 := Elkies28.K28Z044.datum428.root
  root1 := Elkies28.K28Z044.datum429.root
  root2 := Elkies28.K28Z044.datum430.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91845, by decide⟩ ⟨91846, by decide⟩ ⟨91847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148978) = [(91845, 2), (91846, 2), (91847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum428 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum429 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum430 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum428 (mem459 Elkies28.K28Z044.datum428 hm0) ⟨91845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum429 (mem459 Elkies28.K28Z044.datum429 hm1) ⟨91846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum430 (mem459 Elkies28.K28Z044.datum430 hm2) ⟨91847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148978

namespace Row148979
local instance : Fact (Nat.Prime 1186813) := ⟨Elkies28.K28Z044.datum431.prime⟩
noncomputable def split : SplitData 1186813 where
  t0 := Elkies28.K28Z044.datum431.translatedRoot
  t1 := Elkies28.K28Z044.datum432.translatedRoot
  t2 := Elkies28.K28Z044.datum433.translatedRoot
  exponent := Elkies28.K28Z044.datum431.exponent
  root0 := Elkies28.K28Z044.datum431.root
  root1 := Elkies28.K28Z044.datum432.root
  root2 := Elkies28.K28Z044.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91848, by decide⟩ ⟨91849, by decide⟩ ⟨91850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148979) = [(91848, 2), (91849, 2), (91850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum431 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum432 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum433 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum431 (mem459 Elkies28.K28Z044.datum431 hm0) ⟨91848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum432 (mem459 Elkies28.K28Z044.datum432 hm1) ⟨91849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum433 (mem459 Elkies28.K28Z044.datum433 hm2) ⟨91850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148979

namespace Row148980
local instance : Fact (Nat.Prime 1186931) := ⟨Elkies28.K28Z044.datum437.prime⟩
noncomputable def split : SplitData 1186931 where
  t0 := Elkies28.K28Z044.datum437.translatedRoot
  t1 := Elkies28.K28Z044.datum438.translatedRoot
  t2 := Elkies28.K28Z044.datum439.translatedRoot
  exponent := Elkies28.K28Z044.datum437.exponent
  root0 := Elkies28.K28Z044.datum437.root
  root1 := Elkies28.K28Z044.datum438.root
  root2 := Elkies28.K28Z044.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91854, by decide⟩ ⟨91855, by decide⟩ ⟨91856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148980) = [(91854, 2), (91855, 2), (91856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum437 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum438 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum439 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum437 (mem459 Elkies28.K28Z044.datum437 hm0) ⟨91854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum438 (mem459 Elkies28.K28Z044.datum438 hm1) ⟨91855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum439 (mem459 Elkies28.K28Z044.datum439 hm2) ⟨91856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148980

namespace Row148981
local instance : Fact (Nat.Prime 1186937) := ⟨Elkies28.K28Z044.datum440.prime⟩
noncomputable def split : SplitData 1186937 where
  t0 := Elkies28.K28Z044.datum440.translatedRoot
  t1 := Elkies28.K28Z044.datum441.translatedRoot
  t2 := Elkies28.K28Z044.datum442.translatedRoot
  exponent := Elkies28.K28Z044.datum440.exponent
  root0 := Elkies28.K28Z044.datum440.root
  root1 := Elkies28.K28Z044.datum441.root
  root2 := Elkies28.K28Z044.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91857, by decide⟩ ⟨91858, by decide⟩ ⟨91859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148981) = [(91857, 2), (91858, 2), (91859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum440 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum441 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum442 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum440 (mem459 Elkies28.K28Z044.datum440 hm0) ⟨91857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum441 (mem459 Elkies28.K28Z044.datum441 hm1) ⟨91858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum442 (mem459 Elkies28.K28Z044.datum442 hm2) ⟨91859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148981

namespace Row148982
local instance : Fact (Nat.Prime 1187047) := ⟨Elkies28.K28Z044.datum447.prime⟩
noncomputable def split : SplitData 1187047 where
  t0 := Elkies28.K28Z044.datum447.translatedRoot
  t1 := Elkies28.K28Z044.datum448.translatedRoot
  t2 := Elkies28.K28Z044.datum449.translatedRoot
  exponent := Elkies28.K28Z044.datum447.exponent
  root0 := Elkies28.K28Z044.datum447.root
  root1 := Elkies28.K28Z044.datum448.root
  root2 := Elkies28.K28Z044.datum449.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91864, by decide⟩ ⟨91865, by decide⟩ ⟨91866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148982) = [(91864, 2), (91865, 2), (91866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum447 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum448 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum449 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum447 (mem459 Elkies28.K28Z044.datum447 hm0) ⟨91864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum448 (mem459 Elkies28.K28Z044.datum448 hm1) ⟨91865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum449 (mem459 Elkies28.K28Z044.datum449 hm2) ⟨91866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148982

namespace Row148983
local instance : Fact (Nat.Prime 1187051) := ⟨Elkies28.K28Z044.datum450.prime⟩
noncomputable def split : SplitData 1187051 where
  t0 := Elkies28.K28Z044.datum450.translatedRoot
  t1 := Elkies28.K28Z044.datum451.translatedRoot
  t2 := Elkies28.K28Z044.datum452.translatedRoot
  exponent := Elkies28.K28Z044.datum450.exponent
  root0 := Elkies28.K28Z044.datum450.root
  root1 := Elkies28.K28Z044.datum451.root
  root2 := Elkies28.K28Z044.datum452.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91867, by decide⟩ ⟨91868, by decide⟩ ⟨91869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148983) = [(91867, 2), (91868, 2), (91869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum450 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum451 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum452 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum450 (mem459 Elkies28.K28Z044.datum450 hm0) ⟨91867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum451 (mem459 Elkies28.K28Z044.datum451 hm1) ⟨91868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum452 (mem459 Elkies28.K28Z044.datum452 hm2) ⟨91869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148983

namespace Row148984
local instance : Fact (Nat.Prime 1187141) := ⟨Elkies28.K28Z044.datum456.prime⟩
noncomputable def split : SplitData 1187141 where
  t0 := Elkies28.K28Z044.datum456.translatedRoot
  t1 := Elkies28.K28Z044.datum457.translatedRoot
  t2 := Elkies28.K28Z044.datum458.translatedRoot
  exponent := Elkies28.K28Z044.datum456.exponent
  root0 := Elkies28.K28Z044.datum456.root
  root1 := Elkies28.K28Z044.datum457.root
  root2 := Elkies28.K28Z044.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91873, by decide⟩ ⟨91874, by decide⟩ ⟨91875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148984) = [(91873, 2), (91874, 2), (91875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum456 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum457 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum458 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum456 (mem459 Elkies28.K28Z044.datum456 hm0) ⟨91873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum457 (mem459 Elkies28.K28Z044.datum457 hm1) ⟨91874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum458 (mem459 Elkies28.K28Z044.datum458 hm2) ⟨91875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148984

namespace Row148985
local instance : Fact (Nat.Prime 1187233) := ⟨Elkies28.K28Z044.datum463.prime⟩
noncomputable def split : SplitData 1187233 where
  t0 := Elkies28.K28Z044.datum463.translatedRoot
  t1 := Elkies28.K28Z044.datum464.translatedRoot
  t2 := Elkies28.K28Z044.datum465.translatedRoot
  exponent := Elkies28.K28Z044.datum463.exponent
  root0 := Elkies28.K28Z044.datum463.root
  root1 := Elkies28.K28Z044.datum464.root
  root2 := Elkies28.K28Z044.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91880, by decide⟩ ⟨91881, by decide⟩ ⟨91882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148985) = [(91880, 2), (91881, 2), (91882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum463 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum464 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum465 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum463 (mem459 Elkies28.K28Z044.datum463 hm0) ⟨91880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum464 (mem459 Elkies28.K28Z044.datum464 hm1) ⟨91881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum465 (mem459 Elkies28.K28Z044.datum465 hm2) ⟨91882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148985

namespace Row148986
local instance : Fact (Nat.Prime 1187357) := ⟨Elkies28.K28Z044.datum473.prime⟩
noncomputable def split : SplitData 1187357 where
  t0 := Elkies28.K28Z044.datum473.translatedRoot
  t1 := Elkies28.K28Z044.datum474.translatedRoot
  t2 := Elkies28.K28Z044.datum475.translatedRoot
  exponent := Elkies28.K28Z044.datum473.exponent
  root0 := Elkies28.K28Z044.datum473.root
  root1 := Elkies28.K28Z044.datum474.root
  root2 := Elkies28.K28Z044.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91890, by decide⟩ ⟨91891, by decide⟩ ⟨91892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148986) = [(91890, 2), (91891, 2), (91892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum473 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum474 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum475 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum473 (mem459 Elkies28.K28Z044.datum473 hm0) ⟨91890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum474 (mem459 Elkies28.K28Z044.datum474 hm1) ⟨91891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum475 (mem459 Elkies28.K28Z044.datum475 hm2) ⟨91892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148986

namespace Row148987
local instance : Fact (Nat.Prime 1187387) := ⟨Elkies28.K28Z044.datum479.prime⟩
noncomputable def split : SplitData 1187387 where
  t0 := Elkies28.K28Z044.datum479.translatedRoot
  t1 := Elkies28.K28Z044.datum480.translatedRoot
  t2 := Elkies28.K28Z044.datum481.translatedRoot
  exponent := Elkies28.K28Z044.datum479.exponent
  root0 := Elkies28.K28Z044.datum479.root
  root1 := Elkies28.K28Z044.datum480.root
  root2 := Elkies28.K28Z044.datum481.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91896, by decide⟩ ⟨91897, by decide⟩ ⟨91898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148987) = [(91896, 2), (91897, 2), (91898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum479 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum480 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum481 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum479 (mem459 Elkies28.K28Z044.datum479 hm0) ⟨91896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum480 (mem459 Elkies28.K28Z044.datum480 hm1) ⟨91897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum481 (mem459 Elkies28.K28Z044.datum481 hm2) ⟨91898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148987

namespace Row148988
local instance : Fact (Nat.Prime 1187629) := ⟨Elkies28.K28Z044.datum491.prime⟩
noncomputable def split : SplitData 1187629 where
  t0 := Elkies28.K28Z044.datum491.translatedRoot
  t1 := Elkies28.K28Z044.datum492.translatedRoot
  t2 := Elkies28.K28Z044.datum493.translatedRoot
  exponent := Elkies28.K28Z044.datum491.exponent
  root0 := Elkies28.K28Z044.datum491.root
  root1 := Elkies28.K28Z044.datum492.root
  root2 := Elkies28.K28Z044.datum493.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91908, by decide⟩ ⟨91909, by decide⟩ ⟨91910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148988) = [(91908, 2), (91909, 2), (91910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum491 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum492 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum493 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum491 (mem459 Elkies28.K28Z044.datum491 hm0) ⟨91908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum492 (mem459 Elkies28.K28Z044.datum492 hm1) ⟨91909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum493 (mem459 Elkies28.K28Z044.datum493 hm2) ⟨91910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148988

namespace Row148989
local instance : Fact (Nat.Prime 1187873) := ⟨Elkies28.K28Z044.datum507.prime⟩
noncomputable def split : SplitData 1187873 where
  t0 := Elkies28.K28Z044.datum507.translatedRoot
  t1 := Elkies28.K28Z044.datum508.translatedRoot
  t2 := Elkies28.K28Z044.datum509.translatedRoot
  exponent := Elkies28.K28Z044.datum507.exponent
  root0 := Elkies28.K28Z044.datum507.root
  root1 := Elkies28.K28Z044.datum508.root
  root2 := Elkies28.K28Z044.datum509.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91924, by decide⟩ ⟨91925, by decide⟩ ⟨91926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148989) = [(91924, 2), (91925, 2), (91926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum507 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum508 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum509 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum507 (mem459 Elkies28.K28Z044.datum507 hm0) ⟨91924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum508 (mem459 Elkies28.K28Z044.datum508 hm1) ⟨91925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum509 (mem459 Elkies28.K28Z044.datum509 hm2) ⟨91926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148989

namespace Row148990
local instance : Fact (Nat.Prime 1187941) := ⟨Elkies28.K28Z044.datum512.prime⟩
noncomputable def split : SplitData 1187941 where
  t0 := Elkies28.K28Z044.datum512.translatedRoot
  t1 := Elkies28.K28Z044.datum513.translatedRoot
  t2 := Elkies28.K28Z044.datum514.translatedRoot
  exponent := Elkies28.K28Z044.datum512.exponent
  root0 := Elkies28.K28Z044.datum512.root
  root1 := Elkies28.K28Z044.datum513.root
  root2 := Elkies28.K28Z044.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91929, by decide⟩ ⟨91930, by decide⟩ ⟨91931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148990) = [(91929, 2), (91930, 2), (91931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum512 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum513 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum514 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum512 (mem459 Elkies28.K28Z044.datum512 hm0) ⟨91929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum513 (mem459 Elkies28.K28Z044.datum513 hm1) ⟨91930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum514 (mem459 Elkies28.K28Z044.datum514 hm2) ⟨91931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148990

namespace Row148991
local instance : Fact (Nat.Prime 1188041) := ⟨Elkies28.K28Z044.datum521.prime⟩
noncomputable def split : SplitData 1188041 where
  t0 := Elkies28.K28Z044.datum521.translatedRoot
  t1 := Elkies28.K28Z044.datum522.translatedRoot
  t2 := Elkies28.K28Z044.datum523.translatedRoot
  exponent := Elkies28.K28Z044.datum521.exponent
  root0 := Elkies28.K28Z044.datum521.root
  root1 := Elkies28.K28Z044.datum522.root
  root2 := Elkies28.K28Z044.datum523.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91938, by decide⟩ ⟨91939, by decide⟩ ⟨91940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148991) = [(91938, 2), (91939, 2), (91940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum521 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum522 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum523 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum521 (mem459 Elkies28.K28Z044.datum521 hm0) ⟨91938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum522 (mem459 Elkies28.K28Z044.datum522 hm1) ⟨91939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum523 (mem459 Elkies28.K28Z044.datum523 hm2) ⟨91940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148991

namespace Row148992
local instance : Fact (Nat.Prime 1188263) := ⟨Elkies28.K28Z044.datum533.prime⟩
noncomputable def split : SplitData 1188263 where
  t0 := Elkies28.K28Z044.datum533.translatedRoot
  t1 := Elkies28.K28Z044.datum534.translatedRoot
  t2 := Elkies28.K28Z044.datum535.translatedRoot
  exponent := Elkies28.K28Z044.datum533.exponent
  root0 := Elkies28.K28Z044.datum533.root
  root1 := Elkies28.K28Z044.datum534.root
  root2 := Elkies28.K28Z044.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91950, by decide⟩ ⟨91951, by decide⟩ ⟨91952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148992) = [(91950, 2), (91951, 2), (91952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum533 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum534 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum535 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum533 (mem459 Elkies28.K28Z044.datum533 hm0) ⟨91950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum534 (mem459 Elkies28.K28Z044.datum534 hm1) ⟨91951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum535 (mem459 Elkies28.K28Z044.datum535 hm2) ⟨91952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148992

namespace Row148993
local instance : Fact (Nat.Prime 1188359) := ⟨Elkies28.K28Z044.datum540.prime⟩
noncomputable def split : SplitData 1188359 where
  t0 := Elkies28.K28Z044.datum540.translatedRoot
  t1 := Elkies28.K28Z044.datum541.translatedRoot
  t2 := Elkies28.K28Z044.datum542.translatedRoot
  exponent := Elkies28.K28Z044.datum540.exponent
  root0 := Elkies28.K28Z044.datum540.root
  root1 := Elkies28.K28Z044.datum541.root
  root2 := Elkies28.K28Z044.datum542.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91957, by decide⟩ ⟨91958, by decide⟩ ⟨91959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148993) = [(91957, 2), (91958, 2), (91959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum540 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum541 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum542 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum540 (mem459 Elkies28.K28Z044.datum540 hm0) ⟨91957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum541 (mem459 Elkies28.K28Z044.datum541 hm1) ⟨91958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum542 (mem459 Elkies28.K28Z044.datum542 hm2) ⟨91959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148993

namespace Row148994
local instance : Fact (Nat.Prime 1188377) := ⟨Elkies28.K28Z044.datum544.prime⟩
noncomputable def split : SplitData 1188377 where
  t0 := Elkies28.K28Z044.datum544.translatedRoot
  t1 := Elkies28.K28Z044.datum545.translatedRoot
  t2 := Elkies28.K28Z044.datum546.translatedRoot
  exponent := Elkies28.K28Z044.datum544.exponent
  root0 := Elkies28.K28Z044.datum544.root
  root1 := Elkies28.K28Z044.datum545.root
  root2 := Elkies28.K28Z044.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91961, by decide⟩ ⟨91962, by decide⟩ ⟨91963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148994) = [(91961, 2), (91962, 2), (91963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum544 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum545 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum546 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum544 (mem459 Elkies28.K28Z044.datum544 hm0) ⟨91961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum545 (mem459 Elkies28.K28Z044.datum545 hm1) ⟨91962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum546 (mem459 Elkies28.K28Z044.datum546 hm2) ⟨91963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148994

namespace Row148995
local instance : Fact (Nat.Prime 1188457) := ⟨Elkies28.K28Z044.datum548.prime⟩
noncomputable def split : SplitData 1188457 where
  t0 := Elkies28.K28Z044.datum548.translatedRoot
  t1 := Elkies28.K28Z044.datum549.translatedRoot
  t2 := Elkies28.K28Z044.datum550.translatedRoot
  exponent := Elkies28.K28Z044.datum548.exponent
  root0 := Elkies28.K28Z044.datum548.root
  root1 := Elkies28.K28Z044.datum549.root
  root2 := Elkies28.K28Z044.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91965, by decide⟩ ⟨91966, by decide⟩ ⟨91967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148995) = [(91965, 2), (91966, 2), (91967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum548 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum549 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum550 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum548 (mem459 Elkies28.K28Z044.datum548 hm0) ⟨91965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum549 (mem459 Elkies28.K28Z044.datum549 hm1) ⟨91966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum550 (mem459 Elkies28.K28Z044.datum550 hm2) ⟨91967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148995

namespace Row148996
local instance : Fact (Nat.Prime 1188679) := ⟨Elkies28.K28Z044.datum561.prime⟩
noncomputable def split : SplitData 1188679 where
  t0 := Elkies28.K28Z044.datum561.translatedRoot
  t1 := Elkies28.K28Z044.datum562.translatedRoot
  t2 := Elkies28.K28Z044.datum563.translatedRoot
  exponent := Elkies28.K28Z044.datum561.exponent
  root0 := Elkies28.K28Z044.datum561.root
  root1 := Elkies28.K28Z044.datum562.root
  root2 := Elkies28.K28Z044.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91978, by decide⟩ ⟨91979, by decide⟩ ⟨91980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148996) = [(91978, 2), (91979, 2), (91980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum561 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum562 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum563 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum561 (mem459 Elkies28.K28Z044.datum561 hm0) ⟨91978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum562 (mem459 Elkies28.K28Z044.datum562 hm1) ⟨91979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum563 (mem459 Elkies28.K28Z044.datum563 hm2) ⟨91980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148996

namespace Row148997
local instance : Fact (Nat.Prime 1188689) := ⟨Elkies28.K28Z044.datum564.prime⟩
noncomputable def split : SplitData 1188689 where
  t0 := Elkies28.K28Z044.datum564.translatedRoot
  t1 := Elkies28.K28Z044.datum565.translatedRoot
  t2 := Elkies28.K28Z044.datum566.translatedRoot
  exponent := Elkies28.K28Z044.datum564.exponent
  root0 := Elkies28.K28Z044.datum564.root
  root1 := Elkies28.K28Z044.datum565.root
  root2 := Elkies28.K28Z044.datum566.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91981, by decide⟩ ⟨91982, by decide⟩ ⟨91983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148997) = [(91981, 2), (91982, 2), (91983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum564 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum565 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum566 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum564 (mem459 Elkies28.K28Z044.datum564 hm0) ⟨91981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum565 (mem459 Elkies28.K28Z044.datum565 hm1) ⟨91982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum566 (mem459 Elkies28.K28Z044.datum566 hm2) ⟨91983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148997

namespace Row148998
local instance : Fact (Nat.Prime 1188977) := ⟨Elkies28.K28Z044.datum573.prime⟩
noncomputable def split : SplitData 1188977 where
  t0 := Elkies28.K28Z044.datum573.translatedRoot
  t1 := Elkies28.K28Z044.datum574.translatedRoot
  t2 := Elkies28.K28Z044.datum575.translatedRoot
  exponent := Elkies28.K28Z044.datum573.exponent
  root0 := Elkies28.K28Z044.datum573.root
  root1 := Elkies28.K28Z044.datum574.root
  root2 := Elkies28.K28Z044.datum575.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91990, by decide⟩ ⟨91991, by decide⟩ ⟨91992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148998) = [(91990, 2), (91991, 2), (91992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum573 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum574 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum575 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum573 (mem459 Elkies28.K28Z044.datum573 hm0) ⟨91990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum574 (mem459 Elkies28.K28Z044.datum574 hm1) ⟨91991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum575 (mem459 Elkies28.K28Z044.datum575 hm2) ⟨91992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148998

namespace Row148999
local instance : Fact (Nat.Prime 1189021) := ⟨Elkies28.K28Z044.datum579.prime⟩
noncomputable def split : SplitData 1189021 where
  t0 := Elkies28.K28Z044.datum579.translatedRoot
  t1 := Elkies28.K28Z044.datum580.translatedRoot
  t2 := Elkies28.K28Z044.datum581.translatedRoot
  exponent := Elkies28.K28Z044.datum579.exponent
  root0 := Elkies28.K28Z044.datum579.root
  root1 := Elkies28.K28Z044.datum580.root
  root2 := Elkies28.K28Z044.datum581.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91996, by decide⟩ ⟨91997, by decide⟩ ⟨91998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148999) = [(91996, 2), (91997, 2), (91998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum579 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum580 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum581 ∈ Elkies28.K28C459.rawData := by simp [Elkies28.K28C459.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum579 (mem459 Elkies28.K28Z044.datum579 hm0) ⟨91996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum580 (mem459 Elkies28.K28Z044.datum580 hm1) ⟨91997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum581 (mem459 Elkies28.K28Z044.datum581 hm2) ⟨91998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148999

namespace Row149000
local instance : Fact (Nat.Prime 1189057) := ⟨Elkies28.K28Z044.datum583.prime⟩
noncomputable def split : SplitData 1189057 where
  t0 := Elkies28.K28Z044.datum583.translatedRoot
  t1 := Elkies28.K28Z044.datum584.translatedRoot
  t2 := Elkies28.K28Z044.datum585.translatedRoot
  exponent := Elkies28.K28Z044.datum583.exponent
  root0 := Elkies28.K28Z044.datum583.root
  root1 := Elkies28.K28Z044.datum584.root
  root2 := Elkies28.K28Z044.datum585.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92000, by decide⟩ ⟨92001, by decide⟩ ⟨92002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149000) = [(92000, 2), (92001, 2), (92002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum583 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum584 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum585 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum583 (mem460 Elkies28.K28Z044.datum583 hm0) ⟨92000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum584 (mem460 Elkies28.K28Z044.datum584 hm1) ⟨92001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum585 (mem460 Elkies28.K28Z044.datum585 hm2) ⟨92002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149000

namespace Row149001
local instance : Fact (Nat.Prime 1189163) := ⟨Elkies28.K28Z044.datum591.prime⟩
noncomputable def split : SplitData 1189163 where
  t0 := Elkies28.K28Z044.datum591.translatedRoot
  t1 := Elkies28.K28Z044.datum592.translatedRoot
  t2 := Elkies28.K28Z044.datum593.translatedRoot
  exponent := Elkies28.K28Z044.datum591.exponent
  root0 := Elkies28.K28Z044.datum591.root
  root1 := Elkies28.K28Z044.datum592.root
  root2 := Elkies28.K28Z044.datum593.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92008, by decide⟩ ⟨92009, by decide⟩ ⟨92010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149001) = [(92008, 2), (92009, 2), (92010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum591 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum592 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum593 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum591 (mem460 Elkies28.K28Z044.datum591 hm0) ⟨92008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum592 (mem460 Elkies28.K28Z044.datum592 hm1) ⟨92009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum593 (mem460 Elkies28.K28Z044.datum593 hm2) ⟨92010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149001

namespace Row149002
local instance : Fact (Nat.Prime 1189193) := ⟨Elkies28.K28Z044.datum595.prime⟩
noncomputable def split : SplitData 1189193 where
  t0 := Elkies28.K28Z044.datum595.translatedRoot
  t1 := Elkies28.K28Z044.datum596.translatedRoot
  t2 := Elkies28.K28Z044.datum597.translatedRoot
  exponent := Elkies28.K28Z044.datum595.exponent
  root0 := Elkies28.K28Z044.datum595.root
  root1 := Elkies28.K28Z044.datum596.root
  root2 := Elkies28.K28Z044.datum597.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92012, by decide⟩ ⟨92013, by decide⟩ ⟨92014, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149002) = [(92012, 2), (92013, 2), (92014, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum595 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum596 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum597 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum595 (mem460 Elkies28.K28Z044.datum595 hm0) ⟨92012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum596 (mem460 Elkies28.K28Z044.datum596 hm1) ⟨92013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum597 (mem460 Elkies28.K28Z044.datum597 hm2) ⟨92014, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149002

namespace Row149003
local instance : Fact (Nat.Prime 1189339) := ⟨Elkies28.K28Z044.datum603.prime⟩
noncomputable def split : SplitData 1189339 where
  t0 := Elkies28.K28Z044.datum603.translatedRoot
  t1 := Elkies28.K28Z044.datum604.translatedRoot
  t2 := Elkies28.K28Z044.datum605.translatedRoot
  exponent := Elkies28.K28Z044.datum603.exponent
  root0 := Elkies28.K28Z044.datum603.root
  root1 := Elkies28.K28Z044.datum604.root
  root2 := Elkies28.K28Z044.datum605.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92020, by decide⟩ ⟨92021, by decide⟩ ⟨92022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149003) = [(92020, 2), (92021, 2), (92022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum604 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum605 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum603 (mem460 Elkies28.K28Z044.datum603 hm0) ⟨92020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum604 (mem460 Elkies28.K28Z044.datum604 hm1) ⟨92021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum605 (mem460 Elkies28.K28Z044.datum605 hm2) ⟨92022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149003

namespace Row149004
local instance : Fact (Nat.Prime 1189387) := ⟨Elkies28.K28Z044.datum606.prime⟩
noncomputable def split : SplitData 1189387 where
  t0 := Elkies28.K28Z044.datum606.translatedRoot
  t1 := Elkies28.K28Z044.datum607.translatedRoot
  t2 := Elkies28.K28Z044.datum608.translatedRoot
  exponent := Elkies28.K28Z044.datum606.exponent
  root0 := Elkies28.K28Z044.datum606.root
  root1 := Elkies28.K28Z044.datum607.root
  root2 := Elkies28.K28Z044.datum608.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92023, by decide⟩ ⟨92024, by decide⟩ ⟨92025, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149004) = [(92023, 2), (92024, 2), (92025, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum606 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum607 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum608 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum606 (mem460 Elkies28.K28Z044.datum606 hm0) ⟨92023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum607 (mem460 Elkies28.K28Z044.datum607 hm1) ⟨92024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum608 (mem460 Elkies28.K28Z044.datum608 hm2) ⟨92025, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149004

namespace Row149005
local instance : Fact (Nat.Prime 1189633) := ⟨Elkies28.K28Z044.datum620.prime⟩
noncomputable def split : SplitData 1189633 where
  t0 := Elkies28.K28Z044.datum620.translatedRoot
  t1 := Elkies28.K28Z044.datum621.translatedRoot
  t2 := Elkies28.K28Z044.datum622.translatedRoot
  exponent := Elkies28.K28Z044.datum620.exponent
  root0 := Elkies28.K28Z044.datum620.root
  root1 := Elkies28.K28Z044.datum621.root
  root2 := Elkies28.K28Z044.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92037, by decide⟩ ⟨92038, by decide⟩ ⟨92039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149005) = [(92037, 2), (92038, 2), (92039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum620 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum621 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum622 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum620 (mem460 Elkies28.K28Z044.datum620 hm0) ⟨92037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum621 (mem460 Elkies28.K28Z044.datum621 hm1) ⟨92038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum622 (mem460 Elkies28.K28Z044.datum622 hm2) ⟨92039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149005

namespace Row149006
local instance : Fact (Nat.Prime 1189703) := ⟨Elkies28.K28Z044.datum625.prime⟩
noncomputable def split : SplitData 1189703 where
  t0 := Elkies28.K28Z044.datum625.translatedRoot
  t1 := Elkies28.K28Z044.datum626.translatedRoot
  t2 := Elkies28.K28Z044.datum627.translatedRoot
  exponent := Elkies28.K28Z044.datum625.exponent
  root0 := Elkies28.K28Z044.datum625.root
  root1 := Elkies28.K28Z044.datum626.root
  root2 := Elkies28.K28Z044.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92042, by decide⟩ ⟨92043, by decide⟩ ⟨92044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149006) = [(92042, 2), (92043, 2), (92044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum625 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum626 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum627 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum625 (mem460 Elkies28.K28Z044.datum625 hm0) ⟨92042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum626 (mem460 Elkies28.K28Z044.datum626 hm1) ⟨92043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum627 (mem460 Elkies28.K28Z044.datum627 hm2) ⟨92044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149006

namespace Row149007
local instance : Fact (Nat.Prime 1189763) := ⟨Elkies28.K28Z044.datum631.prime⟩
noncomputable def split : SplitData 1189763 where
  t0 := Elkies28.K28Z044.datum631.translatedRoot
  t1 := Elkies28.K28Z044.datum632.translatedRoot
  t2 := Elkies28.K28Z044.datum633.translatedRoot
  exponent := Elkies28.K28Z044.datum631.exponent
  root0 := Elkies28.K28Z044.datum631.root
  root1 := Elkies28.K28Z044.datum632.root
  root2 := Elkies28.K28Z044.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92048, by decide⟩ ⟨92049, by decide⟩ ⟨92050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149007) = [(92048, 2), (92049, 2), (92050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum631 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum632 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum633 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum631 (mem460 Elkies28.K28Z044.datum631 hm0) ⟨92048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum632 (mem460 Elkies28.K28Z044.datum632 hm1) ⟨92049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum633 (mem460 Elkies28.K28Z044.datum633 hm2) ⟨92050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149007

namespace Row149008
local instance : Fact (Nat.Prime 1190023) := ⟨Elkies28.K28Z044.datum642.prime⟩
noncomputable def split : SplitData 1190023 where
  t0 := Elkies28.K28Z044.datum642.translatedRoot
  t1 := Elkies28.K28Z044.datum643.translatedRoot
  t2 := Elkies28.K28Z044.datum644.translatedRoot
  exponent := Elkies28.K28Z044.datum642.exponent
  root0 := Elkies28.K28Z044.datum642.root
  root1 := Elkies28.K28Z044.datum643.root
  root2 := Elkies28.K28Z044.datum644.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92059, by decide⟩ ⟨92060, by decide⟩ ⟨92061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149008) = [(92059, 2), (92060, 2), (92061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum642 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum643 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum644 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum642 (mem460 Elkies28.K28Z044.datum642 hm0) ⟨92059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum643 (mem460 Elkies28.K28Z044.datum643 hm1) ⟨92060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum644 (mem460 Elkies28.K28Z044.datum644 hm2) ⟨92061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149008

namespace Row149009
local instance : Fact (Nat.Prime 1190201) := ⟨Elkies28.K28Z044.datum653.prime⟩
noncomputable def split : SplitData 1190201 where
  t0 := Elkies28.K28Z044.datum653.translatedRoot
  t1 := Elkies28.K28Z044.datum654.translatedRoot
  t2 := Elkies28.K28Z044.datum655.translatedRoot
  exponent := Elkies28.K28Z044.datum653.exponent
  root0 := Elkies28.K28Z044.datum653.root
  root1 := Elkies28.K28Z044.datum654.root
  root2 := Elkies28.K28Z044.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92070, by decide⟩ ⟨92071, by decide⟩ ⟨92072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149009) = [(92070, 2), (92071, 2), (92072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum653 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum654 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum655 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum653 (mem460 Elkies28.K28Z044.datum653 hm0) ⟨92070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum654 (mem460 Elkies28.K28Z044.datum654 hm1) ⟨92071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum655 (mem460 Elkies28.K28Z044.datum655 hm2) ⟨92072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149009

namespace Row149010
local instance : Fact (Nat.Prime 1190359) := ⟨Elkies28.K28Z044.datum661.prime⟩
noncomputable def split : SplitData 1190359 where
  t0 := Elkies28.K28Z044.datum661.translatedRoot
  t1 := Elkies28.K28Z044.datum662.translatedRoot
  t2 := Elkies28.K28Z044.datum663.translatedRoot
  exponent := Elkies28.K28Z044.datum661.exponent
  root0 := Elkies28.K28Z044.datum661.root
  root1 := Elkies28.K28Z044.datum662.root
  root2 := Elkies28.K28Z044.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92078, by decide⟩ ⟨92079, by decide⟩ ⟨92080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149010) = [(92078, 2), (92079, 2), (92080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum661 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum662 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum663 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum661 (mem460 Elkies28.K28Z044.datum661 hm0) ⟨92078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum662 (mem460 Elkies28.K28Z044.datum662 hm1) ⟨92079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum663 (mem460 Elkies28.K28Z044.datum663 hm2) ⟨92080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149010

namespace Row149011
local instance : Fact (Nat.Prime 1190489) := ⟨Elkies28.K28Z044.datum668.prime⟩
noncomputable def split : SplitData 1190489 where
  t0 := Elkies28.K28Z044.datum668.translatedRoot
  t1 := Elkies28.K28Z044.datum669.translatedRoot
  t2 := Elkies28.K28Z044.datum670.translatedRoot
  exponent := Elkies28.K28Z044.datum668.exponent
  root0 := Elkies28.K28Z044.datum668.root
  root1 := Elkies28.K28Z044.datum669.root
  root2 := Elkies28.K28Z044.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92085, by decide⟩ ⟨92086, by decide⟩ ⟨92087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149011) = [(92085, 2), (92086, 2), (92087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum668 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum669 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum670 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum668 (mem460 Elkies28.K28Z044.datum668 hm0) ⟨92085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum669 (mem460 Elkies28.K28Z044.datum669 hm1) ⟨92086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum670 (mem460 Elkies28.K28Z044.datum670 hm2) ⟨92087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149011

namespace Row149012
local instance : Fact (Nat.Prime 1190671) := ⟨Elkies28.K28Z044.datum680.prime⟩
noncomputable def split : SplitData 1190671 where
  t0 := Elkies28.K28Z044.datum680.translatedRoot
  t1 := Elkies28.K28Z044.datum681.translatedRoot
  t2 := Elkies28.K28Z044.datum682.translatedRoot
  exponent := Elkies28.K28Z044.datum680.exponent
  root0 := Elkies28.K28Z044.datum680.root
  root1 := Elkies28.K28Z044.datum681.root
  root2 := Elkies28.K28Z044.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92097, by decide⟩ ⟨92098, by decide⟩ ⟨92099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149012) = [(92097, 2), (92098, 2), (92099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum680 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum681 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum682 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum680 (mem460 Elkies28.K28Z044.datum680 hm0) ⟨92097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum681 (mem460 Elkies28.K28Z044.datum681 hm1) ⟨92098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum682 (mem460 Elkies28.K28Z044.datum682 hm2) ⟨92099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149012

namespace Row149013
local instance : Fact (Nat.Prime 1190737) := ⟨Elkies28.K28Z044.datum685.prime⟩
noncomputable def split : SplitData 1190737 where
  t0 := Elkies28.K28Z044.datum685.translatedRoot
  t1 := Elkies28.K28Z044.datum686.translatedRoot
  t2 := Elkies28.K28Z044.datum687.translatedRoot
  exponent := Elkies28.K28Z044.datum685.exponent
  root0 := Elkies28.K28Z044.datum685.root
  root1 := Elkies28.K28Z044.datum686.root
  root2 := Elkies28.K28Z044.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92102, by decide⟩ ⟨92103, by decide⟩ ⟨92104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149013) = [(92102, 2), (92103, 2), (92104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum685 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum686 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum687 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum685 (mem460 Elkies28.K28Z044.datum685 hm0) ⟨92102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum686 (mem460 Elkies28.K28Z044.datum686 hm1) ⟨92103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum687 (mem460 Elkies28.K28Z044.datum687 hm2) ⟨92104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149013

namespace Row149014
local instance : Fact (Nat.Prime 1190809) := ⟨Elkies28.K28Z044.datum693.prime⟩
noncomputable def split : SplitData 1190809 where
  t0 := Elkies28.K28Z044.datum693.translatedRoot
  t1 := Elkies28.K28Z044.datum694.translatedRoot
  t2 := Elkies28.K28Z044.datum695.translatedRoot
  exponent := Elkies28.K28Z044.datum693.exponent
  root0 := Elkies28.K28Z044.datum693.root
  root1 := Elkies28.K28Z044.datum694.root
  root2 := Elkies28.K28Z044.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92110, by decide⟩ ⟨92111, by decide⟩ ⟨92112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149014) = [(92110, 2), (92111, 2), (92112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum693 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum694 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum695 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum693 (mem460 Elkies28.K28Z044.datum693 hm0) ⟨92110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum694 (mem460 Elkies28.K28Z044.datum694 hm1) ⟨92111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum695 (mem460 Elkies28.K28Z044.datum695 hm2) ⟨92112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149014

namespace Row149015
local instance : Fact (Nat.Prime 1190831) := ⟨Elkies28.K28Z044.datum696.prime⟩
noncomputable def split : SplitData 1190831 where
  t0 := Elkies28.K28Z044.datum696.translatedRoot
  t1 := Elkies28.K28Z044.datum697.translatedRoot
  t2 := Elkies28.K28Z044.datum698.translatedRoot
  exponent := Elkies28.K28Z044.datum696.exponent
  root0 := Elkies28.K28Z044.datum696.root
  root1 := Elkies28.K28Z044.datum697.root
  root2 := Elkies28.K28Z044.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92113, by decide⟩ ⟨92114, by decide⟩ ⟨92115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149015) = [(92113, 2), (92114, 2), (92115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum696 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum697 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum698 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum696 (mem460 Elkies28.K28Z044.datum696 hm0) ⟨92113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum697 (mem460 Elkies28.K28Z044.datum697 hm1) ⟨92114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum698 (mem460 Elkies28.K28Z044.datum698 hm2) ⟨92115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149015

namespace Row149016
local instance : Fact (Nat.Prime 1191079) := ⟨Elkies28.K28Z044.datum709.prime⟩
noncomputable def split : SplitData 1191079 where
  t0 := Elkies28.K28Z044.datum709.translatedRoot
  t1 := Elkies28.K28Z044.datum710.translatedRoot
  t2 := Elkies28.K28Z044.datum711.translatedRoot
  exponent := Elkies28.K28Z044.datum709.exponent
  root0 := Elkies28.K28Z044.datum709.root
  root1 := Elkies28.K28Z044.datum710.root
  root2 := Elkies28.K28Z044.datum711.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92126, by decide⟩ ⟨92127, by decide⟩ ⟨92128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149016) = [(92126, 2), (92127, 2), (92128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum709 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum710 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum711 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum709 (mem460 Elkies28.K28Z044.datum709 hm0) ⟨92126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum710 (mem460 Elkies28.K28Z044.datum710 hm1) ⟨92127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum711 (mem460 Elkies28.K28Z044.datum711 hm2) ⟨92128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149016

namespace Row149017
local instance : Fact (Nat.Prime 1191097) := ⟨Elkies28.K28Z044.datum713.prime⟩
noncomputable def split : SplitData 1191097 where
  t0 := Elkies28.K28Z044.datum713.translatedRoot
  t1 := Elkies28.K28Z044.datum714.translatedRoot
  t2 := Elkies28.K28Z044.datum715.translatedRoot
  exponent := Elkies28.K28Z044.datum713.exponent
  root0 := Elkies28.K28Z044.datum713.root
  root1 := Elkies28.K28Z044.datum714.root
  root2 := Elkies28.K28Z044.datum715.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92130, by decide⟩ ⟨92131, by decide⟩ ⟨92132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149017) = [(92130, 2), (92131, 2), (92132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum713 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum714 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum715 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum713 (mem460 Elkies28.K28Z044.datum713 hm0) ⟨92130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum714 (mem460 Elkies28.K28Z044.datum714 hm1) ⟨92131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum715 (mem460 Elkies28.K28Z044.datum715 hm2) ⟨92132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149017

namespace Row149018
local instance : Fact (Nat.Prime 1191119) := ⟨Elkies28.K28Z044.datum718.prime⟩
noncomputable def split : SplitData 1191119 where
  t0 := Elkies28.K28Z044.datum718.translatedRoot
  t1 := Elkies28.K28Z044.datum719.translatedRoot
  t2 := Elkies28.K28Z044.datum720.translatedRoot
  exponent := Elkies28.K28Z044.datum718.exponent
  root0 := Elkies28.K28Z044.datum718.root
  root1 := Elkies28.K28Z044.datum719.root
  root2 := Elkies28.K28Z044.datum720.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92135, by decide⟩ ⟨92136, by decide⟩ ⟨92137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149018) = [(92135, 2), (92136, 2), (92137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum718 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum719 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum720 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum718 (mem460 Elkies28.K28Z044.datum718 hm0) ⟨92135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum719 (mem460 Elkies28.K28Z044.datum719 hm1) ⟨92136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum720 (mem460 Elkies28.K28Z044.datum720 hm2) ⟨92137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149018

namespace Row149019
local instance : Fact (Nat.Prime 1191149) := ⟨Elkies28.K28Z044.datum722.prime⟩
noncomputable def split : SplitData 1191149 where
  t0 := Elkies28.K28Z044.datum722.translatedRoot
  t1 := Elkies28.K28Z044.datum723.translatedRoot
  t2 := Elkies28.K28Z044.datum724.translatedRoot
  exponent := Elkies28.K28Z044.datum722.exponent
  root0 := Elkies28.K28Z044.datum722.root
  root1 := Elkies28.K28Z044.datum723.root
  root2 := Elkies28.K28Z044.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92139, by decide⟩ ⟨92140, by decide⟩ ⟨92141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149019) = [(92139, 2), (92140, 2), (92141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum722 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum723 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum724 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum722 (mem460 Elkies28.K28Z044.datum722 hm0) ⟨92139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum723 (mem460 Elkies28.K28Z044.datum723 hm1) ⟨92140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum724 (mem460 Elkies28.K28Z044.datum724 hm2) ⟨92141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149019

namespace Row149020
local instance : Fact (Nat.Prime 1191353) := ⟨Elkies28.K28Z044.datum730.prime⟩
noncomputable def split : SplitData 1191353 where
  t0 := Elkies28.K28Z044.datum730.translatedRoot
  t1 := Elkies28.K28Z044.datum731.translatedRoot
  t2 := Elkies28.K28Z044.datum732.translatedRoot
  exponent := Elkies28.K28Z044.datum730.exponent
  root0 := Elkies28.K28Z044.datum730.root
  root1 := Elkies28.K28Z044.datum731.root
  root2 := Elkies28.K28Z044.datum732.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92147, by decide⟩ ⟨92148, by decide⟩ ⟨92149, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149020) = [(92147, 2), (92148, 2), (92149, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum730 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum731 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum732 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum730 (mem460 Elkies28.K28Z044.datum730 hm0) ⟨92147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum731 (mem460 Elkies28.K28Z044.datum731 hm1) ⟨92148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum732 (mem460 Elkies28.K28Z044.datum732 hm2) ⟨92149, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149020

namespace Row149021
local instance : Fact (Nat.Prime 1191559) := ⟨Elkies28.K28Z044.datum739.prime⟩
noncomputable def split : SplitData 1191559 where
  t0 := Elkies28.K28Z044.datum739.translatedRoot
  t1 := Elkies28.K28Z044.datum740.translatedRoot
  t2 := Elkies28.K28Z044.datum741.translatedRoot
  exponent := Elkies28.K28Z044.datum739.exponent
  root0 := Elkies28.K28Z044.datum739.root
  root1 := Elkies28.K28Z044.datum740.root
  root2 := Elkies28.K28Z044.datum741.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92156, by decide⟩ ⟨92157, by decide⟩ ⟨92158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149021) = [(92156, 2), (92157, 2), (92158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum739 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum740 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum741 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum739 (mem460 Elkies28.K28Z044.datum739 hm0) ⟨92156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum740 (mem460 Elkies28.K28Z044.datum740 hm1) ⟨92157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum741 (mem460 Elkies28.K28Z044.datum741 hm2) ⟨92158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149021

namespace Row149022
local instance : Fact (Nat.Prime 1191577) := ⟨Elkies28.K28Z044.datum743.prime⟩
noncomputable def split : SplitData 1191577 where
  t0 := Elkies28.K28Z044.datum743.translatedRoot
  t1 := Elkies28.K28Z044.datum744.translatedRoot
  t2 := Elkies28.K28Z044.datum745.translatedRoot
  exponent := Elkies28.K28Z044.datum743.exponent
  root0 := Elkies28.K28Z044.datum743.root
  root1 := Elkies28.K28Z044.datum744.root
  root2 := Elkies28.K28Z044.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92160, by decide⟩ ⟨92161, by decide⟩ ⟨92162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149022) = [(92160, 2), (92161, 2), (92162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum743 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum744 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum745 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum743 (mem460 Elkies28.K28Z044.datum743 hm0) ⟨92160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum744 (mem460 Elkies28.K28Z044.datum744 hm1) ⟨92161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum745 (mem460 Elkies28.K28Z044.datum745 hm2) ⟨92162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149022

namespace Row149023
local instance : Fact (Nat.Prime 1191601) := ⟨Elkies28.K28Z044.datum746.prime⟩
noncomputable def split : SplitData 1191601 where
  t0 := Elkies28.K28Z044.datum746.translatedRoot
  t1 := Elkies28.K28Z044.datum747.translatedRoot
  t2 := Elkies28.K28Z044.datum748.translatedRoot
  exponent := Elkies28.K28Z044.datum746.exponent
  root0 := Elkies28.K28Z044.datum746.root
  root1 := Elkies28.K28Z044.datum747.root
  root2 := Elkies28.K28Z044.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92163, by decide⟩ ⟨92164, by decide⟩ ⟨92165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149023) = [(92163, 2), (92164, 2), (92165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum746 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum747 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum748 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum746 (mem460 Elkies28.K28Z044.datum746 hm0) ⟨92163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum747 (mem460 Elkies28.K28Z044.datum747 hm1) ⟨92164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum748 (mem460 Elkies28.K28Z044.datum748 hm2) ⟨92165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149023

namespace Row149024
local instance : Fact (Nat.Prime 1191719) := ⟨Elkies28.K28Z044.datum753.prime⟩
noncomputable def split : SplitData 1191719 where
  t0 := Elkies28.K28Z044.datum753.translatedRoot
  t1 := Elkies28.K28Z044.datum754.translatedRoot
  t2 := Elkies28.K28Z044.datum755.translatedRoot
  exponent := Elkies28.K28Z044.datum753.exponent
  root0 := Elkies28.K28Z044.datum753.root
  root1 := Elkies28.K28Z044.datum754.root
  root2 := Elkies28.K28Z044.datum755.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92170, by decide⟩ ⟨92171, by decide⟩ ⟨92172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149024) = [(92170, 2), (92171, 2), (92172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum753 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum754 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum755 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum753 (mem460 Elkies28.K28Z044.datum753 hm0) ⟨92170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum754 (mem460 Elkies28.K28Z044.datum754 hm1) ⟨92171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum755 (mem460 Elkies28.K28Z044.datum755 hm2) ⟨92172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149024

namespace Row149025
local instance : Fact (Nat.Prime 1191739) := ⟨Elkies28.K28Z044.datum757.prime⟩
noncomputable def split : SplitData 1191739 where
  t0 := Elkies28.K28Z044.datum757.translatedRoot
  t1 := Elkies28.K28Z044.datum758.translatedRoot
  t2 := Elkies28.K28Z044.datum759.translatedRoot
  exponent := Elkies28.K28Z044.datum757.exponent
  root0 := Elkies28.K28Z044.datum757.root
  root1 := Elkies28.K28Z044.datum758.root
  root2 := Elkies28.K28Z044.datum759.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92174, by decide⟩ ⟨92175, by decide⟩ ⟨92176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149025) = [(92174, 2), (92175, 2), (92176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum757 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum758 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum759 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum757 (mem460 Elkies28.K28Z044.datum757 hm0) ⟨92174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum758 (mem460 Elkies28.K28Z044.datum758 hm1) ⟨92175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum759 (mem460 Elkies28.K28Z044.datum759 hm2) ⟨92176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149025

namespace Row149026
local instance : Fact (Nat.Prime 1191781) := ⟨Elkies28.K28Z044.datum761.prime⟩
noncomputable def split : SplitData 1191781 where
  t0 := Elkies28.K28Z044.datum761.translatedRoot
  t1 := Elkies28.K28Z044.datum762.translatedRoot
  t2 := Elkies28.K28Z044.datum763.translatedRoot
  exponent := Elkies28.K28Z044.datum761.exponent
  root0 := Elkies28.K28Z044.datum761.root
  root1 := Elkies28.K28Z044.datum762.root
  root2 := Elkies28.K28Z044.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92178, by decide⟩ ⟨92179, by decide⟩ ⟨92180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149026) = [(92178, 2), (92179, 2), (92180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum761 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum762 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum763 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum761 (mem460 Elkies28.K28Z044.datum761 hm0) ⟨92178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum762 (mem460 Elkies28.K28Z044.datum762 hm1) ⟨92179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum763 (mem460 Elkies28.K28Z044.datum763 hm2) ⟨92180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149026

namespace Row149027
local instance : Fact (Nat.Prime 1191941) := ⟨Elkies28.K28Z044.datum768.prime⟩
noncomputable def split : SplitData 1191941 where
  t0 := Elkies28.K28Z044.datum768.translatedRoot
  t1 := Elkies28.K28Z044.datum769.translatedRoot
  t2 := Elkies28.K28Z044.datum770.translatedRoot
  exponent := Elkies28.K28Z044.datum768.exponent
  root0 := Elkies28.K28Z044.datum768.root
  root1 := Elkies28.K28Z044.datum769.root
  root2 := Elkies28.K28Z044.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92185, by decide⟩ ⟨92186, by decide⟩ ⟨92187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149027) = [(92185, 2), (92186, 2), (92187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum768 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum769 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum770 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum768 (mem460 Elkies28.K28Z044.datum768 hm0) ⟨92185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum769 (mem460 Elkies28.K28Z044.datum769 hm1) ⟨92186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum770 (mem460 Elkies28.K28Z044.datum770 hm2) ⟨92187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149027

namespace Row149028
local instance : Fact (Nat.Prime 1192099) := ⟨Elkies28.K28Z044.datum775.prime⟩
noncomputable def split : SplitData 1192099 where
  t0 := Elkies28.K28Z044.datum775.translatedRoot
  t1 := Elkies28.K28Z044.datum776.translatedRoot
  t2 := Elkies28.K28Z044.datum777.translatedRoot
  exponent := Elkies28.K28Z044.datum775.exponent
  root0 := Elkies28.K28Z044.datum775.root
  root1 := Elkies28.K28Z044.datum776.root
  root2 := Elkies28.K28Z044.datum777.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92192, by decide⟩ ⟨92193, by decide⟩ ⟨92194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149028) = [(92192, 2), (92193, 2), (92194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum775 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum776 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum777 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum775 (mem460 Elkies28.K28Z044.datum775 hm0) ⟨92192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum776 (mem460 Elkies28.K28Z044.datum776 hm1) ⟨92193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum777 (mem460 Elkies28.K28Z044.datum777 hm2) ⟨92194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149028

namespace Row149029
local instance : Fact (Nat.Prime 1192127) := ⟨Elkies28.K28Z044.datum778.prime⟩
noncomputable def split : SplitData 1192127 where
  t0 := Elkies28.K28Z044.datum778.translatedRoot
  t1 := Elkies28.K28Z044.datum779.translatedRoot
  t2 := Elkies28.K28Z044.datum780.translatedRoot
  exponent := Elkies28.K28Z044.datum778.exponent
  root0 := Elkies28.K28Z044.datum778.root
  root1 := Elkies28.K28Z044.datum779.root
  root2 := Elkies28.K28Z044.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92195, by decide⟩ ⟨92196, by decide⟩ ⟨92197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149029) = [(92195, 2), (92196, 2), (92197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum778 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum779 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum780 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum778 (mem460 Elkies28.K28Z044.datum778 hm0) ⟨92195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum779 (mem460 Elkies28.K28Z044.datum779 hm1) ⟨92196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum780 (mem460 Elkies28.K28Z044.datum780 hm2) ⟨92197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149029

namespace Row149030
local instance : Fact (Nat.Prime 1192151) := ⟨Elkies28.K28Z044.datum781.prime⟩
noncomputable def split : SplitData 1192151 where
  t0 := Elkies28.K28Z044.datum781.translatedRoot
  t1 := Elkies28.K28Z044.datum782.translatedRoot
  t2 := Elkies28.K28Z044.datum783.translatedRoot
  exponent := Elkies28.K28Z044.datum781.exponent
  root0 := Elkies28.K28Z044.datum781.root
  root1 := Elkies28.K28Z044.datum782.root
  root2 := Elkies28.K28Z044.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92198, by decide⟩ ⟨92199, by decide⟩ ⟨92200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149030) = [(92198, 2), (92199, 2), (92200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum781 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum782 ∈ Elkies28.K28C460.rawData := by simp [Elkies28.K28C460.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum783 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum781 (mem460 Elkies28.K28Z044.datum781 hm0) ⟨92198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum782 (mem460 Elkies28.K28Z044.datum782 hm1) ⟨92199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum783 (mem461 Elkies28.K28Z044.datum783 hm2) ⟨92200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149030

namespace Row149031
local instance : Fact (Nat.Prime 1192183) := ⟨Elkies28.K28Z044.datum786.prime⟩
noncomputable def split : SplitData 1192183 where
  t0 := Elkies28.K28Z044.datum786.translatedRoot
  t1 := Elkies28.K28Z044.datum787.translatedRoot
  t2 := Elkies28.K28Z044.datum788.translatedRoot
  exponent := Elkies28.K28Z044.datum786.exponent
  root0 := Elkies28.K28Z044.datum786.root
  root1 := Elkies28.K28Z044.datum787.root
  root2 := Elkies28.K28Z044.datum788.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92203, by decide⟩ ⟨92204, by decide⟩ ⟨92205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149031) = [(92203, 2), (92204, 2), (92205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum786 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum787 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum788 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum786 (mem461 Elkies28.K28Z044.datum786 hm0) ⟨92203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum787 (mem461 Elkies28.K28Z044.datum787 hm1) ⟨92204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum788 (mem461 Elkies28.K28Z044.datum788 hm2) ⟨92205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149031

namespace Row149032
local instance : Fact (Nat.Prime 1192357) := ⟨Elkies28.K28Z044.datum796.prime⟩
noncomputable def split : SplitData 1192357 where
  t0 := Elkies28.K28Z044.datum796.translatedRoot
  t1 := Elkies28.K28Z044.datum797.translatedRoot
  t2 := Elkies28.K28Z044.datum798.translatedRoot
  exponent := Elkies28.K28Z044.datum796.exponent
  root0 := Elkies28.K28Z044.datum796.root
  root1 := Elkies28.K28Z044.datum797.root
  root2 := Elkies28.K28Z044.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92213, by decide⟩ ⟨92214, by decide⟩ ⟨92215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149032) = [(92213, 2), (92214, 2), (92215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum796 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum797 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum798 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum796 (mem461 Elkies28.K28Z044.datum796 hm0) ⟨92213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum797 (mem461 Elkies28.K28Z044.datum797 hm1) ⟨92214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum798 (mem461 Elkies28.K28Z044.datum798 hm2) ⟨92215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149032

namespace Row149033
local instance : Fact (Nat.Prime 1192561) := ⟨Elkies28.K28Z044.datum807.prime⟩
noncomputable def split : SplitData 1192561 where
  t0 := Elkies28.K28Z044.datum807.translatedRoot
  t1 := Elkies28.K28Z044.datum808.translatedRoot
  t2 := Elkies28.K28Z044.datum809.translatedRoot
  exponent := Elkies28.K28Z044.datum807.exponent
  root0 := Elkies28.K28Z044.datum807.root
  root1 := Elkies28.K28Z044.datum808.root
  root2 := Elkies28.K28Z044.datum809.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92224, by decide⟩ ⟨92225, by decide⟩ ⟨92226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149033) = [(92224, 2), (92225, 2), (92226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum807 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum808 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum809 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum807 (mem461 Elkies28.K28Z044.datum807 hm0) ⟨92224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum808 (mem461 Elkies28.K28Z044.datum808 hm1) ⟨92225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum809 (mem461 Elkies28.K28Z044.datum809 hm2) ⟨92226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149033

namespace Row149034
local instance : Fact (Nat.Prime 1192781) := ⟨Elkies28.K28Z044.datum817.prime⟩
noncomputable def split : SplitData 1192781 where
  t0 := Elkies28.K28Z044.datum817.translatedRoot
  t1 := Elkies28.K28Z044.datum818.translatedRoot
  t2 := Elkies28.K28Z044.datum819.translatedRoot
  exponent := Elkies28.K28Z044.datum817.exponent
  root0 := Elkies28.K28Z044.datum817.root
  root1 := Elkies28.K28Z044.datum818.root
  root2 := Elkies28.K28Z044.datum819.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92234, by decide⟩ ⟨92235, by decide⟩ ⟨92236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149034) = [(92234, 2), (92235, 2), (92236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum817 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum818 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum819 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum817 (mem461 Elkies28.K28Z044.datum817 hm0) ⟨92234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum818 (mem461 Elkies28.K28Z044.datum818 hm1) ⟨92235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum819 (mem461 Elkies28.K28Z044.datum819 hm2) ⟨92236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149034

namespace Row149035
local instance : Fact (Nat.Prime 1192889) := ⟨Elkies28.K28Z044.datum826.prime⟩
noncomputable def split : SplitData 1192889 where
  t0 := Elkies28.K28Z044.datum826.translatedRoot
  t1 := Elkies28.K28Z044.datum827.translatedRoot
  t2 := Elkies28.K28Z044.datum828.translatedRoot
  exponent := Elkies28.K28Z044.datum826.exponent
  root0 := Elkies28.K28Z044.datum826.root
  root1 := Elkies28.K28Z044.datum827.root
  root2 := Elkies28.K28Z044.datum828.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92243, by decide⟩ ⟨92244, by decide⟩ ⟨92245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149035) = [(92243, 2), (92244, 2), (92245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum826 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum827 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum828 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum826 (mem461 Elkies28.K28Z044.datum826 hm0) ⟨92243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum827 (mem461 Elkies28.K28Z044.datum827 hm1) ⟨92244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum828 (mem461 Elkies28.K28Z044.datum828 hm2) ⟨92245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149035

namespace Row149036
local instance : Fact (Nat.Prime 1193081) := ⟨Elkies28.K28Z044.datum838.prime⟩
noncomputable def split : SplitData 1193081 where
  t0 := Elkies28.K28Z044.datum838.translatedRoot
  t1 := Elkies28.K28Z044.datum839.translatedRoot
  t2 := Elkies28.K28Z044.datum840.translatedRoot
  exponent := Elkies28.K28Z044.datum838.exponent
  root0 := Elkies28.K28Z044.datum838.root
  root1 := Elkies28.K28Z044.datum839.root
  root2 := Elkies28.K28Z044.datum840.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92255, by decide⟩ ⟨92256, by decide⟩ ⟨92257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149036) = [(92255, 2), (92256, 2), (92257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum838 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum839 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum840 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum838 (mem461 Elkies28.K28Z044.datum838 hm0) ⟨92255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum839 (mem461 Elkies28.K28Z044.datum839 hm1) ⟨92256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum840 (mem461 Elkies28.K28Z044.datum840 hm2) ⟨92257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149036

namespace Row149037
local instance : Fact (Nat.Prime 1193131) := ⟨Elkies28.K28Z044.datum844.prime⟩
noncomputable def split : SplitData 1193131 where
  t0 := Elkies28.K28Z044.datum844.translatedRoot
  t1 := Elkies28.K28Z044.datum845.translatedRoot
  t2 := Elkies28.K28Z044.datum846.translatedRoot
  exponent := Elkies28.K28Z044.datum844.exponent
  root0 := Elkies28.K28Z044.datum844.root
  root1 := Elkies28.K28Z044.datum845.root
  root2 := Elkies28.K28Z044.datum846.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92261, by decide⟩ ⟨92262, by decide⟩ ⟨92263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149037) = [(92261, 2), (92262, 2), (92263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum844 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum845 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum846 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum844 (mem461 Elkies28.K28Z044.datum844 hm0) ⟨92261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum845 (mem461 Elkies28.K28Z044.datum845 hm1) ⟨92262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum846 (mem461 Elkies28.K28Z044.datum846 hm2) ⟨92263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149037

namespace Row149038
local instance : Fact (Nat.Prime 1193299) := ⟨Elkies28.K28Z044.datum852.prime⟩
noncomputable def split : SplitData 1193299 where
  t0 := Elkies28.K28Z044.datum852.translatedRoot
  t1 := Elkies28.K28Z044.datum853.translatedRoot
  t2 := Elkies28.K28Z044.datum854.translatedRoot
  exponent := Elkies28.K28Z044.datum852.exponent
  root0 := Elkies28.K28Z044.datum852.root
  root1 := Elkies28.K28Z044.datum853.root
  root2 := Elkies28.K28Z044.datum854.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92269, by decide⟩ ⟨92270, by decide⟩ ⟨92271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149038) = [(92269, 2), (92270, 2), (92271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum852 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum853 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum854 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum852 (mem461 Elkies28.K28Z044.datum852 hm0) ⟨92269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum853 (mem461 Elkies28.K28Z044.datum853 hm1) ⟨92270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum854 (mem461 Elkies28.K28Z044.datum854 hm2) ⟨92271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149038

namespace Row149039
local instance : Fact (Nat.Prime 1193483) := ⟨Elkies28.K28Z044.datum863.prime⟩
noncomputable def split : SplitData 1193483 where
  t0 := Elkies28.K28Z044.datum863.translatedRoot
  t1 := Elkies28.K28Z044.datum864.translatedRoot
  t2 := Elkies28.K28Z044.datum865.translatedRoot
  exponent := Elkies28.K28Z044.datum863.exponent
  root0 := Elkies28.K28Z044.datum863.root
  root1 := Elkies28.K28Z044.datum864.root
  root2 := Elkies28.K28Z044.datum865.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92280, by decide⟩ ⟨92281, by decide⟩ ⟨92282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149039) = [(92280, 2), (92281, 2), (92282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum863 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum864 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum865 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum863 (mem461 Elkies28.K28Z044.datum863 hm0) ⟨92280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum864 (mem461 Elkies28.K28Z044.datum864 hm1) ⟨92281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum865 (mem461 Elkies28.K28Z044.datum865 hm2) ⟨92282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149039

namespace Row149040
local instance : Fact (Nat.Prime 1193501) := ⟨Elkies28.K28Z044.datum867.prime⟩
noncomputable def split : SplitData 1193501 where
  t0 := Elkies28.K28Z044.datum867.translatedRoot
  t1 := Elkies28.K28Z044.datum868.translatedRoot
  t2 := Elkies28.K28Z044.datum869.translatedRoot
  exponent := Elkies28.K28Z044.datum867.exponent
  root0 := Elkies28.K28Z044.datum867.root
  root1 := Elkies28.K28Z044.datum868.root
  root2 := Elkies28.K28Z044.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92284, by decide⟩ ⟨92285, by decide⟩ ⟨92286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149040) = [(92284, 2), (92285, 2), (92286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum867 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum868 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum869 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum867 (mem461 Elkies28.K28Z044.datum867 hm0) ⟨92284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum868 (mem461 Elkies28.K28Z044.datum868 hm1) ⟨92285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum869 (mem461 Elkies28.K28Z044.datum869 hm2) ⟨92286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149040

namespace Row149041
local instance : Fact (Nat.Prime 1193513) := ⟨Elkies28.K28Z044.datum871.prime⟩
noncomputable def split : SplitData 1193513 where
  t0 := Elkies28.K28Z044.datum871.translatedRoot
  t1 := Elkies28.K28Z044.datum872.translatedRoot
  t2 := Elkies28.K28Z044.datum873.translatedRoot
  exponent := Elkies28.K28Z044.datum871.exponent
  root0 := Elkies28.K28Z044.datum871.root
  root1 := Elkies28.K28Z044.datum872.root
  root2 := Elkies28.K28Z044.datum873.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92288, by decide⟩ ⟨92289, by decide⟩ ⟨92290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149041) = [(92288, 2), (92289, 2), (92290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum871 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum872 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum873 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum871 (mem461 Elkies28.K28Z044.datum871 hm0) ⟨92288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum872 (mem461 Elkies28.K28Z044.datum872 hm1) ⟨92289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum873 (mem461 Elkies28.K28Z044.datum873 hm2) ⟨92290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149041

namespace Row149042
local instance : Fact (Nat.Prime 1193653) := ⟨Elkies28.K28Z044.datum880.prime⟩
noncomputable def split : SplitData 1193653 where
  t0 := Elkies28.K28Z044.datum880.translatedRoot
  t1 := Elkies28.K28Z044.datum881.translatedRoot
  t2 := Elkies28.K28Z044.datum882.translatedRoot
  exponent := Elkies28.K28Z044.datum880.exponent
  root0 := Elkies28.K28Z044.datum880.root
  root1 := Elkies28.K28Z044.datum881.root
  root2 := Elkies28.K28Z044.datum882.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92297, by decide⟩ ⟨92298, by decide⟩ ⟨92299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149042) = [(92297, 2), (92298, 2), (92299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum880 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum881 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum882 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum880 (mem461 Elkies28.K28Z044.datum880 hm0) ⟨92297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum881 (mem461 Elkies28.K28Z044.datum881 hm1) ⟨92298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum882 (mem461 Elkies28.K28Z044.datum882 hm2) ⟨92299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149042

namespace Row149043
local instance : Fact (Nat.Prime 1193707) := ⟨Elkies28.K28Z044.datum887.prime⟩
noncomputable def split : SplitData 1193707 where
  t0 := Elkies28.K28Z044.datum887.translatedRoot
  t1 := Elkies28.K28Z044.datum888.translatedRoot
  t2 := Elkies28.K28Z044.datum889.translatedRoot
  exponent := Elkies28.K28Z044.datum887.exponent
  root0 := Elkies28.K28Z044.datum887.root
  root1 := Elkies28.K28Z044.datum888.root
  root2 := Elkies28.K28Z044.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92304, by decide⟩ ⟨92305, by decide⟩ ⟨92306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149043) = [(92304, 2), (92305, 2), (92306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum887 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum888 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum889 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum887 (mem461 Elkies28.K28Z044.datum887 hm0) ⟨92304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum888 (mem461 Elkies28.K28Z044.datum888 hm1) ⟨92305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum889 (mem461 Elkies28.K28Z044.datum889 hm2) ⟨92306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149043

namespace Row149044
local instance : Fact (Nat.Prime 1193737) := ⟨Elkies28.K28Z044.datum892.prime⟩
noncomputable def split : SplitData 1193737 where
  t0 := Elkies28.K28Z044.datum892.translatedRoot
  t1 := Elkies28.K28Z044.datum893.translatedRoot
  t2 := Elkies28.K28Z044.datum894.translatedRoot
  exponent := Elkies28.K28Z044.datum892.exponent
  root0 := Elkies28.K28Z044.datum892.root
  root1 := Elkies28.K28Z044.datum893.root
  root2 := Elkies28.K28Z044.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92309, by decide⟩ ⟨92310, by decide⟩ ⟨92311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149044) = [(92309, 2), (92310, 2), (92311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum892 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum893 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum894 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum892 (mem461 Elkies28.K28Z044.datum892 hm0) ⟨92309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum893 (mem461 Elkies28.K28Z044.datum893 hm1) ⟨92310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum894 (mem461 Elkies28.K28Z044.datum894 hm2) ⟨92311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149044

namespace Row149045
local instance : Fact (Nat.Prime 1193939) := ⟨Elkies28.K28Z044.datum901.prime⟩
noncomputable def split : SplitData 1193939 where
  t0 := Elkies28.K28Z044.datum901.translatedRoot
  t1 := Elkies28.K28Z044.datum902.translatedRoot
  t2 := Elkies28.K28Z044.datum903.translatedRoot
  exponent := Elkies28.K28Z044.datum901.exponent
  root0 := Elkies28.K28Z044.datum901.root
  root1 := Elkies28.K28Z044.datum902.root
  root2 := Elkies28.K28Z044.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92318, by decide⟩ ⟨92319, by decide⟩ ⟨92320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149045) = [(92318, 2), (92319, 2), (92320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum901 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum902 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum903 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum901 (mem461 Elkies28.K28Z044.datum901 hm0) ⟨92318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum902 (mem461 Elkies28.K28Z044.datum902 hm1) ⟨92319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum903 (mem461 Elkies28.K28Z044.datum903 hm2) ⟨92320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149045

namespace Row149046
local instance : Fact (Nat.Prime 1194253) := ⟨Elkies28.K28Z044.datum920.prime⟩
noncomputable def split : SplitData 1194253 where
  t0 := Elkies28.K28Z044.datum920.translatedRoot
  t1 := Elkies28.K28Z044.datum921.translatedRoot
  t2 := Elkies28.K28Z044.datum922.translatedRoot
  exponent := Elkies28.K28Z044.datum920.exponent
  root0 := Elkies28.K28Z044.datum920.root
  root1 := Elkies28.K28Z044.datum921.root
  root2 := Elkies28.K28Z044.datum922.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92337, by decide⟩ ⟨92338, by decide⟩ ⟨92339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149046) = [(92337, 2), (92338, 2), (92339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum920 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum921 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum922 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum920 (mem461 Elkies28.K28Z044.datum920 hm0) ⟨92337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum921 (mem461 Elkies28.K28Z044.datum921 hm1) ⟨92338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum922 (mem461 Elkies28.K28Z044.datum922 hm2) ⟨92339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149046

namespace Row149047
local instance : Fact (Nat.Prime 1194329) := ⟨Elkies28.K28Z044.datum925.prime⟩
noncomputable def split : SplitData 1194329 where
  t0 := Elkies28.K28Z044.datum925.translatedRoot
  t1 := Elkies28.K28Z044.datum926.translatedRoot
  t2 := Elkies28.K28Z044.datum927.translatedRoot
  exponent := Elkies28.K28Z044.datum925.exponent
  root0 := Elkies28.K28Z044.datum925.root
  root1 := Elkies28.K28Z044.datum926.root
  root2 := Elkies28.K28Z044.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 149047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨92342, by decide⟩ ⟨92343, by decide⟩ ⟨92344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 149047) = [(92342, 2), (92343, 2), (92344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum925 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum926 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum927 ∈ Elkies28.K28C461.rawData := by simp [Elkies28.K28C461.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z044.datum925 (mem461 Elkies28.K28Z044.datum925 hm0) ⟨92342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum926 (mem461 Elkies28.K28Z044.datum926 hm1) ⟨92343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z044.datum927 (mem461 Elkies28.K28Z044.datum927 hm2) ⟨92344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row149047

def part000 : List (Fin 149155) := [rowFin 148948, rowFin 148949, rowFin 148950, rowFin 148951, rowFin 148952, rowFin 148953, rowFin 148954, rowFin 148955, rowFin 148956, rowFin 148957]

def part001 : List (Fin 149155) := [rowFin 148958, rowFin 148959, rowFin 148960, rowFin 148961, rowFin 148962, rowFin 148963, rowFin 148964, rowFin 148965, rowFin 148966, rowFin 148967]

def part002 : List (Fin 149155) := [rowFin 148968, rowFin 148969, rowFin 148970, rowFin 148971, rowFin 148972, rowFin 148973, rowFin 148974, rowFin 148975, rowFin 148976, rowFin 148977]

def part003 : List (Fin 149155) := [rowFin 148978, rowFin 148979, rowFin 148980, rowFin 148981, rowFin 148982, rowFin 148983, rowFin 148984, rowFin 148985, rowFin 148986, rowFin 148987]

def part004 : List (Fin 149155) := [rowFin 148988, rowFin 148989, rowFin 148990, rowFin 148991, rowFin 148992, rowFin 148993, rowFin 148994, rowFin 148995, rowFin 148996, rowFin 148997]

def part005 : List (Fin 149155) := [rowFin 148998, rowFin 148999, rowFin 149000, rowFin 149001, rowFin 149002, rowFin 149003, rowFin 149004, rowFin 149005, rowFin 149006, rowFin 149007]

def part006 : List (Fin 149155) := [rowFin 149008, rowFin 149009, rowFin 149010, rowFin 149011, rowFin 149012, rowFin 149013, rowFin 149014, rowFin 149015, rowFin 149016, rowFin 149017]

def part007 : List (Fin 149155) := [rowFin 149018, rowFin 149019, rowFin 149020, rowFin 149021, rowFin 149022, rowFin 149023, rowFin 149024, rowFin 149025, rowFin 149026, rowFin 149027]

def part008 : List (Fin 149155) := [rowFin 149028, rowFin 149029, rowFin 149030, rowFin 149031, rowFin 149032, rowFin 149033, rowFin 149034, rowFin 149035, rowFin 149036, rowFin 149037]

def part009 : List (Fin 149155) := [rowFin 149038, rowFin 149039, rowFin 149040, rowFin 149041, rowFin 149042, rowFin 149043, rowFin 149044, rowFin 149045, rowFin 149046, rowFin 149047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148948.done (And.intro Row148949.done (And.intro Row148950.done (And.intro Row148951.done (And.intro Row148952.done (And.intro Row148953.done (And.intro Row148954.done (And.intro Row148955.done (And.intro Row148956.done (Row148957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148958.done (And.intro Row148959.done (And.intro Row148960.done (And.intro Row148961.done (And.intro Row148962.done (And.intro Row148963.done (And.intro Row148964.done (And.intro Row148965.done (And.intro Row148966.done (Row148967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148968.done (And.intro Row148969.done (And.intro Row148970.done (And.intro Row148971.done (And.intro Row148972.done (And.intro Row148973.done (And.intro Row148974.done (And.intro Row148975.done (And.intro Row148976.done (Row148977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148978.done (And.intro Row148979.done (And.intro Row148980.done (And.intro Row148981.done (And.intro Row148982.done (And.intro Row148983.done (And.intro Row148984.done (And.intro Row148985.done (And.intro Row148986.done (Row148987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148988.done (And.intro Row148989.done (And.intro Row148990.done (And.intro Row148991.done (And.intro Row148992.done (And.intro Row148993.done (And.intro Row148994.done (And.intro Row148995.done (And.intro Row148996.done (Row148997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148998.done (And.intro Row148999.done (And.intro Row149000.done (And.intro Row149001.done (And.intro Row149002.done (And.intro Row149003.done (And.intro Row149004.done (And.intro Row149005.done (And.intro Row149006.done (Row149007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149008.done (And.intro Row149009.done (And.intro Row149010.done (And.intro Row149011.done (And.intro Row149012.done (And.intro Row149013.done (And.intro Row149014.done (And.intro Row149015.done (And.intro Row149016.done (Row149017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149018.done (And.intro Row149019.done (And.intro Row149020.done (And.intro Row149021.done (And.intro Row149022.done (And.intro Row149023.done (And.intro Row149024.done (And.intro Row149025.done (And.intro Row149026.done (Row149027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149028.done (And.intro Row149029.done (And.intro Row149030.done (And.intro Row149031.done (And.intro Row149032.done (And.intro Row149033.done (And.intro Row149034.done (And.intro Row149035.done (And.intro Row149036.done (Row149037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row149038.done (And.intro Row149039.done (And.intro Row149040.done (And.intro Row149041.done (And.intro Row149042.done (And.intro Row149043.done (And.intro Row149044.done (And.intro Row149045.done (And.intro Row149046.done (Row149047.done)))))))))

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
end Elkies28.ScalarShards.G154
