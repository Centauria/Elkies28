import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z020
import roots.K28Z021

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G114
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem339 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C339.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem340 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C340.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem341 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C341.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem342 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C342.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N042.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

namespace Row144948
local instance : Fact (Nat.Prime 855191) := ⟨Elkies28.K28Z020.datum384.prime⟩
noncomputable def split : SplitData 855191 where
  t0 := Elkies28.K28Z020.datum384.translatedRoot
  t1 := Elkies28.K28Z020.datum385.translatedRoot
  t2 := Elkies28.K28Z020.datum386.translatedRoot
  exponent := Elkies28.K28Z020.datum384.exponent
  root0 := Elkies28.K28Z020.datum384.root
  root1 := Elkies28.K28Z020.datum385.root
  root2 := Elkies28.K28Z020.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67801, by decide⟩ ⟨67802, by decide⟩ ⟨67803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144948) = [(67801, 2), (67802, 2), (67803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum384 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum385 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum386 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum384 (mem339 Elkies28.K28Z020.datum384 hm0) ⟨67801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum385 (mem339 Elkies28.K28Z020.datum385 hm1) ⟨67802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum386 (mem339 Elkies28.K28Z020.datum386 hm2) ⟨67803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144948

namespace Row144949
local instance : Fact (Nat.Prime 855293) := ⟨Elkies28.K28Z020.datum393.prime⟩
noncomputable def split : SplitData 855293 where
  t0 := Elkies28.K28Z020.datum393.translatedRoot
  t1 := Elkies28.K28Z020.datum394.translatedRoot
  t2 := Elkies28.K28Z020.datum395.translatedRoot
  exponent := Elkies28.K28Z020.datum393.exponent
  root0 := Elkies28.K28Z020.datum393.root
  root1 := Elkies28.K28Z020.datum394.root
  root2 := Elkies28.K28Z020.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67810, by decide⟩ ⟨67811, by decide⟩ ⟨67812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144949) = [(67810, 2), (67811, 2), (67812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum393 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum394 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum395 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum393 (mem339 Elkies28.K28Z020.datum393 hm0) ⟨67810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum394 (mem339 Elkies28.K28Z020.datum394 hm1) ⟨67811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum395 (mem339 Elkies28.K28Z020.datum395 hm2) ⟨67812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144949

namespace Row144950
local instance : Fact (Nat.Prime 855317) := ⟨Elkies28.K28Z020.datum398.prime⟩
noncomputable def split : SplitData 855317 where
  t0 := Elkies28.K28Z020.datum398.translatedRoot
  t1 := Elkies28.K28Z020.datum399.translatedRoot
  t2 := Elkies28.K28Z020.datum400.translatedRoot
  exponent := Elkies28.K28Z020.datum398.exponent
  root0 := Elkies28.K28Z020.datum398.root
  root1 := Elkies28.K28Z020.datum399.root
  root2 := Elkies28.K28Z020.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67815, by decide⟩ ⟨67816, by decide⟩ ⟨67817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144950) = [(67815, 2), (67816, 2), (67817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum398 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum399 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum400 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum398 (mem339 Elkies28.K28Z020.datum398 hm0) ⟨67815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum399 (mem339 Elkies28.K28Z020.datum399 hm1) ⟨67816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum400 (mem339 Elkies28.K28Z020.datum400 hm2) ⟨67817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144950

namespace Row144951
local instance : Fact (Nat.Prime 855391) := ⟨Elkies28.K28Z020.datum405.prime⟩
noncomputable def split : SplitData 855391 where
  t0 := Elkies28.K28Z020.datum405.translatedRoot
  t1 := Elkies28.K28Z020.datum406.translatedRoot
  t2 := Elkies28.K28Z020.datum407.translatedRoot
  exponent := Elkies28.K28Z020.datum405.exponent
  root0 := Elkies28.K28Z020.datum405.root
  root1 := Elkies28.K28Z020.datum406.root
  root2 := Elkies28.K28Z020.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67822, by decide⟩ ⟨67823, by decide⟩ ⟨67824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144951) = [(67822, 2), (67823, 2), (67824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum405 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum406 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum407 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum405 (mem339 Elkies28.K28Z020.datum405 hm0) ⟨67822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum406 (mem339 Elkies28.K28Z020.datum406 hm1) ⟨67823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum407 (mem339 Elkies28.K28Z020.datum407 hm2) ⟨67824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144951

namespace Row144952
local instance : Fact (Nat.Prime 855499) := ⟨Elkies28.K28Z020.datum415.prime⟩
noncomputable def split : SplitData 855499 where
  t0 := Elkies28.K28Z020.datum415.translatedRoot
  t1 := Elkies28.K28Z020.datum416.translatedRoot
  t2 := Elkies28.K28Z020.datum417.translatedRoot
  exponent := Elkies28.K28Z020.datum415.exponent
  root0 := Elkies28.K28Z020.datum415.root
  root1 := Elkies28.K28Z020.datum416.root
  root2 := Elkies28.K28Z020.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67832, by decide⟩ ⟨67833, by decide⟩ ⟨67834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144952) = [(67832, 2), (67833, 2), (67834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum415 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum416 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum417 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum415 (mem339 Elkies28.K28Z020.datum415 hm0) ⟨67832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum416 (mem339 Elkies28.K28Z020.datum416 hm1) ⟨67833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum417 (mem339 Elkies28.K28Z020.datum417 hm2) ⟨67834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144952

namespace Row144953
local instance : Fact (Nat.Prime 855521) := ⟨Elkies28.K28Z020.datum419.prime⟩
noncomputable def split : SplitData 855521 where
  t0 := Elkies28.K28Z020.datum419.translatedRoot
  t1 := Elkies28.K28Z020.datum420.translatedRoot
  t2 := Elkies28.K28Z020.datum421.translatedRoot
  exponent := Elkies28.K28Z020.datum419.exponent
  root0 := Elkies28.K28Z020.datum419.root
  root1 := Elkies28.K28Z020.datum420.root
  root2 := Elkies28.K28Z020.datum421.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67836, by decide⟩ ⟨67837, by decide⟩ ⟨67838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144953) = [(67836, 2), (67837, 2), (67838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum419 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum420 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum421 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum419 (mem339 Elkies28.K28Z020.datum419 hm0) ⟨67836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum420 (mem339 Elkies28.K28Z020.datum420 hm1) ⟨67837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum421 (mem339 Elkies28.K28Z020.datum421 hm2) ⟨67838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144953

namespace Row144954
local instance : Fact (Nat.Prime 855527) := ⟨Elkies28.K28Z020.datum422.prime⟩
noncomputable def split : SplitData 855527 where
  t0 := Elkies28.K28Z020.datum422.translatedRoot
  t1 := Elkies28.K28Z020.datum423.translatedRoot
  t2 := Elkies28.K28Z020.datum424.translatedRoot
  exponent := Elkies28.K28Z020.datum422.exponent
  root0 := Elkies28.K28Z020.datum422.root
  root1 := Elkies28.K28Z020.datum423.root
  root2 := Elkies28.K28Z020.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67839, by decide⟩ ⟨67840, by decide⟩ ⟨67841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144954) = [(67839, 2), (67840, 2), (67841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum422 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum423 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum424 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum422 (mem339 Elkies28.K28Z020.datum422 hm0) ⟨67839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum423 (mem339 Elkies28.K28Z020.datum423 hm1) ⟨67840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum424 (mem339 Elkies28.K28Z020.datum424 hm2) ⟨67841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144954

namespace Row144955
local instance : Fact (Nat.Prime 855601) := ⟨Elkies28.K28Z020.datum426.prime⟩
noncomputable def split : SplitData 855601 where
  t0 := Elkies28.K28Z020.datum426.translatedRoot
  t1 := Elkies28.K28Z020.datum427.translatedRoot
  t2 := Elkies28.K28Z020.datum428.translatedRoot
  exponent := Elkies28.K28Z020.datum426.exponent
  root0 := Elkies28.K28Z020.datum426.root
  root1 := Elkies28.K28Z020.datum427.root
  root2 := Elkies28.K28Z020.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67843, by decide⟩ ⟨67844, by decide⟩ ⟨67845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144955) = [(67843, 2), (67844, 2), (67845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum426 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum427 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum428 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum426 (mem339 Elkies28.K28Z020.datum426 hm0) ⟨67843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum427 (mem339 Elkies28.K28Z020.datum427 hm1) ⟨67844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum428 (mem339 Elkies28.K28Z020.datum428 hm2) ⟨67845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144955

namespace Row144956
local instance : Fact (Nat.Prime 855607) := ⟨Elkies28.K28Z020.datum429.prime⟩
noncomputable def split : SplitData 855607 where
  t0 := Elkies28.K28Z020.datum429.translatedRoot
  t1 := Elkies28.K28Z020.datum430.translatedRoot
  t2 := Elkies28.K28Z020.datum431.translatedRoot
  exponent := Elkies28.K28Z020.datum429.exponent
  root0 := Elkies28.K28Z020.datum429.root
  root1 := Elkies28.K28Z020.datum430.root
  root2 := Elkies28.K28Z020.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67846, by decide⟩ ⟨67847, by decide⟩ ⟨67848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144956) = [(67846, 2), (67847, 2), (67848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum429 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum430 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum431 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum429 (mem339 Elkies28.K28Z020.datum429 hm0) ⟨67846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum430 (mem339 Elkies28.K28Z020.datum430 hm1) ⟨67847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum431 (mem339 Elkies28.K28Z020.datum431 hm2) ⟨67848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144956

namespace Row144957
local instance : Fact (Nat.Prime 855619) := ⟨Elkies28.K28Z020.datum432.prime⟩
noncomputable def split : SplitData 855619 where
  t0 := Elkies28.K28Z020.datum432.translatedRoot
  t1 := Elkies28.K28Z020.datum433.translatedRoot
  t2 := Elkies28.K28Z020.datum434.translatedRoot
  exponent := Elkies28.K28Z020.datum432.exponent
  root0 := Elkies28.K28Z020.datum432.root
  root1 := Elkies28.K28Z020.datum433.root
  root2 := Elkies28.K28Z020.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67849, by decide⟩ ⟨67850, by decide⟩ ⟨67851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144957) = [(67849, 2), (67850, 2), (67851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum432 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum433 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum434 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum432 (mem339 Elkies28.K28Z020.datum432 hm0) ⟨67849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum433 (mem339 Elkies28.K28Z020.datum433 hm1) ⟨67850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum434 (mem339 Elkies28.K28Z020.datum434 hm2) ⟨67851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144957

namespace Row144958
local instance : Fact (Nat.Prime 855731) := ⟨Elkies28.K28Z020.datum441.prime⟩
noncomputable def split : SplitData 855731 where
  t0 := Elkies28.K28Z020.datum441.translatedRoot
  t1 := Elkies28.K28Z020.datum442.translatedRoot
  t2 := Elkies28.K28Z020.datum443.translatedRoot
  exponent := Elkies28.K28Z020.datum441.exponent
  root0 := Elkies28.K28Z020.datum441.root
  root1 := Elkies28.K28Z020.datum442.root
  root2 := Elkies28.K28Z020.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67858, by decide⟩ ⟨67859, by decide⟩ ⟨67860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144958) = [(67858, 2), (67859, 2), (67860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum441 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum442 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum443 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum441 (mem339 Elkies28.K28Z020.datum441 hm0) ⟨67858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum442 (mem339 Elkies28.K28Z020.datum442 hm1) ⟨67859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum443 (mem339 Elkies28.K28Z020.datum443 hm2) ⟨67860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144958

namespace Row144959
local instance : Fact (Nat.Prime 855737) := ⟨Elkies28.K28Z020.datum445.prime⟩
noncomputable def split : SplitData 855737 where
  t0 := Elkies28.K28Z020.datum445.translatedRoot
  t1 := Elkies28.K28Z020.datum446.translatedRoot
  t2 := Elkies28.K28Z020.datum447.translatedRoot
  exponent := Elkies28.K28Z020.datum445.exponent
  root0 := Elkies28.K28Z020.datum445.root
  root1 := Elkies28.K28Z020.datum446.root
  root2 := Elkies28.K28Z020.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67862, by decide⟩ ⟨67863, by decide⟩ ⟨67864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144959) = [(67862, 2), (67863, 2), (67864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum445 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum446 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum447 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum445 (mem339 Elkies28.K28Z020.datum445 hm0) ⟨67862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum446 (mem339 Elkies28.K28Z020.datum446 hm1) ⟨67863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum447 (mem339 Elkies28.K28Z020.datum447 hm2) ⟨67864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144959

namespace Row144960
local instance : Fact (Nat.Prime 855739) := ⟨Elkies28.K28Z020.datum448.prime⟩
noncomputable def split : SplitData 855739 where
  t0 := Elkies28.K28Z020.datum448.translatedRoot
  t1 := Elkies28.K28Z020.datum449.translatedRoot
  t2 := Elkies28.K28Z020.datum450.translatedRoot
  exponent := Elkies28.K28Z020.datum448.exponent
  root0 := Elkies28.K28Z020.datum448.root
  root1 := Elkies28.K28Z020.datum449.root
  root2 := Elkies28.K28Z020.datum450.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67865, by decide⟩ ⟨67866, by decide⟩ ⟨67867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144960) = [(67865, 2), (67866, 2), (67867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum448 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum449 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum450 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum448 (mem339 Elkies28.K28Z020.datum448 hm0) ⟨67865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum449 (mem339 Elkies28.K28Z020.datum449 hm1) ⟨67866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum450 (mem339 Elkies28.K28Z020.datum450 hm2) ⟨67867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144960

namespace Row144961
local instance : Fact (Nat.Prime 855781) := ⟨Elkies28.K28Z020.datum451.prime⟩
noncomputable def split : SplitData 855781 where
  t0 := Elkies28.K28Z020.datum451.translatedRoot
  t1 := Elkies28.K28Z020.datum452.translatedRoot
  t2 := Elkies28.K28Z020.datum453.translatedRoot
  exponent := Elkies28.K28Z020.datum451.exponent
  root0 := Elkies28.K28Z020.datum451.root
  root1 := Elkies28.K28Z020.datum452.root
  root2 := Elkies28.K28Z020.datum453.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67868, by decide⟩ ⟨67869, by decide⟩ ⟨67870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144961) = [(67868, 2), (67869, 2), (67870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum451 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum452 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum453 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum451 (mem339 Elkies28.K28Z020.datum451 hm0) ⟨67868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum452 (mem339 Elkies28.K28Z020.datum452 hm1) ⟨67869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum453 (mem339 Elkies28.K28Z020.datum453 hm2) ⟨67870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144961

namespace Row144962
local instance : Fact (Nat.Prime 855901) := ⟨Elkies28.K28Z020.datum458.prime⟩
noncomputable def split : SplitData 855901 where
  t0 := Elkies28.K28Z020.datum458.translatedRoot
  t1 := Elkies28.K28Z020.datum459.translatedRoot
  t2 := Elkies28.K28Z020.datum460.translatedRoot
  exponent := Elkies28.K28Z020.datum458.exponent
  root0 := Elkies28.K28Z020.datum458.root
  root1 := Elkies28.K28Z020.datum459.root
  root2 := Elkies28.K28Z020.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67875, by decide⟩ ⟨67876, by decide⟩ ⟨67877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144962) = [(67875, 2), (67876, 2), (67877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum458 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum459 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum460 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum458 (mem339 Elkies28.K28Z020.datum458 hm0) ⟨67875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum459 (mem339 Elkies28.K28Z020.datum459 hm1) ⟨67876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum460 (mem339 Elkies28.K28Z020.datum460 hm2) ⟨67877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144962

namespace Row144963
local instance : Fact (Nat.Prime 856117) := ⟨Elkies28.K28Z020.datum470.prime⟩
noncomputable def split : SplitData 856117 where
  t0 := Elkies28.K28Z020.datum470.translatedRoot
  t1 := Elkies28.K28Z020.datum471.translatedRoot
  t2 := Elkies28.K28Z020.datum472.translatedRoot
  exponent := Elkies28.K28Z020.datum470.exponent
  root0 := Elkies28.K28Z020.datum470.root
  root1 := Elkies28.K28Z020.datum471.root
  root2 := Elkies28.K28Z020.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67887, by decide⟩ ⟨67888, by decide⟩ ⟨67889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144963) = [(67887, 2), (67888, 2), (67889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum470 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum471 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum472 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum470 (mem339 Elkies28.K28Z020.datum470 hm0) ⟨67887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum471 (mem339 Elkies28.K28Z020.datum471 hm1) ⟨67888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum472 (mem339 Elkies28.K28Z020.datum472 hm2) ⟨67889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144963

namespace Row144964
local instance : Fact (Nat.Prime 856133) := ⟨Elkies28.K28Z020.datum473.prime⟩
noncomputable def split : SplitData 856133 where
  t0 := Elkies28.K28Z020.datum473.translatedRoot
  t1 := Elkies28.K28Z020.datum474.translatedRoot
  t2 := Elkies28.K28Z020.datum475.translatedRoot
  exponent := Elkies28.K28Z020.datum473.exponent
  root0 := Elkies28.K28Z020.datum473.root
  root1 := Elkies28.K28Z020.datum474.root
  root2 := Elkies28.K28Z020.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67890, by decide⟩ ⟨67891, by decide⟩ ⟨67892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144964) = [(67890, 2), (67891, 2), (67892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum473 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum474 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum475 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum473 (mem339 Elkies28.K28Z020.datum473 hm0) ⟨67890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum474 (mem339 Elkies28.K28Z020.datum474 hm1) ⟨67891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum475 (mem339 Elkies28.K28Z020.datum475 hm2) ⟨67892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144964

namespace Row144965
local instance : Fact (Nat.Prime 856169) := ⟨Elkies28.K28Z020.datum479.prime⟩
noncomputable def split : SplitData 856169 where
  t0 := Elkies28.K28Z020.datum479.translatedRoot
  t1 := Elkies28.K28Z020.datum480.translatedRoot
  t2 := Elkies28.K28Z020.datum481.translatedRoot
  exponent := Elkies28.K28Z020.datum479.exponent
  root0 := Elkies28.K28Z020.datum479.root
  root1 := Elkies28.K28Z020.datum480.root
  root2 := Elkies28.K28Z020.datum481.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67896, by decide⟩ ⟨67897, by decide⟩ ⟨67898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144965) = [(67896, 2), (67897, 2), (67898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum479 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum480 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum481 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum479 (mem339 Elkies28.K28Z020.datum479 hm0) ⟨67896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum480 (mem339 Elkies28.K28Z020.datum480 hm1) ⟨67897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum481 (mem339 Elkies28.K28Z020.datum481 hm2) ⟨67898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144965

namespace Row144966
local instance : Fact (Nat.Prime 856249) := ⟨Elkies28.K28Z020.datum486.prime⟩
noncomputable def split : SplitData 856249 where
  t0 := Elkies28.K28Z020.datum486.translatedRoot
  t1 := Elkies28.K28Z020.datum487.translatedRoot
  t2 := Elkies28.K28Z020.datum488.translatedRoot
  exponent := Elkies28.K28Z020.datum486.exponent
  root0 := Elkies28.K28Z020.datum486.root
  root1 := Elkies28.K28Z020.datum487.root
  root2 := Elkies28.K28Z020.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67903, by decide⟩ ⟨67904, by decide⟩ ⟨67905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144966) = [(67903, 2), (67904, 2), (67905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum486 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum487 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum488 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum486 (mem339 Elkies28.K28Z020.datum486 hm0) ⟨67903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum487 (mem339 Elkies28.K28Z020.datum487 hm1) ⟨67904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum488 (mem339 Elkies28.K28Z020.datum488 hm2) ⟨67905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144966

namespace Row144967
local instance : Fact (Nat.Prime 856333) := ⟨Elkies28.K28Z020.datum492.prime⟩
noncomputable def split : SplitData 856333 where
  t0 := Elkies28.K28Z020.datum492.translatedRoot
  t1 := Elkies28.K28Z020.datum493.translatedRoot
  t2 := Elkies28.K28Z020.datum494.translatedRoot
  exponent := Elkies28.K28Z020.datum492.exponent
  root0 := Elkies28.K28Z020.datum492.root
  root1 := Elkies28.K28Z020.datum493.root
  root2 := Elkies28.K28Z020.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67909, by decide⟩ ⟨67910, by decide⟩ ⟨67911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144967) = [(67909, 2), (67910, 2), (67911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum492 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum493 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum494 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum492 (mem339 Elkies28.K28Z020.datum492 hm0) ⟨67909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum493 (mem339 Elkies28.K28Z020.datum493 hm1) ⟨67910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum494 (mem339 Elkies28.K28Z020.datum494 hm2) ⟨67911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144967

namespace Row144968
local instance : Fact (Nat.Prime 856381) := ⟨Elkies28.K28Z020.datum497.prime⟩
noncomputable def split : SplitData 856381 where
  t0 := Elkies28.K28Z020.datum497.translatedRoot
  t1 := Elkies28.K28Z020.datum498.translatedRoot
  t2 := Elkies28.K28Z020.datum499.translatedRoot
  exponent := Elkies28.K28Z020.datum497.exponent
  root0 := Elkies28.K28Z020.datum497.root
  root1 := Elkies28.K28Z020.datum498.root
  root2 := Elkies28.K28Z020.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67914, by decide⟩ ⟨67915, by decide⟩ ⟨67916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144968) = [(67914, 2), (67915, 2), (67916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum497 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum498 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum499 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum497 (mem339 Elkies28.K28Z020.datum497 hm0) ⟨67914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum498 (mem339 Elkies28.K28Z020.datum498 hm1) ⟨67915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum499 (mem339 Elkies28.K28Z020.datum499 hm2) ⟨67916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144968

namespace Row144969
local instance : Fact (Nat.Prime 856549) := ⟨Elkies28.K28Z020.datum511.prime⟩
noncomputable def split : SplitData 856549 where
  t0 := Elkies28.K28Z020.datum511.translatedRoot
  t1 := Elkies28.K28Z020.datum512.translatedRoot
  t2 := Elkies28.K28Z020.datum513.translatedRoot
  exponent := Elkies28.K28Z020.datum511.exponent
  root0 := Elkies28.K28Z020.datum511.root
  root1 := Elkies28.K28Z020.datum512.root
  root2 := Elkies28.K28Z020.datum513.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67928, by decide⟩ ⟨67929, by decide⟩ ⟨67930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144969) = [(67928, 2), (67929, 2), (67930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum511 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum512 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum513 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum511 (mem339 Elkies28.K28Z020.datum511 hm0) ⟨67928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum512 (mem339 Elkies28.K28Z020.datum512 hm1) ⟨67929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum513 (mem339 Elkies28.K28Z020.datum513 hm2) ⟨67930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144969

namespace Row144970
local instance : Fact (Nat.Prime 856699) := ⟨Elkies28.K28Z020.datum518.prime⟩
noncomputable def split : SplitData 856699 where
  t0 := Elkies28.K28Z020.datum518.translatedRoot
  t1 := Elkies28.K28Z020.datum519.translatedRoot
  t2 := Elkies28.K28Z020.datum520.translatedRoot
  exponent := Elkies28.K28Z020.datum518.exponent
  root0 := Elkies28.K28Z020.datum518.root
  root1 := Elkies28.K28Z020.datum519.root
  root2 := Elkies28.K28Z020.datum520.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67935, by decide⟩ ⟨67936, by decide⟩ ⟨67937, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144970) = [(67935, 2), (67936, 2), (67937, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum518 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum519 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum520 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum518 (mem339 Elkies28.K28Z020.datum518 hm0) ⟨67935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum519 (mem339 Elkies28.K28Z020.datum519 hm1) ⟨67936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum520 (mem339 Elkies28.K28Z020.datum520 hm2) ⟨67937, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144970

namespace Row144971
local instance : Fact (Nat.Prime 856717) := ⟨Elkies28.K28Z020.datum522.prime⟩
noncomputable def split : SplitData 856717 where
  t0 := Elkies28.K28Z020.datum522.translatedRoot
  t1 := Elkies28.K28Z020.datum523.translatedRoot
  t2 := Elkies28.K28Z020.datum524.translatedRoot
  exponent := Elkies28.K28Z020.datum522.exponent
  root0 := Elkies28.K28Z020.datum522.root
  root1 := Elkies28.K28Z020.datum523.root
  root2 := Elkies28.K28Z020.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67939, by decide⟩ ⟨67940, by decide⟩ ⟨67941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144971) = [(67939, 2), (67940, 2), (67941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum522 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum523 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum524 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum522 (mem339 Elkies28.K28Z020.datum522 hm0) ⟨67939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum523 (mem339 Elkies28.K28Z020.datum523 hm1) ⟨67940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum524 (mem339 Elkies28.K28Z020.datum524 hm2) ⟨67941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144971

namespace Row144972
local instance : Fact (Nat.Prime 856787) := ⟨Elkies28.K28Z020.datum527.prime⟩
noncomputable def split : SplitData 856787 where
  t0 := Elkies28.K28Z020.datum527.translatedRoot
  t1 := Elkies28.K28Z020.datum528.translatedRoot
  t2 := Elkies28.K28Z020.datum529.translatedRoot
  exponent := Elkies28.K28Z020.datum527.exponent
  root0 := Elkies28.K28Z020.datum527.root
  root1 := Elkies28.K28Z020.datum528.root
  root2 := Elkies28.K28Z020.datum529.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67944, by decide⟩ ⟨67945, by decide⟩ ⟨67946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144972) = [(67944, 2), (67945, 2), (67946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum527 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum528 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum529 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum527 (mem339 Elkies28.K28Z020.datum527 hm0) ⟨67944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum528 (mem339 Elkies28.K28Z020.datum528 hm1) ⟨67945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum529 (mem339 Elkies28.K28Z020.datum529 hm2) ⟨67946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144972

namespace Row144973
local instance : Fact (Nat.Prime 856897) := ⟨Elkies28.K28Z020.datum536.prime⟩
noncomputable def split : SplitData 856897 where
  t0 := Elkies28.K28Z020.datum536.translatedRoot
  t1 := Elkies28.K28Z020.datum537.translatedRoot
  t2 := Elkies28.K28Z020.datum538.translatedRoot
  exponent := Elkies28.K28Z020.datum536.exponent
  root0 := Elkies28.K28Z020.datum536.root
  root1 := Elkies28.K28Z020.datum537.root
  root2 := Elkies28.K28Z020.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67953, by decide⟩ ⟨67954, by decide⟩ ⟨67955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144973) = [(67953, 2), (67954, 2), (67955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum536 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum537 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum538 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum536 (mem339 Elkies28.K28Z020.datum536 hm0) ⟨67953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum537 (mem339 Elkies28.K28Z020.datum537 hm1) ⟨67954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum538 (mem339 Elkies28.K28Z020.datum538 hm2) ⟨67955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144973

namespace Row144974
local instance : Fact (Nat.Prime 857039) := ⟨Elkies28.K28Z020.datum547.prime⟩
noncomputable def split : SplitData 857039 where
  t0 := Elkies28.K28Z020.datum547.translatedRoot
  t1 := Elkies28.K28Z020.datum548.translatedRoot
  t2 := Elkies28.K28Z020.datum549.translatedRoot
  exponent := Elkies28.K28Z020.datum547.exponent
  root0 := Elkies28.K28Z020.datum547.root
  root1 := Elkies28.K28Z020.datum548.root
  root2 := Elkies28.K28Z020.datum549.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67964, by decide⟩ ⟨67965, by decide⟩ ⟨67966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144974) = [(67964, 2), (67965, 2), (67966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum547 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum548 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum549 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum547 (mem339 Elkies28.K28Z020.datum547 hm0) ⟨67964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum548 (mem339 Elkies28.K28Z020.datum548 hm1) ⟨67965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum549 (mem339 Elkies28.K28Z020.datum549 hm2) ⟨67966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144974

namespace Row144975
local instance : Fact (Nat.Prime 857333) := ⟨Elkies28.K28Z020.datum564.prime⟩
noncomputable def split : SplitData 857333 where
  t0 := Elkies28.K28Z020.datum564.translatedRoot
  t1 := Elkies28.K28Z020.datum565.translatedRoot
  t2 := Elkies28.K28Z020.datum566.translatedRoot
  exponent := Elkies28.K28Z020.datum564.exponent
  root0 := Elkies28.K28Z020.datum564.root
  root1 := Elkies28.K28Z020.datum565.root
  root2 := Elkies28.K28Z020.datum566.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67981, by decide⟩ ⟨67982, by decide⟩ ⟨67983, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144975) = [(67981, 2), (67982, 2), (67983, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum564 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum565 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum566 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum564 (mem339 Elkies28.K28Z020.datum564 hm0) ⟨67981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum565 (mem339 Elkies28.K28Z020.datum565 hm1) ⟨67982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum566 (mem339 Elkies28.K28Z020.datum566 hm2) ⟨67983, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144975

namespace Row144976
local instance : Fact (Nat.Prime 857459) := ⟨Elkies28.K28Z020.datum571.prime⟩
noncomputable def split : SplitData 857459 where
  t0 := Elkies28.K28Z020.datum571.translatedRoot
  t1 := Elkies28.K28Z020.datum572.translatedRoot
  t2 := Elkies28.K28Z020.datum573.translatedRoot
  exponent := Elkies28.K28Z020.datum571.exponent
  root0 := Elkies28.K28Z020.datum571.root
  root1 := Elkies28.K28Z020.datum572.root
  root2 := Elkies28.K28Z020.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67988, by decide⟩ ⟨67989, by decide⟩ ⟨67990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144976) = [(67988, 2), (67989, 2), (67990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum571 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum572 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum573 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum571 (mem339 Elkies28.K28Z020.datum571 hm0) ⟨67988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum572 (mem339 Elkies28.K28Z020.datum572 hm1) ⟨67989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum573 (mem339 Elkies28.K28Z020.datum573 hm2) ⟨67990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144976

namespace Row144977
local instance : Fact (Nat.Prime 857653) := ⟨Elkies28.K28Z020.datum581.prime⟩
noncomputable def split : SplitData 857653 where
  t0 := Elkies28.K28Z020.datum581.translatedRoot
  t1 := Elkies28.K28Z020.datum582.translatedRoot
  t2 := Elkies28.K28Z020.datum583.translatedRoot
  exponent := Elkies28.K28Z020.datum581.exponent
  root0 := Elkies28.K28Z020.datum581.root
  root1 := Elkies28.K28Z020.datum582.root
  root2 := Elkies28.K28Z020.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨67998, by decide⟩ ⟨67999, by decide⟩ ⟨68000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144977) = [(67998, 2), (67999, 2), (68000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum581 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum582 ∈ Elkies28.K28C339.rawData := by simp [Elkies28.K28C339.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum583 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum581 (mem339 Elkies28.K28Z020.datum581 hm0) ⟨67998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum582 (mem339 Elkies28.K28Z020.datum582 hm1) ⟨67999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum583 (mem340 Elkies28.K28Z020.datum583 hm2) ⟨68000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144977

namespace Row144978
local instance : Fact (Nat.Prime 857671) := ⟨Elkies28.K28Z020.datum584.prime⟩
noncomputable def split : SplitData 857671 where
  t0 := Elkies28.K28Z020.datum584.translatedRoot
  t1 := Elkies28.K28Z020.datum585.translatedRoot
  t2 := Elkies28.K28Z020.datum586.translatedRoot
  exponent := Elkies28.K28Z020.datum584.exponent
  root0 := Elkies28.K28Z020.datum584.root
  root1 := Elkies28.K28Z020.datum585.root
  root2 := Elkies28.K28Z020.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68001, by decide⟩ ⟨68002, by decide⟩ ⟨68003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144978) = [(68001, 2), (68002, 2), (68003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum584 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum585 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum586 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum584 (mem340 Elkies28.K28Z020.datum584 hm0) ⟨68001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum585 (mem340 Elkies28.K28Z020.datum585 hm1) ⟨68002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum586 (mem340 Elkies28.K28Z020.datum586 hm2) ⟨68003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144978

namespace Row144979
local instance : Fact (Nat.Prime 857687) := ⟨Elkies28.K28Z020.datum587.prime⟩
noncomputable def split : SplitData 857687 where
  t0 := Elkies28.K28Z020.datum587.translatedRoot
  t1 := Elkies28.K28Z020.datum588.translatedRoot
  t2 := Elkies28.K28Z020.datum589.translatedRoot
  exponent := Elkies28.K28Z020.datum587.exponent
  root0 := Elkies28.K28Z020.datum587.root
  root1 := Elkies28.K28Z020.datum588.root
  root2 := Elkies28.K28Z020.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68004, by decide⟩ ⟨68005, by decide⟩ ⟨68006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144979) = [(68004, 2), (68005, 2), (68006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum587 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum588 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum589 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum587 (mem340 Elkies28.K28Z020.datum587 hm0) ⟨68004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum588 (mem340 Elkies28.K28Z020.datum588 hm1) ⟨68005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum589 (mem340 Elkies28.K28Z020.datum589 hm2) ⟨68006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144979

namespace Row144980
local instance : Fact (Nat.Prime 857713) := ⟨Elkies28.K28Z020.datum591.prime⟩
noncomputable def split : SplitData 857713 where
  t0 := Elkies28.K28Z020.datum591.translatedRoot
  t1 := Elkies28.K28Z020.datum592.translatedRoot
  t2 := Elkies28.K28Z020.datum593.translatedRoot
  exponent := Elkies28.K28Z020.datum591.exponent
  root0 := Elkies28.K28Z020.datum591.root
  root1 := Elkies28.K28Z020.datum592.root
  root2 := Elkies28.K28Z020.datum593.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68008, by decide⟩ ⟨68009, by decide⟩ ⟨68010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144980) = [(68008, 2), (68009, 2), (68010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum591 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum592 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum593 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum591 (mem340 Elkies28.K28Z020.datum591 hm0) ⟨68008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum592 (mem340 Elkies28.K28Z020.datum592 hm1) ⟨68009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum593 (mem340 Elkies28.K28Z020.datum593 hm2) ⟨68010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144980

namespace Row144981
local instance : Fact (Nat.Prime 857873) := ⟨Elkies28.K28Z020.datum602.prime⟩
noncomputable def split : SplitData 857873 where
  t0 := Elkies28.K28Z020.datum602.translatedRoot
  t1 := Elkies28.K28Z020.datum603.translatedRoot
  t2 := Elkies28.K28Z020.datum604.translatedRoot
  exponent := Elkies28.K28Z020.datum602.exponent
  root0 := Elkies28.K28Z020.datum602.root
  root1 := Elkies28.K28Z020.datum603.root
  root2 := Elkies28.K28Z020.datum604.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68019, by decide⟩ ⟨68020, by decide⟩ ⟨68021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144981) = [(68019, 2), (68020, 2), (68021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum602 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum603 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum604 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum602 (mem340 Elkies28.K28Z020.datum602 hm0) ⟨68019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum603 (mem340 Elkies28.K28Z020.datum603 hm1) ⟨68020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum604 (mem340 Elkies28.K28Z020.datum604 hm2) ⟨68021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144981

namespace Row144982
local instance : Fact (Nat.Prime 857897) := ⟨Elkies28.K28Z020.datum605.prime⟩
noncomputable def split : SplitData 857897 where
  t0 := Elkies28.K28Z020.datum605.translatedRoot
  t1 := Elkies28.K28Z020.datum606.translatedRoot
  t2 := Elkies28.K28Z020.datum607.translatedRoot
  exponent := Elkies28.K28Z020.datum605.exponent
  root0 := Elkies28.K28Z020.datum605.root
  root1 := Elkies28.K28Z020.datum606.root
  root2 := Elkies28.K28Z020.datum607.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68022, by decide⟩ ⟨68023, by decide⟩ ⟨68024, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144982) = [(68022, 2), (68023, 2), (68024, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum605 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum606 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum607 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum605 (mem340 Elkies28.K28Z020.datum605 hm0) ⟨68022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum606 (mem340 Elkies28.K28Z020.datum606 hm1) ⟨68023, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum607 (mem340 Elkies28.K28Z020.datum607 hm2) ⟨68024, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144982

namespace Row144983
local instance : Fact (Nat.Prime 857959) := ⟨Elkies28.K28Z020.datum611.prime⟩
noncomputable def split : SplitData 857959 where
  t0 := Elkies28.K28Z020.datum611.translatedRoot
  t1 := Elkies28.K28Z020.datum612.translatedRoot
  t2 := Elkies28.K28Z020.datum613.translatedRoot
  exponent := Elkies28.K28Z020.datum611.exponent
  root0 := Elkies28.K28Z020.datum611.root
  root1 := Elkies28.K28Z020.datum612.root
  root2 := Elkies28.K28Z020.datum613.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68028, by decide⟩ ⟨68029, by decide⟩ ⟨68030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144983) = [(68028, 2), (68029, 2), (68030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum611 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum612 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum613 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum611 (mem340 Elkies28.K28Z020.datum611 hm0) ⟨68028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum612 (mem340 Elkies28.K28Z020.datum612 hm1) ⟨68029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum613 (mem340 Elkies28.K28Z020.datum613 hm2) ⟨68030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144983

namespace Row144984
local instance : Fact (Nat.Prime 858001) := ⟨Elkies28.K28Z020.datum615.prime⟩
noncomputable def split : SplitData 858001 where
  t0 := Elkies28.K28Z020.datum615.translatedRoot
  t1 := Elkies28.K28Z020.datum616.translatedRoot
  t2 := Elkies28.K28Z020.datum617.translatedRoot
  exponent := Elkies28.K28Z020.datum615.exponent
  root0 := Elkies28.K28Z020.datum615.root
  root1 := Elkies28.K28Z020.datum616.root
  root2 := Elkies28.K28Z020.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68032, by decide⟩ ⟨68033, by decide⟩ ⟨68034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144984) = [(68032, 2), (68033, 2), (68034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum615 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum616 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum617 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum615 (mem340 Elkies28.K28Z020.datum615 hm0) ⟨68032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum616 (mem340 Elkies28.K28Z020.datum616 hm1) ⟨68033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum617 (mem340 Elkies28.K28Z020.datum617 hm2) ⟨68034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144984

namespace Row144985
local instance : Fact (Nat.Prime 858103) := ⟨Elkies28.K28Z020.datum620.prime⟩
noncomputable def split : SplitData 858103 where
  t0 := Elkies28.K28Z020.datum620.translatedRoot
  t1 := Elkies28.K28Z020.datum621.translatedRoot
  t2 := Elkies28.K28Z020.datum622.translatedRoot
  exponent := Elkies28.K28Z020.datum620.exponent
  root0 := Elkies28.K28Z020.datum620.root
  root1 := Elkies28.K28Z020.datum621.root
  root2 := Elkies28.K28Z020.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68037, by decide⟩ ⟨68038, by decide⟩ ⟨68039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144985) = [(68037, 2), (68038, 2), (68039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum620 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum621 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum622 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum620 (mem340 Elkies28.K28Z020.datum620 hm0) ⟨68037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum621 (mem340 Elkies28.K28Z020.datum621 hm1) ⟨68038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum622 (mem340 Elkies28.K28Z020.datum622 hm2) ⟨68039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144985

namespace Row144986
local instance : Fact (Nat.Prime 858233) := ⟨Elkies28.K28Z020.datum629.prime⟩
noncomputable def split : SplitData 858233 where
  t0 := Elkies28.K28Z020.datum629.translatedRoot
  t1 := Elkies28.K28Z020.datum630.translatedRoot
  t2 := Elkies28.K28Z020.datum631.translatedRoot
  exponent := Elkies28.K28Z020.datum629.exponent
  root0 := Elkies28.K28Z020.datum629.root
  root1 := Elkies28.K28Z020.datum630.root
  root2 := Elkies28.K28Z020.datum631.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68046, by decide⟩ ⟨68047, by decide⟩ ⟨68048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144986) = [(68046, 2), (68047, 2), (68048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum629 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum630 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum631 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum629 (mem340 Elkies28.K28Z020.datum629 hm0) ⟨68046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum630 (mem340 Elkies28.K28Z020.datum630 hm1) ⟨68047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum631 (mem340 Elkies28.K28Z020.datum631 hm2) ⟨68048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144986

namespace Row144987
local instance : Fact (Nat.Prime 858259) := ⟨Elkies28.K28Z020.datum634.prime⟩
noncomputable def split : SplitData 858259 where
  t0 := Elkies28.K28Z020.datum634.translatedRoot
  t1 := Elkies28.K28Z020.datum635.translatedRoot
  t2 := Elkies28.K28Z020.datum636.translatedRoot
  exponent := Elkies28.K28Z020.datum634.exponent
  root0 := Elkies28.K28Z020.datum634.root
  root1 := Elkies28.K28Z020.datum635.root
  root2 := Elkies28.K28Z020.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68051, by decide⟩ ⟨68052, by decide⟩ ⟨68053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144987) = [(68051, 2), (68052, 2), (68053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum634 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum635 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum636 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum634 (mem340 Elkies28.K28Z020.datum634 hm0) ⟨68051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum635 (mem340 Elkies28.K28Z020.datum635 hm1) ⟨68052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum636 (mem340 Elkies28.K28Z020.datum636 hm2) ⟨68053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144987

namespace Row144988
local instance : Fact (Nat.Prime 858281) := ⟨Elkies28.K28Z020.datum638.prime⟩
noncomputable def split : SplitData 858281 where
  t0 := Elkies28.K28Z020.datum638.translatedRoot
  t1 := Elkies28.K28Z020.datum639.translatedRoot
  t2 := Elkies28.K28Z020.datum640.translatedRoot
  exponent := Elkies28.K28Z020.datum638.exponent
  root0 := Elkies28.K28Z020.datum638.root
  root1 := Elkies28.K28Z020.datum639.root
  root2 := Elkies28.K28Z020.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68055, by decide⟩ ⟨68056, by decide⟩ ⟨68057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144988) = [(68055, 2), (68056, 2), (68057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum638 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum639 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum640 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum638 (mem340 Elkies28.K28Z020.datum638 hm0) ⟨68055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum639 (mem340 Elkies28.K28Z020.datum639 hm1) ⟨68056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum640 (mem340 Elkies28.K28Z020.datum640 hm2) ⟨68057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144988

namespace Row144989
local instance : Fact (Nat.Prime 858311) := ⟨Elkies28.K28Z020.datum643.prime⟩
noncomputable def split : SplitData 858311 where
  t0 := Elkies28.K28Z020.datum643.translatedRoot
  t1 := Elkies28.K28Z020.datum644.translatedRoot
  t2 := Elkies28.K28Z020.datum645.translatedRoot
  exponent := Elkies28.K28Z020.datum643.exponent
  root0 := Elkies28.K28Z020.datum643.root
  root1 := Elkies28.K28Z020.datum644.root
  root2 := Elkies28.K28Z020.datum645.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68060, by decide⟩ ⟨68061, by decide⟩ ⟨68062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144989) = [(68060, 2), (68061, 2), (68062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum643 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum644 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum645 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum643 (mem340 Elkies28.K28Z020.datum643 hm0) ⟨68060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum644 (mem340 Elkies28.K28Z020.datum644 hm1) ⟨68061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum645 (mem340 Elkies28.K28Z020.datum645 hm2) ⟨68062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144989

namespace Row144990
local instance : Fact (Nat.Prime 858427) := ⟨Elkies28.K28Z020.datum648.prime⟩
noncomputable def split : SplitData 858427 where
  t0 := Elkies28.K28Z020.datum648.translatedRoot
  t1 := Elkies28.K28Z020.datum649.translatedRoot
  t2 := Elkies28.K28Z020.datum650.translatedRoot
  exponent := Elkies28.K28Z020.datum648.exponent
  root0 := Elkies28.K28Z020.datum648.root
  root1 := Elkies28.K28Z020.datum649.root
  root2 := Elkies28.K28Z020.datum650.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68065, by decide⟩ ⟨68066, by decide⟩ ⟨68067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144990) = [(68065, 2), (68066, 2), (68067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum648 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum649 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum650 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum648 (mem340 Elkies28.K28Z020.datum648 hm0) ⟨68065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum649 (mem340 Elkies28.K28Z020.datum649 hm1) ⟨68066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum650 (mem340 Elkies28.K28Z020.datum650 hm2) ⟨68067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144990

namespace Row144991
local instance : Fact (Nat.Prime 858457) := ⟨Elkies28.K28Z020.datum652.prime⟩
noncomputable def split : SplitData 858457 where
  t0 := Elkies28.K28Z020.datum652.translatedRoot
  t1 := Elkies28.K28Z020.datum653.translatedRoot
  t2 := Elkies28.K28Z020.datum654.translatedRoot
  exponent := Elkies28.K28Z020.datum652.exponent
  root0 := Elkies28.K28Z020.datum652.root
  root1 := Elkies28.K28Z020.datum653.root
  root2 := Elkies28.K28Z020.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68069, by decide⟩ ⟨68070, by decide⟩ ⟨68071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144991) = [(68069, 2), (68070, 2), (68071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum652 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum653 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum654 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum652 (mem340 Elkies28.K28Z020.datum652 hm0) ⟨68069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum653 (mem340 Elkies28.K28Z020.datum653 hm1) ⟨68070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum654 (mem340 Elkies28.K28Z020.datum654 hm2) ⟨68071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144991

namespace Row144992
local instance : Fact (Nat.Prime 858589) := ⟨Elkies28.K28Z020.datum660.prime⟩
noncomputable def split : SplitData 858589 where
  t0 := Elkies28.K28Z020.datum660.translatedRoot
  t1 := Elkies28.K28Z020.datum661.translatedRoot
  t2 := Elkies28.K28Z020.datum662.translatedRoot
  exponent := Elkies28.K28Z020.datum660.exponent
  root0 := Elkies28.K28Z020.datum660.root
  root1 := Elkies28.K28Z020.datum661.root
  root2 := Elkies28.K28Z020.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68077, by decide⟩ ⟨68078, by decide⟩ ⟨68079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144992) = [(68077, 2), (68078, 2), (68079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum660 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum661 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum662 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum660 (mem340 Elkies28.K28Z020.datum660 hm0) ⟨68077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum661 (mem340 Elkies28.K28Z020.datum661 hm1) ⟨68078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum662 (mem340 Elkies28.K28Z020.datum662 hm2) ⟨68079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144992

namespace Row144993
local instance : Fact (Nat.Prime 858691) := ⟨Elkies28.K28Z020.datum666.prime⟩
noncomputable def split : SplitData 858691 where
  t0 := Elkies28.K28Z020.datum666.translatedRoot
  t1 := Elkies28.K28Z020.datum667.translatedRoot
  t2 := Elkies28.K28Z020.datum668.translatedRoot
  exponent := Elkies28.K28Z020.datum666.exponent
  root0 := Elkies28.K28Z020.datum666.root
  root1 := Elkies28.K28Z020.datum667.root
  root2 := Elkies28.K28Z020.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68083, by decide⟩ ⟨68084, by decide⟩ ⟨68085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144993) = [(68083, 2), (68084, 2), (68085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum666 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum667 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum668 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum666 (mem340 Elkies28.K28Z020.datum666 hm0) ⟨68083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum667 (mem340 Elkies28.K28Z020.datum667 hm1) ⟨68084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum668 (mem340 Elkies28.K28Z020.datum668 hm2) ⟨68085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144993

namespace Row144994
local instance : Fact (Nat.Prime 858899) := ⟨Elkies28.K28Z020.datum675.prime⟩
noncomputable def split : SplitData 858899 where
  t0 := Elkies28.K28Z020.datum675.translatedRoot
  t1 := Elkies28.K28Z020.datum676.translatedRoot
  t2 := Elkies28.K28Z020.datum677.translatedRoot
  exponent := Elkies28.K28Z020.datum675.exponent
  root0 := Elkies28.K28Z020.datum675.root
  root1 := Elkies28.K28Z020.datum676.root
  root2 := Elkies28.K28Z020.datum677.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68092, by decide⟩ ⟨68093, by decide⟩ ⟨68094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144994) = [(68092, 2), (68093, 2), (68094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum675 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum676 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum677 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum675 (mem340 Elkies28.K28Z020.datum675 hm0) ⟨68092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum676 (mem340 Elkies28.K28Z020.datum676 hm1) ⟨68093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum677 (mem340 Elkies28.K28Z020.datum677 hm2) ⟨68094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144994

namespace Row144995
local instance : Fact (Nat.Prime 858943) := ⟨Elkies28.K28Z020.datum680.prime⟩
noncomputable def split : SplitData 858943 where
  t0 := Elkies28.K28Z020.datum680.translatedRoot
  t1 := Elkies28.K28Z020.datum681.translatedRoot
  t2 := Elkies28.K28Z020.datum682.translatedRoot
  exponent := Elkies28.K28Z020.datum680.exponent
  root0 := Elkies28.K28Z020.datum680.root
  root1 := Elkies28.K28Z020.datum681.root
  root2 := Elkies28.K28Z020.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68097, by decide⟩ ⟨68098, by decide⟩ ⟨68099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144995) = [(68097, 2), (68098, 2), (68099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum680 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum681 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum682 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum680 (mem340 Elkies28.K28Z020.datum680 hm0) ⟨68097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum681 (mem340 Elkies28.K28Z020.datum681 hm1) ⟨68098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum682 (mem340 Elkies28.K28Z020.datum682 hm2) ⟨68099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144995

namespace Row144996
local instance : Fact (Nat.Prime 859031) := ⟨Elkies28.K28Z020.datum686.prime⟩
noncomputable def split : SplitData 859031 where
  t0 := Elkies28.K28Z020.datum686.translatedRoot
  t1 := Elkies28.K28Z020.datum687.translatedRoot
  t2 := Elkies28.K28Z020.datum688.translatedRoot
  exponent := Elkies28.K28Z020.datum686.exponent
  root0 := Elkies28.K28Z020.datum686.root
  root1 := Elkies28.K28Z020.datum687.root
  root2 := Elkies28.K28Z020.datum688.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68103, by decide⟩ ⟨68104, by decide⟩ ⟨68105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144996) = [(68103, 2), (68104, 2), (68105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum686 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum687 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum688 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum686 (mem340 Elkies28.K28Z020.datum686 hm0) ⟨68103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum687 (mem340 Elkies28.K28Z020.datum687 hm1) ⟨68104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum688 (mem340 Elkies28.K28Z020.datum688 hm2) ⟨68105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144996

namespace Row144997
local instance : Fact (Nat.Prime 859049) := ⟨Elkies28.K28Z020.datum689.prime⟩
noncomputable def split : SplitData 859049 where
  t0 := Elkies28.K28Z020.datum689.translatedRoot
  t1 := Elkies28.K28Z020.datum690.translatedRoot
  t2 := Elkies28.K28Z020.datum691.translatedRoot
  exponent := Elkies28.K28Z020.datum689.exponent
  root0 := Elkies28.K28Z020.datum689.root
  root1 := Elkies28.K28Z020.datum690.root
  root2 := Elkies28.K28Z020.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68106, by decide⟩ ⟨68107, by decide⟩ ⟨68108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144997) = [(68106, 2), (68107, 2), (68108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum689 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum690 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum691 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum689 (mem340 Elkies28.K28Z020.datum689 hm0) ⟨68106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum690 (mem340 Elkies28.K28Z020.datum690 hm1) ⟨68107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum691 (mem340 Elkies28.K28Z020.datum691 hm2) ⟨68108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144997

namespace Row144998
local instance : Fact (Nat.Prime 859051) := ⟨Elkies28.K28Z020.datum692.prime⟩
noncomputable def split : SplitData 859051 where
  t0 := Elkies28.K28Z020.datum692.translatedRoot
  t1 := Elkies28.K28Z020.datum693.translatedRoot
  t2 := Elkies28.K28Z020.datum694.translatedRoot
  exponent := Elkies28.K28Z020.datum692.exponent
  root0 := Elkies28.K28Z020.datum692.root
  root1 := Elkies28.K28Z020.datum693.root
  root2 := Elkies28.K28Z020.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68109, by decide⟩ ⟨68110, by decide⟩ ⟨68111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144998) = [(68109, 2), (68110, 2), (68111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum692 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum693 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum694 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum692 (mem340 Elkies28.K28Z020.datum692 hm0) ⟨68109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum693 (mem340 Elkies28.K28Z020.datum693 hm1) ⟨68110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum694 (mem340 Elkies28.K28Z020.datum694 hm2) ⟨68111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144998

namespace Row144999
local instance : Fact (Nat.Prime 859057) := ⟨Elkies28.K28Z020.datum695.prime⟩
noncomputable def split : SplitData 859057 where
  t0 := Elkies28.K28Z020.datum695.translatedRoot
  t1 := Elkies28.K28Z020.datum696.translatedRoot
  t2 := Elkies28.K28Z020.datum697.translatedRoot
  exponent := Elkies28.K28Z020.datum695.exponent
  root0 := Elkies28.K28Z020.datum695.root
  root1 := Elkies28.K28Z020.datum696.root
  root2 := Elkies28.K28Z020.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68112, by decide⟩ ⟨68113, by decide⟩ ⟨68114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144999) = [(68112, 2), (68113, 2), (68114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum695 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum696 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum697 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum695 (mem340 Elkies28.K28Z020.datum695 hm0) ⟨68112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum696 (mem340 Elkies28.K28Z020.datum696 hm1) ⟨68113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum697 (mem340 Elkies28.K28Z020.datum697 hm2) ⟨68114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144999

namespace Row145000
local instance : Fact (Nat.Prime 859109) := ⟨Elkies28.K28Z020.datum700.prime⟩
noncomputable def split : SplitData 859109 where
  t0 := Elkies28.K28Z020.datum700.translatedRoot
  t1 := Elkies28.K28Z020.datum701.translatedRoot
  t2 := Elkies28.K28Z020.datum702.translatedRoot
  exponent := Elkies28.K28Z020.datum700.exponent
  root0 := Elkies28.K28Z020.datum700.root
  root1 := Elkies28.K28Z020.datum701.root
  root2 := Elkies28.K28Z020.datum702.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68117, by decide⟩ ⟨68118, by decide⟩ ⟨68119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145000) = [(68117, 2), (68118, 2), (68119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum700 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum701 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum702 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum700 (mem340 Elkies28.K28Z020.datum700 hm0) ⟨68117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum701 (mem340 Elkies28.K28Z020.datum701 hm1) ⟨68118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum702 (mem340 Elkies28.K28Z020.datum702 hm2) ⟨68119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145000

namespace Row145001
local instance : Fact (Nat.Prime 859213) := ⟨Elkies28.K28Z020.datum705.prime⟩
noncomputable def split : SplitData 859213 where
  t0 := Elkies28.K28Z020.datum705.translatedRoot
  t1 := Elkies28.K28Z020.datum706.translatedRoot
  t2 := Elkies28.K28Z020.datum707.translatedRoot
  exponent := Elkies28.K28Z020.datum705.exponent
  root0 := Elkies28.K28Z020.datum705.root
  root1 := Elkies28.K28Z020.datum706.root
  root2 := Elkies28.K28Z020.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68122, by decide⟩ ⟨68123, by decide⟩ ⟨68124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145001) = [(68122, 2), (68123, 2), (68124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum705 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum706 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum707 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum705 (mem340 Elkies28.K28Z020.datum705 hm0) ⟨68122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum706 (mem340 Elkies28.K28Z020.datum706 hm1) ⟨68123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum707 (mem340 Elkies28.K28Z020.datum707 hm2) ⟨68124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145001

namespace Row145002
local instance : Fact (Nat.Prime 859223) := ⟨Elkies28.K28Z020.datum708.prime⟩
noncomputable def split : SplitData 859223 where
  t0 := Elkies28.K28Z020.datum708.translatedRoot
  t1 := Elkies28.K28Z020.datum709.translatedRoot
  t2 := Elkies28.K28Z020.datum710.translatedRoot
  exponent := Elkies28.K28Z020.datum708.exponent
  root0 := Elkies28.K28Z020.datum708.root
  root1 := Elkies28.K28Z020.datum709.root
  root2 := Elkies28.K28Z020.datum710.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68125, by decide⟩ ⟨68126, by decide⟩ ⟨68127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145002) = [(68125, 2), (68126, 2), (68127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum708 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum709 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum710 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum708 (mem340 Elkies28.K28Z020.datum708 hm0) ⟨68125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum709 (mem340 Elkies28.K28Z020.datum709 hm1) ⟨68126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum710 (mem340 Elkies28.K28Z020.datum710 hm2) ⟨68127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145002

namespace Row145003
local instance : Fact (Nat.Prime 859493) := ⟨Elkies28.K28Z020.datum725.prime⟩
noncomputable def split : SplitData 859493 where
  t0 := Elkies28.K28Z020.datum725.translatedRoot
  t1 := Elkies28.K28Z020.datum726.translatedRoot
  t2 := Elkies28.K28Z020.datum727.translatedRoot
  exponent := Elkies28.K28Z020.datum725.exponent
  root0 := Elkies28.K28Z020.datum725.root
  root1 := Elkies28.K28Z020.datum726.root
  root2 := Elkies28.K28Z020.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68142, by decide⟩ ⟨68143, by decide⟩ ⟨68144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145003) = [(68142, 2), (68143, 2), (68144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum725 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum726 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum727 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum725 (mem340 Elkies28.K28Z020.datum725 hm0) ⟨68142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum726 (mem340 Elkies28.K28Z020.datum726 hm1) ⟨68143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum727 (mem340 Elkies28.K28Z020.datum727 hm2) ⟨68144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145003

namespace Row145004
local instance : Fact (Nat.Prime 859553) := ⟨Elkies28.K28Z020.datum729.prime⟩
noncomputable def split : SplitData 859553 where
  t0 := Elkies28.K28Z020.datum729.translatedRoot
  t1 := Elkies28.K28Z020.datum730.translatedRoot
  t2 := Elkies28.K28Z020.datum731.translatedRoot
  exponent := Elkies28.K28Z020.datum729.exponent
  root0 := Elkies28.K28Z020.datum729.root
  root1 := Elkies28.K28Z020.datum730.root
  root2 := Elkies28.K28Z020.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68146, by decide⟩ ⟨68147, by decide⟩ ⟨68148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145004) = [(68146, 2), (68147, 2), (68148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum729 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum730 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum731 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum729 (mem340 Elkies28.K28Z020.datum729 hm0) ⟨68146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum730 (mem340 Elkies28.K28Z020.datum730 hm1) ⟨68147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum731 (mem340 Elkies28.K28Z020.datum731 hm2) ⟨68148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145004

namespace Row145005
local instance : Fact (Nat.Prime 859561) := ⟨Elkies28.K28Z020.datum733.prime⟩
noncomputable def split : SplitData 859561 where
  t0 := Elkies28.K28Z020.datum733.translatedRoot
  t1 := Elkies28.K28Z020.datum734.translatedRoot
  t2 := Elkies28.K28Z020.datum735.translatedRoot
  exponent := Elkies28.K28Z020.datum733.exponent
  root0 := Elkies28.K28Z020.datum733.root
  root1 := Elkies28.K28Z020.datum734.root
  root2 := Elkies28.K28Z020.datum735.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68150, by decide⟩ ⟨68151, by decide⟩ ⟨68152, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145005) = [(68150, 2), (68151, 2), (68152, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum733 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum734 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum735 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum733 (mem340 Elkies28.K28Z020.datum733 hm0) ⟨68150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum734 (mem340 Elkies28.K28Z020.datum734 hm1) ⟨68151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum735 (mem340 Elkies28.K28Z020.datum735 hm2) ⟨68152, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145005

namespace Row145006
local instance : Fact (Nat.Prime 859669) := ⟨Elkies28.K28Z020.datum740.prime⟩
noncomputable def split : SplitData 859669 where
  t0 := Elkies28.K28Z020.datum740.translatedRoot
  t1 := Elkies28.K28Z020.datum741.translatedRoot
  t2 := Elkies28.K28Z020.datum742.translatedRoot
  exponent := Elkies28.K28Z020.datum740.exponent
  root0 := Elkies28.K28Z020.datum740.root
  root1 := Elkies28.K28Z020.datum741.root
  root2 := Elkies28.K28Z020.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68157, by decide⟩ ⟨68158, by decide⟩ ⟨68159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145006) = [(68157, 2), (68158, 2), (68159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum740 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum741 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum742 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum740 (mem340 Elkies28.K28Z020.datum740 hm0) ⟨68157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum741 (mem340 Elkies28.K28Z020.datum741 hm1) ⟨68158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum742 (mem340 Elkies28.K28Z020.datum742 hm2) ⟨68159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145006

namespace Row145007
local instance : Fact (Nat.Prime 860077) := ⟨Elkies28.K28Z020.datum758.prime⟩
noncomputable def split : SplitData 860077 where
  t0 := Elkies28.K28Z020.datum758.translatedRoot
  t1 := Elkies28.K28Z020.datum759.translatedRoot
  t2 := Elkies28.K28Z020.datum760.translatedRoot
  exponent := Elkies28.K28Z020.datum758.exponent
  root0 := Elkies28.K28Z020.datum758.root
  root1 := Elkies28.K28Z020.datum759.root
  root2 := Elkies28.K28Z020.datum760.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68175, by decide⟩ ⟨68176, by decide⟩ ⟨68177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145007) = [(68175, 2), (68176, 2), (68177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum758 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum759 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum760 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum758 (mem340 Elkies28.K28Z020.datum758 hm0) ⟨68175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum759 (mem340 Elkies28.K28Z020.datum759 hm1) ⟨68176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum760 (mem340 Elkies28.K28Z020.datum760 hm2) ⟨68177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145007

namespace Row145008
local instance : Fact (Nat.Prime 860357) := ⟨Elkies28.K28Z020.datum768.prime⟩
noncomputable def split : SplitData 860357 where
  t0 := Elkies28.K28Z020.datum768.translatedRoot
  t1 := Elkies28.K28Z020.datum769.translatedRoot
  t2 := Elkies28.K28Z020.datum770.translatedRoot
  exponent := Elkies28.K28Z020.datum768.exponent
  root0 := Elkies28.K28Z020.datum768.root
  root1 := Elkies28.K28Z020.datum769.root
  root2 := Elkies28.K28Z020.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68185, by decide⟩ ⟨68186, by decide⟩ ⟨68187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145008) = [(68185, 2), (68186, 2), (68187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum768 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum769 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum770 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum768 (mem340 Elkies28.K28Z020.datum768 hm0) ⟨68185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum769 (mem340 Elkies28.K28Z020.datum769 hm1) ⟨68186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum770 (mem340 Elkies28.K28Z020.datum770 hm2) ⟨68187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145008

namespace Row145009
local instance : Fact (Nat.Prime 860441) := ⟨Elkies28.K28Z020.datum777.prime⟩
noncomputable def split : SplitData 860441 where
  t0 := Elkies28.K28Z020.datum777.translatedRoot
  t1 := Elkies28.K28Z020.datum778.translatedRoot
  t2 := Elkies28.K28Z020.datum779.translatedRoot
  exponent := Elkies28.K28Z020.datum777.exponent
  root0 := Elkies28.K28Z020.datum777.root
  root1 := Elkies28.K28Z020.datum778.root
  root2 := Elkies28.K28Z020.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68194, by decide⟩ ⟨68195, by decide⟩ ⟨68196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145009) = [(68194, 2), (68195, 2), (68196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum777 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum778 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum779 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum777 (mem340 Elkies28.K28Z020.datum777 hm0) ⟨68194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum778 (mem340 Elkies28.K28Z020.datum778 hm1) ⟨68195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum779 (mem340 Elkies28.K28Z020.datum779 hm2) ⟨68196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145009

namespace Row145010
local instance : Fact (Nat.Prime 860479) := ⟨Elkies28.K28Z020.datum780.prime⟩
noncomputable def split : SplitData 860479 where
  t0 := Elkies28.K28Z020.datum780.translatedRoot
  t1 := Elkies28.K28Z020.datum781.translatedRoot
  t2 := Elkies28.K28Z020.datum782.translatedRoot
  exponent := Elkies28.K28Z020.datum780.exponent
  root0 := Elkies28.K28Z020.datum780.root
  root1 := Elkies28.K28Z020.datum781.root
  root2 := Elkies28.K28Z020.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68197, by decide⟩ ⟨68198, by decide⟩ ⟨68199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145010) = [(68197, 2), (68198, 2), (68199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum780 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum781 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum782 ∈ Elkies28.K28C340.rawData := by simp [Elkies28.K28C340.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum780 (mem340 Elkies28.K28Z020.datum780 hm0) ⟨68197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum781 (mem340 Elkies28.K28Z020.datum781 hm1) ⟨68198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum782 (mem340 Elkies28.K28Z020.datum782 hm2) ⟨68199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145010

namespace Row145011
local instance : Fact (Nat.Prime 860543) := ⟨Elkies28.K28Z020.datum786.prime⟩
noncomputable def split : SplitData 860543 where
  t0 := Elkies28.K28Z020.datum786.translatedRoot
  t1 := Elkies28.K28Z020.datum787.translatedRoot
  t2 := Elkies28.K28Z020.datum788.translatedRoot
  exponent := Elkies28.K28Z020.datum786.exponent
  root0 := Elkies28.K28Z020.datum786.root
  root1 := Elkies28.K28Z020.datum787.root
  root2 := Elkies28.K28Z020.datum788.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68203, by decide⟩ ⟨68204, by decide⟩ ⟨68205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145011) = [(68203, 2), (68204, 2), (68205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum786 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum787 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum788 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum786 (mem341 Elkies28.K28Z020.datum786 hm0) ⟨68203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum787 (mem341 Elkies28.K28Z020.datum787 hm1) ⟨68204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum788 (mem341 Elkies28.K28Z020.datum788 hm2) ⟨68205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145011

namespace Row145012
local instance : Fact (Nat.Prime 860569) := ⟨Elkies28.K28Z020.datum789.prime⟩
noncomputable def split : SplitData 860569 where
  t0 := Elkies28.K28Z020.datum789.translatedRoot
  t1 := Elkies28.K28Z020.datum790.translatedRoot
  t2 := Elkies28.K28Z020.datum791.translatedRoot
  exponent := Elkies28.K28Z020.datum789.exponent
  root0 := Elkies28.K28Z020.datum789.root
  root1 := Elkies28.K28Z020.datum790.root
  root2 := Elkies28.K28Z020.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68206, by decide⟩ ⟨68207, by decide⟩ ⟨68208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145012) = [(68206, 2), (68207, 2), (68208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum789 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum790 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum791 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum789 (mem341 Elkies28.K28Z020.datum789 hm0) ⟨68206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum790 (mem341 Elkies28.K28Z020.datum790 hm1) ⟨68207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum791 (mem341 Elkies28.K28Z020.datum791 hm2) ⟨68208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145012

namespace Row145013
local instance : Fact (Nat.Prime 860579) := ⟨Elkies28.K28Z020.datum792.prime⟩
noncomputable def split : SplitData 860579 where
  t0 := Elkies28.K28Z020.datum792.translatedRoot
  t1 := Elkies28.K28Z020.datum793.translatedRoot
  t2 := Elkies28.K28Z020.datum794.translatedRoot
  exponent := Elkies28.K28Z020.datum792.exponent
  root0 := Elkies28.K28Z020.datum792.root
  root1 := Elkies28.K28Z020.datum793.root
  root2 := Elkies28.K28Z020.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68209, by decide⟩ ⟨68210, by decide⟩ ⟨68211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145013) = [(68209, 2), (68210, 2), (68211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum792 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum793 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum794 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum792 (mem341 Elkies28.K28Z020.datum792 hm0) ⟨68209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum793 (mem341 Elkies28.K28Z020.datum793 hm1) ⟨68210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum794 (mem341 Elkies28.K28Z020.datum794 hm2) ⟨68211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145013

namespace Row145014
local instance : Fact (Nat.Prime 860593) := ⟨Elkies28.K28Z020.datum796.prime⟩
noncomputable def split : SplitData 860593 where
  t0 := Elkies28.K28Z020.datum796.translatedRoot
  t1 := Elkies28.K28Z020.datum797.translatedRoot
  t2 := Elkies28.K28Z020.datum798.translatedRoot
  exponent := Elkies28.K28Z020.datum796.exponent
  root0 := Elkies28.K28Z020.datum796.root
  root1 := Elkies28.K28Z020.datum797.root
  root2 := Elkies28.K28Z020.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68213, by decide⟩ ⟨68214, by decide⟩ ⟨68215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145014) = [(68213, 2), (68214, 2), (68215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum796 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum797 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum798 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum796 (mem341 Elkies28.K28Z020.datum796 hm0) ⟨68213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum797 (mem341 Elkies28.K28Z020.datum797 hm1) ⟨68214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum798 (mem341 Elkies28.K28Z020.datum798 hm2) ⟨68215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145014

namespace Row145015
local instance : Fact (Nat.Prime 860599) := ⟨Elkies28.K28Z020.datum799.prime⟩
noncomputable def split : SplitData 860599 where
  t0 := Elkies28.K28Z020.datum799.translatedRoot
  t1 := Elkies28.K28Z020.datum800.translatedRoot
  t2 := Elkies28.K28Z020.datum801.translatedRoot
  exponent := Elkies28.K28Z020.datum799.exponent
  root0 := Elkies28.K28Z020.datum799.root
  root1 := Elkies28.K28Z020.datum800.root
  root2 := Elkies28.K28Z020.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68216, by decide⟩ ⟨68217, by decide⟩ ⟨68218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145015) = [(68216, 2), (68217, 2), (68218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum799 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum800 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum801 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum799 (mem341 Elkies28.K28Z020.datum799 hm0) ⟨68216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum800 (mem341 Elkies28.K28Z020.datum800 hm1) ⟨68217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum801 (mem341 Elkies28.K28Z020.datum801 hm2) ⟨68218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145015

namespace Row145016
local instance : Fact (Nat.Prime 860689) := ⟨Elkies28.K28Z020.datum805.prime⟩
noncomputable def split : SplitData 860689 where
  t0 := Elkies28.K28Z020.datum805.translatedRoot
  t1 := Elkies28.K28Z020.datum806.translatedRoot
  t2 := Elkies28.K28Z020.datum807.translatedRoot
  exponent := Elkies28.K28Z020.datum805.exponent
  root0 := Elkies28.K28Z020.datum805.root
  root1 := Elkies28.K28Z020.datum806.root
  root2 := Elkies28.K28Z020.datum807.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68222, by decide⟩ ⟨68223, by decide⟩ ⟨68224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145016) = [(68222, 2), (68223, 2), (68224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum805 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum806 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum807 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum805 (mem341 Elkies28.K28Z020.datum805 hm0) ⟨68222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum806 (mem341 Elkies28.K28Z020.datum806 hm1) ⟨68223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum807 (mem341 Elkies28.K28Z020.datum807 hm2) ⟨68224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145016

namespace Row145017
local instance : Fact (Nat.Prime 860887) := ⟨Elkies28.K28Z020.datum816.prime⟩
noncomputable def split : SplitData 860887 where
  t0 := Elkies28.K28Z020.datum816.translatedRoot
  t1 := Elkies28.K28Z020.datum817.translatedRoot
  t2 := Elkies28.K28Z020.datum818.translatedRoot
  exponent := Elkies28.K28Z020.datum816.exponent
  root0 := Elkies28.K28Z020.datum816.root
  root1 := Elkies28.K28Z020.datum817.root
  root2 := Elkies28.K28Z020.datum818.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68233, by decide⟩ ⟨68234, by decide⟩ ⟨68235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145017) = [(68233, 2), (68234, 2), (68235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum816 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum817 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum818 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum816 (mem341 Elkies28.K28Z020.datum816 hm0) ⟨68233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum817 (mem341 Elkies28.K28Z020.datum817 hm1) ⟨68234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum818 (mem341 Elkies28.K28Z020.datum818 hm2) ⟨68235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145017

namespace Row145018
local instance : Fact (Nat.Prime 860911) := ⟨Elkies28.K28Z020.datum820.prime⟩
noncomputable def split : SplitData 860911 where
  t0 := Elkies28.K28Z020.datum820.translatedRoot
  t1 := Elkies28.K28Z020.datum821.translatedRoot
  t2 := Elkies28.K28Z020.datum822.translatedRoot
  exponent := Elkies28.K28Z020.datum820.exponent
  root0 := Elkies28.K28Z020.datum820.root
  root1 := Elkies28.K28Z020.datum821.root
  root2 := Elkies28.K28Z020.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68237, by decide⟩ ⟨68238, by decide⟩ ⟨68239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145018) = [(68237, 2), (68238, 2), (68239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum820 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum821 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum822 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum820 (mem341 Elkies28.K28Z020.datum820 hm0) ⟨68237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum821 (mem341 Elkies28.K28Z020.datum821 hm1) ⟨68238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum822 (mem341 Elkies28.K28Z020.datum822 hm2) ⟨68239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145018

namespace Row145019
local instance : Fact (Nat.Prime 860929) := ⟨Elkies28.K28Z020.datum823.prime⟩
noncomputable def split : SplitData 860929 where
  t0 := Elkies28.K28Z020.datum823.translatedRoot
  t1 := Elkies28.K28Z020.datum824.translatedRoot
  t2 := Elkies28.K28Z020.datum825.translatedRoot
  exponent := Elkies28.K28Z020.datum823.exponent
  root0 := Elkies28.K28Z020.datum823.root
  root1 := Elkies28.K28Z020.datum824.root
  root2 := Elkies28.K28Z020.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68240, by decide⟩ ⟨68241, by decide⟩ ⟨68242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145019) = [(68240, 2), (68241, 2), (68242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum823 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum824 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum825 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum823 (mem341 Elkies28.K28Z020.datum823 hm0) ⟨68240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum824 (mem341 Elkies28.K28Z020.datum824 hm1) ⟨68241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum825 (mem341 Elkies28.K28Z020.datum825 hm2) ⟨68242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145019

namespace Row145020
local instance : Fact (Nat.Prime 861031) := ⟨Elkies28.K28Z020.datum832.prime⟩
noncomputable def split : SplitData 861031 where
  t0 := Elkies28.K28Z020.datum832.translatedRoot
  t1 := Elkies28.K28Z020.datum833.translatedRoot
  t2 := Elkies28.K28Z020.datum834.translatedRoot
  exponent := Elkies28.K28Z020.datum832.exponent
  root0 := Elkies28.K28Z020.datum832.root
  root1 := Elkies28.K28Z020.datum833.root
  root2 := Elkies28.K28Z020.datum834.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68249, by decide⟩ ⟨68250, by decide⟩ ⟨68251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145020) = [(68249, 2), (68250, 2), (68251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum832 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum833 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum834 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum832 (mem341 Elkies28.K28Z020.datum832 hm0) ⟨68249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum833 (mem341 Elkies28.K28Z020.datum833 hm1) ⟨68250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum834 (mem341 Elkies28.K28Z020.datum834 hm2) ⟨68251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145020

namespace Row145021
local instance : Fact (Nat.Prime 861043) := ⟨Elkies28.K28Z020.datum835.prime⟩
noncomputable def split : SplitData 861043 where
  t0 := Elkies28.K28Z020.datum835.translatedRoot
  t1 := Elkies28.K28Z020.datum836.translatedRoot
  t2 := Elkies28.K28Z020.datum837.translatedRoot
  exponent := Elkies28.K28Z020.datum835.exponent
  root0 := Elkies28.K28Z020.datum835.root
  root1 := Elkies28.K28Z020.datum836.root
  root2 := Elkies28.K28Z020.datum837.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68252, by decide⟩ ⟨68253, by decide⟩ ⟨68254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145021) = [(68252, 2), (68253, 2), (68254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum835 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum836 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum837 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum835 (mem341 Elkies28.K28Z020.datum835 hm0) ⟨68252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum836 (mem341 Elkies28.K28Z020.datum836 hm1) ⟨68253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum837 (mem341 Elkies28.K28Z020.datum837 hm2) ⟨68254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145021

namespace Row145022
local instance : Fact (Nat.Prime 861079) := ⟨Elkies28.K28Z020.datum840.prime⟩
noncomputable def split : SplitData 861079 where
  t0 := Elkies28.K28Z020.datum840.translatedRoot
  t1 := Elkies28.K28Z020.datum841.translatedRoot
  t2 := Elkies28.K28Z020.datum842.translatedRoot
  exponent := Elkies28.K28Z020.datum840.exponent
  root0 := Elkies28.K28Z020.datum840.root
  root1 := Elkies28.K28Z020.datum841.root
  root2 := Elkies28.K28Z020.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68257, by decide⟩ ⟨68258, by decide⟩ ⟨68259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145022) = [(68257, 2), (68258, 2), (68259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum840 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum841 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum842 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum840 (mem341 Elkies28.K28Z020.datum840 hm0) ⟨68257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum841 (mem341 Elkies28.K28Z020.datum841 hm1) ⟨68258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum842 (mem341 Elkies28.K28Z020.datum842 hm2) ⟨68259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145022

namespace Row145023
local instance : Fact (Nat.Prime 861083) := ⟨Elkies28.K28Z020.datum843.prime⟩
noncomputable def split : SplitData 861083 where
  t0 := Elkies28.K28Z020.datum843.translatedRoot
  t1 := Elkies28.K28Z020.datum844.translatedRoot
  t2 := Elkies28.K28Z020.datum845.translatedRoot
  exponent := Elkies28.K28Z020.datum843.exponent
  root0 := Elkies28.K28Z020.datum843.root
  root1 := Elkies28.K28Z020.datum844.root
  root2 := Elkies28.K28Z020.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68260, by decide⟩ ⟨68261, by decide⟩ ⟨68262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145023) = [(68260, 2), (68261, 2), (68262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum843 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum844 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum845 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum843 (mem341 Elkies28.K28Z020.datum843 hm0) ⟨68260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum844 (mem341 Elkies28.K28Z020.datum844 hm1) ⟨68261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum845 (mem341 Elkies28.K28Z020.datum845 hm2) ⟨68262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145023

namespace Row145024
local instance : Fact (Nat.Prime 861121) := ⟨Elkies28.K28Z020.datum847.prime⟩
noncomputable def split : SplitData 861121 where
  t0 := Elkies28.K28Z020.datum847.translatedRoot
  t1 := Elkies28.K28Z020.datum848.translatedRoot
  t2 := Elkies28.K28Z020.datum849.translatedRoot
  exponent := Elkies28.K28Z020.datum847.exponent
  root0 := Elkies28.K28Z020.datum847.root
  root1 := Elkies28.K28Z020.datum848.root
  root2 := Elkies28.K28Z020.datum849.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68264, by decide⟩ ⟨68265, by decide⟩ ⟨68266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145024) = [(68264, 2), (68265, 2), (68266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum847 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum848 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum849 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum847 (mem341 Elkies28.K28Z020.datum847 hm0) ⟨68264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum848 (mem341 Elkies28.K28Z020.datum848 hm1) ⟨68265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum849 (mem341 Elkies28.K28Z020.datum849 hm2) ⟨68266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145024

namespace Row145025
local instance : Fact (Nat.Prime 861293) := ⟨Elkies28.K28Z020.datum856.prime⟩
noncomputable def split : SplitData 861293 where
  t0 := Elkies28.K28Z020.datum856.translatedRoot
  t1 := Elkies28.K28Z020.datum857.translatedRoot
  t2 := Elkies28.K28Z020.datum858.translatedRoot
  exponent := Elkies28.K28Z020.datum856.exponent
  root0 := Elkies28.K28Z020.datum856.root
  root1 := Elkies28.K28Z020.datum857.root
  root2 := Elkies28.K28Z020.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68273, by decide⟩ ⟨68274, by decide⟩ ⟨68275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145025) = [(68273, 2), (68274, 2), (68275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum857 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum858 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum856 (mem341 Elkies28.K28Z020.datum856 hm0) ⟨68273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum857 (mem341 Elkies28.K28Z020.datum857 hm1) ⟨68274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum858 (mem341 Elkies28.K28Z020.datum858 hm2) ⟨68275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145025

namespace Row145026
local instance : Fact (Nat.Prime 861317) := ⟨Elkies28.K28Z020.datum860.prime⟩
noncomputable def split : SplitData 861317 where
  t0 := Elkies28.K28Z020.datum860.translatedRoot
  t1 := Elkies28.K28Z020.datum861.translatedRoot
  t2 := Elkies28.K28Z020.datum862.translatedRoot
  exponent := Elkies28.K28Z020.datum860.exponent
  root0 := Elkies28.K28Z020.datum860.root
  root1 := Elkies28.K28Z020.datum861.root
  root2 := Elkies28.K28Z020.datum862.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68277, by decide⟩ ⟨68278, by decide⟩ ⟨68279, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145026) = [(68277, 2), (68278, 2), (68279, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum860 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum861 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum862 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum860 (mem341 Elkies28.K28Z020.datum860 hm0) ⟨68277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum861 (mem341 Elkies28.K28Z020.datum861 hm1) ⟨68278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum862 (mem341 Elkies28.K28Z020.datum862 hm2) ⟨68279, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145026

namespace Row145027
local instance : Fact (Nat.Prime 861547) := ⟨Elkies28.K28Z020.datum871.prime⟩
noncomputable def split : SplitData 861547 where
  t0 := Elkies28.K28Z020.datum871.translatedRoot
  t1 := Elkies28.K28Z020.datum872.translatedRoot
  t2 := Elkies28.K28Z020.datum873.translatedRoot
  exponent := Elkies28.K28Z020.datum871.exponent
  root0 := Elkies28.K28Z020.datum871.root
  root1 := Elkies28.K28Z020.datum872.root
  root2 := Elkies28.K28Z020.datum873.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68288, by decide⟩ ⟨68289, by decide⟩ ⟨68290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145027) = [(68288, 2), (68289, 2), (68290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum871 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum872 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum873 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum871 (mem341 Elkies28.K28Z020.datum871 hm0) ⟨68288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum872 (mem341 Elkies28.K28Z020.datum872 hm1) ⟨68289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum873 (mem341 Elkies28.K28Z020.datum873 hm2) ⟨68290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145027

namespace Row145028
local instance : Fact (Nat.Prime 861739) := ⟨Elkies28.K28Z020.datum883.prime⟩
noncomputable def split : SplitData 861739 where
  t0 := Elkies28.K28Z020.datum883.translatedRoot
  t1 := Elkies28.K28Z020.datum884.translatedRoot
  t2 := Elkies28.K28Z020.datum885.translatedRoot
  exponent := Elkies28.K28Z020.datum883.exponent
  root0 := Elkies28.K28Z020.datum883.root
  root1 := Elkies28.K28Z020.datum884.root
  root2 := Elkies28.K28Z020.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68300, by decide⟩ ⟨68301, by decide⟩ ⟨68302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145028) = [(68300, 2), (68301, 2), (68302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum883 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum884 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum885 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum883 (mem341 Elkies28.K28Z020.datum883 hm0) ⟨68300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum884 (mem341 Elkies28.K28Z020.datum884 hm1) ⟨68301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum885 (mem341 Elkies28.K28Z020.datum885 hm2) ⟨68302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145028

namespace Row145029
local instance : Fact (Nat.Prime 861901) := ⟨Elkies28.K28Z020.datum895.prime⟩
noncomputable def split : SplitData 861901 where
  t0 := Elkies28.K28Z020.datum895.translatedRoot
  t1 := Elkies28.K28Z020.datum896.translatedRoot
  t2 := Elkies28.K28Z020.datum897.translatedRoot
  exponent := Elkies28.K28Z020.datum895.exponent
  root0 := Elkies28.K28Z020.datum895.root
  root1 := Elkies28.K28Z020.datum896.root
  root2 := Elkies28.K28Z020.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68312, by decide⟩ ⟨68313, by decide⟩ ⟨68314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145029) = [(68312, 2), (68313, 2), (68314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum895 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum896 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum897 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum895 (mem341 Elkies28.K28Z020.datum895 hm0) ⟨68312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum896 (mem341 Elkies28.K28Z020.datum896 hm1) ⟨68313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum897 (mem341 Elkies28.K28Z020.datum897 hm2) ⟨68314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145029

namespace Row145030
local instance : Fact (Nat.Prime 861941) := ⟨Elkies28.K28Z020.datum901.prime⟩
noncomputable def split : SplitData 861941 where
  t0 := Elkies28.K28Z020.datum901.translatedRoot
  t1 := Elkies28.K28Z020.datum902.translatedRoot
  t2 := Elkies28.K28Z020.datum903.translatedRoot
  exponent := Elkies28.K28Z020.datum901.exponent
  root0 := Elkies28.K28Z020.datum901.root
  root1 := Elkies28.K28Z020.datum902.root
  root2 := Elkies28.K28Z020.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68318, by decide⟩ ⟨68319, by decide⟩ ⟨68320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145030) = [(68318, 2), (68319, 2), (68320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum901 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum902 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum903 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum901 (mem341 Elkies28.K28Z020.datum901 hm0) ⟨68318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum902 (mem341 Elkies28.K28Z020.datum902 hm1) ⟨68319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum903 (mem341 Elkies28.K28Z020.datum903 hm2) ⟨68320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145030

namespace Row145031
local instance : Fact (Nat.Prime 862013) := ⟨Elkies28.K28Z020.datum909.prime⟩
noncomputable def split : SplitData 862013 where
  t0 := Elkies28.K28Z020.datum909.translatedRoot
  t1 := Elkies28.K28Z020.datum910.translatedRoot
  t2 := Elkies28.K28Z020.datum911.translatedRoot
  exponent := Elkies28.K28Z020.datum909.exponent
  root0 := Elkies28.K28Z020.datum909.root
  root1 := Elkies28.K28Z020.datum910.root
  root2 := Elkies28.K28Z020.datum911.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68326, by decide⟩ ⟨68327, by decide⟩ ⟨68328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145031) = [(68326, 2), (68327, 2), (68328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum909 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum910 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum911 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum909 (mem341 Elkies28.K28Z020.datum909 hm0) ⟨68326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum910 (mem341 Elkies28.K28Z020.datum910 hm1) ⟨68327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum911 (mem341 Elkies28.K28Z020.datum911 hm2) ⟨68328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145031

namespace Row145032
local instance : Fact (Nat.Prime 862123) := ⟨Elkies28.K28Z020.datum915.prime⟩
noncomputable def split : SplitData 862123 where
  t0 := Elkies28.K28Z020.datum915.translatedRoot
  t1 := Elkies28.K28Z020.datum916.translatedRoot
  t2 := Elkies28.K28Z020.datum917.translatedRoot
  exponent := Elkies28.K28Z020.datum915.exponent
  root0 := Elkies28.K28Z020.datum915.root
  root1 := Elkies28.K28Z020.datum916.root
  root2 := Elkies28.K28Z020.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68332, by decide⟩ ⟨68333, by decide⟩ ⟨68334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145032) = [(68332, 2), (68333, 2), (68334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum915 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum916 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum917 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum915 (mem341 Elkies28.K28Z020.datum915 hm0) ⟨68332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum916 (mem341 Elkies28.K28Z020.datum916 hm1) ⟨68333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum917 (mem341 Elkies28.K28Z020.datum917 hm2) ⟨68334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145032

namespace Row145033
local instance : Fact (Nat.Prime 862129) := ⟨Elkies28.K28Z020.datum918.prime⟩
noncomputable def split : SplitData 862129 where
  t0 := Elkies28.K28Z020.datum918.translatedRoot
  t1 := Elkies28.K28Z020.datum919.translatedRoot
  t2 := Elkies28.K28Z020.datum920.translatedRoot
  exponent := Elkies28.K28Z020.datum918.exponent
  root0 := Elkies28.K28Z020.datum918.root
  root1 := Elkies28.K28Z020.datum919.root
  root2 := Elkies28.K28Z020.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68335, by decide⟩ ⟨68336, by decide⟩ ⟨68337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145033) = [(68335, 2), (68336, 2), (68337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum918 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum919 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum920 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum918 (mem341 Elkies28.K28Z020.datum918 hm0) ⟨68335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum919 (mem341 Elkies28.K28Z020.datum919 hm1) ⟨68336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum920 (mem341 Elkies28.K28Z020.datum920 hm2) ⟨68337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145033

namespace Row145034
local instance : Fact (Nat.Prime 862181) := ⟨Elkies28.K28Z020.datum923.prime⟩
noncomputable def split : SplitData 862181 where
  t0 := Elkies28.K28Z020.datum923.translatedRoot
  t1 := Elkies28.K28Z020.datum924.translatedRoot
  t2 := Elkies28.K28Z020.datum925.translatedRoot
  exponent := Elkies28.K28Z020.datum923.exponent
  root0 := Elkies28.K28Z020.datum923.root
  root1 := Elkies28.K28Z020.datum924.root
  root2 := Elkies28.K28Z020.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68340, by decide⟩ ⟨68341, by decide⟩ ⟨68342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145034) = [(68340, 2), (68341, 2), (68342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum923 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum924 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum925 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum923 (mem341 Elkies28.K28Z020.datum923 hm0) ⟨68340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum924 (mem341 Elkies28.K28Z020.datum924 hm1) ⟨68341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum925 (mem341 Elkies28.K28Z020.datum925 hm2) ⟨68342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145034

namespace Row145035
local instance : Fact (Nat.Prime 862319) := ⟨Elkies28.K28Z020.datum933.prime⟩
noncomputable def split : SplitData 862319 where
  t0 := Elkies28.K28Z020.datum933.translatedRoot
  t1 := Elkies28.K28Z020.datum934.translatedRoot
  t2 := Elkies28.K28Z020.datum935.translatedRoot
  exponent := Elkies28.K28Z020.datum933.exponent
  root0 := Elkies28.K28Z020.datum933.root
  root1 := Elkies28.K28Z020.datum934.root
  root2 := Elkies28.K28Z020.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68350, by decide⟩ ⟨68351, by decide⟩ ⟨68352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145035) = [(68350, 2), (68351, 2), (68352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum933 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum934 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum935 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum933 (mem341 Elkies28.K28Z020.datum933 hm0) ⟨68350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum934 (mem341 Elkies28.K28Z020.datum934 hm1) ⟨68351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum935 (mem341 Elkies28.K28Z020.datum935 hm2) ⟨68352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145035

namespace Row145036
local instance : Fact (Nat.Prime 862331) := ⟨Elkies28.K28Z020.datum936.prime⟩
noncomputable def split : SplitData 862331 where
  t0 := Elkies28.K28Z020.datum936.translatedRoot
  t1 := Elkies28.K28Z020.datum937.translatedRoot
  t2 := Elkies28.K28Z020.datum938.translatedRoot
  exponent := Elkies28.K28Z020.datum936.exponent
  root0 := Elkies28.K28Z020.datum936.root
  root1 := Elkies28.K28Z020.datum937.root
  root2 := Elkies28.K28Z020.datum938.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68353, by decide⟩ ⟨68354, by decide⟩ ⟨68355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145036) = [(68353, 2), (68354, 2), (68355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum936 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum937 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum938 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum936 (mem341 Elkies28.K28Z020.datum936 hm0) ⟨68353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum937 (mem341 Elkies28.K28Z020.datum937 hm1) ⟨68354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum938 (mem341 Elkies28.K28Z020.datum938 hm2) ⟨68355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145036

namespace Row145037
local instance : Fact (Nat.Prime 862423) := ⟨Elkies28.K28Z020.datum943.prime⟩
noncomputable def split : SplitData 862423 where
  t0 := Elkies28.K28Z020.datum943.translatedRoot
  t1 := Elkies28.K28Z020.datum944.translatedRoot
  t2 := Elkies28.K28Z020.datum945.translatedRoot
  exponent := Elkies28.K28Z020.datum943.exponent
  root0 := Elkies28.K28Z020.datum943.root
  root1 := Elkies28.K28Z020.datum944.root
  root2 := Elkies28.K28Z020.datum945.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68360, by decide⟩ ⟨68361, by decide⟩ ⟨68362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145037) = [(68360, 2), (68361, 2), (68362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum943 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum944 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum945 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum943 (mem341 Elkies28.K28Z020.datum943 hm0) ⟨68360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum944 (mem341 Elkies28.K28Z020.datum944 hm1) ⟨68361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum945 (mem341 Elkies28.K28Z020.datum945 hm2) ⟨68362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145037

namespace Row145038
local instance : Fact (Nat.Prime 862633) := ⟨Elkies28.K28Z020.datum957.prime⟩
noncomputable def split : SplitData 862633 where
  t0 := Elkies28.K28Z020.datum957.translatedRoot
  t1 := Elkies28.K28Z020.datum958.translatedRoot
  t2 := Elkies28.K28Z020.datum959.translatedRoot
  exponent := Elkies28.K28Z020.datum957.exponent
  root0 := Elkies28.K28Z020.datum957.root
  root1 := Elkies28.K28Z020.datum958.root
  root2 := Elkies28.K28Z020.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68374, by decide⟩ ⟨68375, by decide⟩ ⟨68376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145038) = [(68374, 2), (68375, 2), (68376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum957 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum958 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum959 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum957 (mem341 Elkies28.K28Z020.datum957 hm0) ⟨68374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum958 (mem341 Elkies28.K28Z020.datum958 hm1) ⟨68375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum959 (mem341 Elkies28.K28Z020.datum959 hm2) ⟨68376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145038

namespace Row145039
local instance : Fact (Nat.Prime 862727) := ⟨Elkies28.K28Z020.datum964.prime⟩
noncomputable def split : SplitData 862727 where
  t0 := Elkies28.K28Z020.datum964.translatedRoot
  t1 := Elkies28.K28Z020.datum965.translatedRoot
  t2 := Elkies28.K28Z020.datum966.translatedRoot
  exponent := Elkies28.K28Z020.datum964.exponent
  root0 := Elkies28.K28Z020.datum964.root
  root1 := Elkies28.K28Z020.datum965.root
  root2 := Elkies28.K28Z020.datum966.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68381, by decide⟩ ⟨68382, by decide⟩ ⟨68383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145039) = [(68381, 2), (68382, 2), (68383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum964 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum965 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum966 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum964 (mem341 Elkies28.K28Z020.datum964 hm0) ⟨68381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum965 (mem341 Elkies28.K28Z020.datum965 hm1) ⟨68382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum966 (mem341 Elkies28.K28Z020.datum966 hm2) ⟨68383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145039

namespace Row145040
local instance : Fact (Nat.Prime 862879) := ⟨Elkies28.K28Z020.datum972.prime⟩
noncomputable def split : SplitData 862879 where
  t0 := Elkies28.K28Z020.datum972.translatedRoot
  t1 := Elkies28.K28Z020.datum973.translatedRoot
  t2 := Elkies28.K28Z020.datum974.translatedRoot
  exponent := Elkies28.K28Z020.datum972.exponent
  root0 := Elkies28.K28Z020.datum972.root
  root1 := Elkies28.K28Z020.datum973.root
  root2 := Elkies28.K28Z020.datum974.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68389, by decide⟩ ⟨68390, by decide⟩ ⟨68391, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145040) = [(68389, 2), (68390, 2), (68391, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum972 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum973 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum974 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum972 (mem341 Elkies28.K28Z020.datum972 hm0) ⟨68389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum973 (mem341 Elkies28.K28Z020.datum973 hm1) ⟨68390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum974 (mem341 Elkies28.K28Z020.datum974 hm2) ⟨68391, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145040

namespace Row145041
local instance : Fact (Nat.Prime 863003) := ⟨Elkies28.K28Z020.datum981.prime⟩
noncomputable def split : SplitData 863003 where
  t0 := Elkies28.K28Z020.datum981.translatedRoot
  t1 := Elkies28.K28Z020.datum982.translatedRoot
  t2 := Elkies28.K28Z020.datum983.translatedRoot
  exponent := Elkies28.K28Z020.datum981.exponent
  root0 := Elkies28.K28Z020.datum981.root
  root1 := Elkies28.K28Z020.datum982.root
  root2 := Elkies28.K28Z020.datum983.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68398, by decide⟩ ⟨68399, by decide⟩ ⟨68400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145041) = [(68398, 2), (68399, 2), (68400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum981 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum982 ∈ Elkies28.K28C341.rawData := by simp [Elkies28.K28C341.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum983 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum981 (mem341 Elkies28.K28Z020.datum981 hm0) ⟨68398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum982 (mem341 Elkies28.K28Z020.datum982 hm1) ⟨68399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum983 (mem342 Elkies28.K28Z020.datum983 hm2) ⟨68400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145041

namespace Row145042
local instance : Fact (Nat.Prime 863017) := ⟨Elkies28.K28Z020.datum984.prime⟩
noncomputable def split : SplitData 863017 where
  t0 := Elkies28.K28Z020.datum984.translatedRoot
  t1 := Elkies28.K28Z020.datum985.translatedRoot
  t2 := Elkies28.K28Z020.datum986.translatedRoot
  exponent := Elkies28.K28Z020.datum984.exponent
  root0 := Elkies28.K28Z020.datum984.root
  root1 := Elkies28.K28Z020.datum985.root
  root2 := Elkies28.K28Z020.datum986.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68401, by decide⟩ ⟨68402, by decide⟩ ⟨68403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145042) = [(68401, 2), (68402, 2), (68403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum984 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum985 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum986 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum984 (mem342 Elkies28.K28Z020.datum984 hm0) ⟨68401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum985 (mem342 Elkies28.K28Z020.datum985 hm1) ⟨68402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum986 (mem342 Elkies28.K28Z020.datum986 hm2) ⟨68403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145042

namespace Row145043
local instance : Fact (Nat.Prime 863197) := ⟨Elkies28.K28Z020.datum992.prime⟩
noncomputable def split : SplitData 863197 where
  t0 := Elkies28.K28Z020.datum992.translatedRoot
  t1 := Elkies28.K28Z020.datum993.translatedRoot
  t2 := Elkies28.K28Z020.datum994.translatedRoot
  exponent := Elkies28.K28Z020.datum992.exponent
  root0 := Elkies28.K28Z020.datum992.root
  root1 := Elkies28.K28Z020.datum993.root
  root2 := Elkies28.K28Z020.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68409, by decide⟩ ⟨68410, by decide⟩ ⟨68411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145043) = [(68409, 2), (68410, 2), (68411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum992 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum993 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum994 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum992 (mem342 Elkies28.K28Z020.datum992 hm0) ⟨68409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum993 (mem342 Elkies28.K28Z020.datum993 hm1) ⟨68410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum994 (mem342 Elkies28.K28Z020.datum994 hm2) ⟨68411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145043

namespace Row145044
local instance : Fact (Nat.Prime 863299) := ⟨Elkies28.K28Z020.datum997.prime⟩
noncomputable def split : SplitData 863299 where
  t0 := Elkies28.K28Z020.datum997.translatedRoot
  t1 := Elkies28.K28Z020.datum998.translatedRoot
  t2 := Elkies28.K28Z020.datum999.translatedRoot
  exponent := Elkies28.K28Z020.datum997.exponent
  root0 := Elkies28.K28Z020.datum997.root
  root1 := Elkies28.K28Z020.datum998.root
  root2 := Elkies28.K28Z020.datum999.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68414, by decide⟩ ⟨68415, by decide⟩ ⟨68416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145044) = [(68414, 2), (68415, 2), (68416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum997 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum998 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum999 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z020.datum997 (mem342 Elkies28.K28Z020.datum997 hm0) ⟨68414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum998 (mem342 Elkies28.K28Z020.datum998 hm1) ⟨68415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z020.datum999 (mem342 Elkies28.K28Z020.datum999 hm2) ⟨68416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145044

namespace Row145045
local instance : Fact (Nat.Prime 863363) := ⟨Elkies28.K28Z021.datum000.prime⟩
noncomputable def split : SplitData 863363 where
  t0 := Elkies28.K28Z021.datum000.translatedRoot
  t1 := Elkies28.K28Z021.datum001.translatedRoot
  t2 := Elkies28.K28Z021.datum002.translatedRoot
  exponent := Elkies28.K28Z021.datum000.exponent
  root0 := Elkies28.K28Z021.datum000.root
  root1 := Elkies28.K28Z021.datum001.root
  root2 := Elkies28.K28Z021.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68417, by decide⟩ ⟨68418, by decide⟩ ⟨68419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145045) = [(68417, 2), (68418, 2), (68419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum000 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum001 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum002 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum000 (mem342 Elkies28.K28Z021.datum000 hm0) ⟨68417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum001 (mem342 Elkies28.K28Z021.datum001 hm1) ⟨68418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum002 (mem342 Elkies28.K28Z021.datum002 hm2) ⟨68419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145045

namespace Row145046
local instance : Fact (Nat.Prime 863393) := ⟨Elkies28.K28Z021.datum003.prime⟩
noncomputable def split : SplitData 863393 where
  t0 := Elkies28.K28Z021.datum003.translatedRoot
  t1 := Elkies28.K28Z021.datum004.translatedRoot
  t2 := Elkies28.K28Z021.datum005.translatedRoot
  exponent := Elkies28.K28Z021.datum003.exponent
  root0 := Elkies28.K28Z021.datum003.root
  root1 := Elkies28.K28Z021.datum004.root
  root2 := Elkies28.K28Z021.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68420, by decide⟩ ⟨68421, by decide⟩ ⟨68422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145046) = [(68420, 2), (68421, 2), (68422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum003 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum004 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum005 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum003 (mem342 Elkies28.K28Z021.datum003 hm0) ⟨68420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum004 (mem342 Elkies28.K28Z021.datum004 hm1) ⟨68421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum005 (mem342 Elkies28.K28Z021.datum005 hm2) ⟨68422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145046

namespace Row145047
local instance : Fact (Nat.Prime 863537) := ⟨Elkies28.K28Z021.datum009.prime⟩
noncomputable def split : SplitData 863537 where
  t0 := Elkies28.K28Z021.datum009.translatedRoot
  t1 := Elkies28.K28Z021.datum010.translatedRoot
  t2 := Elkies28.K28Z021.datum011.translatedRoot
  exponent := Elkies28.K28Z021.datum009.exponent
  root0 := Elkies28.K28Z021.datum009.root
  root1 := Elkies28.K28Z021.datum010.root
  root2 := Elkies28.K28Z021.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨68426, by decide⟩ ⟨68427, by decide⟩ ⟨68428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145047) = [(68426, 2), (68427, 2), (68428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum009 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum010 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum011 ∈ Elkies28.K28C342.rawData := by simp [Elkies28.K28C342.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z021.datum009 (mem342 Elkies28.K28Z021.datum009 hm0) ⟨68426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum010 (mem342 Elkies28.K28Z021.datum010 hm1) ⟨68427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z021.datum011 (mem342 Elkies28.K28Z021.datum011 hm2) ⟨68428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145047

def part000 : List (Fin 149155) := [rowFin 144948, rowFin 144949, rowFin 144950, rowFin 144951, rowFin 144952, rowFin 144953, rowFin 144954, rowFin 144955, rowFin 144956, rowFin 144957]

def part001 : List (Fin 149155) := [rowFin 144958, rowFin 144959, rowFin 144960, rowFin 144961, rowFin 144962, rowFin 144963, rowFin 144964, rowFin 144965, rowFin 144966, rowFin 144967]

def part002 : List (Fin 149155) := [rowFin 144968, rowFin 144969, rowFin 144970, rowFin 144971, rowFin 144972, rowFin 144973, rowFin 144974, rowFin 144975, rowFin 144976, rowFin 144977]

def part003 : List (Fin 149155) := [rowFin 144978, rowFin 144979, rowFin 144980, rowFin 144981, rowFin 144982, rowFin 144983, rowFin 144984, rowFin 144985, rowFin 144986, rowFin 144987]

def part004 : List (Fin 149155) := [rowFin 144988, rowFin 144989, rowFin 144990, rowFin 144991, rowFin 144992, rowFin 144993, rowFin 144994, rowFin 144995, rowFin 144996, rowFin 144997]

def part005 : List (Fin 149155) := [rowFin 144998, rowFin 144999, rowFin 145000, rowFin 145001, rowFin 145002, rowFin 145003, rowFin 145004, rowFin 145005, rowFin 145006, rowFin 145007]

def part006 : List (Fin 149155) := [rowFin 145008, rowFin 145009, rowFin 145010, rowFin 145011, rowFin 145012, rowFin 145013, rowFin 145014, rowFin 145015, rowFin 145016, rowFin 145017]

def part007 : List (Fin 149155) := [rowFin 145018, rowFin 145019, rowFin 145020, rowFin 145021, rowFin 145022, rowFin 145023, rowFin 145024, rowFin 145025, rowFin 145026, rowFin 145027]

def part008 : List (Fin 149155) := [rowFin 145028, rowFin 145029, rowFin 145030, rowFin 145031, rowFin 145032, rowFin 145033, rowFin 145034, rowFin 145035, rowFin 145036, rowFin 145037]

def part009 : List (Fin 149155) := [rowFin 145038, rowFin 145039, rowFin 145040, rowFin 145041, rowFin 145042, rowFin 145043, rowFin 145044, rowFin 145045, rowFin 145046, rowFin 145047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144948.done (And.intro Row144949.done (And.intro Row144950.done (And.intro Row144951.done (And.intro Row144952.done (And.intro Row144953.done (And.intro Row144954.done (And.intro Row144955.done (And.intro Row144956.done (Row144957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144958.done (And.intro Row144959.done (And.intro Row144960.done (And.intro Row144961.done (And.intro Row144962.done (And.intro Row144963.done (And.intro Row144964.done (And.intro Row144965.done (And.intro Row144966.done (Row144967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144968.done (And.intro Row144969.done (And.intro Row144970.done (And.intro Row144971.done (And.intro Row144972.done (And.intro Row144973.done (And.intro Row144974.done (And.intro Row144975.done (And.intro Row144976.done (Row144977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144978.done (And.intro Row144979.done (And.intro Row144980.done (And.intro Row144981.done (And.intro Row144982.done (And.intro Row144983.done (And.intro Row144984.done (And.intro Row144985.done (And.intro Row144986.done (Row144987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144988.done (And.intro Row144989.done (And.intro Row144990.done (And.intro Row144991.done (And.intro Row144992.done (And.intro Row144993.done (And.intro Row144994.done (And.intro Row144995.done (And.intro Row144996.done (Row144997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144998.done (And.intro Row144999.done (And.intro Row145000.done (And.intro Row145001.done (And.intro Row145002.done (And.intro Row145003.done (And.intro Row145004.done (And.intro Row145005.done (And.intro Row145006.done (Row145007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145008.done (And.intro Row145009.done (And.intro Row145010.done (And.intro Row145011.done (And.intro Row145012.done (And.intro Row145013.done (And.intro Row145014.done (And.intro Row145015.done (And.intro Row145016.done (Row145017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145018.done (And.intro Row145019.done (And.intro Row145020.done (And.intro Row145021.done (And.intro Row145022.done (And.intro Row145023.done (And.intro Row145024.done (And.intro Row145025.done (And.intro Row145026.done (Row145027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145028.done (And.intro Row145029.done (And.intro Row145030.done (And.intro Row145031.done (And.intro Row145032.done (And.intro Row145033.done (And.intro Row145034.done (And.intro Row145035.done (And.intro Row145036.done (Row145037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145038.done (And.intro Row145039.done (And.intro Row145040.done (And.intro Row145041.done (And.intro Row145042.done (And.intro Row145043.done (And.intro Row145044.done (And.intro Row145045.done (And.intro Row145046.done (Row145047.done)))))))))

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
end Elkies28.ScalarShards.G114
