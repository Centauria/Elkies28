import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q046
import roots.K28Q047

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G061
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem179 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C179.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem180 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C180.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem181 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C181.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem182 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C182.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row139648
local instance : Fact (Nat.Prime 427859) := ⟨Elkies28.K28Q046.datum125.prime⟩
noncomputable def split : SplitData 427859 where
  t0 := Elkies28.K28Q046.datum125.translatedRoot
  t1 := Elkies28.K28Q046.datum126.translatedRoot
  t2 := Elkies28.K28Q046.datum127.translatedRoot
  exponent := Elkies28.K28Q046.datum125.exponent
  root0 := Elkies28.K28Q046.datum125.root
  root1 := Elkies28.K28Q046.datum126.root
  root2 := Elkies28.K28Q046.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35942, by decide⟩ ⟨35943, by decide⟩ ⟨35944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139648) = [(35942, 2), (35943, 2), (35944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum125 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum126 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum127 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum125 (mem179 Elkies28.K28Q046.datum125 hm0) ⟨35942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum126 (mem179 Elkies28.K28Q046.datum126 hm1) ⟨35943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum127 (mem179 Elkies28.K28Q046.datum127 hm2) ⟨35944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139648

namespace Row139649
local instance : Fact (Nat.Prime 427883) := ⟨Elkies28.K28Q046.datum129.prime⟩
noncomputable def split : SplitData 427883 where
  t0 := Elkies28.K28Q046.datum129.translatedRoot
  t1 := Elkies28.K28Q046.datum130.translatedRoot
  t2 := Elkies28.K28Q046.datum131.translatedRoot
  exponent := Elkies28.K28Q046.datum129.exponent
  root0 := Elkies28.K28Q046.datum129.root
  root1 := Elkies28.K28Q046.datum130.root
  root2 := Elkies28.K28Q046.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35946, by decide⟩ ⟨35947, by decide⟩ ⟨35948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139649) = [(35946, 2), (35947, 2), (35948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum129 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum130 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum131 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum129 (mem179 Elkies28.K28Q046.datum129 hm0) ⟨35946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum130 (mem179 Elkies28.K28Q046.datum130 hm1) ⟨35947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum131 (mem179 Elkies28.K28Q046.datum131 hm2) ⟨35948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139649

namespace Row139650
local instance : Fact (Nat.Prime 427949) := ⟨Elkies28.K28Q046.datum134.prime⟩
noncomputable def split : SplitData 427949 where
  t0 := Elkies28.K28Q046.datum134.translatedRoot
  t1 := Elkies28.K28Q046.datum135.translatedRoot
  t2 := Elkies28.K28Q046.datum136.translatedRoot
  exponent := Elkies28.K28Q046.datum134.exponent
  root0 := Elkies28.K28Q046.datum134.root
  root1 := Elkies28.K28Q046.datum135.root
  root2 := Elkies28.K28Q046.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35951, by decide⟩ ⟨35952, by decide⟩ ⟨35953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139650) = [(35951, 2), (35952, 2), (35953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum134 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum135 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum136 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum134 (mem179 Elkies28.K28Q046.datum134 hm0) ⟨35951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum135 (mem179 Elkies28.K28Q046.datum135 hm1) ⟨35952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum136 (mem179 Elkies28.K28Q046.datum136 hm2) ⟨35953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139650

namespace Row139651
local instance : Fact (Nat.Prime 427969) := ⟨Elkies28.K28Q046.datum138.prime⟩
noncomputable def split : SplitData 427969 where
  t0 := Elkies28.K28Q046.datum138.translatedRoot
  t1 := Elkies28.K28Q046.datum139.translatedRoot
  t2 := Elkies28.K28Q046.datum140.translatedRoot
  exponent := Elkies28.K28Q046.datum138.exponent
  root0 := Elkies28.K28Q046.datum138.root
  root1 := Elkies28.K28Q046.datum139.root
  root2 := Elkies28.K28Q046.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35955, by decide⟩ ⟨35956, by decide⟩ ⟨35957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139651) = [(35955, 2), (35956, 2), (35957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum138 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum139 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum140 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum138 (mem179 Elkies28.K28Q046.datum138 hm0) ⟨35955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum139 (mem179 Elkies28.K28Q046.datum139 hm1) ⟨35956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum140 (mem179 Elkies28.K28Q046.datum140 hm2) ⟨35957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139651

namespace Row139652
local instance : Fact (Nat.Prime 427993) := ⟨Elkies28.K28Q046.datum142.prime⟩
noncomputable def split : SplitData 427993 where
  t0 := Elkies28.K28Q046.datum142.translatedRoot
  t1 := Elkies28.K28Q046.datum143.translatedRoot
  t2 := Elkies28.K28Q046.datum144.translatedRoot
  exponent := Elkies28.K28Q046.datum142.exponent
  root0 := Elkies28.K28Q046.datum142.root
  root1 := Elkies28.K28Q046.datum143.root
  root2 := Elkies28.K28Q046.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35959, by decide⟩ ⟨35960, by decide⟩ ⟨35961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139652) = [(35959, 2), (35960, 2), (35961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum142 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum143 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum144 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum142 (mem179 Elkies28.K28Q046.datum142 hm0) ⟨35959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum143 (mem179 Elkies28.K28Q046.datum143 hm1) ⟨35960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum144 (mem179 Elkies28.K28Q046.datum144 hm2) ⟨35961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139652

namespace Row139653
local instance : Fact (Nat.Prime 428033) := ⟨Elkies28.K28Q046.datum146.prime⟩
noncomputable def split : SplitData 428033 where
  t0 := Elkies28.K28Q046.datum146.translatedRoot
  t1 := Elkies28.K28Q046.datum147.translatedRoot
  t2 := Elkies28.K28Q046.datum148.translatedRoot
  exponent := Elkies28.K28Q046.datum146.exponent
  root0 := Elkies28.K28Q046.datum146.root
  root1 := Elkies28.K28Q046.datum147.root
  root2 := Elkies28.K28Q046.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35963, by decide⟩ ⟨35964, by decide⟩ ⟨35965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139653) = [(35963, 2), (35964, 2), (35965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum146 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum147 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum148 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum146 (mem179 Elkies28.K28Q046.datum146 hm0) ⟨35963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum147 (mem179 Elkies28.K28Q046.datum147 hm1) ⟨35964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum148 (mem179 Elkies28.K28Q046.datum148 hm2) ⟨35965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139653

namespace Row139654
local instance : Fact (Nat.Prime 428041) := ⟨Elkies28.K28Q046.datum150.prime⟩
noncomputable def split : SplitData 428041 where
  t0 := Elkies28.K28Q046.datum150.translatedRoot
  t1 := Elkies28.K28Q046.datum151.translatedRoot
  t2 := Elkies28.K28Q046.datum152.translatedRoot
  exponent := Elkies28.K28Q046.datum150.exponent
  root0 := Elkies28.K28Q046.datum150.root
  root1 := Elkies28.K28Q046.datum151.root
  root2 := Elkies28.K28Q046.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35967, by decide⟩ ⟨35968, by decide⟩ ⟨35969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139654) = [(35967, 2), (35968, 2), (35969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum150 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum151 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum152 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum150 (mem179 Elkies28.K28Q046.datum150 hm0) ⟨35967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum151 (mem179 Elkies28.K28Q046.datum151 hm1) ⟨35968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum152 (mem179 Elkies28.K28Q046.datum152 hm2) ⟨35969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139654

namespace Row139655
local instance : Fact (Nat.Prime 428221) := ⟨Elkies28.K28Q046.datum160.prime⟩
noncomputable def split : SplitData 428221 where
  t0 := Elkies28.K28Q046.datum160.translatedRoot
  t1 := Elkies28.K28Q046.datum161.translatedRoot
  t2 := Elkies28.K28Q046.datum162.translatedRoot
  exponent := Elkies28.K28Q046.datum160.exponent
  root0 := Elkies28.K28Q046.datum160.root
  root1 := Elkies28.K28Q046.datum161.root
  root2 := Elkies28.K28Q046.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35977, by decide⟩ ⟨35978, by decide⟩ ⟨35979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139655) = [(35977, 2), (35978, 2), (35979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum160 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum161 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum162 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum160 (mem179 Elkies28.K28Q046.datum160 hm0) ⟨35977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum161 (mem179 Elkies28.K28Q046.datum161 hm1) ⟨35978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum162 (mem179 Elkies28.K28Q046.datum162 hm2) ⟨35979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139655

namespace Row139656
local instance : Fact (Nat.Prime 428227) := ⟨Elkies28.K28Q046.datum163.prime⟩
noncomputable def split : SplitData 428227 where
  t0 := Elkies28.K28Q046.datum163.translatedRoot
  t1 := Elkies28.K28Q046.datum164.translatedRoot
  t2 := Elkies28.K28Q046.datum165.translatedRoot
  exponent := Elkies28.K28Q046.datum163.exponent
  root0 := Elkies28.K28Q046.datum163.root
  root1 := Elkies28.K28Q046.datum164.root
  root2 := Elkies28.K28Q046.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35980, by decide⟩ ⟨35981, by decide⟩ ⟨35982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139656) = [(35980, 2), (35981, 2), (35982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum163 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum164 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum165 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum163 (mem179 Elkies28.K28Q046.datum163 hm0) ⟨35980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum164 (mem179 Elkies28.K28Q046.datum164 hm1) ⟨35981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum165 (mem179 Elkies28.K28Q046.datum165 hm2) ⟨35982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139656

namespace Row139657
local instance : Fact (Nat.Prime 428273) := ⟨Elkies28.K28Q046.datum167.prime⟩
noncomputable def split : SplitData 428273 where
  t0 := Elkies28.K28Q046.datum167.translatedRoot
  t1 := Elkies28.K28Q046.datum168.translatedRoot
  t2 := Elkies28.K28Q046.datum169.translatedRoot
  exponent := Elkies28.K28Q046.datum167.exponent
  root0 := Elkies28.K28Q046.datum167.root
  root1 := Elkies28.K28Q046.datum168.root
  root2 := Elkies28.K28Q046.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35984, by decide⟩ ⟨35985, by decide⟩ ⟨35986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139657) = [(35984, 2), (35985, 2), (35986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum167 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum168 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum169 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum167 (mem179 Elkies28.K28Q046.datum167 hm0) ⟨35984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum168 (mem179 Elkies28.K28Q046.datum168 hm1) ⟨35985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum169 (mem179 Elkies28.K28Q046.datum169 hm2) ⟨35986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139657

namespace Row139658
local instance : Fact (Nat.Prime 428579) := ⟨Elkies28.K28Q046.datum184.prime⟩
noncomputable def split : SplitData 428579 where
  t0 := Elkies28.K28Q046.datum184.translatedRoot
  t1 := Elkies28.K28Q046.datum185.translatedRoot
  t2 := Elkies28.K28Q046.datum186.translatedRoot
  exponent := Elkies28.K28Q046.datum184.exponent
  root0 := Elkies28.K28Q046.datum184.root
  root1 := Elkies28.K28Q046.datum185.root
  root2 := Elkies28.K28Q046.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36001, by decide⟩ ⟨36002, by decide⟩ ⟨36003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139658) = [(36001, 2), (36002, 2), (36003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum184 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum185 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum186 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum184 (mem180 Elkies28.K28Q046.datum184 hm0) ⟨36001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum185 (mem180 Elkies28.K28Q046.datum185 hm1) ⟨36002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum186 (mem180 Elkies28.K28Q046.datum186 hm2) ⟨36003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139658

namespace Row139659
local instance : Fact (Nat.Prime 428633) := ⟨Elkies28.K28Q046.datum187.prime⟩
noncomputable def split : SplitData 428633 where
  t0 := Elkies28.K28Q046.datum187.translatedRoot
  t1 := Elkies28.K28Q046.datum188.translatedRoot
  t2 := Elkies28.K28Q046.datum189.translatedRoot
  exponent := Elkies28.K28Q046.datum187.exponent
  root0 := Elkies28.K28Q046.datum187.root
  root1 := Elkies28.K28Q046.datum188.root
  root2 := Elkies28.K28Q046.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36004, by decide⟩ ⟨36005, by decide⟩ ⟨36006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139659) = [(36004, 2), (36005, 2), (36006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum187 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum188 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum189 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum187 (mem180 Elkies28.K28Q046.datum187 hm0) ⟨36004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum188 (mem180 Elkies28.K28Q046.datum188 hm1) ⟨36005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum189 (mem180 Elkies28.K28Q046.datum189 hm2) ⟨36006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139659

namespace Row139660
local instance : Fact (Nat.Prime 428663) := ⟨Elkies28.K28Q046.datum191.prime⟩
noncomputable def split : SplitData 428663 where
  t0 := Elkies28.K28Q046.datum191.translatedRoot
  t1 := Elkies28.K28Q046.datum192.translatedRoot
  t2 := Elkies28.K28Q046.datum193.translatedRoot
  exponent := Elkies28.K28Q046.datum191.exponent
  root0 := Elkies28.K28Q046.datum191.root
  root1 := Elkies28.K28Q046.datum192.root
  root2 := Elkies28.K28Q046.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36008, by decide⟩ ⟨36009, by decide⟩ ⟨36010, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139660) = [(36008, 2), (36009, 2), (36010, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum191 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum192 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum193 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum191 (mem180 Elkies28.K28Q046.datum191 hm0) ⟨36008, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum192 (mem180 Elkies28.K28Q046.datum192 hm1) ⟨36009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum193 (mem180 Elkies28.K28Q046.datum193 hm2) ⟨36010, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139660

namespace Row139661
local instance : Fact (Nat.Prime 428741) := ⟨Elkies28.K28Q046.datum199.prime⟩
noncomputable def split : SplitData 428741 where
  t0 := Elkies28.K28Q046.datum199.translatedRoot
  t1 := Elkies28.K28Q046.datum200.translatedRoot
  t2 := Elkies28.K28Q046.datum201.translatedRoot
  exponent := Elkies28.K28Q046.datum199.exponent
  root0 := Elkies28.K28Q046.datum199.root
  root1 := Elkies28.K28Q046.datum200.root
  root2 := Elkies28.K28Q046.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36016, by decide⟩ ⟨36017, by decide⟩ ⟨36018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139661) = [(36016, 2), (36017, 2), (36018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum199 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum200 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum201 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum199 (mem180 Elkies28.K28Q046.datum199 hm0) ⟨36016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum200 (mem180 Elkies28.K28Q046.datum200 hm1) ⟨36017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum201 (mem180 Elkies28.K28Q046.datum201 hm2) ⟨36018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139661

namespace Row139662
local instance : Fact (Nat.Prime 428777) := ⟨Elkies28.K28Q046.datum202.prime⟩
noncomputable def split : SplitData 428777 where
  t0 := Elkies28.K28Q046.datum202.translatedRoot
  t1 := Elkies28.K28Q046.datum203.translatedRoot
  t2 := Elkies28.K28Q046.datum204.translatedRoot
  exponent := Elkies28.K28Q046.datum202.exponent
  root0 := Elkies28.K28Q046.datum202.root
  root1 := Elkies28.K28Q046.datum203.root
  root2 := Elkies28.K28Q046.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36019, by decide⟩ ⟨36020, by decide⟩ ⟨36021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139662) = [(36019, 2), (36020, 2), (36021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum202 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum203 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum204 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum202 (mem180 Elkies28.K28Q046.datum202 hm0) ⟨36019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum203 (mem180 Elkies28.K28Q046.datum203 hm1) ⟨36020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum204 (mem180 Elkies28.K28Q046.datum204 hm2) ⟨36021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139662

namespace Row139663
local instance : Fact (Nat.Prime 429017) := ⟨Elkies28.K28Q046.datum213.prime⟩
noncomputable def split : SplitData 429017 where
  t0 := Elkies28.K28Q046.datum213.translatedRoot
  t1 := Elkies28.K28Q046.datum214.translatedRoot
  t2 := Elkies28.K28Q046.datum215.translatedRoot
  exponent := Elkies28.K28Q046.datum213.exponent
  root0 := Elkies28.K28Q046.datum213.root
  root1 := Elkies28.K28Q046.datum214.root
  root2 := Elkies28.K28Q046.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36030, by decide⟩ ⟨36031, by decide⟩ ⟨36032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139663) = [(36030, 2), (36031, 2), (36032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum213 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum214 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum215 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum213 (mem180 Elkies28.K28Q046.datum213 hm0) ⟨36030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum214 (mem180 Elkies28.K28Q046.datum214 hm1) ⟨36031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum215 (mem180 Elkies28.K28Q046.datum215 hm2) ⟨36032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139663

namespace Row139664
local instance : Fact (Nat.Prime 429043) := ⟨Elkies28.K28Q046.datum216.prime⟩
noncomputable def split : SplitData 429043 where
  t0 := Elkies28.K28Q046.datum216.translatedRoot
  t1 := Elkies28.K28Q046.datum217.translatedRoot
  t2 := Elkies28.K28Q046.datum218.translatedRoot
  exponent := Elkies28.K28Q046.datum216.exponent
  root0 := Elkies28.K28Q046.datum216.root
  root1 := Elkies28.K28Q046.datum217.root
  root2 := Elkies28.K28Q046.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36033, by decide⟩ ⟨36034, by decide⟩ ⟨36035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139664) = [(36033, 2), (36034, 2), (36035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum216 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum217 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum218 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum216 (mem180 Elkies28.K28Q046.datum216 hm0) ⟨36033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum217 (mem180 Elkies28.K28Q046.datum217 hm1) ⟨36034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum218 (mem180 Elkies28.K28Q046.datum218 hm2) ⟨36035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139664

namespace Row139665
local instance : Fact (Nat.Prime 429119) := ⟨Elkies28.K28Q046.datum222.prime⟩
noncomputable def split : SplitData 429119 where
  t0 := Elkies28.K28Q046.datum222.translatedRoot
  t1 := Elkies28.K28Q046.datum223.translatedRoot
  t2 := Elkies28.K28Q046.datum224.translatedRoot
  exponent := Elkies28.K28Q046.datum222.exponent
  root0 := Elkies28.K28Q046.datum222.root
  root1 := Elkies28.K28Q046.datum223.root
  root2 := Elkies28.K28Q046.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36039, by decide⟩ ⟨36040, by decide⟩ ⟨36041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139665) = [(36039, 2), (36040, 2), (36041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum222 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum223 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum224 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum222 (mem180 Elkies28.K28Q046.datum222 hm0) ⟨36039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum223 (mem180 Elkies28.K28Q046.datum223 hm1) ⟨36040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum224 (mem180 Elkies28.K28Q046.datum224 hm2) ⟨36041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139665

namespace Row139666
local instance : Fact (Nat.Prime 429161) := ⟨Elkies28.K28Q046.datum227.prime⟩
noncomputable def split : SplitData 429161 where
  t0 := Elkies28.K28Q046.datum227.translatedRoot
  t1 := Elkies28.K28Q046.datum228.translatedRoot
  t2 := Elkies28.K28Q046.datum229.translatedRoot
  exponent := Elkies28.K28Q046.datum227.exponent
  root0 := Elkies28.K28Q046.datum227.root
  root1 := Elkies28.K28Q046.datum228.root
  root2 := Elkies28.K28Q046.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36044, by decide⟩ ⟨36045, by decide⟩ ⟨36046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139666) = [(36044, 2), (36045, 2), (36046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum227 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum228 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum229 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum227 (mem180 Elkies28.K28Q046.datum227 hm0) ⟨36044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum228 (mem180 Elkies28.K28Q046.datum228 hm1) ⟨36045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum229 (mem180 Elkies28.K28Q046.datum229 hm2) ⟨36046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139666

namespace Row139667
local instance : Fact (Nat.Prime 429277) := ⟨Elkies28.K28Q046.datum237.prime⟩
noncomputable def split : SplitData 429277 where
  t0 := Elkies28.K28Q046.datum237.translatedRoot
  t1 := Elkies28.K28Q046.datum238.translatedRoot
  t2 := Elkies28.K28Q046.datum239.translatedRoot
  exponent := Elkies28.K28Q046.datum237.exponent
  root0 := Elkies28.K28Q046.datum237.root
  root1 := Elkies28.K28Q046.datum238.root
  root2 := Elkies28.K28Q046.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36054, by decide⟩ ⟨36055, by decide⟩ ⟨36056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139667) = [(36054, 2), (36055, 2), (36056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum237 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum238 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum239 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum237 (mem180 Elkies28.K28Q046.datum237 hm0) ⟨36054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum238 (mem180 Elkies28.K28Q046.datum238 hm1) ⟨36055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum239 (mem180 Elkies28.K28Q046.datum239 hm2) ⟨36056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139667

namespace Row139668
local instance : Fact (Nat.Prime 429329) := ⟨Elkies28.K28Q046.datum241.prime⟩
noncomputable def split : SplitData 429329 where
  t0 := Elkies28.K28Q046.datum241.translatedRoot
  t1 := Elkies28.K28Q046.datum242.translatedRoot
  t2 := Elkies28.K28Q046.datum243.translatedRoot
  exponent := Elkies28.K28Q046.datum241.exponent
  root0 := Elkies28.K28Q046.datum241.root
  root1 := Elkies28.K28Q046.datum242.root
  root2 := Elkies28.K28Q046.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36058, by decide⟩ ⟨36059, by decide⟩ ⟨36060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139668) = [(36058, 2), (36059, 2), (36060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum241 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum242 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum243 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum241 (mem180 Elkies28.K28Q046.datum241 hm0) ⟨36058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum242 (mem180 Elkies28.K28Q046.datum242 hm1) ⟨36059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum243 (mem180 Elkies28.K28Q046.datum243 hm2) ⟨36060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139668

namespace Row139669
local instance : Fact (Nat.Prime 429347) := ⟨Elkies28.K28Q046.datum244.prime⟩
noncomputable def split : SplitData 429347 where
  t0 := Elkies28.K28Q046.datum244.translatedRoot
  t1 := Elkies28.K28Q046.datum245.translatedRoot
  t2 := Elkies28.K28Q046.datum246.translatedRoot
  exponent := Elkies28.K28Q046.datum244.exponent
  root0 := Elkies28.K28Q046.datum244.root
  root1 := Elkies28.K28Q046.datum245.root
  root2 := Elkies28.K28Q046.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36061, by decide⟩ ⟨36062, by decide⟩ ⟨36063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139669) = [(36061, 2), (36062, 2), (36063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum244 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum245 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum246 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum244 (mem180 Elkies28.K28Q046.datum244 hm0) ⟨36061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum245 (mem180 Elkies28.K28Q046.datum245 hm1) ⟨36062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum246 (mem180 Elkies28.K28Q046.datum246 hm2) ⟨36063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139669

namespace Row139670
local instance : Fact (Nat.Prime 429349) := ⟨Elkies28.K28Q046.datum247.prime⟩
noncomputable def split : SplitData 429349 where
  t0 := Elkies28.K28Q046.datum247.translatedRoot
  t1 := Elkies28.K28Q046.datum248.translatedRoot
  t2 := Elkies28.K28Q046.datum249.translatedRoot
  exponent := Elkies28.K28Q046.datum247.exponent
  root0 := Elkies28.K28Q046.datum247.root
  root1 := Elkies28.K28Q046.datum248.root
  root2 := Elkies28.K28Q046.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36064, by decide⟩ ⟨36065, by decide⟩ ⟨36066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139670) = [(36064, 2), (36065, 2), (36066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum247 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum248 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum249 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum247 (mem180 Elkies28.K28Q046.datum247 hm0) ⟨36064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum248 (mem180 Elkies28.K28Q046.datum248 hm1) ⟨36065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum249 (mem180 Elkies28.K28Q046.datum249 hm2) ⟨36066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139670

namespace Row139671
local instance : Fact (Nat.Prime 429361) := ⟨Elkies28.K28Q046.datum250.prime⟩
noncomputable def split : SplitData 429361 where
  t0 := Elkies28.K28Q046.datum250.translatedRoot
  t1 := Elkies28.K28Q046.datum251.translatedRoot
  t2 := Elkies28.K28Q046.datum252.translatedRoot
  exponent := Elkies28.K28Q046.datum250.exponent
  root0 := Elkies28.K28Q046.datum250.root
  root1 := Elkies28.K28Q046.datum251.root
  root2 := Elkies28.K28Q046.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36067, by decide⟩ ⟨36068, by decide⟩ ⟨36069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139671) = [(36067, 2), (36068, 2), (36069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum250 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum251 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum252 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum250 (mem180 Elkies28.K28Q046.datum250 hm0) ⟨36067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum251 (mem180 Elkies28.K28Q046.datum251 hm1) ⟨36068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum252 (mem180 Elkies28.K28Q046.datum252 hm2) ⟨36069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139671

namespace Row139672
local instance : Fact (Nat.Prime 429367) := ⟨Elkies28.K28Q046.datum253.prime⟩
noncomputable def split : SplitData 429367 where
  t0 := Elkies28.K28Q046.datum253.translatedRoot
  t1 := Elkies28.K28Q046.datum254.translatedRoot
  t2 := Elkies28.K28Q046.datum255.translatedRoot
  exponent := Elkies28.K28Q046.datum253.exponent
  root0 := Elkies28.K28Q046.datum253.root
  root1 := Elkies28.K28Q046.datum254.root
  root2 := Elkies28.K28Q046.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36070, by decide⟩ ⟨36071, by decide⟩ ⟨36072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139672) = [(36070, 2), (36071, 2), (36072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum253 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum254 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum255 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum253 (mem180 Elkies28.K28Q046.datum253 hm0) ⟨36070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum254 (mem180 Elkies28.K28Q046.datum254 hm1) ⟨36071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum255 (mem180 Elkies28.K28Q046.datum255 hm2) ⟨36072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139672

namespace Row139673
local instance : Fact (Nat.Prime 429431) := ⟨Elkies28.K28Q046.datum260.prime⟩
noncomputable def split : SplitData 429431 where
  t0 := Elkies28.K28Q046.datum260.translatedRoot
  t1 := Elkies28.K28Q046.datum261.translatedRoot
  t2 := Elkies28.K28Q046.datum262.translatedRoot
  exponent := Elkies28.K28Q046.datum260.exponent
  root0 := Elkies28.K28Q046.datum260.root
  root1 := Elkies28.K28Q046.datum261.root
  root2 := Elkies28.K28Q046.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36077, by decide⟩ ⟨36078, by decide⟩ ⟨36079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139673) = [(36077, 2), (36078, 2), (36079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum260 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum261 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum262 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum260 (mem180 Elkies28.K28Q046.datum260 hm0) ⟨36077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum261 (mem180 Elkies28.K28Q046.datum261 hm1) ⟨36078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum262 (mem180 Elkies28.K28Q046.datum262 hm2) ⟨36079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139673

namespace Row139674
local instance : Fact (Nat.Prime 429563) := ⟨Elkies28.K28Q046.datum269.prime⟩
noncomputable def split : SplitData 429563 where
  t0 := Elkies28.K28Q046.datum269.translatedRoot
  t1 := Elkies28.K28Q046.datum270.translatedRoot
  t2 := Elkies28.K28Q046.datum271.translatedRoot
  exponent := Elkies28.K28Q046.datum269.exponent
  root0 := Elkies28.K28Q046.datum269.root
  root1 := Elkies28.K28Q046.datum270.root
  root2 := Elkies28.K28Q046.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36086, by decide⟩ ⟨36087, by decide⟩ ⟨36088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139674) = [(36086, 2), (36087, 2), (36088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum269 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum270 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum271 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum269 (mem180 Elkies28.K28Q046.datum269 hm0) ⟨36086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum270 (mem180 Elkies28.K28Q046.datum270 hm1) ⟨36087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum271 (mem180 Elkies28.K28Q046.datum271 hm2) ⟨36088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139674

namespace Row139675
local instance : Fact (Nat.Prime 429643) := ⟨Elkies28.K28Q046.datum274.prime⟩
noncomputable def split : SplitData 429643 where
  t0 := Elkies28.K28Q046.datum274.translatedRoot
  t1 := Elkies28.K28Q046.datum275.translatedRoot
  t2 := Elkies28.K28Q046.datum276.translatedRoot
  exponent := Elkies28.K28Q046.datum274.exponent
  root0 := Elkies28.K28Q046.datum274.root
  root1 := Elkies28.K28Q046.datum275.root
  root2 := Elkies28.K28Q046.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36091, by decide⟩ ⟨36092, by decide⟩ ⟨36093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139675) = [(36091, 2), (36092, 2), (36093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum274 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum275 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum276 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum274 (mem180 Elkies28.K28Q046.datum274 hm0) ⟨36091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum275 (mem180 Elkies28.K28Q046.datum275 hm1) ⟨36092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum276 (mem180 Elkies28.K28Q046.datum276 hm2) ⟨36093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139675

namespace Row139676
local instance : Fact (Nat.Prime 429659) := ⟨Elkies28.K28Q046.datum277.prime⟩
noncomputable def split : SplitData 429659 where
  t0 := Elkies28.K28Q046.datum277.translatedRoot
  t1 := Elkies28.K28Q046.datum278.translatedRoot
  t2 := Elkies28.K28Q046.datum279.translatedRoot
  exponent := Elkies28.K28Q046.datum277.exponent
  root0 := Elkies28.K28Q046.datum277.root
  root1 := Elkies28.K28Q046.datum278.root
  root2 := Elkies28.K28Q046.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36094, by decide⟩ ⟨36095, by decide⟩ ⟨36096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139676) = [(36094, 2), (36095, 2), (36096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum277 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum278 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum279 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum277 (mem180 Elkies28.K28Q046.datum277 hm0) ⟨36094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum278 (mem180 Elkies28.K28Q046.datum278 hm1) ⟨36095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum279 (mem180 Elkies28.K28Q046.datum279 hm2) ⟨36096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139676

namespace Row139677
local instance : Fact (Nat.Prime 429679) := ⟨Elkies28.K28Q046.datum282.prime⟩
noncomputable def split : SplitData 429679 where
  t0 := Elkies28.K28Q046.datum282.translatedRoot
  t1 := Elkies28.K28Q046.datum283.translatedRoot
  t2 := Elkies28.K28Q046.datum284.translatedRoot
  exponent := Elkies28.K28Q046.datum282.exponent
  root0 := Elkies28.K28Q046.datum282.root
  root1 := Elkies28.K28Q046.datum283.root
  root2 := Elkies28.K28Q046.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36099, by decide⟩ ⟨36100, by decide⟩ ⟨36101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139677) = [(36099, 2), (36100, 2), (36101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum282 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum283 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum284 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum282 (mem180 Elkies28.K28Q046.datum282 hm0) ⟨36099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum283 (mem180 Elkies28.K28Q046.datum283 hm1) ⟨36100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum284 (mem180 Elkies28.K28Q046.datum284 hm2) ⟨36101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139677

namespace Row139678
local instance : Fact (Nat.Prime 429851) := ⟨Elkies28.K28Q046.datum293.prime⟩
noncomputable def split : SplitData 429851 where
  t0 := Elkies28.K28Q046.datum293.translatedRoot
  t1 := Elkies28.K28Q046.datum294.translatedRoot
  t2 := Elkies28.K28Q046.datum295.translatedRoot
  exponent := Elkies28.K28Q046.datum293.exponent
  root0 := Elkies28.K28Q046.datum293.root
  root1 := Elkies28.K28Q046.datum294.root
  root2 := Elkies28.K28Q046.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36110, by decide⟩ ⟨36111, by decide⟩ ⟨36112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139678) = [(36110, 2), (36111, 2), (36112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum293 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum294 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum295 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum293 (mem180 Elkies28.K28Q046.datum293 hm0) ⟨36110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum294 (mem180 Elkies28.K28Q046.datum294 hm1) ⟨36111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum295 (mem180 Elkies28.K28Q046.datum295 hm2) ⟨36112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139678

namespace Row139679
local instance : Fact (Nat.Prime 429853) := ⟨Elkies28.K28Q046.datum296.prime⟩
noncomputable def split : SplitData 429853 where
  t0 := Elkies28.K28Q046.datum296.translatedRoot
  t1 := Elkies28.K28Q046.datum297.translatedRoot
  t2 := Elkies28.K28Q046.datum298.translatedRoot
  exponent := Elkies28.K28Q046.datum296.exponent
  root0 := Elkies28.K28Q046.datum296.root
  root1 := Elkies28.K28Q046.datum297.root
  root2 := Elkies28.K28Q046.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36113, by decide⟩ ⟨36114, by decide⟩ ⟨36115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139679) = [(36113, 2), (36114, 2), (36115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum296 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum297 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum298 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum296 (mem180 Elkies28.K28Q046.datum296 hm0) ⟨36113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum297 (mem180 Elkies28.K28Q046.datum297 hm1) ⟨36114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum298 (mem180 Elkies28.K28Q046.datum298 hm2) ⟨36115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139679

namespace Row139680
local instance : Fact (Nat.Prime 429911) := ⟨Elkies28.K28Q046.datum302.prime⟩
noncomputable def split : SplitData 429911 where
  t0 := Elkies28.K28Q046.datum302.translatedRoot
  t1 := Elkies28.K28Q046.datum303.translatedRoot
  t2 := Elkies28.K28Q046.datum304.translatedRoot
  exponent := Elkies28.K28Q046.datum302.exponent
  root0 := Elkies28.K28Q046.datum302.root
  root1 := Elkies28.K28Q046.datum303.root
  root2 := Elkies28.K28Q046.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36119, by decide⟩ ⟨36120, by decide⟩ ⟨36121, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139680) = [(36119, 2), (36120, 2), (36121, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum302 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum303 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum304 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum302 (mem180 Elkies28.K28Q046.datum302 hm0) ⟨36119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum303 (mem180 Elkies28.K28Q046.datum303 hm1) ⟨36120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum304 (mem180 Elkies28.K28Q046.datum304 hm2) ⟨36121, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139680

namespace Row139681
local instance : Fact (Nat.Prime 429917) := ⟨Elkies28.K28Q046.datum305.prime⟩
noncomputable def split : SplitData 429917 where
  t0 := Elkies28.K28Q046.datum305.translatedRoot
  t1 := Elkies28.K28Q046.datum306.translatedRoot
  t2 := Elkies28.K28Q046.datum307.translatedRoot
  exponent := Elkies28.K28Q046.datum305.exponent
  root0 := Elkies28.K28Q046.datum305.root
  root1 := Elkies28.K28Q046.datum306.root
  root2 := Elkies28.K28Q046.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36122, by decide⟩ ⟨36123, by decide⟩ ⟨36124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139681) = [(36122, 2), (36123, 2), (36124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum305 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum306 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum307 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum305 (mem180 Elkies28.K28Q046.datum305 hm0) ⟨36122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum306 (mem180 Elkies28.K28Q046.datum306 hm1) ⟨36123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum307 (mem180 Elkies28.K28Q046.datum307 hm2) ⟨36124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139681

namespace Row139682
local instance : Fact (Nat.Prime 430139) := ⟨Elkies28.K28Q046.datum317.prime⟩
noncomputable def split : SplitData 430139 where
  t0 := Elkies28.K28Q046.datum317.translatedRoot
  t1 := Elkies28.K28Q046.datum318.translatedRoot
  t2 := Elkies28.K28Q046.datum319.translatedRoot
  exponent := Elkies28.K28Q046.datum317.exponent
  root0 := Elkies28.K28Q046.datum317.root
  root1 := Elkies28.K28Q046.datum318.root
  root2 := Elkies28.K28Q046.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36134, by decide⟩ ⟨36135, by decide⟩ ⟨36136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139682) = [(36134, 2), (36135, 2), (36136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum317 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum318 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum319 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum317 (mem180 Elkies28.K28Q046.datum317 hm0) ⟨36134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum318 (mem180 Elkies28.K28Q046.datum318 hm1) ⟨36135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum319 (mem180 Elkies28.K28Q046.datum319 hm2) ⟨36136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139682

namespace Row139683
local instance : Fact (Nat.Prime 430303) := ⟨Elkies28.K28Q046.datum325.prime⟩
noncomputable def split : SplitData 430303 where
  t0 := Elkies28.K28Q046.datum325.translatedRoot
  t1 := Elkies28.K28Q046.datum326.translatedRoot
  t2 := Elkies28.K28Q046.datum327.translatedRoot
  exponent := Elkies28.K28Q046.datum325.exponent
  root0 := Elkies28.K28Q046.datum325.root
  root1 := Elkies28.K28Q046.datum326.root
  root2 := Elkies28.K28Q046.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36142, by decide⟩ ⟨36143, by decide⟩ ⟨36144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139683) = [(36142, 2), (36143, 2), (36144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum325 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum326 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum327 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum325 (mem180 Elkies28.K28Q046.datum325 hm0) ⟨36142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum326 (mem180 Elkies28.K28Q046.datum326 hm1) ⟨36143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum327 (mem180 Elkies28.K28Q046.datum327 hm2) ⟨36144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139683

namespace Row139684
local instance : Fact (Nat.Prime 430333) := ⟨Elkies28.K28Q046.datum329.prime⟩
noncomputable def split : SplitData 430333 where
  t0 := Elkies28.K28Q046.datum329.translatedRoot
  t1 := Elkies28.K28Q046.datum330.translatedRoot
  t2 := Elkies28.K28Q046.datum331.translatedRoot
  exponent := Elkies28.K28Q046.datum329.exponent
  root0 := Elkies28.K28Q046.datum329.root
  root1 := Elkies28.K28Q046.datum330.root
  root2 := Elkies28.K28Q046.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36146, by decide⟩ ⟨36147, by decide⟩ ⟨36148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139684) = [(36146, 2), (36147, 2), (36148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum329 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum330 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum331 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum329 (mem180 Elkies28.K28Q046.datum329 hm0) ⟨36146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum330 (mem180 Elkies28.K28Q046.datum330 hm1) ⟨36147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum331 (mem180 Elkies28.K28Q046.datum331 hm2) ⟨36148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139684

namespace Row139685
local instance : Fact (Nat.Prime 430663) := ⟨Elkies28.K28Q046.datum345.prime⟩
noncomputable def split : SplitData 430663 where
  t0 := Elkies28.K28Q046.datum345.translatedRoot
  t1 := Elkies28.K28Q046.datum346.translatedRoot
  t2 := Elkies28.K28Q046.datum347.translatedRoot
  exponent := Elkies28.K28Q046.datum345.exponent
  root0 := Elkies28.K28Q046.datum345.root
  root1 := Elkies28.K28Q046.datum346.root
  root2 := Elkies28.K28Q046.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36162, by decide⟩ ⟨36163, by decide⟩ ⟨36164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139685) = [(36162, 2), (36163, 2), (36164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum345 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum346 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum347 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum345 (mem180 Elkies28.K28Q046.datum345 hm0) ⟨36162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum346 (mem180 Elkies28.K28Q046.datum346 hm1) ⟨36163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum347 (mem180 Elkies28.K28Q046.datum347 hm2) ⟨36164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139685

namespace Row139686
local instance : Fact (Nat.Prime 430691) := ⟨Elkies28.K28Q046.datum348.prime⟩
noncomputable def split : SplitData 430691 where
  t0 := Elkies28.K28Q046.datum348.translatedRoot
  t1 := Elkies28.K28Q046.datum349.translatedRoot
  t2 := Elkies28.K28Q046.datum350.translatedRoot
  exponent := Elkies28.K28Q046.datum348.exponent
  root0 := Elkies28.K28Q046.datum348.root
  root1 := Elkies28.K28Q046.datum349.root
  root2 := Elkies28.K28Q046.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36165, by decide⟩ ⟨36166, by decide⟩ ⟨36167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139686) = [(36165, 2), (36166, 2), (36167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum348 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum349 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum350 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum348 (mem180 Elkies28.K28Q046.datum348 hm0) ⟨36165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum349 (mem180 Elkies28.K28Q046.datum349 hm1) ⟨36166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum350 (mem180 Elkies28.K28Q046.datum350 hm2) ⟨36167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139686

namespace Row139687
local instance : Fact (Nat.Prime 430741) := ⟨Elkies28.K28Q046.datum355.prime⟩
noncomputable def split : SplitData 430741 where
  t0 := Elkies28.K28Q046.datum355.translatedRoot
  t1 := Elkies28.K28Q046.datum356.translatedRoot
  t2 := Elkies28.K28Q046.datum357.translatedRoot
  exponent := Elkies28.K28Q046.datum355.exponent
  root0 := Elkies28.K28Q046.datum355.root
  root1 := Elkies28.K28Q046.datum356.root
  root2 := Elkies28.K28Q046.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36172, by decide⟩ ⟨36173, by decide⟩ ⟨36174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139687) = [(36172, 2), (36173, 2), (36174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum355 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum356 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum357 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum355 (mem180 Elkies28.K28Q046.datum355 hm0) ⟨36172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum356 (mem180 Elkies28.K28Q046.datum356 hm1) ⟨36173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum357 (mem180 Elkies28.K28Q046.datum357 hm2) ⟨36174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139687

namespace Row139688
local instance : Fact (Nat.Prime 430907) := ⟨Elkies28.K28Q046.datum373.prime⟩
noncomputable def split : SplitData 430907 where
  t0 := Elkies28.K28Q046.datum373.translatedRoot
  t1 := Elkies28.K28Q046.datum374.translatedRoot
  t2 := Elkies28.K28Q046.datum375.translatedRoot
  exponent := Elkies28.K28Q046.datum373.exponent
  root0 := Elkies28.K28Q046.datum373.root
  root1 := Elkies28.K28Q046.datum374.root
  root2 := Elkies28.K28Q046.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36190, by decide⟩ ⟨36191, by decide⟩ ⟨36192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139688) = [(36190, 2), (36191, 2), (36192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum373 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum374 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum375 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum373 (mem180 Elkies28.K28Q046.datum373 hm0) ⟨36190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum374 (mem180 Elkies28.K28Q046.datum374 hm1) ⟨36191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum375 (mem180 Elkies28.K28Q046.datum375 hm2) ⟨36192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139688

namespace Row139689
local instance : Fact (Nat.Prime 430979) := ⟨Elkies28.K28Q046.datum378.prime⟩
noncomputable def split : SplitData 430979 where
  t0 := Elkies28.K28Q046.datum378.translatedRoot
  t1 := Elkies28.K28Q046.datum379.translatedRoot
  t2 := Elkies28.K28Q046.datum380.translatedRoot
  exponent := Elkies28.K28Q046.datum378.exponent
  root0 := Elkies28.K28Q046.datum378.root
  root1 := Elkies28.K28Q046.datum379.root
  root2 := Elkies28.K28Q046.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36195, by decide⟩ ⟨36196, by decide⟩ ⟨36197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139689) = [(36195, 2), (36196, 2), (36197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum378 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum379 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum380 ∈ Elkies28.K28C180.rawData := by simp [Elkies28.K28C180.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum378 (mem180 Elkies28.K28Q046.datum378 hm0) ⟨36195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum379 (mem180 Elkies28.K28Q046.datum379 hm1) ⟨36196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum380 (mem180 Elkies28.K28Q046.datum380 hm2) ⟨36197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139689

namespace Row139690
local instance : Fact (Nat.Prime 431141) := ⟨Elkies28.K28Q046.datum386.prime⟩
noncomputable def split : SplitData 431141 where
  t0 := Elkies28.K28Q046.datum386.translatedRoot
  t1 := Elkies28.K28Q046.datum387.translatedRoot
  t2 := Elkies28.K28Q046.datum388.translatedRoot
  exponent := Elkies28.K28Q046.datum386.exponent
  root0 := Elkies28.K28Q046.datum386.root
  root1 := Elkies28.K28Q046.datum387.root
  root2 := Elkies28.K28Q046.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36203, by decide⟩ ⟨36204, by decide⟩ ⟨36205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139690) = [(36203, 2), (36204, 2), (36205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum386 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum387 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum388 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum386 (mem181 Elkies28.K28Q046.datum386 hm0) ⟨36203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum387 (mem181 Elkies28.K28Q046.datum387 hm1) ⟨36204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum388 (mem181 Elkies28.K28Q046.datum388 hm2) ⟨36205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139690

namespace Row139691
local instance : Fact (Nat.Prime 431269) := ⟨Elkies28.K28Q046.datum394.prime⟩
noncomputable def split : SplitData 431269 where
  t0 := Elkies28.K28Q046.datum394.translatedRoot
  t1 := Elkies28.K28Q046.datum395.translatedRoot
  t2 := Elkies28.K28Q046.datum396.translatedRoot
  exponent := Elkies28.K28Q046.datum394.exponent
  root0 := Elkies28.K28Q046.datum394.root
  root1 := Elkies28.K28Q046.datum395.root
  root2 := Elkies28.K28Q046.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36211, by decide⟩ ⟨36212, by decide⟩ ⟨36213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139691) = [(36211, 2), (36212, 2), (36213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum394 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum395 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum396 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum394 (mem181 Elkies28.K28Q046.datum394 hm0) ⟨36211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum395 (mem181 Elkies28.K28Q046.datum395 hm1) ⟨36212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum396 (mem181 Elkies28.K28Q046.datum396 hm2) ⟨36213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139691

namespace Row139692
local instance : Fact (Nat.Prime 431441) := ⟨Elkies28.K28Q047.datum004.prime⟩
noncomputable def split : SplitData 431441 where
  t0 := Elkies28.K28Q047.datum004.translatedRoot
  t1 := Elkies28.K28Q047.datum005.translatedRoot
  t2 := Elkies28.K28Q047.datum006.translatedRoot
  exponent := Elkies28.K28Q047.datum004.exponent
  root0 := Elkies28.K28Q047.datum004.root
  root1 := Elkies28.K28Q047.datum005.root
  root2 := Elkies28.K28Q047.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36221, by decide⟩ ⟨36222, by decide⟩ ⟨36223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139692) = [(36221, 2), (36222, 2), (36223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum004 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum005 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum006 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum004 (mem181 Elkies28.K28Q047.datum004 hm0) ⟨36221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum005 (mem181 Elkies28.K28Q047.datum005 hm1) ⟨36222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum006 (mem181 Elkies28.K28Q047.datum006 hm2) ⟨36223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139692

namespace Row139693
local instance : Fact (Nat.Prime 431521) := ⟨Elkies28.K28Q047.datum009.prime⟩
noncomputable def split : SplitData 431521 where
  t0 := Elkies28.K28Q047.datum009.translatedRoot
  t1 := Elkies28.K28Q047.datum010.translatedRoot
  t2 := Elkies28.K28Q047.datum011.translatedRoot
  exponent := Elkies28.K28Q047.datum009.exponent
  root0 := Elkies28.K28Q047.datum009.root
  root1 := Elkies28.K28Q047.datum010.root
  root2 := Elkies28.K28Q047.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36226, by decide⟩ ⟨36227, by decide⟩ ⟨36228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139693) = [(36226, 2), (36227, 2), (36228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum009 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum010 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum011 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum009 (mem181 Elkies28.K28Q047.datum009 hm0) ⟨36226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum010 (mem181 Elkies28.K28Q047.datum010 hm1) ⟨36227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum011 (mem181 Elkies28.K28Q047.datum011 hm2) ⟨36228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139693

namespace Row139694
local instance : Fact (Nat.Prime 431581) := ⟨Elkies28.K28Q047.datum014.prime⟩
noncomputable def split : SplitData 431581 where
  t0 := Elkies28.K28Q047.datum014.translatedRoot
  t1 := Elkies28.K28Q047.datum015.translatedRoot
  t2 := Elkies28.K28Q047.datum016.translatedRoot
  exponent := Elkies28.K28Q047.datum014.exponent
  root0 := Elkies28.K28Q047.datum014.root
  root1 := Elkies28.K28Q047.datum015.root
  root2 := Elkies28.K28Q047.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36231, by decide⟩ ⟨36232, by decide⟩ ⟨36233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139694) = [(36231, 2), (36232, 2), (36233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum014 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum015 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum016 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum014 (mem181 Elkies28.K28Q047.datum014 hm0) ⟨36231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum015 (mem181 Elkies28.K28Q047.datum015 hm1) ⟨36232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum016 (mem181 Elkies28.K28Q047.datum016 hm2) ⟨36233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139694

namespace Row139695
local instance : Fact (Nat.Prime 431603) := ⟨Elkies28.K28Q047.datum018.prime⟩
noncomputable def split : SplitData 431603 where
  t0 := Elkies28.K28Q047.datum018.translatedRoot
  t1 := Elkies28.K28Q047.datum019.translatedRoot
  t2 := Elkies28.K28Q047.datum020.translatedRoot
  exponent := Elkies28.K28Q047.datum018.exponent
  root0 := Elkies28.K28Q047.datum018.root
  root1 := Elkies28.K28Q047.datum019.root
  root2 := Elkies28.K28Q047.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36235, by decide⟩ ⟨36236, by decide⟩ ⟨36237, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139695) = [(36235, 2), (36236, 2), (36237, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum018 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum019 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum020 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum018 (mem181 Elkies28.K28Q047.datum018 hm0) ⟨36235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum019 (mem181 Elkies28.K28Q047.datum019 hm1) ⟨36236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum020 (mem181 Elkies28.K28Q047.datum020 hm2) ⟨36237, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139695

namespace Row139696
local instance : Fact (Nat.Prime 431659) := ⟨Elkies28.K28Q047.datum023.prime⟩
noncomputable def split : SplitData 431659 where
  t0 := Elkies28.K28Q047.datum023.translatedRoot
  t1 := Elkies28.K28Q047.datum024.translatedRoot
  t2 := Elkies28.K28Q047.datum025.translatedRoot
  exponent := Elkies28.K28Q047.datum023.exponent
  root0 := Elkies28.K28Q047.datum023.root
  root1 := Elkies28.K28Q047.datum024.root
  root2 := Elkies28.K28Q047.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36240, by decide⟩ ⟨36241, by decide⟩ ⟨36242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139696) = [(36240, 2), (36241, 2), (36242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum023 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum024 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum025 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum023 (mem181 Elkies28.K28Q047.datum023 hm0) ⟨36240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum024 (mem181 Elkies28.K28Q047.datum024 hm1) ⟨36241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum025 (mem181 Elkies28.K28Q047.datum025 hm2) ⟨36242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139696

namespace Row139697
local instance : Fact (Nat.Prime 431777) := ⟨Elkies28.K28Q047.datum030.prime⟩
noncomputable def split : SplitData 431777 where
  t0 := Elkies28.K28Q047.datum030.translatedRoot
  t1 := Elkies28.K28Q047.datum031.translatedRoot
  t2 := Elkies28.K28Q047.datum032.translatedRoot
  exponent := Elkies28.K28Q047.datum030.exponent
  root0 := Elkies28.K28Q047.datum030.root
  root1 := Elkies28.K28Q047.datum031.root
  root2 := Elkies28.K28Q047.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36247, by decide⟩ ⟨36248, by decide⟩ ⟨36249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139697) = [(36247, 2), (36248, 2), (36249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum030 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum031 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum032 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum030 (mem181 Elkies28.K28Q047.datum030 hm0) ⟨36247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum031 (mem181 Elkies28.K28Q047.datum031 hm1) ⟨36248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum032 (mem181 Elkies28.K28Q047.datum032 hm2) ⟨36249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139697

namespace Row139698
local instance : Fact (Nat.Prime 431833) := ⟨Elkies28.K28Q047.datum036.prime⟩
noncomputable def split : SplitData 431833 where
  t0 := Elkies28.K28Q047.datum036.translatedRoot
  t1 := Elkies28.K28Q047.datum037.translatedRoot
  t2 := Elkies28.K28Q047.datum038.translatedRoot
  exponent := Elkies28.K28Q047.datum036.exponent
  root0 := Elkies28.K28Q047.datum036.root
  root1 := Elkies28.K28Q047.datum037.root
  root2 := Elkies28.K28Q047.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36253, by decide⟩ ⟨36254, by decide⟩ ⟨36255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139698) = [(36253, 2), (36254, 2), (36255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum036 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum037 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum038 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum036 (mem181 Elkies28.K28Q047.datum036 hm0) ⟨36253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum037 (mem181 Elkies28.K28Q047.datum037 hm1) ⟨36254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum038 (mem181 Elkies28.K28Q047.datum038 hm2) ⟨36255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139698

namespace Row139699
local instance : Fact (Nat.Prime 431869) := ⟨Elkies28.K28Q047.datum041.prime⟩
noncomputable def split : SplitData 431869 where
  t0 := Elkies28.K28Q047.datum041.translatedRoot
  t1 := Elkies28.K28Q047.datum042.translatedRoot
  t2 := Elkies28.K28Q047.datum043.translatedRoot
  exponent := Elkies28.K28Q047.datum041.exponent
  root0 := Elkies28.K28Q047.datum041.root
  root1 := Elkies28.K28Q047.datum042.root
  root2 := Elkies28.K28Q047.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36258, by decide⟩ ⟨36259, by decide⟩ ⟨36260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139699) = [(36258, 2), (36259, 2), (36260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum041 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum042 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum043 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum041 (mem181 Elkies28.K28Q047.datum041 hm0) ⟨36258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum042 (mem181 Elkies28.K28Q047.datum042 hm1) ⟨36259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum043 (mem181 Elkies28.K28Q047.datum043 hm2) ⟨36260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139699

namespace Row139700
local instance : Fact (Nat.Prime 431887) := ⟨Elkies28.K28Q047.datum045.prime⟩
noncomputable def split : SplitData 431887 where
  t0 := Elkies28.K28Q047.datum045.translatedRoot
  t1 := Elkies28.K28Q047.datum046.translatedRoot
  t2 := Elkies28.K28Q047.datum047.translatedRoot
  exponent := Elkies28.K28Q047.datum045.exponent
  root0 := Elkies28.K28Q047.datum045.root
  root1 := Elkies28.K28Q047.datum046.root
  root2 := Elkies28.K28Q047.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36262, by decide⟩ ⟨36263, by decide⟩ ⟨36264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139700) = [(36262, 2), (36263, 2), (36264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum045 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum046 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum047 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum045 (mem181 Elkies28.K28Q047.datum045 hm0) ⟨36262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum046 (mem181 Elkies28.K28Q047.datum046 hm1) ⟨36263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum047 (mem181 Elkies28.K28Q047.datum047 hm2) ⟨36264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139700

namespace Row139701
local instance : Fact (Nat.Prime 432067) := ⟨Elkies28.K28Q047.datum057.prime⟩
noncomputable def split : SplitData 432067 where
  t0 := Elkies28.K28Q047.datum057.translatedRoot
  t1 := Elkies28.K28Q047.datum058.translatedRoot
  t2 := Elkies28.K28Q047.datum059.translatedRoot
  exponent := Elkies28.K28Q047.datum057.exponent
  root0 := Elkies28.K28Q047.datum057.root
  root1 := Elkies28.K28Q047.datum058.root
  root2 := Elkies28.K28Q047.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36274, by decide⟩ ⟨36275, by decide⟩ ⟨36276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139701) = [(36274, 2), (36275, 2), (36276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum057 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum058 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum059 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum057 (mem181 Elkies28.K28Q047.datum057 hm0) ⟨36274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum058 (mem181 Elkies28.K28Q047.datum058 hm1) ⟨36275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum059 (mem181 Elkies28.K28Q047.datum059 hm2) ⟨36276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139701

namespace Row139702
local instance : Fact (Nat.Prime 432143) := ⟨Elkies28.K28Q047.datum065.prime⟩
noncomputable def split : SplitData 432143 where
  t0 := Elkies28.K28Q047.datum065.translatedRoot
  t1 := Elkies28.K28Q047.datum066.translatedRoot
  t2 := Elkies28.K28Q047.datum067.translatedRoot
  exponent := Elkies28.K28Q047.datum065.exponent
  root0 := Elkies28.K28Q047.datum065.root
  root1 := Elkies28.K28Q047.datum066.root
  root2 := Elkies28.K28Q047.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36282, by decide⟩ ⟨36283, by decide⟩ ⟨36284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139702) = [(36282, 2), (36283, 2), (36284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum065 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum066 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum067 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum065 (mem181 Elkies28.K28Q047.datum065 hm0) ⟨36282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum066 (mem181 Elkies28.K28Q047.datum066 hm1) ⟨36283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum067 (mem181 Elkies28.K28Q047.datum067 hm2) ⟨36284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139702

namespace Row139703
local instance : Fact (Nat.Prime 432161) := ⟨Elkies28.K28Q047.datum068.prime⟩
noncomputable def split : SplitData 432161 where
  t0 := Elkies28.K28Q047.datum068.translatedRoot
  t1 := Elkies28.K28Q047.datum069.translatedRoot
  t2 := Elkies28.K28Q047.datum070.translatedRoot
  exponent := Elkies28.K28Q047.datum068.exponent
  root0 := Elkies28.K28Q047.datum068.root
  root1 := Elkies28.K28Q047.datum069.root
  root2 := Elkies28.K28Q047.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36285, by decide⟩ ⟨36286, by decide⟩ ⟨36287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139703) = [(36285, 2), (36286, 2), (36287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum068 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum069 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum070 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum068 (mem181 Elkies28.K28Q047.datum068 hm0) ⟨36285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum069 (mem181 Elkies28.K28Q047.datum069 hm1) ⟨36286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum070 (mem181 Elkies28.K28Q047.datum070 hm2) ⟨36287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139703

namespace Row139704
local instance : Fact (Nat.Prime 432287) := ⟨Elkies28.K28Q047.datum076.prime⟩
noncomputable def split : SplitData 432287 where
  t0 := Elkies28.K28Q047.datum076.translatedRoot
  t1 := Elkies28.K28Q047.datum077.translatedRoot
  t2 := Elkies28.K28Q047.datum078.translatedRoot
  exponent := Elkies28.K28Q047.datum076.exponent
  root0 := Elkies28.K28Q047.datum076.root
  root1 := Elkies28.K28Q047.datum077.root
  root2 := Elkies28.K28Q047.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36293, by decide⟩ ⟨36294, by decide⟩ ⟨36295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139704) = [(36293, 2), (36294, 2), (36295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum076 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum077 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum078 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum076 (mem181 Elkies28.K28Q047.datum076 hm0) ⟨36293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum077 (mem181 Elkies28.K28Q047.datum077 hm1) ⟨36294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum078 (mem181 Elkies28.K28Q047.datum078 hm2) ⟨36295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139704

namespace Row139705
local instance : Fact (Nat.Prime 432301) := ⟨Elkies28.K28Q047.datum079.prime⟩
noncomputable def split : SplitData 432301 where
  t0 := Elkies28.K28Q047.datum079.translatedRoot
  t1 := Elkies28.K28Q047.datum080.translatedRoot
  t2 := Elkies28.K28Q047.datum081.translatedRoot
  exponent := Elkies28.K28Q047.datum079.exponent
  root0 := Elkies28.K28Q047.datum079.root
  root1 := Elkies28.K28Q047.datum080.root
  root2 := Elkies28.K28Q047.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36296, by decide⟩ ⟨36297, by decide⟩ ⟨36298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139705) = [(36296, 2), (36297, 2), (36298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum079 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum080 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum081 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum079 (mem181 Elkies28.K28Q047.datum079 hm0) ⟨36296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum080 (mem181 Elkies28.K28Q047.datum080 hm1) ⟨36297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum081 (mem181 Elkies28.K28Q047.datum081 hm2) ⟨36298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139705

namespace Row139706
local instance : Fact (Nat.Prime 432349) := ⟨Elkies28.K28Q047.datum085.prime⟩
noncomputable def split : SplitData 432349 where
  t0 := Elkies28.K28Q047.datum085.translatedRoot
  t1 := Elkies28.K28Q047.datum086.translatedRoot
  t2 := Elkies28.K28Q047.datum087.translatedRoot
  exponent := Elkies28.K28Q047.datum085.exponent
  root0 := Elkies28.K28Q047.datum085.root
  root1 := Elkies28.K28Q047.datum086.root
  root2 := Elkies28.K28Q047.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36302, by decide⟩ ⟨36303, by decide⟩ ⟨36304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139706) = [(36302, 2), (36303, 2), (36304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum085 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum086 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum087 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum085 (mem181 Elkies28.K28Q047.datum085 hm0) ⟨36302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum086 (mem181 Elkies28.K28Q047.datum086 hm1) ⟨36303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum087 (mem181 Elkies28.K28Q047.datum087 hm2) ⟨36304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139706

namespace Row139707
local instance : Fact (Nat.Prime 432401) := ⟨Elkies28.K28Q047.datum091.prime⟩
noncomputable def split : SplitData 432401 where
  t0 := Elkies28.K28Q047.datum091.translatedRoot
  t1 := Elkies28.K28Q047.datum092.translatedRoot
  t2 := Elkies28.K28Q047.datum093.translatedRoot
  exponent := Elkies28.K28Q047.datum091.exponent
  root0 := Elkies28.K28Q047.datum091.root
  root1 := Elkies28.K28Q047.datum092.root
  root2 := Elkies28.K28Q047.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36308, by decide⟩ ⟨36309, by decide⟩ ⟨36310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139707) = [(36308, 2), (36309, 2), (36310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum091 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum092 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum093 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum091 (mem181 Elkies28.K28Q047.datum091 hm0) ⟨36308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum092 (mem181 Elkies28.K28Q047.datum092 hm1) ⟨36309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum093 (mem181 Elkies28.K28Q047.datum093 hm2) ⟨36310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139707

namespace Row139708
local instance : Fact (Nat.Prime 432433) := ⟨Elkies28.K28Q047.datum095.prime⟩
noncomputable def split : SplitData 432433 where
  t0 := Elkies28.K28Q047.datum095.translatedRoot
  t1 := Elkies28.K28Q047.datum096.translatedRoot
  t2 := Elkies28.K28Q047.datum097.translatedRoot
  exponent := Elkies28.K28Q047.datum095.exponent
  root0 := Elkies28.K28Q047.datum095.root
  root1 := Elkies28.K28Q047.datum096.root
  root2 := Elkies28.K28Q047.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36312, by decide⟩ ⟨36313, by decide⟩ ⟨36314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139708) = [(36312, 2), (36313, 2), (36314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum095 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum096 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum097 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum095 (mem181 Elkies28.K28Q047.datum095 hm0) ⟨36312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum096 (mem181 Elkies28.K28Q047.datum096 hm1) ⟨36313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum097 (mem181 Elkies28.K28Q047.datum097 hm2) ⟨36314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139708

namespace Row139709
local instance : Fact (Nat.Prime 432479) := ⟨Elkies28.K28Q047.datum099.prime⟩
noncomputable def split : SplitData 432479 where
  t0 := Elkies28.K28Q047.datum099.translatedRoot
  t1 := Elkies28.K28Q047.datum100.translatedRoot
  t2 := Elkies28.K28Q047.datum101.translatedRoot
  exponent := Elkies28.K28Q047.datum099.exponent
  root0 := Elkies28.K28Q047.datum099.root
  root1 := Elkies28.K28Q047.datum100.root
  root2 := Elkies28.K28Q047.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36316, by decide⟩ ⟨36317, by decide⟩ ⟨36318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139709) = [(36316, 2), (36317, 2), (36318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum099 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum100 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum101 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum099 (mem181 Elkies28.K28Q047.datum099 hm0) ⟨36316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum100 (mem181 Elkies28.K28Q047.datum100 hm1) ⟨36317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum101 (mem181 Elkies28.K28Q047.datum101 hm2) ⟨36318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139709

namespace Row139710
local instance : Fact (Nat.Prime 432499) := ⟨Elkies28.K28Q047.datum102.prime⟩
noncomputable def split : SplitData 432499 where
  t0 := Elkies28.K28Q047.datum102.translatedRoot
  t1 := Elkies28.K28Q047.datum103.translatedRoot
  t2 := Elkies28.K28Q047.datum104.translatedRoot
  exponent := Elkies28.K28Q047.datum102.exponent
  root0 := Elkies28.K28Q047.datum102.root
  root1 := Elkies28.K28Q047.datum103.root
  root2 := Elkies28.K28Q047.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36319, by decide⟩ ⟨36320, by decide⟩ ⟨36321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139710) = [(36319, 2), (36320, 2), (36321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum102 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum103 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum104 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum102 (mem181 Elkies28.K28Q047.datum102 hm0) ⟨36319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum103 (mem181 Elkies28.K28Q047.datum103 hm1) ⟨36320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum104 (mem181 Elkies28.K28Q047.datum104 hm2) ⟨36321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139710

namespace Row139711
local instance : Fact (Nat.Prime 432503) := ⟨Elkies28.K28Q047.datum105.prime⟩
noncomputable def split : SplitData 432503 where
  t0 := Elkies28.K28Q047.datum105.translatedRoot
  t1 := Elkies28.K28Q047.datum106.translatedRoot
  t2 := Elkies28.K28Q047.datum107.translatedRoot
  exponent := Elkies28.K28Q047.datum105.exponent
  root0 := Elkies28.K28Q047.datum105.root
  root1 := Elkies28.K28Q047.datum106.root
  root2 := Elkies28.K28Q047.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36322, by decide⟩ ⟨36323, by decide⟩ ⟨36324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139711) = [(36322, 2), (36323, 2), (36324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum105 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum106 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum107 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum105 (mem181 Elkies28.K28Q047.datum105 hm0) ⟨36322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum106 (mem181 Elkies28.K28Q047.datum106 hm1) ⟨36323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum107 (mem181 Elkies28.K28Q047.datum107 hm2) ⟨36324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139711

namespace Row139712
local instance : Fact (Nat.Prime 432793) := ⟨Elkies28.K28Q047.datum123.prime⟩
noncomputable def split : SplitData 432793 where
  t0 := Elkies28.K28Q047.datum123.translatedRoot
  t1 := Elkies28.K28Q047.datum124.translatedRoot
  t2 := Elkies28.K28Q047.datum125.translatedRoot
  exponent := Elkies28.K28Q047.datum123.exponent
  root0 := Elkies28.K28Q047.datum123.root
  root1 := Elkies28.K28Q047.datum124.root
  root2 := Elkies28.K28Q047.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36340, by decide⟩ ⟨36341, by decide⟩ ⟨36342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139712) = [(36340, 2), (36341, 2), (36342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum123 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum124 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum125 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum123 (mem181 Elkies28.K28Q047.datum123 hm0) ⟨36340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum124 (mem181 Elkies28.K28Q047.datum124 hm1) ⟨36341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum125 (mem181 Elkies28.K28Q047.datum125 hm2) ⟨36342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139712

namespace Row139713
local instance : Fact (Nat.Prime 432857) := ⟨Elkies28.K28Q047.datum127.prime⟩
noncomputable def split : SplitData 432857 where
  t0 := Elkies28.K28Q047.datum127.translatedRoot
  t1 := Elkies28.K28Q047.datum128.translatedRoot
  t2 := Elkies28.K28Q047.datum129.translatedRoot
  exponent := Elkies28.K28Q047.datum127.exponent
  root0 := Elkies28.K28Q047.datum127.root
  root1 := Elkies28.K28Q047.datum128.root
  root2 := Elkies28.K28Q047.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36344, by decide⟩ ⟨36345, by decide⟩ ⟨36346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139713) = [(36344, 2), (36345, 2), (36346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum127 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum128 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum129 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum127 (mem181 Elkies28.K28Q047.datum127 hm0) ⟨36344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum128 (mem181 Elkies28.K28Q047.datum128 hm1) ⟨36345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum129 (mem181 Elkies28.K28Q047.datum129 hm2) ⟨36346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139713

namespace Row139714
local instance : Fact (Nat.Prime 433051) := ⟨Elkies28.K28Q047.datum133.prime⟩
noncomputable def split : SplitData 433051 where
  t0 := Elkies28.K28Q047.datum133.translatedRoot
  t1 := Elkies28.K28Q047.datum134.translatedRoot
  t2 := Elkies28.K28Q047.datum135.translatedRoot
  exponent := Elkies28.K28Q047.datum133.exponent
  root0 := Elkies28.K28Q047.datum133.root
  root1 := Elkies28.K28Q047.datum134.root
  root2 := Elkies28.K28Q047.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36350, by decide⟩ ⟨36351, by decide⟩ ⟨36352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139714) = [(36350, 2), (36351, 2), (36352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum133 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum134 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum135 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum133 (mem181 Elkies28.K28Q047.datum133 hm0) ⟨36350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum134 (mem181 Elkies28.K28Q047.datum134 hm1) ⟨36351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum135 (mem181 Elkies28.K28Q047.datum135 hm2) ⟨36352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139714

namespace Row139715
local instance : Fact (Nat.Prime 433267) := ⟨Elkies28.K28Q047.datum146.prime⟩
noncomputable def split : SplitData 433267 where
  t0 := Elkies28.K28Q047.datum146.translatedRoot
  t1 := Elkies28.K28Q047.datum147.translatedRoot
  t2 := Elkies28.K28Q047.datum148.translatedRoot
  exponent := Elkies28.K28Q047.datum146.exponent
  root0 := Elkies28.K28Q047.datum146.root
  root1 := Elkies28.K28Q047.datum147.root
  root2 := Elkies28.K28Q047.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36363, by decide⟩ ⟨36364, by decide⟩ ⟨36365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139715) = [(36363, 2), (36364, 2), (36365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum146 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum147 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum148 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum146 (mem181 Elkies28.K28Q047.datum146 hm0) ⟨36363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum147 (mem181 Elkies28.K28Q047.datum147 hm1) ⟨36364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum148 (mem181 Elkies28.K28Q047.datum148 hm2) ⟨36365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139715

namespace Row139716
local instance : Fact (Nat.Prime 433319) := ⟨Elkies28.K28Q047.datum151.prime⟩
noncomputable def split : SplitData 433319 where
  t0 := Elkies28.K28Q047.datum151.translatedRoot
  t1 := Elkies28.K28Q047.datum152.translatedRoot
  t2 := Elkies28.K28Q047.datum153.translatedRoot
  exponent := Elkies28.K28Q047.datum151.exponent
  root0 := Elkies28.K28Q047.datum151.root
  root1 := Elkies28.K28Q047.datum152.root
  root2 := Elkies28.K28Q047.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36368, by decide⟩ ⟨36369, by decide⟩ ⟨36370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139716) = [(36368, 2), (36369, 2), (36370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum151 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum152 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum153 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum151 (mem181 Elkies28.K28Q047.datum151 hm0) ⟨36368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum152 (mem181 Elkies28.K28Q047.datum152 hm1) ⟨36369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum153 (mem181 Elkies28.K28Q047.datum153 hm2) ⟨36370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139716

namespace Row139717
local instance : Fact (Nat.Prime 433357) := ⟨Elkies28.K28Q047.datum155.prime⟩
noncomputable def split : SplitData 433357 where
  t0 := Elkies28.K28Q047.datum155.translatedRoot
  t1 := Elkies28.K28Q047.datum156.translatedRoot
  t2 := Elkies28.K28Q047.datum157.translatedRoot
  exponent := Elkies28.K28Q047.datum155.exponent
  root0 := Elkies28.K28Q047.datum155.root
  root1 := Elkies28.K28Q047.datum156.root
  root2 := Elkies28.K28Q047.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36372, by decide⟩ ⟨36373, by decide⟩ ⟨36374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139717) = [(36372, 2), (36373, 2), (36374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum155 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum156 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum157 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum155 (mem181 Elkies28.K28Q047.datum155 hm0) ⟨36372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum156 (mem181 Elkies28.K28Q047.datum156 hm1) ⟨36373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum157 (mem181 Elkies28.K28Q047.datum157 hm2) ⟨36374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139717

namespace Row139718
local instance : Fact (Nat.Prime 433369) := ⟨Elkies28.K28Q047.datum159.prime⟩
noncomputable def split : SplitData 433369 where
  t0 := Elkies28.K28Q047.datum159.translatedRoot
  t1 := Elkies28.K28Q047.datum160.translatedRoot
  t2 := Elkies28.K28Q047.datum161.translatedRoot
  exponent := Elkies28.K28Q047.datum159.exponent
  root0 := Elkies28.K28Q047.datum159.root
  root1 := Elkies28.K28Q047.datum160.root
  root2 := Elkies28.K28Q047.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36376, by decide⟩ ⟨36377, by decide⟩ ⟨36378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139718) = [(36376, 2), (36377, 2), (36378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum159 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum160 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum161 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum159 (mem181 Elkies28.K28Q047.datum159 hm0) ⟨36376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum160 (mem181 Elkies28.K28Q047.datum160 hm1) ⟨36377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum161 (mem181 Elkies28.K28Q047.datum161 hm2) ⟨36378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139718

namespace Row139719
local instance : Fact (Nat.Prime 433399) := ⟨Elkies28.K28Q047.datum163.prime⟩
noncomputable def split : SplitData 433399 where
  t0 := Elkies28.K28Q047.datum163.translatedRoot
  t1 := Elkies28.K28Q047.datum164.translatedRoot
  t2 := Elkies28.K28Q047.datum165.translatedRoot
  exponent := Elkies28.K28Q047.datum163.exponent
  root0 := Elkies28.K28Q047.datum163.root
  root1 := Elkies28.K28Q047.datum164.root
  root2 := Elkies28.K28Q047.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36380, by decide⟩ ⟨36381, by decide⟩ ⟨36382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139719) = [(36380, 2), (36381, 2), (36382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum163 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum164 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum165 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum163 (mem181 Elkies28.K28Q047.datum163 hm0) ⟨36380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum164 (mem181 Elkies28.K28Q047.datum164 hm1) ⟨36381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum165 (mem181 Elkies28.K28Q047.datum165 hm2) ⟨36382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139719

namespace Row139720
local instance : Fact (Nat.Prime 433453) := ⟨Elkies28.K28Q047.datum168.prime⟩
noncomputable def split : SplitData 433453 where
  t0 := Elkies28.K28Q047.datum168.translatedRoot
  t1 := Elkies28.K28Q047.datum169.translatedRoot
  t2 := Elkies28.K28Q047.datum170.translatedRoot
  exponent := Elkies28.K28Q047.datum168.exponent
  root0 := Elkies28.K28Q047.datum168.root
  root1 := Elkies28.K28Q047.datum169.root
  root2 := Elkies28.K28Q047.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36385, by decide⟩ ⟨36386, by decide⟩ ⟨36387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139720) = [(36385, 2), (36386, 2), (36387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum168 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum169 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum170 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum168 (mem181 Elkies28.K28Q047.datum168 hm0) ⟨36385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum169 (mem181 Elkies28.K28Q047.datum169 hm1) ⟨36386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum170 (mem181 Elkies28.K28Q047.datum170 hm2) ⟨36387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139720

namespace Row139721
local instance : Fact (Nat.Prime 433627) := ⟨Elkies28.K28Q047.datum177.prime⟩
noncomputable def split : SplitData 433627 where
  t0 := Elkies28.K28Q047.datum177.translatedRoot
  t1 := Elkies28.K28Q047.datum178.translatedRoot
  t2 := Elkies28.K28Q047.datum179.translatedRoot
  exponent := Elkies28.K28Q047.datum177.exponent
  root0 := Elkies28.K28Q047.datum177.root
  root1 := Elkies28.K28Q047.datum178.root
  root2 := Elkies28.K28Q047.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36394, by decide⟩ ⟨36395, by decide⟩ ⟨36396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139721) = [(36394, 2), (36395, 2), (36396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum177 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum178 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum179 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum177 (mem181 Elkies28.K28Q047.datum177 hm0) ⟨36394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum178 (mem181 Elkies28.K28Q047.datum178 hm1) ⟨36395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum179 (mem181 Elkies28.K28Q047.datum179 hm2) ⟨36396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139721

namespace Row139722
local instance : Fact (Nat.Prime 433639) := ⟨Elkies28.K28Q047.datum181.prime⟩
noncomputable def split : SplitData 433639 where
  t0 := Elkies28.K28Q047.datum181.translatedRoot
  t1 := Elkies28.K28Q047.datum182.translatedRoot
  t2 := Elkies28.K28Q047.datum183.translatedRoot
  exponent := Elkies28.K28Q047.datum181.exponent
  root0 := Elkies28.K28Q047.datum181.root
  root1 := Elkies28.K28Q047.datum182.root
  root2 := Elkies28.K28Q047.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36398, by decide⟩ ⟨36399, by decide⟩ ⟨36400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139722) = [(36398, 2), (36399, 2), (36400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum181 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum182 ∈ Elkies28.K28C181.rawData := by simp [Elkies28.K28C181.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum183 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum181 (mem181 Elkies28.K28Q047.datum181 hm0) ⟨36398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum182 (mem181 Elkies28.K28Q047.datum182 hm1) ⟨36399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum183 (mem182 Elkies28.K28Q047.datum183 hm2) ⟨36400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139722

namespace Row139723
local instance : Fact (Nat.Prime 433787) := ⟨Elkies28.K28Q047.datum193.prime⟩
noncomputable def split : SplitData 433787 where
  t0 := Elkies28.K28Q047.datum193.translatedRoot
  t1 := Elkies28.K28Q047.datum194.translatedRoot
  t2 := Elkies28.K28Q047.datum195.translatedRoot
  exponent := Elkies28.K28Q047.datum193.exponent
  root0 := Elkies28.K28Q047.datum193.root
  root1 := Elkies28.K28Q047.datum194.root
  root2 := Elkies28.K28Q047.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36410, by decide⟩ ⟨36411, by decide⟩ ⟨36412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139723) = [(36410, 2), (36411, 2), (36412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum193 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum194 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum195 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum193 (mem182 Elkies28.K28Q047.datum193 hm0) ⟨36410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum194 (mem182 Elkies28.K28Q047.datum194 hm1) ⟨36411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum195 (mem182 Elkies28.K28Q047.datum195 hm2) ⟨36412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139723

namespace Row139724
local instance : Fact (Nat.Prime 433861) := ⟨Elkies28.K28Q047.datum197.prime⟩
noncomputable def split : SplitData 433861 where
  t0 := Elkies28.K28Q047.datum197.translatedRoot
  t1 := Elkies28.K28Q047.datum198.translatedRoot
  t2 := Elkies28.K28Q047.datum199.translatedRoot
  exponent := Elkies28.K28Q047.datum197.exponent
  root0 := Elkies28.K28Q047.datum197.root
  root1 := Elkies28.K28Q047.datum198.root
  root2 := Elkies28.K28Q047.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36414, by decide⟩ ⟨36415, by decide⟩ ⟨36416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139724) = [(36414, 2), (36415, 2), (36416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum197 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum198 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum199 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum197 (mem182 Elkies28.K28Q047.datum197 hm0) ⟨36414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum198 (mem182 Elkies28.K28Q047.datum198 hm1) ⟨36415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum199 (mem182 Elkies28.K28Q047.datum199 hm2) ⟨36416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139724

namespace Row139725
local instance : Fact (Nat.Prime 433931) := ⟨Elkies28.K28Q047.datum203.prime⟩
noncomputable def split : SplitData 433931 where
  t0 := Elkies28.K28Q047.datum203.translatedRoot
  t1 := Elkies28.K28Q047.datum204.translatedRoot
  t2 := Elkies28.K28Q047.datum205.translatedRoot
  exponent := Elkies28.K28Q047.datum203.exponent
  root0 := Elkies28.K28Q047.datum203.root
  root1 := Elkies28.K28Q047.datum204.root
  root2 := Elkies28.K28Q047.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36420, by decide⟩ ⟨36421, by decide⟩ ⟨36422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139725) = [(36420, 2), (36421, 2), (36422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum203 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum204 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum205 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum203 (mem182 Elkies28.K28Q047.datum203 hm0) ⟨36420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum204 (mem182 Elkies28.K28Q047.datum204 hm1) ⟨36421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum205 (mem182 Elkies28.K28Q047.datum205 hm2) ⟨36422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139725

namespace Row139726
local instance : Fact (Nat.Prime 434039) := ⟨Elkies28.K28Q047.datum208.prime⟩
noncomputable def split : SplitData 434039 where
  t0 := Elkies28.K28Q047.datum208.translatedRoot
  t1 := Elkies28.K28Q047.datum209.translatedRoot
  t2 := Elkies28.K28Q047.datum210.translatedRoot
  exponent := Elkies28.K28Q047.datum208.exponent
  root0 := Elkies28.K28Q047.datum208.root
  root1 := Elkies28.K28Q047.datum209.root
  root2 := Elkies28.K28Q047.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36425, by decide⟩ ⟨36426, by decide⟩ ⟨36427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139726) = [(36425, 2), (36426, 2), (36427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum208 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum209 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum210 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum208 (mem182 Elkies28.K28Q047.datum208 hm0) ⟨36425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum209 (mem182 Elkies28.K28Q047.datum209 hm1) ⟨36426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum210 (mem182 Elkies28.K28Q047.datum210 hm2) ⟨36427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139726

namespace Row139727
local instance : Fact (Nat.Prime 434179) := ⟨Elkies28.K28Q047.datum217.prime⟩
noncomputable def split : SplitData 434179 where
  t0 := Elkies28.K28Q047.datum217.translatedRoot
  t1 := Elkies28.K28Q047.datum218.translatedRoot
  t2 := Elkies28.K28Q047.datum219.translatedRoot
  exponent := Elkies28.K28Q047.datum217.exponent
  root0 := Elkies28.K28Q047.datum217.root
  root1 := Elkies28.K28Q047.datum218.root
  root2 := Elkies28.K28Q047.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36434, by decide⟩ ⟨36435, by decide⟩ ⟨36436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139727) = [(36434, 2), (36435, 2), (36436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum217 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum218 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum219 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum217 (mem182 Elkies28.K28Q047.datum217 hm0) ⟨36434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum218 (mem182 Elkies28.K28Q047.datum218 hm1) ⟨36435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum219 (mem182 Elkies28.K28Q047.datum219 hm2) ⟨36436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139727

namespace Row139728
local instance : Fact (Nat.Prime 434191) := ⟨Elkies28.K28Q047.datum220.prime⟩
noncomputable def split : SplitData 434191 where
  t0 := Elkies28.K28Q047.datum220.translatedRoot
  t1 := Elkies28.K28Q047.datum221.translatedRoot
  t2 := Elkies28.K28Q047.datum222.translatedRoot
  exponent := Elkies28.K28Q047.datum220.exponent
  root0 := Elkies28.K28Q047.datum220.root
  root1 := Elkies28.K28Q047.datum221.root
  root2 := Elkies28.K28Q047.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36437, by decide⟩ ⟨36438, by decide⟩ ⟨36439, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139728) = [(36437, 2), (36438, 2), (36439, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum220 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum221 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum222 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum220 (mem182 Elkies28.K28Q047.datum220 hm0) ⟨36437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum221 (mem182 Elkies28.K28Q047.datum221 hm1) ⟨36438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum222 (mem182 Elkies28.K28Q047.datum222 hm2) ⟨36439, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139728

namespace Row139729
local instance : Fact (Nat.Prime 434209) := ⟨Elkies28.K28Q047.datum224.prime⟩
noncomputable def split : SplitData 434209 where
  t0 := Elkies28.K28Q047.datum224.translatedRoot
  t1 := Elkies28.K28Q047.datum225.translatedRoot
  t2 := Elkies28.K28Q047.datum226.translatedRoot
  exponent := Elkies28.K28Q047.datum224.exponent
  root0 := Elkies28.K28Q047.datum224.root
  root1 := Elkies28.K28Q047.datum225.root
  root2 := Elkies28.K28Q047.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36441, by decide⟩ ⟨36442, by decide⟩ ⟨36443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139729) = [(36441, 2), (36442, 2), (36443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum224 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum225 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum226 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum224 (mem182 Elkies28.K28Q047.datum224 hm0) ⟨36441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum225 (mem182 Elkies28.K28Q047.datum225 hm1) ⟨36442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum226 (mem182 Elkies28.K28Q047.datum226 hm2) ⟨36443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139729

namespace Row139730
local instance : Fact (Nat.Prime 434249) := ⟨Elkies28.K28Q047.datum230.prime⟩
noncomputable def split : SplitData 434249 where
  t0 := Elkies28.K28Q047.datum230.translatedRoot
  t1 := Elkies28.K28Q047.datum231.translatedRoot
  t2 := Elkies28.K28Q047.datum232.translatedRoot
  exponent := Elkies28.K28Q047.datum230.exponent
  root0 := Elkies28.K28Q047.datum230.root
  root1 := Elkies28.K28Q047.datum231.root
  root2 := Elkies28.K28Q047.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36447, by decide⟩ ⟨36448, by decide⟩ ⟨36449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139730) = [(36447, 2), (36448, 2), (36449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum230 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum231 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum232 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum230 (mem182 Elkies28.K28Q047.datum230 hm0) ⟨36447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum231 (mem182 Elkies28.K28Q047.datum231 hm1) ⟨36448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum232 (mem182 Elkies28.K28Q047.datum232 hm2) ⟨36449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139730

namespace Row139731
local instance : Fact (Nat.Prime 434267) := ⟨Elkies28.K28Q047.datum234.prime⟩
noncomputable def split : SplitData 434267 where
  t0 := Elkies28.K28Q047.datum234.translatedRoot
  t1 := Elkies28.K28Q047.datum235.translatedRoot
  t2 := Elkies28.K28Q047.datum236.translatedRoot
  exponent := Elkies28.K28Q047.datum234.exponent
  root0 := Elkies28.K28Q047.datum234.root
  root1 := Elkies28.K28Q047.datum235.root
  root2 := Elkies28.K28Q047.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36451, by decide⟩ ⟨36452, by decide⟩ ⟨36453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139731) = [(36451, 2), (36452, 2), (36453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum234 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum235 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum236 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum234 (mem182 Elkies28.K28Q047.datum234 hm0) ⟨36451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum235 (mem182 Elkies28.K28Q047.datum235 hm1) ⟨36452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum236 (mem182 Elkies28.K28Q047.datum236 hm2) ⟨36453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139731

namespace Row139732
local instance : Fact (Nat.Prime 434303) := ⟨Elkies28.K28Q047.datum239.prime⟩
noncomputable def split : SplitData 434303 where
  t0 := Elkies28.K28Q047.datum239.translatedRoot
  t1 := Elkies28.K28Q047.datum240.translatedRoot
  t2 := Elkies28.K28Q047.datum241.translatedRoot
  exponent := Elkies28.K28Q047.datum239.exponent
  root0 := Elkies28.K28Q047.datum239.root
  root1 := Elkies28.K28Q047.datum240.root
  root2 := Elkies28.K28Q047.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36456, by decide⟩ ⟨36457, by decide⟩ ⟨36458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139732) = [(36456, 2), (36457, 2), (36458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum239 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum240 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum241 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum239 (mem182 Elkies28.K28Q047.datum239 hm0) ⟨36456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum240 (mem182 Elkies28.K28Q047.datum240 hm1) ⟨36457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum241 (mem182 Elkies28.K28Q047.datum241 hm2) ⟨36458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139732

namespace Row139733
local instance : Fact (Nat.Prime 434363) := ⟨Elkies28.K28Q047.datum243.prime⟩
noncomputable def split : SplitData 434363 where
  t0 := Elkies28.K28Q047.datum243.translatedRoot
  t1 := Elkies28.K28Q047.datum244.translatedRoot
  t2 := Elkies28.K28Q047.datum245.translatedRoot
  exponent := Elkies28.K28Q047.datum243.exponent
  root0 := Elkies28.K28Q047.datum243.root
  root1 := Elkies28.K28Q047.datum244.root
  root2 := Elkies28.K28Q047.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36460, by decide⟩ ⟨36461, by decide⟩ ⟨36462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139733) = [(36460, 2), (36461, 2), (36462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum243 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum244 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum245 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum243 (mem182 Elkies28.K28Q047.datum243 hm0) ⟨36460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum244 (mem182 Elkies28.K28Q047.datum244 hm1) ⟨36461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum245 (mem182 Elkies28.K28Q047.datum245 hm2) ⟨36462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139733

namespace Row139734
local instance : Fact (Nat.Prime 434461) := ⟨Elkies28.K28Q047.datum253.prime⟩
noncomputable def split : SplitData 434461 where
  t0 := Elkies28.K28Q047.datum253.translatedRoot
  t1 := Elkies28.K28Q047.datum254.translatedRoot
  t2 := Elkies28.K28Q047.datum255.translatedRoot
  exponent := Elkies28.K28Q047.datum253.exponent
  root0 := Elkies28.K28Q047.datum253.root
  root1 := Elkies28.K28Q047.datum254.root
  root2 := Elkies28.K28Q047.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36470, by decide⟩ ⟨36471, by decide⟩ ⟨36472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139734) = [(36470, 2), (36471, 2), (36472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum253 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum254 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum255 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum253 (mem182 Elkies28.K28Q047.datum253 hm0) ⟨36470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum254 (mem182 Elkies28.K28Q047.datum254 hm1) ⟨36471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum255 (mem182 Elkies28.K28Q047.datum255 hm2) ⟨36472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139734

namespace Row139735
local instance : Fact (Nat.Prime 434611) := ⟨Elkies28.K28Q047.datum262.prime⟩
noncomputable def split : SplitData 434611 where
  t0 := Elkies28.K28Q047.datum262.translatedRoot
  t1 := Elkies28.K28Q047.datum263.translatedRoot
  t2 := Elkies28.K28Q047.datum264.translatedRoot
  exponent := Elkies28.K28Q047.datum262.exponent
  root0 := Elkies28.K28Q047.datum262.root
  root1 := Elkies28.K28Q047.datum263.root
  root2 := Elkies28.K28Q047.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36479, by decide⟩ ⟨36480, by decide⟩ ⟨36481, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139735) = [(36479, 2), (36480, 2), (36481, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum262 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum263 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum264 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum262 (mem182 Elkies28.K28Q047.datum262 hm0) ⟨36479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum263 (mem182 Elkies28.K28Q047.datum263 hm1) ⟨36480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum264 (mem182 Elkies28.K28Q047.datum264 hm2) ⟨36481, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139735

namespace Row139736
local instance : Fact (Nat.Prime 434849) := ⟨Elkies28.K28Q047.datum278.prime⟩
noncomputable def split : SplitData 434849 where
  t0 := Elkies28.K28Q047.datum278.translatedRoot
  t1 := Elkies28.K28Q047.datum279.translatedRoot
  t2 := Elkies28.K28Q047.datum280.translatedRoot
  exponent := Elkies28.K28Q047.datum278.exponent
  root0 := Elkies28.K28Q047.datum278.root
  root1 := Elkies28.K28Q047.datum279.root
  root2 := Elkies28.K28Q047.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36495, by decide⟩ ⟨36496, by decide⟩ ⟨36497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139736) = [(36495, 2), (36496, 2), (36497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum278 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum279 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum280 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum278 (mem182 Elkies28.K28Q047.datum278 hm0) ⟨36495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum279 (mem182 Elkies28.K28Q047.datum279 hm1) ⟨36496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum280 (mem182 Elkies28.K28Q047.datum280 hm2) ⟨36497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139736

namespace Row139737
local instance : Fact (Nat.Prime 434857) := ⟨Elkies28.K28Q047.datum281.prime⟩
noncomputable def split : SplitData 434857 where
  t0 := Elkies28.K28Q047.datum281.translatedRoot
  t1 := Elkies28.K28Q047.datum282.translatedRoot
  t2 := Elkies28.K28Q047.datum283.translatedRoot
  exponent := Elkies28.K28Q047.datum281.exponent
  root0 := Elkies28.K28Q047.datum281.root
  root1 := Elkies28.K28Q047.datum282.root
  root2 := Elkies28.K28Q047.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36498, by decide⟩ ⟨36499, by decide⟩ ⟨36500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139737) = [(36498, 2), (36499, 2), (36500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum281 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum282 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum283 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum281 (mem182 Elkies28.K28Q047.datum281 hm0) ⟨36498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum282 (mem182 Elkies28.K28Q047.datum282 hm1) ⟨36499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum283 (mem182 Elkies28.K28Q047.datum283 hm2) ⟨36500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139737

namespace Row139738
local instance : Fact (Nat.Prime 434909) := ⟨Elkies28.K28Q047.datum285.prime⟩
noncomputable def split : SplitData 434909 where
  t0 := Elkies28.K28Q047.datum285.translatedRoot
  t1 := Elkies28.K28Q047.datum286.translatedRoot
  t2 := Elkies28.K28Q047.datum287.translatedRoot
  exponent := Elkies28.K28Q047.datum285.exponent
  root0 := Elkies28.K28Q047.datum285.root
  root1 := Elkies28.K28Q047.datum286.root
  root2 := Elkies28.K28Q047.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36502, by decide⟩ ⟨36503, by decide⟩ ⟨36504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139738) = [(36502, 2), (36503, 2), (36504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum285 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum286 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum287 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum285 (mem182 Elkies28.K28Q047.datum285 hm0) ⟨36502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum286 (mem182 Elkies28.K28Q047.datum286 hm1) ⟨36503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum287 (mem182 Elkies28.K28Q047.datum287 hm2) ⟨36504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139738

namespace Row139739
local instance : Fact (Nat.Prime 434923) := ⟨Elkies28.K28Q047.datum288.prime⟩
noncomputable def split : SplitData 434923 where
  t0 := Elkies28.K28Q047.datum288.translatedRoot
  t1 := Elkies28.K28Q047.datum289.translatedRoot
  t2 := Elkies28.K28Q047.datum290.translatedRoot
  exponent := Elkies28.K28Q047.datum288.exponent
  root0 := Elkies28.K28Q047.datum288.root
  root1 := Elkies28.K28Q047.datum289.root
  root2 := Elkies28.K28Q047.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36505, by decide⟩ ⟨36506, by decide⟩ ⟨36507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139739) = [(36505, 2), (36506, 2), (36507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum288 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum289 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum290 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum288 (mem182 Elkies28.K28Q047.datum288 hm0) ⟨36505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum289 (mem182 Elkies28.K28Q047.datum289 hm1) ⟨36506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum290 (mem182 Elkies28.K28Q047.datum290 hm2) ⟨36507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139739

namespace Row139740
local instance : Fact (Nat.Prime 434933) := ⟨Elkies28.K28Q047.datum292.prime⟩
noncomputable def split : SplitData 434933 where
  t0 := Elkies28.K28Q047.datum292.translatedRoot
  t1 := Elkies28.K28Q047.datum293.translatedRoot
  t2 := Elkies28.K28Q047.datum294.translatedRoot
  exponent := Elkies28.K28Q047.datum292.exponent
  root0 := Elkies28.K28Q047.datum292.root
  root1 := Elkies28.K28Q047.datum293.root
  root2 := Elkies28.K28Q047.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36509, by decide⟩ ⟨36510, by decide⟩ ⟨36511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139740) = [(36509, 2), (36510, 2), (36511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum292 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum293 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum294 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum292 (mem182 Elkies28.K28Q047.datum292 hm0) ⟨36509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum293 (mem182 Elkies28.K28Q047.datum293 hm1) ⟨36510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum294 (mem182 Elkies28.K28Q047.datum294 hm2) ⟨36511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139740

namespace Row139741
local instance : Fact (Nat.Prime 434939) := ⟨Elkies28.K28Q047.datum295.prime⟩
noncomputable def split : SplitData 434939 where
  t0 := Elkies28.K28Q047.datum295.translatedRoot
  t1 := Elkies28.K28Q047.datum296.translatedRoot
  t2 := Elkies28.K28Q047.datum297.translatedRoot
  exponent := Elkies28.K28Q047.datum295.exponent
  root0 := Elkies28.K28Q047.datum295.root
  root1 := Elkies28.K28Q047.datum296.root
  root2 := Elkies28.K28Q047.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36512, by decide⟩ ⟨36513, by decide⟩ ⟨36514, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139741) = [(36512, 2), (36513, 2), (36514, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum295 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum296 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum297 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum295 (mem182 Elkies28.K28Q047.datum295 hm0) ⟨36512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum296 (mem182 Elkies28.K28Q047.datum296 hm1) ⟨36513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum297 (mem182 Elkies28.K28Q047.datum297 hm2) ⟨36514, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139741

namespace Row139742
local instance : Fact (Nat.Prime 434977) := ⟨Elkies28.K28Q047.datum299.prime⟩
noncomputable def split : SplitData 434977 where
  t0 := Elkies28.K28Q047.datum299.translatedRoot
  t1 := Elkies28.K28Q047.datum300.translatedRoot
  t2 := Elkies28.K28Q047.datum301.translatedRoot
  exponent := Elkies28.K28Q047.datum299.exponent
  root0 := Elkies28.K28Q047.datum299.root
  root1 := Elkies28.K28Q047.datum300.root
  root2 := Elkies28.K28Q047.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36516, by decide⟩ ⟨36517, by decide⟩ ⟨36518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139742) = [(36516, 2), (36517, 2), (36518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum299 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum300 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum301 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum299 (mem182 Elkies28.K28Q047.datum299 hm0) ⟨36516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum300 (mem182 Elkies28.K28Q047.datum300 hm1) ⟨36517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum301 (mem182 Elkies28.K28Q047.datum301 hm2) ⟨36518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139742

namespace Row139743
local instance : Fact (Nat.Prime 435041) := ⟨Elkies28.K28Q047.datum304.prime⟩
noncomputable def split : SplitData 435041 where
  t0 := Elkies28.K28Q047.datum304.translatedRoot
  t1 := Elkies28.K28Q047.datum305.translatedRoot
  t2 := Elkies28.K28Q047.datum306.translatedRoot
  exponent := Elkies28.K28Q047.datum304.exponent
  root0 := Elkies28.K28Q047.datum304.root
  root1 := Elkies28.K28Q047.datum305.root
  root2 := Elkies28.K28Q047.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36521, by decide⟩ ⟨36522, by decide⟩ ⟨36523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139743) = [(36521, 2), (36522, 2), (36523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum304 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum305 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum306 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum304 (mem182 Elkies28.K28Q047.datum304 hm0) ⟨36521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum305 (mem182 Elkies28.K28Q047.datum305 hm1) ⟨36522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum306 (mem182 Elkies28.K28Q047.datum306 hm2) ⟨36523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139743

namespace Row139744
local instance : Fact (Nat.Prime 435181) := ⟨Elkies28.K28Q047.datum314.prime⟩
noncomputable def split : SplitData 435181 where
  t0 := Elkies28.K28Q047.datum314.translatedRoot
  t1 := Elkies28.K28Q047.datum315.translatedRoot
  t2 := Elkies28.K28Q047.datum316.translatedRoot
  exponent := Elkies28.K28Q047.datum314.exponent
  root0 := Elkies28.K28Q047.datum314.root
  root1 := Elkies28.K28Q047.datum315.root
  root2 := Elkies28.K28Q047.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36531, by decide⟩ ⟨36532, by decide⟩ ⟨36533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139744) = [(36531, 2), (36532, 2), (36533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum314 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum315 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum316 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum314 (mem182 Elkies28.K28Q047.datum314 hm0) ⟨36531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum315 (mem182 Elkies28.K28Q047.datum315 hm1) ⟨36532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum316 (mem182 Elkies28.K28Q047.datum316 hm2) ⟨36533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139744

namespace Row139745
local instance : Fact (Nat.Prime 435187) := ⟨Elkies28.K28Q047.datum317.prime⟩
noncomputable def split : SplitData 435187 where
  t0 := Elkies28.K28Q047.datum317.translatedRoot
  t1 := Elkies28.K28Q047.datum318.translatedRoot
  t2 := Elkies28.K28Q047.datum319.translatedRoot
  exponent := Elkies28.K28Q047.datum317.exponent
  root0 := Elkies28.K28Q047.datum317.root
  root1 := Elkies28.K28Q047.datum318.root
  root2 := Elkies28.K28Q047.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36534, by decide⟩ ⟨36535, by decide⟩ ⟨36536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139745) = [(36534, 2), (36535, 2), (36536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum317 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum318 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum319 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum317 (mem182 Elkies28.K28Q047.datum317 hm0) ⟨36534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum318 (mem182 Elkies28.K28Q047.datum318 hm1) ⟨36535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum319 (mem182 Elkies28.K28Q047.datum319 hm2) ⟨36536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139745

namespace Row139746
local instance : Fact (Nat.Prime 435247) := ⟨Elkies28.K28Q047.datum322.prime⟩
noncomputable def split : SplitData 435247 where
  t0 := Elkies28.K28Q047.datum322.translatedRoot
  t1 := Elkies28.K28Q047.datum323.translatedRoot
  t2 := Elkies28.K28Q047.datum324.translatedRoot
  exponent := Elkies28.K28Q047.datum322.exponent
  root0 := Elkies28.K28Q047.datum322.root
  root1 := Elkies28.K28Q047.datum323.root
  root2 := Elkies28.K28Q047.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36539, by decide⟩ ⟨36540, by decide⟩ ⟨36541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139746) = [(36539, 2), (36540, 2), (36541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum322 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum323 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum324 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum322 (mem182 Elkies28.K28Q047.datum322 hm0) ⟨36539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum323 (mem182 Elkies28.K28Q047.datum323 hm1) ⟨36540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum324 (mem182 Elkies28.K28Q047.datum324 hm2) ⟨36541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139746

namespace Row139747
local instance : Fact (Nat.Prime 435287) := ⟨Elkies28.K28Q047.datum328.prime⟩
noncomputable def split : SplitData 435287 where
  t0 := Elkies28.K28Q047.datum328.translatedRoot
  t1 := Elkies28.K28Q047.datum329.translatedRoot
  t2 := Elkies28.K28Q047.datum330.translatedRoot
  exponent := Elkies28.K28Q047.datum328.exponent
  root0 := Elkies28.K28Q047.datum328.root
  root1 := Elkies28.K28Q047.datum329.root
  root2 := Elkies28.K28Q047.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨36545, by decide⟩ ⟨36546, by decide⟩ ⟨36547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139747) = [(36545, 2), (36546, 2), (36547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum328 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum329 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q047.datum330 ∈ Elkies28.K28C182.rawData := by simp [Elkies28.K28C182.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q047.datum328 (mem182 Elkies28.K28Q047.datum328 hm0) ⟨36545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum329 (mem182 Elkies28.K28Q047.datum329 hm1) ⟨36546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q047.datum330 (mem182 Elkies28.K28Q047.datum330 hm2) ⟨36547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139747

def part000 : List (Fin 149155) := [rowFin 139648, rowFin 139649, rowFin 139650, rowFin 139651, rowFin 139652, rowFin 139653, rowFin 139654, rowFin 139655, rowFin 139656, rowFin 139657]

def part001 : List (Fin 149155) := [rowFin 139658, rowFin 139659, rowFin 139660, rowFin 139661, rowFin 139662, rowFin 139663, rowFin 139664, rowFin 139665, rowFin 139666, rowFin 139667]

def part002 : List (Fin 149155) := [rowFin 139668, rowFin 139669, rowFin 139670, rowFin 139671, rowFin 139672, rowFin 139673, rowFin 139674, rowFin 139675, rowFin 139676, rowFin 139677]

def part003 : List (Fin 149155) := [rowFin 139678, rowFin 139679, rowFin 139680, rowFin 139681, rowFin 139682, rowFin 139683, rowFin 139684, rowFin 139685, rowFin 139686, rowFin 139687]

def part004 : List (Fin 149155) := [rowFin 139688, rowFin 139689, rowFin 139690, rowFin 139691, rowFin 139692, rowFin 139693, rowFin 139694, rowFin 139695, rowFin 139696, rowFin 139697]

def part005 : List (Fin 149155) := [rowFin 139698, rowFin 139699, rowFin 139700, rowFin 139701, rowFin 139702, rowFin 139703, rowFin 139704, rowFin 139705, rowFin 139706, rowFin 139707]

def part006 : List (Fin 149155) := [rowFin 139708, rowFin 139709, rowFin 139710, rowFin 139711, rowFin 139712, rowFin 139713, rowFin 139714, rowFin 139715, rowFin 139716, rowFin 139717]

def part007 : List (Fin 149155) := [rowFin 139718, rowFin 139719, rowFin 139720, rowFin 139721, rowFin 139722, rowFin 139723, rowFin 139724, rowFin 139725, rowFin 139726, rowFin 139727]

def part008 : List (Fin 149155) := [rowFin 139728, rowFin 139729, rowFin 139730, rowFin 139731, rowFin 139732, rowFin 139733, rowFin 139734, rowFin 139735, rowFin 139736, rowFin 139737]

def part009 : List (Fin 149155) := [rowFin 139738, rowFin 139739, rowFin 139740, rowFin 139741, rowFin 139742, rowFin 139743, rowFin 139744, rowFin 139745, rowFin 139746, rowFin 139747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139648.done (And.intro Row139649.done (And.intro Row139650.done (And.intro Row139651.done (And.intro Row139652.done (And.intro Row139653.done (And.intro Row139654.done (And.intro Row139655.done (And.intro Row139656.done (Row139657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139658.done (And.intro Row139659.done (And.intro Row139660.done (And.intro Row139661.done (And.intro Row139662.done (And.intro Row139663.done (And.intro Row139664.done (And.intro Row139665.done (And.intro Row139666.done (Row139667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139668.done (And.intro Row139669.done (And.intro Row139670.done (And.intro Row139671.done (And.intro Row139672.done (And.intro Row139673.done (And.intro Row139674.done (And.intro Row139675.done (And.intro Row139676.done (Row139677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139678.done (And.intro Row139679.done (And.intro Row139680.done (And.intro Row139681.done (And.intro Row139682.done (And.intro Row139683.done (And.intro Row139684.done (And.intro Row139685.done (And.intro Row139686.done (Row139687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139688.done (And.intro Row139689.done (And.intro Row139690.done (And.intro Row139691.done (And.intro Row139692.done (And.intro Row139693.done (And.intro Row139694.done (And.intro Row139695.done (And.intro Row139696.done (Row139697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139698.done (And.intro Row139699.done (And.intro Row139700.done (And.intro Row139701.done (And.intro Row139702.done (And.intro Row139703.done (And.intro Row139704.done (And.intro Row139705.done (And.intro Row139706.done (Row139707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139708.done (And.intro Row139709.done (And.intro Row139710.done (And.intro Row139711.done (And.intro Row139712.done (And.intro Row139713.done (And.intro Row139714.done (And.intro Row139715.done (And.intro Row139716.done (Row139717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139718.done (And.intro Row139719.done (And.intro Row139720.done (And.intro Row139721.done (And.intro Row139722.done (And.intro Row139723.done (And.intro Row139724.done (And.intro Row139725.done (And.intro Row139726.done (Row139727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139728.done (And.intro Row139729.done (And.intro Row139730.done (And.intro Row139731.done (And.intro Row139732.done (And.intro Row139733.done (And.intro Row139734.done (And.intro Row139735.done (And.intro Row139736.done (Row139737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139738.done (And.intro Row139739.done (And.intro Row139740.done (And.intro Row139741.done (And.intro Row139742.done (And.intro Row139743.done (And.intro Row139744.done (And.intro Row139745.done (And.intro Row139746.done (Row139747.done)))))))))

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
end Elkies28.ScalarShards.G061
