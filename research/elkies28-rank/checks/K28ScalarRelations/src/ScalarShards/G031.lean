import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q001
import roots.K28Q002

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G031
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem089 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C089.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem090 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C090.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem091 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C091.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem092 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C092.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row136648
local instance : Fact (Nat.Prime 199103) := ⟨Elkies28.K28Q001.datum127.prime⟩
noncomputable def split : SplitData 199103 where
  t0 := Elkies28.K28Q001.datum127.translatedRoot
  t1 := Elkies28.K28Q001.datum128.translatedRoot
  t2 := Elkies28.K28Q001.datum129.translatedRoot
  exponent := Elkies28.K28Q001.datum127.exponent
  root0 := Elkies28.K28Q001.datum127.root
  root1 := Elkies28.K28Q001.datum128.root
  root2 := Elkies28.K28Q001.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17944, by decide⟩ ⟨17945, by decide⟩ ⟨17946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136648) = [(17944, 2), (17945, 2), (17946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum127 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum128 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum129 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum127 (mem089 Elkies28.K28Q001.datum127 hm0) ⟨17944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum128 (mem089 Elkies28.K28Q001.datum128 hm1) ⟨17945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum129 (mem089 Elkies28.K28Q001.datum129 hm2) ⟨17946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136648

namespace Row136649
local instance : Fact (Nat.Prime 199151) := ⟨Elkies28.K28Q001.datum131.prime⟩
noncomputable def split : SplitData 199151 where
  t0 := Elkies28.K28Q001.datum131.translatedRoot
  t1 := Elkies28.K28Q001.datum132.translatedRoot
  t2 := Elkies28.K28Q001.datum133.translatedRoot
  exponent := Elkies28.K28Q001.datum131.exponent
  root0 := Elkies28.K28Q001.datum131.root
  root1 := Elkies28.K28Q001.datum132.root
  root2 := Elkies28.K28Q001.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17948, by decide⟩ ⟨17949, by decide⟩ ⟨17950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136649) = [(17948, 2), (17949, 2), (17950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum131 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum132 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum133 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum131 (mem089 Elkies28.K28Q001.datum131 hm0) ⟨17948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum132 (mem089 Elkies28.K28Q001.datum132 hm1) ⟨17949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum133 (mem089 Elkies28.K28Q001.datum133 hm2) ⟨17950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136649

namespace Row136650
local instance : Fact (Nat.Prime 199289) := ⟨Elkies28.K28Q001.datum138.prime⟩
noncomputable def split : SplitData 199289 where
  t0 := Elkies28.K28Q001.datum138.translatedRoot
  t1 := Elkies28.K28Q001.datum139.translatedRoot
  t2 := Elkies28.K28Q001.datum140.translatedRoot
  exponent := Elkies28.K28Q001.datum138.exponent
  root0 := Elkies28.K28Q001.datum138.root
  root1 := Elkies28.K28Q001.datum139.root
  root2 := Elkies28.K28Q001.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17955, by decide⟩ ⟨17956, by decide⟩ ⟨17957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136650) = [(17955, 2), (17956, 2), (17957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum138 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum139 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum140 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum138 (mem089 Elkies28.K28Q001.datum138 hm0) ⟨17955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum139 (mem089 Elkies28.K28Q001.datum139 hm1) ⟨17956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum140 (mem089 Elkies28.K28Q001.datum140 hm2) ⟨17957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136650

namespace Row136651
local instance : Fact (Nat.Prime 199357) := ⟨Elkies28.K28Q001.datum145.prime⟩
noncomputable def split : SplitData 199357 where
  t0 := Elkies28.K28Q001.datum145.translatedRoot
  t1 := Elkies28.K28Q001.datum146.translatedRoot
  t2 := Elkies28.K28Q001.datum147.translatedRoot
  exponent := Elkies28.K28Q001.datum145.exponent
  root0 := Elkies28.K28Q001.datum145.root
  root1 := Elkies28.K28Q001.datum146.root
  root2 := Elkies28.K28Q001.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17962, by decide⟩ ⟨17963, by decide⟩ ⟨17964, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136651) = [(17962, 2), (17963, 2), (17964, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum145 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum146 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum147 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum145 (mem089 Elkies28.K28Q001.datum145 hm0) ⟨17962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum146 (mem089 Elkies28.K28Q001.datum146 hm1) ⟨17963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum147 (mem089 Elkies28.K28Q001.datum147 hm2) ⟨17964, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136651

namespace Row136652
local instance : Fact (Nat.Prime 199447) := ⟨Elkies28.K28Q001.datum152.prime⟩
noncomputable def split : SplitData 199447 where
  t0 := Elkies28.K28Q001.datum152.translatedRoot
  t1 := Elkies28.K28Q001.datum153.translatedRoot
  t2 := Elkies28.K28Q001.datum154.translatedRoot
  exponent := Elkies28.K28Q001.datum152.exponent
  root0 := Elkies28.K28Q001.datum152.root
  root1 := Elkies28.K28Q001.datum153.root
  root2 := Elkies28.K28Q001.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17969, by decide⟩ ⟨17970, by decide⟩ ⟨17971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136652) = [(17969, 2), (17970, 2), (17971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum152 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum153 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum154 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum152 (mem089 Elkies28.K28Q001.datum152 hm0) ⟨17969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum153 (mem089 Elkies28.K28Q001.datum153 hm1) ⟨17970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum154 (mem089 Elkies28.K28Q001.datum154 hm2) ⟨17971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136652

namespace Row136653
local instance : Fact (Nat.Prime 199489) := ⟨Elkies28.K28Q001.datum159.prime⟩
noncomputable def split : SplitData 199489 where
  t0 := Elkies28.K28Q001.datum159.translatedRoot
  t1 := Elkies28.K28Q001.datum160.translatedRoot
  t2 := Elkies28.K28Q001.datum161.translatedRoot
  exponent := Elkies28.K28Q001.datum159.exponent
  root0 := Elkies28.K28Q001.datum159.root
  root1 := Elkies28.K28Q001.datum160.root
  root2 := Elkies28.K28Q001.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17976, by decide⟩ ⟨17977, by decide⟩ ⟨17978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136653) = [(17976, 2), (17977, 2), (17978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum159 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum160 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum161 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum159 (mem089 Elkies28.K28Q001.datum159 hm0) ⟨17976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum160 (mem089 Elkies28.K28Q001.datum160 hm1) ⟨17977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum161 (mem089 Elkies28.K28Q001.datum161 hm2) ⟨17978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136653

namespace Row136654
local instance : Fact (Nat.Prime 199583) := ⟨Elkies28.K28Q001.datum167.prime⟩
noncomputable def split : SplitData 199583 where
  t0 := Elkies28.K28Q001.datum167.translatedRoot
  t1 := Elkies28.K28Q001.datum168.translatedRoot
  t2 := Elkies28.K28Q001.datum169.translatedRoot
  exponent := Elkies28.K28Q001.datum167.exponent
  root0 := Elkies28.K28Q001.datum167.root
  root1 := Elkies28.K28Q001.datum168.root
  root2 := Elkies28.K28Q001.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17984, by decide⟩ ⟨17985, by decide⟩ ⟨17986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136654) = [(17984, 2), (17985, 2), (17986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum167 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum168 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum169 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum167 (mem089 Elkies28.K28Q001.datum167 hm0) ⟨17984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum168 (mem089 Elkies28.K28Q001.datum168 hm1) ⟨17985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum169 (mem089 Elkies28.K28Q001.datum169 hm2) ⟨17986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136654

namespace Row136655
local instance : Fact (Nat.Prime 199601) := ⟨Elkies28.K28Q001.datum170.prime⟩
noncomputable def split : SplitData 199601 where
  t0 := Elkies28.K28Q001.datum170.translatedRoot
  t1 := Elkies28.K28Q001.datum171.translatedRoot
  t2 := Elkies28.K28Q001.datum172.translatedRoot
  exponent := Elkies28.K28Q001.datum170.exponent
  root0 := Elkies28.K28Q001.datum170.root
  root1 := Elkies28.K28Q001.datum171.root
  root2 := Elkies28.K28Q001.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17987, by decide⟩ ⟨17988, by decide⟩ ⟨17989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136655) = [(17987, 2), (17988, 2), (17989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum170 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum171 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum172 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum170 (mem089 Elkies28.K28Q001.datum170 hm0) ⟨17987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum171 (mem089 Elkies28.K28Q001.datum171 hm1) ⟨17988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum172 (mem089 Elkies28.K28Q001.datum172 hm2) ⟨17989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136655

namespace Row136656
local instance : Fact (Nat.Prime 199637) := ⟨Elkies28.K28Q001.datum173.prime⟩
noncomputable def split : SplitData 199637 where
  t0 := Elkies28.K28Q001.datum173.translatedRoot
  t1 := Elkies28.K28Q001.datum174.translatedRoot
  t2 := Elkies28.K28Q001.datum175.translatedRoot
  exponent := Elkies28.K28Q001.datum173.exponent
  root0 := Elkies28.K28Q001.datum173.root
  root1 := Elkies28.K28Q001.datum174.root
  root2 := Elkies28.K28Q001.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17990, by decide⟩ ⟨17991, by decide⟩ ⟨17992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136656) = [(17990, 2), (17991, 2), (17992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum173 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum174 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum175 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum173 (mem089 Elkies28.K28Q001.datum173 hm0) ⟨17990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum174 (mem089 Elkies28.K28Q001.datum174 hm1) ⟨17991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum175 (mem089 Elkies28.K28Q001.datum175 hm2) ⟨17992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136656

namespace Row136657
local instance : Fact (Nat.Prime 199679) := ⟨Elkies28.K28Q001.datum179.prime⟩
noncomputable def split : SplitData 199679 where
  t0 := Elkies28.K28Q001.datum179.translatedRoot
  t1 := Elkies28.K28Q001.datum180.translatedRoot
  t2 := Elkies28.K28Q001.datum181.translatedRoot
  exponent := Elkies28.K28Q001.datum179.exponent
  root0 := Elkies28.K28Q001.datum179.root
  root1 := Elkies28.K28Q001.datum180.root
  root2 := Elkies28.K28Q001.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17996, by decide⟩ ⟨17997, by decide⟩ ⟨17998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136657) = [(17996, 2), (17997, 2), (17998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum179 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum180 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum181 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum179 (mem089 Elkies28.K28Q001.datum179 hm0) ⟨17996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum180 (mem089 Elkies28.K28Q001.datum180 hm1) ⟨17997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum181 (mem089 Elkies28.K28Q001.datum181 hm2) ⟨17998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136657

namespace Row136658
local instance : Fact (Nat.Prime 199751) := ⟨Elkies28.K28Q001.datum185.prime⟩
noncomputable def split : SplitData 199751 where
  t0 := Elkies28.K28Q001.datum185.translatedRoot
  t1 := Elkies28.K28Q001.datum186.translatedRoot
  t2 := Elkies28.K28Q001.datum187.translatedRoot
  exponent := Elkies28.K28Q001.datum185.exponent
  root0 := Elkies28.K28Q001.datum185.root
  root1 := Elkies28.K28Q001.datum186.root
  root2 := Elkies28.K28Q001.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18002, by decide⟩ ⟨18003, by decide⟩ ⟨18004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136658) = [(18002, 2), (18003, 2), (18004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum185 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum186 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum187 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum185 (mem090 Elkies28.K28Q001.datum185 hm0) ⟨18002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum186 (mem090 Elkies28.K28Q001.datum186 hm1) ⟨18003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum187 (mem090 Elkies28.K28Q001.datum187 hm2) ⟨18004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136658

namespace Row136659
local instance : Fact (Nat.Prime 199777) := ⟨Elkies28.K28Q001.datum189.prime⟩
noncomputable def split : SplitData 199777 where
  t0 := Elkies28.K28Q001.datum189.translatedRoot
  t1 := Elkies28.K28Q001.datum190.translatedRoot
  t2 := Elkies28.K28Q001.datum191.translatedRoot
  exponent := Elkies28.K28Q001.datum189.exponent
  root0 := Elkies28.K28Q001.datum189.root
  root1 := Elkies28.K28Q001.datum190.root
  root2 := Elkies28.K28Q001.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18006, by decide⟩ ⟨18007, by decide⟩ ⟨18008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136659) = [(18006, 2), (18007, 2), (18008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum189 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum190 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum191 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum189 (mem090 Elkies28.K28Q001.datum189 hm0) ⟨18006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum190 (mem090 Elkies28.K28Q001.datum190 hm1) ⟨18007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum191 (mem090 Elkies28.K28Q001.datum191 hm2) ⟨18008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136659

namespace Row136660
local instance : Fact (Nat.Prime 199783) := ⟨Elkies28.K28Q001.datum192.prime⟩
noncomputable def split : SplitData 199783 where
  t0 := Elkies28.K28Q001.datum192.translatedRoot
  t1 := Elkies28.K28Q001.datum193.translatedRoot
  t2 := Elkies28.K28Q001.datum194.translatedRoot
  exponent := Elkies28.K28Q001.datum192.exponent
  root0 := Elkies28.K28Q001.datum192.root
  root1 := Elkies28.K28Q001.datum193.root
  root2 := Elkies28.K28Q001.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18009, by decide⟩ ⟨18010, by decide⟩ ⟨18011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136660) = [(18009, 2), (18010, 2), (18011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum192 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum193 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum194 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum192 (mem090 Elkies28.K28Q001.datum192 hm0) ⟨18009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum193 (mem090 Elkies28.K28Q001.datum193 hm1) ⟨18010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum194 (mem090 Elkies28.K28Q001.datum194 hm2) ⟨18011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136660

namespace Row136661
local instance : Fact (Nat.Prime 199813) := ⟨Elkies28.K28Q001.datum196.prime⟩
noncomputable def split : SplitData 199813 where
  t0 := Elkies28.K28Q001.datum196.translatedRoot
  t1 := Elkies28.K28Q001.datum197.translatedRoot
  t2 := Elkies28.K28Q001.datum198.translatedRoot
  exponent := Elkies28.K28Q001.datum196.exponent
  root0 := Elkies28.K28Q001.datum196.root
  root1 := Elkies28.K28Q001.datum197.root
  root2 := Elkies28.K28Q001.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18013, by decide⟩ ⟨18014, by decide⟩ ⟨18015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136661) = [(18013, 2), (18014, 2), (18015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum196 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum197 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum198 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum196 (mem090 Elkies28.K28Q001.datum196 hm0) ⟨18013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum197 (mem090 Elkies28.K28Q001.datum197 hm1) ⟨18014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum198 (mem090 Elkies28.K28Q001.datum198 hm2) ⟨18015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136661

namespace Row136662
local instance : Fact (Nat.Prime 199873) := ⟨Elkies28.K28Q001.datum201.prime⟩
noncomputable def split : SplitData 199873 where
  t0 := Elkies28.K28Q001.datum201.translatedRoot
  t1 := Elkies28.K28Q001.datum202.translatedRoot
  t2 := Elkies28.K28Q001.datum203.translatedRoot
  exponent := Elkies28.K28Q001.datum201.exponent
  root0 := Elkies28.K28Q001.datum201.root
  root1 := Elkies28.K28Q001.datum202.root
  root2 := Elkies28.K28Q001.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18018, by decide⟩ ⟨18019, by decide⟩ ⟨18020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136662) = [(18018, 2), (18019, 2), (18020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum201 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum202 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum203 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum201 (mem090 Elkies28.K28Q001.datum201 hm0) ⟨18018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum202 (mem090 Elkies28.K28Q001.datum202 hm1) ⟨18019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum203 (mem090 Elkies28.K28Q001.datum203 hm2) ⟨18020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136662

namespace Row136663
local instance : Fact (Nat.Prime 199877) := ⟨Elkies28.K28Q001.datum204.prime⟩
noncomputable def split : SplitData 199877 where
  t0 := Elkies28.K28Q001.datum204.translatedRoot
  t1 := Elkies28.K28Q001.datum205.translatedRoot
  t2 := Elkies28.K28Q001.datum206.translatedRoot
  exponent := Elkies28.K28Q001.datum204.exponent
  root0 := Elkies28.K28Q001.datum204.root
  root1 := Elkies28.K28Q001.datum205.root
  root2 := Elkies28.K28Q001.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18021, by decide⟩ ⟨18022, by decide⟩ ⟨18023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136663) = [(18021, 2), (18022, 2), (18023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum204 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum205 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum206 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum204 (mem090 Elkies28.K28Q001.datum204 hm0) ⟨18021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum205 (mem090 Elkies28.K28Q001.datum205 hm1) ⟨18022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum206 (mem090 Elkies28.K28Q001.datum206 hm2) ⟨18023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136663

namespace Row136664
local instance : Fact (Nat.Prime 200087) := ⟨Elkies28.K28Q001.datum215.prime⟩
noncomputable def split : SplitData 200087 where
  t0 := Elkies28.K28Q001.datum215.translatedRoot
  t1 := Elkies28.K28Q001.datum216.translatedRoot
  t2 := Elkies28.K28Q001.datum217.translatedRoot
  exponent := Elkies28.K28Q001.datum215.exponent
  root0 := Elkies28.K28Q001.datum215.root
  root1 := Elkies28.K28Q001.datum216.root
  root2 := Elkies28.K28Q001.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18032, by decide⟩ ⟨18033, by decide⟩ ⟨18034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136664) = [(18032, 2), (18033, 2), (18034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum215 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum216 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum217 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum215 (mem090 Elkies28.K28Q001.datum215 hm0) ⟨18032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum216 (mem090 Elkies28.K28Q001.datum216 hm1) ⟨18033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum217 (mem090 Elkies28.K28Q001.datum217 hm2) ⟨18034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136664

namespace Row136665
local instance : Fact (Nat.Prime 200159) := ⟨Elkies28.K28Q001.datum219.prime⟩
noncomputable def split : SplitData 200159 where
  t0 := Elkies28.K28Q001.datum219.translatedRoot
  t1 := Elkies28.K28Q001.datum220.translatedRoot
  t2 := Elkies28.K28Q001.datum221.translatedRoot
  exponent := Elkies28.K28Q001.datum219.exponent
  root0 := Elkies28.K28Q001.datum219.root
  root1 := Elkies28.K28Q001.datum220.root
  root2 := Elkies28.K28Q001.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18036, by decide⟩ ⟨18037, by decide⟩ ⟨18038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136665) = [(18036, 2), (18037, 2), (18038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum219 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum220 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum221 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum219 (mem090 Elkies28.K28Q001.datum219 hm0) ⟨18036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum220 (mem090 Elkies28.K28Q001.datum220 hm1) ⟨18037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum221 (mem090 Elkies28.K28Q001.datum221 hm2) ⟨18038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136665

namespace Row136666
local instance : Fact (Nat.Prime 200171) := ⟨Elkies28.K28Q001.datum222.prime⟩
noncomputable def split : SplitData 200171 where
  t0 := Elkies28.K28Q001.datum222.translatedRoot
  t1 := Elkies28.K28Q001.datum223.translatedRoot
  t2 := Elkies28.K28Q001.datum224.translatedRoot
  exponent := Elkies28.K28Q001.datum222.exponent
  root0 := Elkies28.K28Q001.datum222.root
  root1 := Elkies28.K28Q001.datum223.root
  root2 := Elkies28.K28Q001.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18039, by decide⟩ ⟨18040, by decide⟩ ⟨18041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136666) = [(18039, 2), (18040, 2), (18041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum222 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum223 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum224 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum222 (mem090 Elkies28.K28Q001.datum222 hm0) ⟨18039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum223 (mem090 Elkies28.K28Q001.datum223 hm1) ⟨18040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum224 (mem090 Elkies28.K28Q001.datum224 hm2) ⟨18041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136666

namespace Row136667
local instance : Fact (Nat.Prime 200257) := ⟨Elkies28.K28Q001.datum229.prime⟩
noncomputable def split : SplitData 200257 where
  t0 := Elkies28.K28Q001.datum229.translatedRoot
  t1 := Elkies28.K28Q001.datum230.translatedRoot
  t2 := Elkies28.K28Q001.datum231.translatedRoot
  exponent := Elkies28.K28Q001.datum229.exponent
  root0 := Elkies28.K28Q001.datum229.root
  root1 := Elkies28.K28Q001.datum230.root
  root2 := Elkies28.K28Q001.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18046, by decide⟩ ⟨18047, by decide⟩ ⟨18048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136667) = [(18046, 2), (18047, 2), (18048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum229 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum230 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum231 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum229 (mem090 Elkies28.K28Q001.datum229 hm0) ⟨18046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum230 (mem090 Elkies28.K28Q001.datum230 hm1) ⟨18047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum231 (mem090 Elkies28.K28Q001.datum231 hm2) ⟨18048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136667

namespace Row136668
local instance : Fact (Nat.Prime 200371) := ⟨Elkies28.K28Q001.datum235.prime⟩
noncomputable def split : SplitData 200371 where
  t0 := Elkies28.K28Q001.datum235.translatedRoot
  t1 := Elkies28.K28Q001.datum236.translatedRoot
  t2 := Elkies28.K28Q001.datum237.translatedRoot
  exponent := Elkies28.K28Q001.datum235.exponent
  root0 := Elkies28.K28Q001.datum235.root
  root1 := Elkies28.K28Q001.datum236.root
  root2 := Elkies28.K28Q001.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18052, by decide⟩ ⟨18053, by decide⟩ ⟨18054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136668) = [(18052, 2), (18053, 2), (18054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum235 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum236 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum237 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum235 (mem090 Elkies28.K28Q001.datum235 hm0) ⟨18052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum236 (mem090 Elkies28.K28Q001.datum236 hm1) ⟨18053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum237 (mem090 Elkies28.K28Q001.datum237 hm2) ⟨18054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136668

namespace Row136669
local instance : Fact (Nat.Prime 200381) := ⟨Elkies28.K28Q001.datum238.prime⟩
noncomputable def split : SplitData 200381 where
  t0 := Elkies28.K28Q001.datum238.translatedRoot
  t1 := Elkies28.K28Q001.datum239.translatedRoot
  t2 := Elkies28.K28Q001.datum240.translatedRoot
  exponent := Elkies28.K28Q001.datum238.exponent
  root0 := Elkies28.K28Q001.datum238.root
  root1 := Elkies28.K28Q001.datum239.root
  root2 := Elkies28.K28Q001.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18055, by decide⟩ ⟨18056, by decide⟩ ⟨18057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136669) = [(18055, 2), (18056, 2), (18057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum238 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum239 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum240 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum238 (mem090 Elkies28.K28Q001.datum238 hm0) ⟨18055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum239 (mem090 Elkies28.K28Q001.datum239 hm1) ⟨18056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum240 (mem090 Elkies28.K28Q001.datum240 hm2) ⟨18057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136669

namespace Row136670
local instance : Fact (Nat.Prime 200383) := ⟨Elkies28.K28Q001.datum241.prime⟩
noncomputable def split : SplitData 200383 where
  t0 := Elkies28.K28Q001.datum241.translatedRoot
  t1 := Elkies28.K28Q001.datum242.translatedRoot
  t2 := Elkies28.K28Q001.datum243.translatedRoot
  exponent := Elkies28.K28Q001.datum241.exponent
  root0 := Elkies28.K28Q001.datum241.root
  root1 := Elkies28.K28Q001.datum242.root
  root2 := Elkies28.K28Q001.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18058, by decide⟩ ⟨18059, by decide⟩ ⟨18060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136670) = [(18058, 2), (18059, 2), (18060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum241 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum242 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum243 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum241 (mem090 Elkies28.K28Q001.datum241 hm0) ⟨18058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum242 (mem090 Elkies28.K28Q001.datum242 hm1) ⟨18059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum243 (mem090 Elkies28.K28Q001.datum243 hm2) ⟨18060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136670

namespace Row136671
local instance : Fact (Nat.Prime 200639) := ⟨Elkies28.K28Q001.datum254.prime⟩
noncomputable def split : SplitData 200639 where
  t0 := Elkies28.K28Q001.datum254.translatedRoot
  t1 := Elkies28.K28Q001.datum255.translatedRoot
  t2 := Elkies28.K28Q001.datum256.translatedRoot
  exponent := Elkies28.K28Q001.datum254.exponent
  root0 := Elkies28.K28Q001.datum254.root
  root1 := Elkies28.K28Q001.datum255.root
  root2 := Elkies28.K28Q001.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18071, by decide⟩ ⟨18072, by decide⟩ ⟨18073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136671) = [(18071, 2), (18072, 2), (18073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum254 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum255 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum256 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum254 (mem090 Elkies28.K28Q001.datum254 hm0) ⟨18071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum255 (mem090 Elkies28.K28Q001.datum255 hm1) ⟨18072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum256 (mem090 Elkies28.K28Q001.datum256 hm2) ⟨18073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136671

namespace Row136672
local instance : Fact (Nat.Prime 200689) := ⟨Elkies28.K28Q001.datum259.prime⟩
noncomputable def split : SplitData 200689 where
  t0 := Elkies28.K28Q001.datum259.translatedRoot
  t1 := Elkies28.K28Q001.datum260.translatedRoot
  t2 := Elkies28.K28Q001.datum261.translatedRoot
  exponent := Elkies28.K28Q001.datum259.exponent
  root0 := Elkies28.K28Q001.datum259.root
  root1 := Elkies28.K28Q001.datum260.root
  root2 := Elkies28.K28Q001.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18076, by decide⟩ ⟨18077, by decide⟩ ⟨18078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136672) = [(18076, 2), (18077, 2), (18078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum259 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum260 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum261 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum259 (mem090 Elkies28.K28Q001.datum259 hm0) ⟨18076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum260 (mem090 Elkies28.K28Q001.datum260 hm1) ⟨18077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum261 (mem090 Elkies28.K28Q001.datum261 hm2) ⟨18078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136672

namespace Row136673
local instance : Fact (Nat.Prime 200699) := ⟨Elkies28.K28Q001.datum262.prime⟩
noncomputable def split : SplitData 200699 where
  t0 := Elkies28.K28Q001.datum262.translatedRoot
  t1 := Elkies28.K28Q001.datum263.translatedRoot
  t2 := Elkies28.K28Q001.datum264.translatedRoot
  exponent := Elkies28.K28Q001.datum262.exponent
  root0 := Elkies28.K28Q001.datum262.root
  root1 := Elkies28.K28Q001.datum263.root
  root2 := Elkies28.K28Q001.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18079, by decide⟩ ⟨18080, by decide⟩ ⟨18081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136673) = [(18079, 2), (18080, 2), (18081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum262 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum263 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum264 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum262 (mem090 Elkies28.K28Q001.datum262 hm0) ⟨18079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum263 (mem090 Elkies28.K28Q001.datum263 hm1) ⟨18080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum264 (mem090 Elkies28.K28Q001.datum264 hm2) ⟨18081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136673

namespace Row136674
local instance : Fact (Nat.Prime 200723) := ⟨Elkies28.K28Q001.datum265.prime⟩
noncomputable def split : SplitData 200723 where
  t0 := Elkies28.K28Q001.datum265.translatedRoot
  t1 := Elkies28.K28Q001.datum266.translatedRoot
  t2 := Elkies28.K28Q001.datum267.translatedRoot
  exponent := Elkies28.K28Q001.datum265.exponent
  root0 := Elkies28.K28Q001.datum265.root
  root1 := Elkies28.K28Q001.datum266.root
  root2 := Elkies28.K28Q001.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18082, by decide⟩ ⟨18083, by decide⟩ ⟨18084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136674) = [(18082, 2), (18083, 2), (18084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum265 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum266 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum267 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum265 (mem090 Elkies28.K28Q001.datum265 hm0) ⟨18082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum266 (mem090 Elkies28.K28Q001.datum266 hm1) ⟨18083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum267 (mem090 Elkies28.K28Q001.datum267 hm2) ⟨18084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136674

namespace Row136675
local instance : Fact (Nat.Prime 200869) := ⟨Elkies28.K28Q001.datum274.prime⟩
noncomputable def split : SplitData 200869 where
  t0 := Elkies28.K28Q001.datum274.translatedRoot
  t1 := Elkies28.K28Q001.datum275.translatedRoot
  t2 := Elkies28.K28Q001.datum276.translatedRoot
  exponent := Elkies28.K28Q001.datum274.exponent
  root0 := Elkies28.K28Q001.datum274.root
  root1 := Elkies28.K28Q001.datum275.root
  root2 := Elkies28.K28Q001.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18091, by decide⟩ ⟨18092, by decide⟩ ⟨18093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136675) = [(18091, 2), (18092, 2), (18093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum274 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum275 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum276 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum274 (mem090 Elkies28.K28Q001.datum274 hm0) ⟨18091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum275 (mem090 Elkies28.K28Q001.datum275 hm1) ⟨18092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum276 (mem090 Elkies28.K28Q001.datum276 hm2) ⟨18093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136675

namespace Row136676
local instance : Fact (Nat.Prime 201007) := ⟨Elkies28.K28Q001.datum282.prime⟩
noncomputable def split : SplitData 201007 where
  t0 := Elkies28.K28Q001.datum282.translatedRoot
  t1 := Elkies28.K28Q001.datum283.translatedRoot
  t2 := Elkies28.K28Q001.datum284.translatedRoot
  exponent := Elkies28.K28Q001.datum282.exponent
  root0 := Elkies28.K28Q001.datum282.root
  root1 := Elkies28.K28Q001.datum283.root
  root2 := Elkies28.K28Q001.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18099, by decide⟩ ⟨18100, by decide⟩ ⟨18101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136676) = [(18099, 2), (18100, 2), (18101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum282 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum283 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum284 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum282 (mem090 Elkies28.K28Q001.datum282 hm0) ⟨18099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum283 (mem090 Elkies28.K28Q001.datum283 hm1) ⟨18100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum284 (mem090 Elkies28.K28Q001.datum284 hm2) ⟨18101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136676

namespace Row136677
local instance : Fact (Nat.Prime 201031) := ⟨Elkies28.K28Q001.datum285.prime⟩
noncomputable def split : SplitData 201031 where
  t0 := Elkies28.K28Q001.datum285.translatedRoot
  t1 := Elkies28.K28Q001.datum286.translatedRoot
  t2 := Elkies28.K28Q001.datum287.translatedRoot
  exponent := Elkies28.K28Q001.datum285.exponent
  root0 := Elkies28.K28Q001.datum285.root
  root1 := Elkies28.K28Q001.datum286.root
  root2 := Elkies28.K28Q001.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18102, by decide⟩ ⟨18103, by decide⟩ ⟨18104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136677) = [(18102, 2), (18103, 2), (18104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum285 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum286 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum287 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum285 (mem090 Elkies28.K28Q001.datum285 hm0) ⟨18102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum286 (mem090 Elkies28.K28Q001.datum286 hm1) ⟨18103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum287 (mem090 Elkies28.K28Q001.datum287 hm2) ⟨18104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136677

namespace Row136678
local instance : Fact (Nat.Prime 201049) := ⟨Elkies28.K28Q001.datum288.prime⟩
noncomputable def split : SplitData 201049 where
  t0 := Elkies28.K28Q001.datum288.translatedRoot
  t1 := Elkies28.K28Q001.datum289.translatedRoot
  t2 := Elkies28.K28Q001.datum290.translatedRoot
  exponent := Elkies28.K28Q001.datum288.exponent
  root0 := Elkies28.K28Q001.datum288.root
  root1 := Elkies28.K28Q001.datum289.root
  root2 := Elkies28.K28Q001.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18105, by decide⟩ ⟨18106, by decide⟩ ⟨18107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136678) = [(18105, 2), (18106, 2), (18107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum288 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum289 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum290 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum288 (mem090 Elkies28.K28Q001.datum288 hm0) ⟨18105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum289 (mem090 Elkies28.K28Q001.datum289 hm1) ⟨18106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum290 (mem090 Elkies28.K28Q001.datum290 hm2) ⟨18107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136678

namespace Row136679
local instance : Fact (Nat.Prime 201247) := ⟨Elkies28.K28Q001.datum300.prime⟩
noncomputable def split : SplitData 201247 where
  t0 := Elkies28.K28Q001.datum300.translatedRoot
  t1 := Elkies28.K28Q001.datum301.translatedRoot
  t2 := Elkies28.K28Q001.datum302.translatedRoot
  exponent := Elkies28.K28Q001.datum300.exponent
  root0 := Elkies28.K28Q001.datum300.root
  root1 := Elkies28.K28Q001.datum301.root
  root2 := Elkies28.K28Q001.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18117, by decide⟩ ⟨18118, by decide⟩ ⟨18119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136679) = [(18117, 2), (18118, 2), (18119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum300 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum301 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum302 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum300 (mem090 Elkies28.K28Q001.datum300 hm0) ⟨18117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum301 (mem090 Elkies28.K28Q001.datum301 hm1) ⟨18118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum302 (mem090 Elkies28.K28Q001.datum302 hm2) ⟨18119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136679

namespace Row136680
local instance : Fact (Nat.Prime 201251) := ⟨Elkies28.K28Q001.datum303.prime⟩
noncomputable def split : SplitData 201251 where
  t0 := Elkies28.K28Q001.datum303.translatedRoot
  t1 := Elkies28.K28Q001.datum304.translatedRoot
  t2 := Elkies28.K28Q001.datum305.translatedRoot
  exponent := Elkies28.K28Q001.datum303.exponent
  root0 := Elkies28.K28Q001.datum303.root
  root1 := Elkies28.K28Q001.datum304.root
  root2 := Elkies28.K28Q001.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18120, by decide⟩ ⟨18121, by decide⟩ ⟨18122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136680) = [(18120, 2), (18121, 2), (18122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum303 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum304 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum305 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum303 (mem090 Elkies28.K28Q001.datum303 hm0) ⟨18120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum304 (mem090 Elkies28.K28Q001.datum304 hm1) ⟨18121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum305 (mem090 Elkies28.K28Q001.datum305 hm2) ⟨18122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136680

namespace Row136681
local instance : Fact (Nat.Prime 201281) := ⟨Elkies28.K28Q001.datum306.prime⟩
noncomputable def split : SplitData 201281 where
  t0 := Elkies28.K28Q001.datum306.translatedRoot
  t1 := Elkies28.K28Q001.datum307.translatedRoot
  t2 := Elkies28.K28Q001.datum308.translatedRoot
  exponent := Elkies28.K28Q001.datum306.exponent
  root0 := Elkies28.K28Q001.datum306.root
  root1 := Elkies28.K28Q001.datum307.root
  root2 := Elkies28.K28Q001.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18123, by decide⟩ ⟨18124, by decide⟩ ⟨18125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136681) = [(18123, 2), (18124, 2), (18125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum306 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum307 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum308 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum306 (mem090 Elkies28.K28Q001.datum306 hm0) ⟨18123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum307 (mem090 Elkies28.K28Q001.datum307 hm1) ⟨18124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum308 (mem090 Elkies28.K28Q001.datum308 hm2) ⟨18125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136681

namespace Row136682
local instance : Fact (Nat.Prime 201653) := ⟨Elkies28.K28Q001.datum323.prime⟩
noncomputable def split : SplitData 201653 where
  t0 := Elkies28.K28Q001.datum323.translatedRoot
  t1 := Elkies28.K28Q001.datum324.translatedRoot
  t2 := Elkies28.K28Q001.datum325.translatedRoot
  exponent := Elkies28.K28Q001.datum323.exponent
  root0 := Elkies28.K28Q001.datum323.root
  root1 := Elkies28.K28Q001.datum324.root
  root2 := Elkies28.K28Q001.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18140, by decide⟩ ⟨18141, by decide⟩ ⟨18142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136682) = [(18140, 2), (18141, 2), (18142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum323 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum324 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum325 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum323 (mem090 Elkies28.K28Q001.datum323 hm0) ⟨18140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum324 (mem090 Elkies28.K28Q001.datum324 hm1) ⟨18141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum325 (mem090 Elkies28.K28Q001.datum325 hm2) ⟨18142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136682

namespace Row136683
local instance : Fact (Nat.Prime 201769) := ⟨Elkies28.K28Q001.datum331.prime⟩
noncomputable def split : SplitData 201769 where
  t0 := Elkies28.K28Q001.datum331.translatedRoot
  t1 := Elkies28.K28Q001.datum332.translatedRoot
  t2 := Elkies28.K28Q001.datum333.translatedRoot
  exponent := Elkies28.K28Q001.datum331.exponent
  root0 := Elkies28.K28Q001.datum331.root
  root1 := Elkies28.K28Q001.datum332.root
  root2 := Elkies28.K28Q001.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18148, by decide⟩ ⟨18149, by decide⟩ ⟨18150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136683) = [(18148, 2), (18149, 2), (18150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum331 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum332 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum333 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum331 (mem090 Elkies28.K28Q001.datum331 hm0) ⟨18148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum332 (mem090 Elkies28.K28Q001.datum332 hm1) ⟨18149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum333 (mem090 Elkies28.K28Q001.datum333 hm2) ⟨18150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136683

namespace Row136684
local instance : Fact (Nat.Prime 201781) := ⟨Elkies28.K28Q001.datum334.prime⟩
noncomputable def split : SplitData 201781 where
  t0 := Elkies28.K28Q001.datum334.translatedRoot
  t1 := Elkies28.K28Q001.datum335.translatedRoot
  t2 := Elkies28.K28Q001.datum336.translatedRoot
  exponent := Elkies28.K28Q001.datum334.exponent
  root0 := Elkies28.K28Q001.datum334.root
  root1 := Elkies28.K28Q001.datum335.root
  root2 := Elkies28.K28Q001.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18151, by decide⟩ ⟨18152, by decide⟩ ⟨18153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136684) = [(18151, 2), (18152, 2), (18153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum334 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum335 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum336 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum334 (mem090 Elkies28.K28Q001.datum334 hm0) ⟨18151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum335 (mem090 Elkies28.K28Q001.datum335 hm1) ⟨18152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum336 (mem090 Elkies28.K28Q001.datum336 hm2) ⟨18153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136684

namespace Row136685
local instance : Fact (Nat.Prime 201823) := ⟨Elkies28.K28Q001.datum340.prime⟩
noncomputable def split : SplitData 201823 where
  t0 := Elkies28.K28Q001.datum340.translatedRoot
  t1 := Elkies28.K28Q001.datum341.translatedRoot
  t2 := Elkies28.K28Q001.datum342.translatedRoot
  exponent := Elkies28.K28Q001.datum340.exponent
  root0 := Elkies28.K28Q001.datum340.root
  root1 := Elkies28.K28Q001.datum341.root
  root2 := Elkies28.K28Q001.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18157, by decide⟩ ⟨18158, by decide⟩ ⟨18159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136685) = [(18157, 2), (18158, 2), (18159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum340 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum341 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum342 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum340 (mem090 Elkies28.K28Q001.datum340 hm0) ⟨18157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum341 (mem090 Elkies28.K28Q001.datum341 hm1) ⟨18158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum342 (mem090 Elkies28.K28Q001.datum342 hm2) ⟨18159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136685

namespace Row136686
local instance : Fact (Nat.Prime 201833) := ⟨Elkies28.K28Q001.datum344.prime⟩
noncomputable def split : SplitData 201833 where
  t0 := Elkies28.K28Q001.datum344.translatedRoot
  t1 := Elkies28.K28Q001.datum345.translatedRoot
  t2 := Elkies28.K28Q001.datum346.translatedRoot
  exponent := Elkies28.K28Q001.datum344.exponent
  root0 := Elkies28.K28Q001.datum344.root
  root1 := Elkies28.K28Q001.datum345.root
  root2 := Elkies28.K28Q001.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18161, by decide⟩ ⟨18162, by decide⟩ ⟨18163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136686) = [(18161, 2), (18162, 2), (18163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum344 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum345 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum346 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum344 (mem090 Elkies28.K28Q001.datum344 hm0) ⟨18161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum345 (mem090 Elkies28.K28Q001.datum345 hm1) ⟨18162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum346 (mem090 Elkies28.K28Q001.datum346 hm2) ⟨18163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136686

namespace Row136687
local instance : Fact (Nat.Prime 201937) := ⟨Elkies28.K28Q001.datum352.prime⟩
noncomputable def split : SplitData 201937 where
  t0 := Elkies28.K28Q001.datum352.translatedRoot
  t1 := Elkies28.K28Q001.datum353.translatedRoot
  t2 := Elkies28.K28Q001.datum354.translatedRoot
  exponent := Elkies28.K28Q001.datum352.exponent
  root0 := Elkies28.K28Q001.datum352.root
  root1 := Elkies28.K28Q001.datum353.root
  root2 := Elkies28.K28Q001.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18169, by decide⟩ ⟨18170, by decide⟩ ⟨18171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136687) = [(18169, 2), (18170, 2), (18171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum352 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum353 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum354 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum352 (mem090 Elkies28.K28Q001.datum352 hm0) ⟨18169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum353 (mem090 Elkies28.K28Q001.datum353 hm1) ⟨18170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum354 (mem090 Elkies28.K28Q001.datum354 hm2) ⟨18171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136687

namespace Row136688
local instance : Fact (Nat.Prime 202087) := ⟨Elkies28.K28Q001.datum364.prime⟩
noncomputable def split : SplitData 202087 where
  t0 := Elkies28.K28Q001.datum364.translatedRoot
  t1 := Elkies28.K28Q001.datum365.translatedRoot
  t2 := Elkies28.K28Q001.datum366.translatedRoot
  exponent := Elkies28.K28Q001.datum364.exponent
  root0 := Elkies28.K28Q001.datum364.root
  root1 := Elkies28.K28Q001.datum365.root
  root2 := Elkies28.K28Q001.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18181, by decide⟩ ⟨18182, by decide⟩ ⟨18183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136688) = [(18181, 2), (18182, 2), (18183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum364 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum365 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum366 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum364 (mem090 Elkies28.K28Q001.datum364 hm0) ⟨18181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum365 (mem090 Elkies28.K28Q001.datum365 hm1) ⟨18182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum366 (mem090 Elkies28.K28Q001.datum366 hm2) ⟨18183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136688

namespace Row136689
local instance : Fact (Nat.Prime 202219) := ⟨Elkies28.K28Q001.datum372.prime⟩
noncomputable def split : SplitData 202219 where
  t0 := Elkies28.K28Q001.datum372.translatedRoot
  t1 := Elkies28.K28Q001.datum373.translatedRoot
  t2 := Elkies28.K28Q001.datum374.translatedRoot
  exponent := Elkies28.K28Q001.datum372.exponent
  root0 := Elkies28.K28Q001.datum372.root
  root1 := Elkies28.K28Q001.datum373.root
  root2 := Elkies28.K28Q001.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18189, by decide⟩ ⟨18190, by decide⟩ ⟨18191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136689) = [(18189, 2), (18190, 2), (18191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum372 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum373 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum374 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum372 (mem090 Elkies28.K28Q001.datum372 hm0) ⟨18189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum373 (mem090 Elkies28.K28Q001.datum373 hm1) ⟨18190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum374 (mem090 Elkies28.K28Q001.datum374 hm2) ⟨18191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136689

namespace Row136690
local instance : Fact (Nat.Prime 202289) := ⟨Elkies28.K28Q001.datum378.prime⟩
noncomputable def split : SplitData 202289 where
  t0 := Elkies28.K28Q001.datum378.translatedRoot
  t1 := Elkies28.K28Q001.datum379.translatedRoot
  t2 := Elkies28.K28Q001.datum380.translatedRoot
  exponent := Elkies28.K28Q001.datum378.exponent
  root0 := Elkies28.K28Q001.datum378.root
  root1 := Elkies28.K28Q001.datum379.root
  root2 := Elkies28.K28Q001.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18195, by decide⟩ ⟨18196, by decide⟩ ⟨18197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136690) = [(18195, 2), (18196, 2), (18197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum378 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum379 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum380 ∈ Elkies28.K28C090.rawData := by simp [Elkies28.K28C090.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum378 (mem090 Elkies28.K28Q001.datum378 hm0) ⟨18195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum379 (mem090 Elkies28.K28Q001.datum379 hm1) ⟨18196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum380 (mem090 Elkies28.K28Q001.datum380 hm2) ⟨18197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136690

namespace Row136691
local instance : Fact (Nat.Prime 202327) := ⟨Elkies28.K28Q001.datum383.prime⟩
noncomputable def split : SplitData 202327 where
  t0 := Elkies28.K28Q001.datum383.translatedRoot
  t1 := Elkies28.K28Q001.datum384.translatedRoot
  t2 := Elkies28.K28Q001.datum385.translatedRoot
  exponent := Elkies28.K28Q001.datum383.exponent
  root0 := Elkies28.K28Q001.datum383.root
  root1 := Elkies28.K28Q001.datum384.root
  root2 := Elkies28.K28Q001.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18200, by decide⟩ ⟨18201, by decide⟩ ⟨18202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136691) = [(18200, 2), (18201, 2), (18202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum383 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum384 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum385 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum383 (mem091 Elkies28.K28Q001.datum383 hm0) ⟨18200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum384 (mem091 Elkies28.K28Q001.datum384 hm1) ⟨18201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum385 (mem091 Elkies28.K28Q001.datum385 hm2) ⟨18202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136691

namespace Row136692
local instance : Fact (Nat.Prime 202339) := ⟨Elkies28.K28Q001.datum386.prime⟩
noncomputable def split : SplitData 202339 where
  t0 := Elkies28.K28Q001.datum386.translatedRoot
  t1 := Elkies28.K28Q001.datum387.translatedRoot
  t2 := Elkies28.K28Q001.datum388.translatedRoot
  exponent := Elkies28.K28Q001.datum386.exponent
  root0 := Elkies28.K28Q001.datum386.root
  root1 := Elkies28.K28Q001.datum387.root
  root2 := Elkies28.K28Q001.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18203, by decide⟩ ⟨18204, by decide⟩ ⟨18205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136692) = [(18203, 2), (18204, 2), (18205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum386 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum387 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum388 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum386 (mem091 Elkies28.K28Q001.datum386 hm0) ⟨18203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum387 (mem091 Elkies28.K28Q001.datum387 hm1) ⟨18204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum388 (mem091 Elkies28.K28Q001.datum388 hm2) ⟨18205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136692

namespace Row136693
local instance : Fact (Nat.Prime 202381) := ⟨Elkies28.K28Q001.datum391.prime⟩
noncomputable def split : SplitData 202381 where
  t0 := Elkies28.K28Q001.datum391.translatedRoot
  t1 := Elkies28.K28Q001.datum392.translatedRoot
  t2 := Elkies28.K28Q001.datum393.translatedRoot
  exponent := Elkies28.K28Q001.datum391.exponent
  root0 := Elkies28.K28Q001.datum391.root
  root1 := Elkies28.K28Q001.datum392.root
  root2 := Elkies28.K28Q001.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18208, by decide⟩ ⟨18209, by decide⟩ ⟨18210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136693) = [(18208, 2), (18209, 2), (18210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum391 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum392 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum393 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum391 (mem091 Elkies28.K28Q001.datum391 hm0) ⟨18208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum392 (mem091 Elkies28.K28Q001.datum392 hm1) ⟨18209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum393 (mem091 Elkies28.K28Q001.datum393 hm2) ⟨18210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136693

namespace Row136694
local instance : Fact (Nat.Prime 202637) := ⟨Elkies28.K28Q002.datum004.prime⟩
noncomputable def split : SplitData 202637 where
  t0 := Elkies28.K28Q002.datum004.translatedRoot
  t1 := Elkies28.K28Q002.datum005.translatedRoot
  t2 := Elkies28.K28Q002.datum006.translatedRoot
  exponent := Elkies28.K28Q002.datum004.exponent
  root0 := Elkies28.K28Q002.datum004.root
  root1 := Elkies28.K28Q002.datum005.root
  root2 := Elkies28.K28Q002.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18221, by decide⟩ ⟨18222, by decide⟩ ⟨18223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136694) = [(18221, 2), (18222, 2), (18223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum004 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum005 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum006 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum004 (mem091 Elkies28.K28Q002.datum004 hm0) ⟨18221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum005 (mem091 Elkies28.K28Q002.datum005 hm1) ⟨18222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum006 (mem091 Elkies28.K28Q002.datum006 hm2) ⟨18223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136694

namespace Row136695
local instance : Fact (Nat.Prime 202717) := ⟨Elkies28.K28Q002.datum011.prime⟩
noncomputable def split : SplitData 202717 where
  t0 := Elkies28.K28Q002.datum011.translatedRoot
  t1 := Elkies28.K28Q002.datum012.translatedRoot
  t2 := Elkies28.K28Q002.datum013.translatedRoot
  exponent := Elkies28.K28Q002.datum011.exponent
  root0 := Elkies28.K28Q002.datum011.root
  root1 := Elkies28.K28Q002.datum012.root
  root2 := Elkies28.K28Q002.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18228, by decide⟩ ⟨18229, by decide⟩ ⟨18230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136695) = [(18228, 2), (18229, 2), (18230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum011 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum012 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum013 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum011 (mem091 Elkies28.K28Q002.datum011 hm0) ⟨18228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum012 (mem091 Elkies28.K28Q002.datum012 hm1) ⟨18229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum013 (mem091 Elkies28.K28Q002.datum013 hm2) ⟨18230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136695

namespace Row136696
local instance : Fact (Nat.Prime 202877) := ⟨Elkies28.K28Q002.datum021.prime⟩
noncomputable def split : SplitData 202877 where
  t0 := Elkies28.K28Q002.datum021.translatedRoot
  t1 := Elkies28.K28Q002.datum022.translatedRoot
  t2 := Elkies28.K28Q002.datum023.translatedRoot
  exponent := Elkies28.K28Q002.datum021.exponent
  root0 := Elkies28.K28Q002.datum021.root
  root1 := Elkies28.K28Q002.datum022.root
  root2 := Elkies28.K28Q002.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18238, by decide⟩ ⟨18239, by decide⟩ ⟨18240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136696) = [(18238, 2), (18239, 2), (18240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum021 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum022 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum023 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum021 (mem091 Elkies28.K28Q002.datum021 hm0) ⟨18238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum022 (mem091 Elkies28.K28Q002.datum022 hm1) ⟨18239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum023 (mem091 Elkies28.K28Q002.datum023 hm2) ⟨18240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136696

namespace Row136697
local instance : Fact (Nat.Prime 202931) := ⟨Elkies28.K28Q002.datum027.prime⟩
noncomputable def split : SplitData 202931 where
  t0 := Elkies28.K28Q002.datum027.translatedRoot
  t1 := Elkies28.K28Q002.datum028.translatedRoot
  t2 := Elkies28.K28Q002.datum029.translatedRoot
  exponent := Elkies28.K28Q002.datum027.exponent
  root0 := Elkies28.K28Q002.datum027.root
  root1 := Elkies28.K28Q002.datum028.root
  root2 := Elkies28.K28Q002.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18244, by decide⟩ ⟨18245, by decide⟩ ⟨18246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136697) = [(18244, 2), (18245, 2), (18246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum027 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum028 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum029 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum027 (mem091 Elkies28.K28Q002.datum027 hm0) ⟨18244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum028 (mem091 Elkies28.K28Q002.datum028 hm1) ⟨18245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum029 (mem091 Elkies28.K28Q002.datum029 hm2) ⟨18246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136697

namespace Row136698
local instance : Fact (Nat.Prime 202967) := ⟨Elkies28.K28Q002.datum030.prime⟩
noncomputable def split : SplitData 202967 where
  t0 := Elkies28.K28Q002.datum030.translatedRoot
  t1 := Elkies28.K28Q002.datum031.translatedRoot
  t2 := Elkies28.K28Q002.datum032.translatedRoot
  exponent := Elkies28.K28Q002.datum030.exponent
  root0 := Elkies28.K28Q002.datum030.root
  root1 := Elkies28.K28Q002.datum031.root
  root2 := Elkies28.K28Q002.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18247, by decide⟩ ⟨18248, by decide⟩ ⟨18249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136698) = [(18247, 2), (18248, 2), (18249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum030 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum031 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum032 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum030 (mem091 Elkies28.K28Q002.datum030 hm0) ⟨18247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum031 (mem091 Elkies28.K28Q002.datum031 hm1) ⟨18248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum032 (mem091 Elkies28.K28Q002.datum032 hm2) ⟨18249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136698

namespace Row136699
local instance : Fact (Nat.Prime 202973) := ⟨Elkies28.K28Q002.datum033.prime⟩
noncomputable def split : SplitData 202973 where
  t0 := Elkies28.K28Q002.datum033.translatedRoot
  t1 := Elkies28.K28Q002.datum034.translatedRoot
  t2 := Elkies28.K28Q002.datum035.translatedRoot
  exponent := Elkies28.K28Q002.datum033.exponent
  root0 := Elkies28.K28Q002.datum033.root
  root1 := Elkies28.K28Q002.datum034.root
  root2 := Elkies28.K28Q002.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18250, by decide⟩ ⟨18251, by decide⟩ ⟨18252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136699) = [(18250, 2), (18251, 2), (18252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum033 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum034 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum035 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum033 (mem091 Elkies28.K28Q002.datum033 hm0) ⟨18250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum034 (mem091 Elkies28.K28Q002.datum034 hm1) ⟨18251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum035 (mem091 Elkies28.K28Q002.datum035 hm2) ⟨18252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136699

namespace Row136700
local instance : Fact (Nat.Prime 203213) := ⟨Elkies28.K28Q002.datum046.prime⟩
noncomputable def split : SplitData 203213 where
  t0 := Elkies28.K28Q002.datum046.translatedRoot
  t1 := Elkies28.K28Q002.datum047.translatedRoot
  t2 := Elkies28.K28Q002.datum048.translatedRoot
  exponent := Elkies28.K28Q002.datum046.exponent
  root0 := Elkies28.K28Q002.datum046.root
  root1 := Elkies28.K28Q002.datum047.root
  root2 := Elkies28.K28Q002.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18263, by decide⟩ ⟨18264, by decide⟩ ⟨18265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136700) = [(18263, 2), (18264, 2), (18265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum046 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum047 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum048 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum046 (mem091 Elkies28.K28Q002.datum046 hm0) ⟨18263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum047 (mem091 Elkies28.K28Q002.datum047 hm1) ⟨18264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum048 (mem091 Elkies28.K28Q002.datum048 hm2) ⟨18265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136700

namespace Row136701
local instance : Fact (Nat.Prime 203321) := ⟨Elkies28.K28Q002.datum054.prime⟩
noncomputable def split : SplitData 203321 where
  t0 := Elkies28.K28Q002.datum054.translatedRoot
  t1 := Elkies28.K28Q002.datum055.translatedRoot
  t2 := Elkies28.K28Q002.datum056.translatedRoot
  exponent := Elkies28.K28Q002.datum054.exponent
  root0 := Elkies28.K28Q002.datum054.root
  root1 := Elkies28.K28Q002.datum055.root
  root2 := Elkies28.K28Q002.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18271, by decide⟩ ⟨18272, by decide⟩ ⟨18273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136701) = [(18271, 2), (18272, 2), (18273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum054 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum055 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum056 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum054 (mem091 Elkies28.K28Q002.datum054 hm0) ⟨18271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum055 (mem091 Elkies28.K28Q002.datum055 hm1) ⟨18272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum056 (mem091 Elkies28.K28Q002.datum056 hm2) ⟨18273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136701

namespace Row136702
local instance : Fact (Nat.Prime 203387) := ⟨Elkies28.K28Q002.datum064.prime⟩
noncomputable def split : SplitData 203387 where
  t0 := Elkies28.K28Q002.datum064.translatedRoot
  t1 := Elkies28.K28Q002.datum065.translatedRoot
  t2 := Elkies28.K28Q002.datum066.translatedRoot
  exponent := Elkies28.K28Q002.datum064.exponent
  root0 := Elkies28.K28Q002.datum064.root
  root1 := Elkies28.K28Q002.datum065.root
  root2 := Elkies28.K28Q002.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18281, by decide⟩ ⟨18282, by decide⟩ ⟨18283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136702) = [(18281, 2), (18282, 2), (18283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum064 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum065 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum066 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum064 (mem091 Elkies28.K28Q002.datum064 hm0) ⟨18281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum065 (mem091 Elkies28.K28Q002.datum065 hm1) ⟨18282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum066 (mem091 Elkies28.K28Q002.datum066 hm2) ⟨18283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136702

namespace Row136703
local instance : Fact (Nat.Prime 203431) := ⟨Elkies28.K28Q002.datum068.prime⟩
noncomputable def split : SplitData 203431 where
  t0 := Elkies28.K28Q002.datum068.translatedRoot
  t1 := Elkies28.K28Q002.datum069.translatedRoot
  t2 := Elkies28.K28Q002.datum070.translatedRoot
  exponent := Elkies28.K28Q002.datum068.exponent
  root0 := Elkies28.K28Q002.datum068.root
  root1 := Elkies28.K28Q002.datum069.root
  root2 := Elkies28.K28Q002.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18285, by decide⟩ ⟨18286, by decide⟩ ⟨18287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136703) = [(18285, 2), (18286, 2), (18287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum068 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum069 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum070 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum068 (mem091 Elkies28.K28Q002.datum068 hm0) ⟨18285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum069 (mem091 Elkies28.K28Q002.datum069 hm1) ⟨18286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum070 (mem091 Elkies28.K28Q002.datum070 hm2) ⟨18287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136703

namespace Row136704
local instance : Fact (Nat.Prime 203549) := ⟨Elkies28.K28Q002.datum072.prime⟩
noncomputable def split : SplitData 203549 where
  t0 := Elkies28.K28Q002.datum072.translatedRoot
  t1 := Elkies28.K28Q002.datum073.translatedRoot
  t2 := Elkies28.K28Q002.datum074.translatedRoot
  exponent := Elkies28.K28Q002.datum072.exponent
  root0 := Elkies28.K28Q002.datum072.root
  root1 := Elkies28.K28Q002.datum073.root
  root2 := Elkies28.K28Q002.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18289, by decide⟩ ⟨18290, by decide⟩ ⟨18291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136704) = [(18289, 2), (18290, 2), (18291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum072 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum073 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum074 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum072 (mem091 Elkies28.K28Q002.datum072 hm0) ⟨18289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum073 (mem091 Elkies28.K28Q002.datum073 hm1) ⟨18290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum074 (mem091 Elkies28.K28Q002.datum074 hm2) ⟨18291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136704

namespace Row136705
local instance : Fact (Nat.Prime 203657) := ⟨Elkies28.K28Q002.datum082.prime⟩
noncomputable def split : SplitData 203657 where
  t0 := Elkies28.K28Q002.datum082.translatedRoot
  t1 := Elkies28.K28Q002.datum083.translatedRoot
  t2 := Elkies28.K28Q002.datum084.translatedRoot
  exponent := Elkies28.K28Q002.datum082.exponent
  root0 := Elkies28.K28Q002.datum082.root
  root1 := Elkies28.K28Q002.datum083.root
  root2 := Elkies28.K28Q002.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18299, by decide⟩ ⟨18300, by decide⟩ ⟨18301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136705) = [(18299, 2), (18300, 2), (18301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum082 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum083 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum084 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum082 (mem091 Elkies28.K28Q002.datum082 hm0) ⟨18299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum083 (mem091 Elkies28.K28Q002.datum083 hm1) ⟨18300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum084 (mem091 Elkies28.K28Q002.datum084 hm2) ⟨18301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136705

namespace Row136706
local instance : Fact (Nat.Prime 203659) := ⟨Elkies28.K28Q002.datum085.prime⟩
noncomputable def split : SplitData 203659 where
  t0 := Elkies28.K28Q002.datum085.translatedRoot
  t1 := Elkies28.K28Q002.datum086.translatedRoot
  t2 := Elkies28.K28Q002.datum087.translatedRoot
  exponent := Elkies28.K28Q002.datum085.exponent
  root0 := Elkies28.K28Q002.datum085.root
  root1 := Elkies28.K28Q002.datum086.root
  root2 := Elkies28.K28Q002.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18302, by decide⟩ ⟨18303, by decide⟩ ⟨18304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136706) = [(18302, 2), (18303, 2), (18304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum085 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum086 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum087 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum085 (mem091 Elkies28.K28Q002.datum085 hm0) ⟨18302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum086 (mem091 Elkies28.K28Q002.datum086 hm1) ⟨18303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum087 (mem091 Elkies28.K28Q002.datum087 hm2) ⟨18304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136706

namespace Row136707
local instance : Fact (Nat.Prime 203843) := ⟨Elkies28.K28Q002.datum095.prime⟩
noncomputable def split : SplitData 203843 where
  t0 := Elkies28.K28Q002.datum095.translatedRoot
  t1 := Elkies28.K28Q002.datum096.translatedRoot
  t2 := Elkies28.K28Q002.datum097.translatedRoot
  exponent := Elkies28.K28Q002.datum095.exponent
  root0 := Elkies28.K28Q002.datum095.root
  root1 := Elkies28.K28Q002.datum096.root
  root2 := Elkies28.K28Q002.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18312, by decide⟩ ⟨18313, by decide⟩ ⟨18314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136707) = [(18312, 2), (18313, 2), (18314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum095 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum096 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum097 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum095 (mem091 Elkies28.K28Q002.datum095 hm0) ⟨18312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum096 (mem091 Elkies28.K28Q002.datum096 hm1) ⟨18313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum097 (mem091 Elkies28.K28Q002.datum097 hm2) ⟨18314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136707

namespace Row136708
local instance : Fact (Nat.Prime 203857) := ⟨Elkies28.K28Q002.datum098.prime⟩
noncomputable def split : SplitData 203857 where
  t0 := Elkies28.K28Q002.datum098.translatedRoot
  t1 := Elkies28.K28Q002.datum099.translatedRoot
  t2 := Elkies28.K28Q002.datum100.translatedRoot
  exponent := Elkies28.K28Q002.datum098.exponent
  root0 := Elkies28.K28Q002.datum098.root
  root1 := Elkies28.K28Q002.datum099.root
  root2 := Elkies28.K28Q002.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18315, by decide⟩ ⟨18316, by decide⟩ ⟨18317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136708) = [(18315, 2), (18316, 2), (18317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum098 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum099 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum100 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum098 (mem091 Elkies28.K28Q002.datum098 hm0) ⟨18315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum099 (mem091 Elkies28.K28Q002.datum099 hm1) ⟨18316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum100 (mem091 Elkies28.K28Q002.datum100 hm2) ⟨18317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136708

namespace Row136709
local instance : Fact (Nat.Prime 203909) := ⟨Elkies28.K28Q002.datum103.prime⟩
noncomputable def split : SplitData 203909 where
  t0 := Elkies28.K28Q002.datum103.translatedRoot
  t1 := Elkies28.K28Q002.datum104.translatedRoot
  t2 := Elkies28.K28Q002.datum105.translatedRoot
  exponent := Elkies28.K28Q002.datum103.exponent
  root0 := Elkies28.K28Q002.datum103.root
  root1 := Elkies28.K28Q002.datum104.root
  root2 := Elkies28.K28Q002.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18320, by decide⟩ ⟨18321, by decide⟩ ⟨18322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136709) = [(18320, 2), (18321, 2), (18322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum103 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum104 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum105 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum103 (mem091 Elkies28.K28Q002.datum103 hm0) ⟨18320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum104 (mem091 Elkies28.K28Q002.datum104 hm1) ⟨18321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum105 (mem091 Elkies28.K28Q002.datum105 hm2) ⟨18322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136709

namespace Row136710
local instance : Fact (Nat.Prime 203921) := ⟨Elkies28.K28Q002.datum106.prime⟩
noncomputable def split : SplitData 203921 where
  t0 := Elkies28.K28Q002.datum106.translatedRoot
  t1 := Elkies28.K28Q002.datum107.translatedRoot
  t2 := Elkies28.K28Q002.datum108.translatedRoot
  exponent := Elkies28.K28Q002.datum106.exponent
  root0 := Elkies28.K28Q002.datum106.root
  root1 := Elkies28.K28Q002.datum107.root
  root2 := Elkies28.K28Q002.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18323, by decide⟩ ⟨18324, by decide⟩ ⟨18325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136710) = [(18323, 2), (18324, 2), (18325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum106 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum107 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum108 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum106 (mem091 Elkies28.K28Q002.datum106 hm0) ⟨18323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum107 (mem091 Elkies28.K28Q002.datum107 hm1) ⟨18324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum108 (mem091 Elkies28.K28Q002.datum108 hm2) ⟨18325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136710

namespace Row136711
local instance : Fact (Nat.Prime 203971) := ⟨Elkies28.K28Q002.datum111.prime⟩
noncomputable def split : SplitData 203971 where
  t0 := Elkies28.K28Q002.datum111.translatedRoot
  t1 := Elkies28.K28Q002.datum112.translatedRoot
  t2 := Elkies28.K28Q002.datum113.translatedRoot
  exponent := Elkies28.K28Q002.datum111.exponent
  root0 := Elkies28.K28Q002.datum111.root
  root1 := Elkies28.K28Q002.datum112.root
  root2 := Elkies28.K28Q002.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18328, by decide⟩ ⟨18329, by decide⟩ ⟨18330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136711) = [(18328, 2), (18329, 2), (18330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum111 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum112 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum113 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum111 (mem091 Elkies28.K28Q002.datum111 hm0) ⟨18328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum112 (mem091 Elkies28.K28Q002.datum112 hm1) ⟨18329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum113 (mem091 Elkies28.K28Q002.datum113 hm2) ⟨18330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136711

namespace Row136712
local instance : Fact (Nat.Prime 203977) := ⟨Elkies28.K28Q002.datum114.prime⟩
noncomputable def split : SplitData 203977 where
  t0 := Elkies28.K28Q002.datum114.translatedRoot
  t1 := Elkies28.K28Q002.datum115.translatedRoot
  t2 := Elkies28.K28Q002.datum116.translatedRoot
  exponent := Elkies28.K28Q002.datum114.exponent
  root0 := Elkies28.K28Q002.datum114.root
  root1 := Elkies28.K28Q002.datum115.root
  root2 := Elkies28.K28Q002.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18331, by decide⟩ ⟨18332, by decide⟩ ⟨18333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136712) = [(18331, 2), (18332, 2), (18333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum114 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum115 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum116 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum114 (mem091 Elkies28.K28Q002.datum114 hm0) ⟨18331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum115 (mem091 Elkies28.K28Q002.datum115 hm1) ⟨18332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum116 (mem091 Elkies28.K28Q002.datum116 hm2) ⟨18333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136712

namespace Row136713
local instance : Fact (Nat.Prime 204133) := ⟨Elkies28.K28Q002.datum121.prime⟩
noncomputable def split : SplitData 204133 where
  t0 := Elkies28.K28Q002.datum121.translatedRoot
  t1 := Elkies28.K28Q002.datum122.translatedRoot
  t2 := Elkies28.K28Q002.datum123.translatedRoot
  exponent := Elkies28.K28Q002.datum121.exponent
  root0 := Elkies28.K28Q002.datum121.root
  root1 := Elkies28.K28Q002.datum122.root
  root2 := Elkies28.K28Q002.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18338, by decide⟩ ⟨18339, by decide⟩ ⟨18340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136713) = [(18338, 2), (18339, 2), (18340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum121 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum122 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum123 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum121 (mem091 Elkies28.K28Q002.datum121 hm0) ⟨18338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum122 (mem091 Elkies28.K28Q002.datum122 hm1) ⟨18339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum123 (mem091 Elkies28.K28Q002.datum123 hm2) ⟨18340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136713

namespace Row136714
local instance : Fact (Nat.Prime 204359) := ⟨Elkies28.K28Q002.datum133.prime⟩
noncomputable def split : SplitData 204359 where
  t0 := Elkies28.K28Q002.datum133.translatedRoot
  t1 := Elkies28.K28Q002.datum134.translatedRoot
  t2 := Elkies28.K28Q002.datum135.translatedRoot
  exponent := Elkies28.K28Q002.datum133.exponent
  root0 := Elkies28.K28Q002.datum133.root
  root1 := Elkies28.K28Q002.datum134.root
  root2 := Elkies28.K28Q002.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18350, by decide⟩ ⟨18351, by decide⟩ ⟨18352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136714) = [(18350, 2), (18351, 2), (18352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum133 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum134 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum135 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum133 (mem091 Elkies28.K28Q002.datum133 hm0) ⟨18350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum134 (mem091 Elkies28.K28Q002.datum134 hm1) ⟨18351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum135 (mem091 Elkies28.K28Q002.datum135 hm2) ⟨18352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136714

namespace Row136715
local instance : Fact (Nat.Prime 204361) := ⟨Elkies28.K28Q002.datum136.prime⟩
noncomputable def split : SplitData 204361 where
  t0 := Elkies28.K28Q002.datum136.translatedRoot
  t1 := Elkies28.K28Q002.datum137.translatedRoot
  t2 := Elkies28.K28Q002.datum138.translatedRoot
  exponent := Elkies28.K28Q002.datum136.exponent
  root0 := Elkies28.K28Q002.datum136.root
  root1 := Elkies28.K28Q002.datum137.root
  root2 := Elkies28.K28Q002.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18353, by decide⟩ ⟨18354, by decide⟩ ⟨18355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136715) = [(18353, 2), (18354, 2), (18355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum136 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum137 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum138 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum136 (mem091 Elkies28.K28Q002.datum136 hm0) ⟨18353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum137 (mem091 Elkies28.K28Q002.datum137 hm1) ⟨18354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum138 (mem091 Elkies28.K28Q002.datum138 hm2) ⟨18355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136715

namespace Row136716
local instance : Fact (Nat.Prime 204377) := ⟨Elkies28.K28Q002.datum140.prime⟩
noncomputable def split : SplitData 204377 where
  t0 := Elkies28.K28Q002.datum140.translatedRoot
  t1 := Elkies28.K28Q002.datum141.translatedRoot
  t2 := Elkies28.K28Q002.datum142.translatedRoot
  exponent := Elkies28.K28Q002.datum140.exponent
  root0 := Elkies28.K28Q002.datum140.root
  root1 := Elkies28.K28Q002.datum141.root
  root2 := Elkies28.K28Q002.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18357, by decide⟩ ⟨18358, by decide⟩ ⟨18359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136716) = [(18357, 2), (18358, 2), (18359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum140 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum141 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum142 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum140 (mem091 Elkies28.K28Q002.datum140 hm0) ⟨18357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum141 (mem091 Elkies28.K28Q002.datum141 hm1) ⟨18358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum142 (mem091 Elkies28.K28Q002.datum142 hm2) ⟨18359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136716

namespace Row136717
local instance : Fact (Nat.Prime 204509) := ⟨Elkies28.K28Q002.datum150.prime⟩
noncomputable def split : SplitData 204509 where
  t0 := Elkies28.K28Q002.datum150.translatedRoot
  t1 := Elkies28.K28Q002.datum151.translatedRoot
  t2 := Elkies28.K28Q002.datum152.translatedRoot
  exponent := Elkies28.K28Q002.datum150.exponent
  root0 := Elkies28.K28Q002.datum150.root
  root1 := Elkies28.K28Q002.datum151.root
  root2 := Elkies28.K28Q002.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18367, by decide⟩ ⟨18368, by decide⟩ ⟨18369, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136717) = [(18367, 2), (18368, 2), (18369, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum150 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum151 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum152 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum150 (mem091 Elkies28.K28Q002.datum150 hm0) ⟨18367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum151 (mem091 Elkies28.K28Q002.datum151 hm1) ⟨18368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum152 (mem091 Elkies28.K28Q002.datum152 hm2) ⟨18369, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136717

namespace Row136718
local instance : Fact (Nat.Prime 204517) := ⟨Elkies28.K28Q002.datum153.prime⟩
noncomputable def split : SplitData 204517 where
  t0 := Elkies28.K28Q002.datum153.translatedRoot
  t1 := Elkies28.K28Q002.datum154.translatedRoot
  t2 := Elkies28.K28Q002.datum155.translatedRoot
  exponent := Elkies28.K28Q002.datum153.exponent
  root0 := Elkies28.K28Q002.datum153.root
  root1 := Elkies28.K28Q002.datum154.root
  root2 := Elkies28.K28Q002.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18370, by decide⟩ ⟨18371, by decide⟩ ⟨18372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136718) = [(18370, 2), (18371, 2), (18372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum153 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum154 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum155 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum153 (mem091 Elkies28.K28Q002.datum153 hm0) ⟨18370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum154 (mem091 Elkies28.K28Q002.datum154 hm1) ⟨18371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum155 (mem091 Elkies28.K28Q002.datum155 hm2) ⟨18372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136718

namespace Row136719
local instance : Fact (Nat.Prime 204587) := ⟨Elkies28.K28Q002.datum158.prime⟩
noncomputable def split : SplitData 204587 where
  t0 := Elkies28.K28Q002.datum158.translatedRoot
  t1 := Elkies28.K28Q002.datum159.translatedRoot
  t2 := Elkies28.K28Q002.datum160.translatedRoot
  exponent := Elkies28.K28Q002.datum158.exponent
  root0 := Elkies28.K28Q002.datum158.root
  root1 := Elkies28.K28Q002.datum159.root
  root2 := Elkies28.K28Q002.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18375, by decide⟩ ⟨18376, by decide⟩ ⟨18377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136719) = [(18375, 2), (18376, 2), (18377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum158 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum159 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum160 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum158 (mem091 Elkies28.K28Q002.datum158 hm0) ⟨18375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum159 (mem091 Elkies28.K28Q002.datum159 hm1) ⟨18376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum160 (mem091 Elkies28.K28Q002.datum160 hm2) ⟨18377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136719

namespace Row136720
local instance : Fact (Nat.Prime 204601) := ⟨Elkies28.K28Q002.datum162.prime⟩
noncomputable def split : SplitData 204601 where
  t0 := Elkies28.K28Q002.datum162.translatedRoot
  t1 := Elkies28.K28Q002.datum163.translatedRoot
  t2 := Elkies28.K28Q002.datum164.translatedRoot
  exponent := Elkies28.K28Q002.datum162.exponent
  root0 := Elkies28.K28Q002.datum162.root
  root1 := Elkies28.K28Q002.datum163.root
  root2 := Elkies28.K28Q002.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18379, by decide⟩ ⟨18380, by decide⟩ ⟨18381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136720) = [(18379, 2), (18380, 2), (18381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum162 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum163 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum164 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum162 (mem091 Elkies28.K28Q002.datum162 hm0) ⟨18379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum163 (mem091 Elkies28.K28Q002.datum163 hm1) ⟨18380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum164 (mem091 Elkies28.K28Q002.datum164 hm2) ⟨18381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136720

namespace Row136721
local instance : Fact (Nat.Prime 204667) := ⟨Elkies28.K28Q002.datum168.prime⟩
noncomputable def split : SplitData 204667 where
  t0 := Elkies28.K28Q002.datum168.translatedRoot
  t1 := Elkies28.K28Q002.datum169.translatedRoot
  t2 := Elkies28.K28Q002.datum170.translatedRoot
  exponent := Elkies28.K28Q002.datum168.exponent
  root0 := Elkies28.K28Q002.datum168.root
  root1 := Elkies28.K28Q002.datum169.root
  root2 := Elkies28.K28Q002.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18385, by decide⟩ ⟨18386, by decide⟩ ⟨18387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136721) = [(18385, 2), (18386, 2), (18387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum168 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum169 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum170 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum168 (mem091 Elkies28.K28Q002.datum168 hm0) ⟨18385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum169 (mem091 Elkies28.K28Q002.datum169 hm1) ⟨18386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum170 (mem091 Elkies28.K28Q002.datum170 hm2) ⟨18387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136721

namespace Row136722
local instance : Fact (Nat.Prime 204859) := ⟨Elkies28.K28Q002.datum180.prime⟩
noncomputable def split : SplitData 204859 where
  t0 := Elkies28.K28Q002.datum180.translatedRoot
  t1 := Elkies28.K28Q002.datum181.translatedRoot
  t2 := Elkies28.K28Q002.datum182.translatedRoot
  exponent := Elkies28.K28Q002.datum180.exponent
  root0 := Elkies28.K28Q002.datum180.root
  root1 := Elkies28.K28Q002.datum181.root
  root2 := Elkies28.K28Q002.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18397, by decide⟩ ⟨18398, by decide⟩ ⟨18399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136722) = [(18397, 2), (18398, 2), (18399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum180 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum181 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum182 ∈ Elkies28.K28C091.rawData := by simp [Elkies28.K28C091.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum180 (mem091 Elkies28.K28Q002.datum180 hm0) ⟨18397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum181 (mem091 Elkies28.K28Q002.datum181 hm1) ⟨18398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum182 (mem091 Elkies28.K28Q002.datum182 hm2) ⟨18399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136722

namespace Row136723
local instance : Fact (Nat.Prime 204947) := ⟨Elkies28.K28Q002.datum186.prime⟩
noncomputable def split : SplitData 204947 where
  t0 := Elkies28.K28Q002.datum186.translatedRoot
  t1 := Elkies28.K28Q002.datum187.translatedRoot
  t2 := Elkies28.K28Q002.datum188.translatedRoot
  exponent := Elkies28.K28Q002.datum186.exponent
  root0 := Elkies28.K28Q002.datum186.root
  root1 := Elkies28.K28Q002.datum187.root
  root2 := Elkies28.K28Q002.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18403, by decide⟩ ⟨18404, by decide⟩ ⟨18405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136723) = [(18403, 2), (18404, 2), (18405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum186 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum187 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum188 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum186 (mem092 Elkies28.K28Q002.datum186 hm0) ⟨18403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum187 (mem092 Elkies28.K28Q002.datum187 hm1) ⟨18404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum188 (mem092 Elkies28.K28Q002.datum188 hm2) ⟨18405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136723

namespace Row136724
local instance : Fact (Nat.Prime 205033) := ⟨Elkies28.K28Q002.datum192.prime⟩
noncomputable def split : SplitData 205033 where
  t0 := Elkies28.K28Q002.datum192.translatedRoot
  t1 := Elkies28.K28Q002.datum193.translatedRoot
  t2 := Elkies28.K28Q002.datum194.translatedRoot
  exponent := Elkies28.K28Q002.datum192.exponent
  root0 := Elkies28.K28Q002.datum192.root
  root1 := Elkies28.K28Q002.datum193.root
  root2 := Elkies28.K28Q002.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18409, by decide⟩ ⟨18410, by decide⟩ ⟨18411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136724) = [(18409, 2), (18410, 2), (18411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum192 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum193 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum194 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum192 (mem092 Elkies28.K28Q002.datum192 hm0) ⟨18409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum193 (mem092 Elkies28.K28Q002.datum193 hm1) ⟨18410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum194 (mem092 Elkies28.K28Q002.datum194 hm2) ⟨18411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136724

namespace Row136725
local instance : Fact (Nat.Prime 205069) := ⟨Elkies28.K28Q002.datum197.prime⟩
noncomputable def split : SplitData 205069 where
  t0 := Elkies28.K28Q002.datum197.translatedRoot
  t1 := Elkies28.K28Q002.datum198.translatedRoot
  t2 := Elkies28.K28Q002.datum199.translatedRoot
  exponent := Elkies28.K28Q002.datum197.exponent
  root0 := Elkies28.K28Q002.datum197.root
  root1 := Elkies28.K28Q002.datum198.root
  root2 := Elkies28.K28Q002.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18414, by decide⟩ ⟨18415, by decide⟩ ⟨18416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136725) = [(18414, 2), (18415, 2), (18416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum197 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum198 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum199 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum197 (mem092 Elkies28.K28Q002.datum197 hm0) ⟨18414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum198 (mem092 Elkies28.K28Q002.datum198 hm1) ⟨18415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum199 (mem092 Elkies28.K28Q002.datum199 hm2) ⟨18416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136725

namespace Row136726
local instance : Fact (Nat.Prime 205253) := ⟨Elkies28.K28Q002.datum209.prime⟩
noncomputable def split : SplitData 205253 where
  t0 := Elkies28.K28Q002.datum209.translatedRoot
  t1 := Elkies28.K28Q002.datum210.translatedRoot
  t2 := Elkies28.K28Q002.datum211.translatedRoot
  exponent := Elkies28.K28Q002.datum209.exponent
  root0 := Elkies28.K28Q002.datum209.root
  root1 := Elkies28.K28Q002.datum210.root
  root2 := Elkies28.K28Q002.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18426, by decide⟩ ⟨18427, by decide⟩ ⟨18428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136726) = [(18426, 2), (18427, 2), (18428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum209 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum210 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum211 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum209 (mem092 Elkies28.K28Q002.datum209 hm0) ⟨18426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum210 (mem092 Elkies28.K28Q002.datum210 hm1) ⟨18427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum211 (mem092 Elkies28.K28Q002.datum211 hm2) ⟨18428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136726

namespace Row136727
local instance : Fact (Nat.Prime 205267) := ⟨Elkies28.K28Q002.datum212.prime⟩
noncomputable def split : SplitData 205267 where
  t0 := Elkies28.K28Q002.datum212.translatedRoot
  t1 := Elkies28.K28Q002.datum213.translatedRoot
  t2 := Elkies28.K28Q002.datum214.translatedRoot
  exponent := Elkies28.K28Q002.datum212.exponent
  root0 := Elkies28.K28Q002.datum212.root
  root1 := Elkies28.K28Q002.datum213.root
  root2 := Elkies28.K28Q002.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18429, by decide⟩ ⟨18430, by decide⟩ ⟨18431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136727) = [(18429, 2), (18430, 2), (18431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum212 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum213 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum214 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum212 (mem092 Elkies28.K28Q002.datum212 hm0) ⟨18429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum213 (mem092 Elkies28.K28Q002.datum213 hm1) ⟨18430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum214 (mem092 Elkies28.K28Q002.datum214 hm2) ⟨18431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136727

namespace Row136728
local instance : Fact (Nat.Prime 205297) := ⟨Elkies28.K28Q002.datum215.prime⟩
noncomputable def split : SplitData 205297 where
  t0 := Elkies28.K28Q002.datum215.translatedRoot
  t1 := Elkies28.K28Q002.datum216.translatedRoot
  t2 := Elkies28.K28Q002.datum217.translatedRoot
  exponent := Elkies28.K28Q002.datum215.exponent
  root0 := Elkies28.K28Q002.datum215.root
  root1 := Elkies28.K28Q002.datum216.root
  root2 := Elkies28.K28Q002.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18432, by decide⟩ ⟨18433, by decide⟩ ⟨18434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136728) = [(18432, 2), (18433, 2), (18434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum215 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum216 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum217 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum215 (mem092 Elkies28.K28Q002.datum215 hm0) ⟨18432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum216 (mem092 Elkies28.K28Q002.datum216 hm1) ⟨18433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum217 (mem092 Elkies28.K28Q002.datum217 hm2) ⟨18434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136728

namespace Row136729
local instance : Fact (Nat.Prime 205319) := ⟨Elkies28.K28Q002.datum219.prime⟩
noncomputable def split : SplitData 205319 where
  t0 := Elkies28.K28Q002.datum219.translatedRoot
  t1 := Elkies28.K28Q002.datum220.translatedRoot
  t2 := Elkies28.K28Q002.datum221.translatedRoot
  exponent := Elkies28.K28Q002.datum219.exponent
  root0 := Elkies28.K28Q002.datum219.root
  root1 := Elkies28.K28Q002.datum220.root
  root2 := Elkies28.K28Q002.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18436, by decide⟩ ⟨18437, by decide⟩ ⟨18438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136729) = [(18436, 2), (18437, 2), (18438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum219 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum220 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum221 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum219 (mem092 Elkies28.K28Q002.datum219 hm0) ⟨18436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum220 (mem092 Elkies28.K28Q002.datum220 hm1) ⟨18437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum221 (mem092 Elkies28.K28Q002.datum221 hm2) ⟨18438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136729

namespace Row136730
local instance : Fact (Nat.Prime 205427) := ⟨Elkies28.K28Q002.datum226.prime⟩
noncomputable def split : SplitData 205427 where
  t0 := Elkies28.K28Q002.datum226.translatedRoot
  t1 := Elkies28.K28Q002.datum227.translatedRoot
  t2 := Elkies28.K28Q002.datum228.translatedRoot
  exponent := Elkies28.K28Q002.datum226.exponent
  root0 := Elkies28.K28Q002.datum226.root
  root1 := Elkies28.K28Q002.datum227.root
  root2 := Elkies28.K28Q002.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18443, by decide⟩ ⟨18444, by decide⟩ ⟨18445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136730) = [(18443, 2), (18444, 2), (18445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum226 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum227 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum228 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum226 (mem092 Elkies28.K28Q002.datum226 hm0) ⟨18443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum227 (mem092 Elkies28.K28Q002.datum227 hm1) ⟨18444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum228 (mem092 Elkies28.K28Q002.datum228 hm2) ⟨18445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136730

namespace Row136731
local instance : Fact (Nat.Prime 205463) := ⟨Elkies28.K28Q002.datum231.prime⟩
noncomputable def split : SplitData 205463 where
  t0 := Elkies28.K28Q002.datum231.translatedRoot
  t1 := Elkies28.K28Q002.datum232.translatedRoot
  t2 := Elkies28.K28Q002.datum233.translatedRoot
  exponent := Elkies28.K28Q002.datum231.exponent
  root0 := Elkies28.K28Q002.datum231.root
  root1 := Elkies28.K28Q002.datum232.root
  root2 := Elkies28.K28Q002.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18448, by decide⟩ ⟨18449, by decide⟩ ⟨18450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136731) = [(18448, 2), (18449, 2), (18450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum231 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum232 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum233 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum231 (mem092 Elkies28.K28Q002.datum231 hm0) ⟨18448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum232 (mem092 Elkies28.K28Q002.datum232 hm1) ⟨18449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum233 (mem092 Elkies28.K28Q002.datum233 hm2) ⟨18450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136731

namespace Row136732
local instance : Fact (Nat.Prime 205519) := ⟨Elkies28.K28Q002.datum237.prime⟩
noncomputable def split : SplitData 205519 where
  t0 := Elkies28.K28Q002.datum237.translatedRoot
  t1 := Elkies28.K28Q002.datum238.translatedRoot
  t2 := Elkies28.K28Q002.datum239.translatedRoot
  exponent := Elkies28.K28Q002.datum237.exponent
  root0 := Elkies28.K28Q002.datum237.root
  root1 := Elkies28.K28Q002.datum238.root
  root2 := Elkies28.K28Q002.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18454, by decide⟩ ⟨18455, by decide⟩ ⟨18456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136732) = [(18454, 2), (18455, 2), (18456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum237 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum238 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum239 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum237 (mem092 Elkies28.K28Q002.datum237 hm0) ⟨18454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum238 (mem092 Elkies28.K28Q002.datum238 hm1) ⟨18455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum239 (mem092 Elkies28.K28Q002.datum239 hm2) ⟨18456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136732

namespace Row136733
local instance : Fact (Nat.Prime 205537) := ⟨Elkies28.K28Q002.datum240.prime⟩
noncomputable def split : SplitData 205537 where
  t0 := Elkies28.K28Q002.datum240.translatedRoot
  t1 := Elkies28.K28Q002.datum241.translatedRoot
  t2 := Elkies28.K28Q002.datum242.translatedRoot
  exponent := Elkies28.K28Q002.datum240.exponent
  root0 := Elkies28.K28Q002.datum240.root
  root1 := Elkies28.K28Q002.datum241.root
  root2 := Elkies28.K28Q002.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18457, by decide⟩ ⟨18458, by decide⟩ ⟨18459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136733) = [(18457, 2), (18458, 2), (18459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum240 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum241 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum242 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum240 (mem092 Elkies28.K28Q002.datum240 hm0) ⟨18457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum241 (mem092 Elkies28.K28Q002.datum241 hm1) ⟨18458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum242 (mem092 Elkies28.K28Q002.datum242 hm2) ⟨18459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136733

namespace Row136734
local instance : Fact (Nat.Prime 205559) := ⟨Elkies28.K28Q002.datum245.prime⟩
noncomputable def split : SplitData 205559 where
  t0 := Elkies28.K28Q002.datum245.translatedRoot
  t1 := Elkies28.K28Q002.datum246.translatedRoot
  t2 := Elkies28.K28Q002.datum247.translatedRoot
  exponent := Elkies28.K28Q002.datum245.exponent
  root0 := Elkies28.K28Q002.datum245.root
  root1 := Elkies28.K28Q002.datum246.root
  root2 := Elkies28.K28Q002.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18462, by decide⟩ ⟨18463, by decide⟩ ⟨18464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136734) = [(18462, 2), (18463, 2), (18464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum245 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum246 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum247 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum245 (mem092 Elkies28.K28Q002.datum245 hm0) ⟨18462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum246 (mem092 Elkies28.K28Q002.datum246 hm1) ⟨18463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum247 (mem092 Elkies28.K28Q002.datum247 hm2) ⟨18464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136734

namespace Row136735
local instance : Fact (Nat.Prime 205949) := ⟨Elkies28.K28Q002.datum264.prime⟩
noncomputable def split : SplitData 205949 where
  t0 := Elkies28.K28Q002.datum264.translatedRoot
  t1 := Elkies28.K28Q002.datum265.translatedRoot
  t2 := Elkies28.K28Q002.datum266.translatedRoot
  exponent := Elkies28.K28Q002.datum264.exponent
  root0 := Elkies28.K28Q002.datum264.root
  root1 := Elkies28.K28Q002.datum265.root
  root2 := Elkies28.K28Q002.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18481, by decide⟩ ⟨18482, by decide⟩ ⟨18483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136735) = [(18481, 2), (18482, 2), (18483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum264 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum265 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum266 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum264 (mem092 Elkies28.K28Q002.datum264 hm0) ⟨18481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum265 (mem092 Elkies28.K28Q002.datum265 hm1) ⟨18482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum266 (mem092 Elkies28.K28Q002.datum266 hm2) ⟨18483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136735

namespace Row136736
local instance : Fact (Nat.Prime 205981) := ⟨Elkies28.K28Q002.datum268.prime⟩
noncomputable def split : SplitData 205981 where
  t0 := Elkies28.K28Q002.datum268.translatedRoot
  t1 := Elkies28.K28Q002.datum269.translatedRoot
  t2 := Elkies28.K28Q002.datum270.translatedRoot
  exponent := Elkies28.K28Q002.datum268.exponent
  root0 := Elkies28.K28Q002.datum268.root
  root1 := Elkies28.K28Q002.datum269.root
  root2 := Elkies28.K28Q002.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18485, by decide⟩ ⟨18486, by decide⟩ ⟨18487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136736) = [(18485, 2), (18486, 2), (18487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum268 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum269 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum270 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum268 (mem092 Elkies28.K28Q002.datum268 hm0) ⟨18485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum269 (mem092 Elkies28.K28Q002.datum269 hm1) ⟨18486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum270 (mem092 Elkies28.K28Q002.datum270 hm2) ⟨18487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136736

namespace Row136737
local instance : Fact (Nat.Prime 206081) := ⟨Elkies28.K28Q002.datum277.prime⟩
noncomputable def split : SplitData 206081 where
  t0 := Elkies28.K28Q002.datum277.translatedRoot
  t1 := Elkies28.K28Q002.datum278.translatedRoot
  t2 := Elkies28.K28Q002.datum279.translatedRoot
  exponent := Elkies28.K28Q002.datum277.exponent
  root0 := Elkies28.K28Q002.datum277.root
  root1 := Elkies28.K28Q002.datum278.root
  root2 := Elkies28.K28Q002.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18494, by decide⟩ ⟨18495, by decide⟩ ⟨18496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136737) = [(18494, 2), (18495, 2), (18496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum277 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum278 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum279 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum277 (mem092 Elkies28.K28Q002.datum277 hm0) ⟨18494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum278 (mem092 Elkies28.K28Q002.datum278 hm1) ⟨18495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum279 (mem092 Elkies28.K28Q002.datum279 hm2) ⟨18496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136737

namespace Row136738
local instance : Fact (Nat.Prime 206237) := ⟨Elkies28.K28Q002.datum284.prime⟩
noncomputable def split : SplitData 206237 where
  t0 := Elkies28.K28Q002.datum284.translatedRoot
  t1 := Elkies28.K28Q002.datum285.translatedRoot
  t2 := Elkies28.K28Q002.datum286.translatedRoot
  exponent := Elkies28.K28Q002.datum284.exponent
  root0 := Elkies28.K28Q002.datum284.root
  root1 := Elkies28.K28Q002.datum285.root
  root2 := Elkies28.K28Q002.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18501, by decide⟩ ⟨18502, by decide⟩ ⟨18503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136738) = [(18501, 2), (18502, 2), (18503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum284 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum285 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum286 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum284 (mem092 Elkies28.K28Q002.datum284 hm0) ⟨18501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum285 (mem092 Elkies28.K28Q002.datum285 hm1) ⟨18502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum286 (mem092 Elkies28.K28Q002.datum286 hm2) ⟨18503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136738

namespace Row136739
local instance : Fact (Nat.Prime 206281) := ⟨Elkies28.K28Q002.datum290.prime⟩
noncomputable def split : SplitData 206281 where
  t0 := Elkies28.K28Q002.datum290.translatedRoot
  t1 := Elkies28.K28Q002.datum291.translatedRoot
  t2 := Elkies28.K28Q002.datum292.translatedRoot
  exponent := Elkies28.K28Q002.datum290.exponent
  root0 := Elkies28.K28Q002.datum290.root
  root1 := Elkies28.K28Q002.datum291.root
  root2 := Elkies28.K28Q002.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18507, by decide⟩ ⟨18508, by decide⟩ ⟨18509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136739) = [(18507, 2), (18508, 2), (18509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum290 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum291 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum292 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum290 (mem092 Elkies28.K28Q002.datum290 hm0) ⟨18507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum291 (mem092 Elkies28.K28Q002.datum291 hm1) ⟨18508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum292 (mem092 Elkies28.K28Q002.datum292 hm2) ⟨18509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136739

namespace Row136740
local instance : Fact (Nat.Prime 206351) := ⟨Elkies28.K28Q002.datum297.prime⟩
noncomputable def split : SplitData 206351 where
  t0 := Elkies28.K28Q002.datum297.translatedRoot
  t1 := Elkies28.K28Q002.datum298.translatedRoot
  t2 := Elkies28.K28Q002.datum299.translatedRoot
  exponent := Elkies28.K28Q002.datum297.exponent
  root0 := Elkies28.K28Q002.datum297.root
  root1 := Elkies28.K28Q002.datum298.root
  root2 := Elkies28.K28Q002.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18514, by decide⟩ ⟨18515, by decide⟩ ⟨18516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136740) = [(18514, 2), (18515, 2), (18516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum297 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum298 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum299 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum297 (mem092 Elkies28.K28Q002.datum297 hm0) ⟨18514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum298 (mem092 Elkies28.K28Q002.datum298 hm1) ⟨18515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum299 (mem092 Elkies28.K28Q002.datum299 hm2) ⟨18516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136740

namespace Row136741
local instance : Fact (Nat.Prime 206477) := ⟨Elkies28.K28Q002.datum305.prime⟩
noncomputable def split : SplitData 206477 where
  t0 := Elkies28.K28Q002.datum305.translatedRoot
  t1 := Elkies28.K28Q002.datum306.translatedRoot
  t2 := Elkies28.K28Q002.datum307.translatedRoot
  exponent := Elkies28.K28Q002.datum305.exponent
  root0 := Elkies28.K28Q002.datum305.root
  root1 := Elkies28.K28Q002.datum306.root
  root2 := Elkies28.K28Q002.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18522, by decide⟩ ⟨18523, by decide⟩ ⟨18524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136741) = [(18522, 2), (18523, 2), (18524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum305 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum306 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum307 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum305 (mem092 Elkies28.K28Q002.datum305 hm0) ⟨18522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum306 (mem092 Elkies28.K28Q002.datum306 hm1) ⟨18523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum307 (mem092 Elkies28.K28Q002.datum307 hm2) ⟨18524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136741

namespace Row136742
local instance : Fact (Nat.Prime 206519) := ⟨Elkies28.K28Q002.datum309.prime⟩
noncomputable def split : SplitData 206519 where
  t0 := Elkies28.K28Q002.datum309.translatedRoot
  t1 := Elkies28.K28Q002.datum310.translatedRoot
  t2 := Elkies28.K28Q002.datum311.translatedRoot
  exponent := Elkies28.K28Q002.datum309.exponent
  root0 := Elkies28.K28Q002.datum309.root
  root1 := Elkies28.K28Q002.datum310.root
  root2 := Elkies28.K28Q002.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18526, by decide⟩ ⟨18527, by decide⟩ ⟨18528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136742) = [(18526, 2), (18527, 2), (18528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum309 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum310 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum311 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum309 (mem092 Elkies28.K28Q002.datum309 hm0) ⟨18526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum310 (mem092 Elkies28.K28Q002.datum310 hm1) ⟨18527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum311 (mem092 Elkies28.K28Q002.datum311 hm2) ⟨18528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136742

namespace Row136743
local instance : Fact (Nat.Prime 206597) := ⟨Elkies28.K28Q002.datum314.prime⟩
noncomputable def split : SplitData 206597 where
  t0 := Elkies28.K28Q002.datum314.translatedRoot
  t1 := Elkies28.K28Q002.datum315.translatedRoot
  t2 := Elkies28.K28Q002.datum316.translatedRoot
  exponent := Elkies28.K28Q002.datum314.exponent
  root0 := Elkies28.K28Q002.datum314.root
  root1 := Elkies28.K28Q002.datum315.root
  root2 := Elkies28.K28Q002.datum316.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18531, by decide⟩ ⟨18532, by decide⟩ ⟨18533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136743) = [(18531, 2), (18532, 2), (18533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum314 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum315 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum316 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum314 (mem092 Elkies28.K28Q002.datum314 hm0) ⟨18531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum315 (mem092 Elkies28.K28Q002.datum315 hm1) ⟨18532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum316 (mem092 Elkies28.K28Q002.datum316 hm2) ⟨18533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136743

namespace Row136744
local instance : Fact (Nat.Prime 206651) := ⟨Elkies28.K28Q002.datum321.prime⟩
noncomputable def split : SplitData 206651 where
  t0 := Elkies28.K28Q002.datum321.translatedRoot
  t1 := Elkies28.K28Q002.datum322.translatedRoot
  t2 := Elkies28.K28Q002.datum323.translatedRoot
  exponent := Elkies28.K28Q002.datum321.exponent
  root0 := Elkies28.K28Q002.datum321.root
  root1 := Elkies28.K28Q002.datum322.root
  root2 := Elkies28.K28Q002.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18538, by decide⟩ ⟨18539, by decide⟩ ⟨18540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136744) = [(18538, 2), (18539, 2), (18540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum321 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum322 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum323 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum321 (mem092 Elkies28.K28Q002.datum321 hm0) ⟨18538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum322 (mem092 Elkies28.K28Q002.datum322 hm1) ⟨18539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum323 (mem092 Elkies28.K28Q002.datum323 hm2) ⟨18540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136744

namespace Row136745
local instance : Fact (Nat.Prime 206917) := ⟨Elkies28.K28Q002.datum334.prime⟩
noncomputable def split : SplitData 206917 where
  t0 := Elkies28.K28Q002.datum334.translatedRoot
  t1 := Elkies28.K28Q002.datum335.translatedRoot
  t2 := Elkies28.K28Q002.datum336.translatedRoot
  exponent := Elkies28.K28Q002.datum334.exponent
  root0 := Elkies28.K28Q002.datum334.root
  root1 := Elkies28.K28Q002.datum335.root
  root2 := Elkies28.K28Q002.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18551, by decide⟩ ⟨18552, by decide⟩ ⟨18553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136745) = [(18551, 2), (18552, 2), (18553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum334 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum335 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum336 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum334 (mem092 Elkies28.K28Q002.datum334 hm0) ⟨18551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum335 (mem092 Elkies28.K28Q002.datum335 hm1) ⟨18552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum336 (mem092 Elkies28.K28Q002.datum336 hm2) ⟨18553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136745

namespace Row136746
local instance : Fact (Nat.Prime 206933) := ⟨Elkies28.K28Q002.datum338.prime⟩
noncomputable def split : SplitData 206933 where
  t0 := Elkies28.K28Q002.datum338.translatedRoot
  t1 := Elkies28.K28Q002.datum339.translatedRoot
  t2 := Elkies28.K28Q002.datum340.translatedRoot
  exponent := Elkies28.K28Q002.datum338.exponent
  root0 := Elkies28.K28Q002.datum338.root
  root1 := Elkies28.K28Q002.datum339.root
  root2 := Elkies28.K28Q002.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18555, by decide⟩ ⟨18556, by decide⟩ ⟨18557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136746) = [(18555, 2), (18556, 2), (18557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum338 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum339 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum340 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum338 (mem092 Elkies28.K28Q002.datum338 hm0) ⟨18555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum339 (mem092 Elkies28.K28Q002.datum339 hm1) ⟨18556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum340 (mem092 Elkies28.K28Q002.datum340 hm2) ⟨18557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136746

namespace Row136747
local instance : Fact (Nat.Prime 207013) := ⟨Elkies28.K28Q002.datum342.prime⟩
noncomputable def split : SplitData 207013 where
  t0 := Elkies28.K28Q002.datum342.translatedRoot
  t1 := Elkies28.K28Q002.datum343.translatedRoot
  t2 := Elkies28.K28Q002.datum344.translatedRoot
  exponent := Elkies28.K28Q002.datum342.exponent
  root0 := Elkies28.K28Q002.datum342.root
  root1 := Elkies28.K28Q002.datum343.root
  root2 := Elkies28.K28Q002.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨18559, by decide⟩ ⟨18560, by decide⟩ ⟨18561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136747) = [(18559, 2), (18560, 2), (18561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum342 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum343 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q002.datum344 ∈ Elkies28.K28C092.rawData := by simp [Elkies28.K28C092.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q002.datum342 (mem092 Elkies28.K28Q002.datum342 hm0) ⟨18559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum343 (mem092 Elkies28.K28Q002.datum343 hm1) ⟨18560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q002.datum344 (mem092 Elkies28.K28Q002.datum344 hm2) ⟨18561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136747

def part000 : List (Fin 149155) := [rowFin 136648, rowFin 136649, rowFin 136650, rowFin 136651, rowFin 136652, rowFin 136653, rowFin 136654, rowFin 136655, rowFin 136656, rowFin 136657]

def part001 : List (Fin 149155) := [rowFin 136658, rowFin 136659, rowFin 136660, rowFin 136661, rowFin 136662, rowFin 136663, rowFin 136664, rowFin 136665, rowFin 136666, rowFin 136667]

def part002 : List (Fin 149155) := [rowFin 136668, rowFin 136669, rowFin 136670, rowFin 136671, rowFin 136672, rowFin 136673, rowFin 136674, rowFin 136675, rowFin 136676, rowFin 136677]

def part003 : List (Fin 149155) := [rowFin 136678, rowFin 136679, rowFin 136680, rowFin 136681, rowFin 136682, rowFin 136683, rowFin 136684, rowFin 136685, rowFin 136686, rowFin 136687]

def part004 : List (Fin 149155) := [rowFin 136688, rowFin 136689, rowFin 136690, rowFin 136691, rowFin 136692, rowFin 136693, rowFin 136694, rowFin 136695, rowFin 136696, rowFin 136697]

def part005 : List (Fin 149155) := [rowFin 136698, rowFin 136699, rowFin 136700, rowFin 136701, rowFin 136702, rowFin 136703, rowFin 136704, rowFin 136705, rowFin 136706, rowFin 136707]

def part006 : List (Fin 149155) := [rowFin 136708, rowFin 136709, rowFin 136710, rowFin 136711, rowFin 136712, rowFin 136713, rowFin 136714, rowFin 136715, rowFin 136716, rowFin 136717]

def part007 : List (Fin 149155) := [rowFin 136718, rowFin 136719, rowFin 136720, rowFin 136721, rowFin 136722, rowFin 136723, rowFin 136724, rowFin 136725, rowFin 136726, rowFin 136727]

def part008 : List (Fin 149155) := [rowFin 136728, rowFin 136729, rowFin 136730, rowFin 136731, rowFin 136732, rowFin 136733, rowFin 136734, rowFin 136735, rowFin 136736, rowFin 136737]

def part009 : List (Fin 149155) := [rowFin 136738, rowFin 136739, rowFin 136740, rowFin 136741, rowFin 136742, rowFin 136743, rowFin 136744, rowFin 136745, rowFin 136746, rowFin 136747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136648.done (And.intro Row136649.done (And.intro Row136650.done (And.intro Row136651.done (And.intro Row136652.done (And.intro Row136653.done (And.intro Row136654.done (And.intro Row136655.done (And.intro Row136656.done (Row136657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136658.done (And.intro Row136659.done (And.intro Row136660.done (And.intro Row136661.done (And.intro Row136662.done (And.intro Row136663.done (And.intro Row136664.done (And.intro Row136665.done (And.intro Row136666.done (Row136667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136668.done (And.intro Row136669.done (And.intro Row136670.done (And.intro Row136671.done (And.intro Row136672.done (And.intro Row136673.done (And.intro Row136674.done (And.intro Row136675.done (And.intro Row136676.done (Row136677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136678.done (And.intro Row136679.done (And.intro Row136680.done (And.intro Row136681.done (And.intro Row136682.done (And.intro Row136683.done (And.intro Row136684.done (And.intro Row136685.done (And.intro Row136686.done (Row136687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136688.done (And.intro Row136689.done (And.intro Row136690.done (And.intro Row136691.done (And.intro Row136692.done (And.intro Row136693.done (And.intro Row136694.done (And.intro Row136695.done (And.intro Row136696.done (Row136697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136698.done (And.intro Row136699.done (And.intro Row136700.done (And.intro Row136701.done (And.intro Row136702.done (And.intro Row136703.done (And.intro Row136704.done (And.intro Row136705.done (And.intro Row136706.done (Row136707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136708.done (And.intro Row136709.done (And.intro Row136710.done (And.intro Row136711.done (And.intro Row136712.done (And.intro Row136713.done (And.intro Row136714.done (And.intro Row136715.done (And.intro Row136716.done (Row136717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136718.done (And.intro Row136719.done (And.intro Row136720.done (And.intro Row136721.done (And.intro Row136722.done (And.intro Row136723.done (And.intro Row136724.done (And.intro Row136725.done (And.intro Row136726.done (Row136727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136728.done (And.intro Row136729.done (And.intro Row136730.done (And.intro Row136731.done (And.intro Row136732.done (And.intro Row136733.done (And.intro Row136734.done (And.intro Row136735.done (And.intro Row136736.done (Row136737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136738.done (And.intro Row136739.done (And.intro Row136740.done (And.intro Row136741.done (And.intro Row136742.done (And.intro Row136743.done (And.intro Row136744.done (And.intro Row136745.done (And.intro Row136746.done (Row136747.done)))))))))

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
end Elkies28.ScalarShards.G031
