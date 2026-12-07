import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q000
import roots.K28Q001
import roots.K28R086

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G030
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem086 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C086.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem087 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C087.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N010.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))))

private lemma mem088 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C088.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

private lemma mem089 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C089.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N011.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

namespace Row136548
local instance : Fact (Nat.Prime 191537) := ⟨Elkies28.K28R086.datum131.prime⟩
noncomputable def split : SplitData 191537 where
  t0 := Elkies28.K28R086.datum131.translatedRoot
  t1 := Elkies28.K28R086.datum132.translatedRoot
  t2 := Elkies28.K28R086.datum133.translatedRoot
  exponent := Elkies28.K28R086.datum131.exponent
  root0 := Elkies28.K28R086.datum131.root
  root1 := Elkies28.K28R086.datum132.root
  root2 := Elkies28.K28R086.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17348, by decide⟩ ⟨17349, by decide⟩ ⟨17350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136548) = [(17348, 2), (17349, 2), (17350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum131 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum132 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum133 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum131 (mem086 Elkies28.K28R086.datum131 hm0) ⟨17348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum132 (mem086 Elkies28.K28R086.datum132 hm1) ⟨17349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum133 (mem086 Elkies28.K28R086.datum133 hm2) ⟨17350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136548

namespace Row136549
local instance : Fact (Nat.Prime 191621) := ⟨Elkies28.K28R086.datum137.prime⟩
noncomputable def split : SplitData 191621 where
  t0 := Elkies28.K28R086.datum137.translatedRoot
  t1 := Elkies28.K28R086.datum138.translatedRoot
  t2 := Elkies28.K28R086.datum139.translatedRoot
  exponent := Elkies28.K28R086.datum137.exponent
  root0 := Elkies28.K28R086.datum137.root
  root1 := Elkies28.K28R086.datum138.root
  root2 := Elkies28.K28R086.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17354, by decide⟩ ⟨17355, by decide⟩ ⟨17356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136549) = [(17354, 2), (17355, 2), (17356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum137 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum138 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum139 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum137 (mem086 Elkies28.K28R086.datum137 hm0) ⟨17354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum138 (mem086 Elkies28.K28R086.datum138 hm1) ⟨17355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum139 (mem086 Elkies28.K28R086.datum139 hm2) ⟨17356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136549

namespace Row136550
local instance : Fact (Nat.Prime 191669) := ⟨Elkies28.K28R086.datum141.prime⟩
noncomputable def split : SplitData 191669 where
  t0 := Elkies28.K28R086.datum141.translatedRoot
  t1 := Elkies28.K28R086.datum142.translatedRoot
  t2 := Elkies28.K28R086.datum143.translatedRoot
  exponent := Elkies28.K28R086.datum141.exponent
  root0 := Elkies28.K28R086.datum141.root
  root1 := Elkies28.K28R086.datum142.root
  root2 := Elkies28.K28R086.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17358, by decide⟩ ⟨17359, by decide⟩ ⟨17360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136550) = [(17358, 2), (17359, 2), (17360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum141 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum142 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum143 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum141 (mem086 Elkies28.K28R086.datum141 hm0) ⟨17358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum142 (mem086 Elkies28.K28R086.datum142 hm1) ⟨17359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum143 (mem086 Elkies28.K28R086.datum143 hm2) ⟨17360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136550

namespace Row136551
local instance : Fact (Nat.Prime 191791) := ⟨Elkies28.K28R086.datum152.prime⟩
noncomputable def split : SplitData 191791 where
  t0 := Elkies28.K28R086.datum152.translatedRoot
  t1 := Elkies28.K28R086.datum153.translatedRoot
  t2 := Elkies28.K28R086.datum154.translatedRoot
  exponent := Elkies28.K28R086.datum152.exponent
  root0 := Elkies28.K28R086.datum152.root
  root1 := Elkies28.K28R086.datum153.root
  root2 := Elkies28.K28R086.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17369, by decide⟩ ⟨17370, by decide⟩ ⟨17371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136551) = [(17369, 2), (17370, 2), (17371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum152 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum153 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum154 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum152 (mem086 Elkies28.K28R086.datum152 hm0) ⟨17369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum153 (mem086 Elkies28.K28R086.datum153 hm1) ⟨17370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum154 (mem086 Elkies28.K28R086.datum154 hm2) ⟨17371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136551

namespace Row136552
local instance : Fact (Nat.Prime 191827) := ⟨Elkies28.K28R086.datum157.prime⟩
noncomputable def split : SplitData 191827 where
  t0 := Elkies28.K28R086.datum157.translatedRoot
  t1 := Elkies28.K28R086.datum158.translatedRoot
  t2 := Elkies28.K28R086.datum159.translatedRoot
  exponent := Elkies28.K28R086.datum157.exponent
  root0 := Elkies28.K28R086.datum157.root
  root1 := Elkies28.K28R086.datum158.root
  root2 := Elkies28.K28R086.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17374, by decide⟩ ⟨17375, by decide⟩ ⟨17376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136552) = [(17374, 2), (17375, 2), (17376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum157 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum158 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum159 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum157 (mem086 Elkies28.K28R086.datum157 hm0) ⟨17374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum158 (mem086 Elkies28.K28R086.datum158 hm1) ⟨17375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum159 (mem086 Elkies28.K28R086.datum159 hm2) ⟨17376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136552

namespace Row136553
local instance : Fact (Nat.Prime 191899) := ⟨Elkies28.K28R086.datum161.prime⟩
noncomputable def split : SplitData 191899 where
  t0 := Elkies28.K28R086.datum161.translatedRoot
  t1 := Elkies28.K28R086.datum162.translatedRoot
  t2 := Elkies28.K28R086.datum163.translatedRoot
  exponent := Elkies28.K28R086.datum161.exponent
  root0 := Elkies28.K28R086.datum161.root
  root1 := Elkies28.K28R086.datum162.root
  root2 := Elkies28.K28R086.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17378, by decide⟩ ⟨17379, by decide⟩ ⟨17380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136553) = [(17378, 2), (17379, 2), (17380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum161 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum162 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum163 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum161 (mem086 Elkies28.K28R086.datum161 hm0) ⟨17378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum162 (mem086 Elkies28.K28R086.datum162 hm1) ⟨17379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum163 (mem086 Elkies28.K28R086.datum163 hm2) ⟨17380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136553

namespace Row136554
local instance : Fact (Nat.Prime 192037) := ⟨Elkies28.K28R086.datum171.prime⟩
noncomputable def split : SplitData 192037 where
  t0 := Elkies28.K28R086.datum171.translatedRoot
  t1 := Elkies28.K28R086.datum172.translatedRoot
  t2 := Elkies28.K28R086.datum173.translatedRoot
  exponent := Elkies28.K28R086.datum171.exponent
  root0 := Elkies28.K28R086.datum171.root
  root1 := Elkies28.K28R086.datum172.root
  root2 := Elkies28.K28R086.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17388, by decide⟩ ⟨17389, by decide⟩ ⟨17390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136554) = [(17388, 2), (17389, 2), (17390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum171 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum172 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum173 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum171 (mem086 Elkies28.K28R086.datum171 hm0) ⟨17388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum172 (mem086 Elkies28.K28R086.datum172 hm1) ⟨17389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum173 (mem086 Elkies28.K28R086.datum173 hm2) ⟨17390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136554

namespace Row136555
local instance : Fact (Nat.Prime 192103) := ⟨Elkies28.K28R086.datum174.prime⟩
noncomputable def split : SplitData 192103 where
  t0 := Elkies28.K28R086.datum174.translatedRoot
  t1 := Elkies28.K28R086.datum175.translatedRoot
  t2 := Elkies28.K28R086.datum176.translatedRoot
  exponent := Elkies28.K28R086.datum174.exponent
  root0 := Elkies28.K28R086.datum174.root
  root1 := Elkies28.K28R086.datum175.root
  root2 := Elkies28.K28R086.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17391, by decide⟩ ⟨17392, by decide⟩ ⟨17393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136555) = [(17391, 2), (17392, 2), (17393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum174 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum175 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum176 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum174 (mem086 Elkies28.K28R086.datum174 hm0) ⟨17391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum175 (mem086 Elkies28.K28R086.datum175 hm1) ⟨17392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum176 (mem086 Elkies28.K28R086.datum176 hm2) ⟨17393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136555

namespace Row136556
local instance : Fact (Nat.Prime 192191) := ⟨Elkies28.K28R086.datum182.prime⟩
noncomputable def split : SplitData 192191 where
  t0 := Elkies28.K28R086.datum182.translatedRoot
  t1 := Elkies28.K28R086.datum183.translatedRoot
  t2 := Elkies28.K28R086.datum184.translatedRoot
  exponent := Elkies28.K28R086.datum182.exponent
  root0 := Elkies28.K28R086.datum182.root
  root1 := Elkies28.K28R086.datum183.root
  root2 := Elkies28.K28R086.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17399, by decide⟩ ⟨17400, by decide⟩ ⟨17401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136556) = [(17399, 2), (17400, 2), (17401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum182 ∈ Elkies28.K28C086.rawData := by simp [Elkies28.K28C086.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum183 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum184 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum182 (mem086 Elkies28.K28R086.datum182 hm0) ⟨17399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum183 (mem087 Elkies28.K28R086.datum183 hm1) ⟨17400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum184 (mem087 Elkies28.K28R086.datum184 hm2) ⟨17401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136556

namespace Row136557
local instance : Fact (Nat.Prime 192343) := ⟨Elkies28.K28R086.datum193.prime⟩
noncomputable def split : SplitData 192343 where
  t0 := Elkies28.K28R086.datum193.translatedRoot
  t1 := Elkies28.K28R086.datum194.translatedRoot
  t2 := Elkies28.K28R086.datum195.translatedRoot
  exponent := Elkies28.K28R086.datum193.exponent
  root0 := Elkies28.K28R086.datum193.root
  root1 := Elkies28.K28R086.datum194.root
  root2 := Elkies28.K28R086.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17410, by decide⟩ ⟨17411, by decide⟩ ⟨17412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136557) = [(17410, 2), (17411, 2), (17412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum193 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum194 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum195 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum193 (mem087 Elkies28.K28R086.datum193 hm0) ⟨17410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum194 (mem087 Elkies28.K28R086.datum194 hm1) ⟨17411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R086.datum195 (mem087 Elkies28.K28R086.datum195 hm2) ⟨17412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136557

namespace Row136558
local instance : Fact (Nat.Prime 192391) := ⟨Elkies28.K28R086.datum199.prime⟩
noncomputable def split : SplitData 192391 where
  t0 := Elkies28.K28R086.datum199.translatedRoot
  t1 := Elkies28.K28Q000.datum000.translatedRoot
  t2 := Elkies28.K28Q000.datum001.translatedRoot
  exponent := Elkies28.K28R086.datum199.exponent
  root0 := Elkies28.K28R086.datum199.root
  root1 := Elkies28.K28Q000.datum000.root
  root2 := Elkies28.K28Q000.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17416, by decide⟩ ⟨17417, by decide⟩ ⟨17418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136558) = [(17416, 2), (17417, 2), (17418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R086.datum199 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum000 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum001 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R086.datum199 (mem087 Elkies28.K28R086.datum199 hm0) ⟨17416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum000 (mem087 Elkies28.K28Q000.datum000 hm1) ⟨17417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum001 (mem087 Elkies28.K28Q000.datum001 hm2) ⟨17418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136558

namespace Row136559
local instance : Fact (Nat.Prime 192497) := ⟨Elkies28.K28Q000.datum004.prime⟩
noncomputable def split : SplitData 192497 where
  t0 := Elkies28.K28Q000.datum004.translatedRoot
  t1 := Elkies28.K28Q000.datum005.translatedRoot
  t2 := Elkies28.K28Q000.datum006.translatedRoot
  exponent := Elkies28.K28Q000.datum004.exponent
  root0 := Elkies28.K28Q000.datum004.root
  root1 := Elkies28.K28Q000.datum005.root
  root2 := Elkies28.K28Q000.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17421, by decide⟩ ⟨17422, by decide⟩ ⟨17423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136559) = [(17421, 2), (17422, 2), (17423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum004 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum005 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum006 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum004 (mem087 Elkies28.K28Q000.datum004 hm0) ⟨17421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum005 (mem087 Elkies28.K28Q000.datum005 hm1) ⟨17422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum006 (mem087 Elkies28.K28Q000.datum006 hm2) ⟨17423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136559

namespace Row136560
local instance : Fact (Nat.Prime 192613) := ⟨Elkies28.K28Q000.datum012.prime⟩
noncomputable def split : SplitData 192613 where
  t0 := Elkies28.K28Q000.datum012.translatedRoot
  t1 := Elkies28.K28Q000.datum013.translatedRoot
  t2 := Elkies28.K28Q000.datum014.translatedRoot
  exponent := Elkies28.K28Q000.datum012.exponent
  root0 := Elkies28.K28Q000.datum012.root
  root1 := Elkies28.K28Q000.datum013.root
  root2 := Elkies28.K28Q000.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17429, by decide⟩ ⟨17430, by decide⟩ ⟨17431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136560) = [(17429, 2), (17430, 2), (17431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum012 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum013 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum014 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum012 (mem087 Elkies28.K28Q000.datum012 hm0) ⟨17429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum013 (mem087 Elkies28.K28Q000.datum013 hm1) ⟨17430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum014 (mem087 Elkies28.K28Q000.datum014 hm2) ⟨17431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136560

namespace Row136561
local instance : Fact (Nat.Prime 192799) := ⟨Elkies28.K28Q000.datum021.prime⟩
noncomputable def split : SplitData 192799 where
  t0 := Elkies28.K28Q000.datum021.translatedRoot
  t1 := Elkies28.K28Q000.datum022.translatedRoot
  t2 := Elkies28.K28Q000.datum023.translatedRoot
  exponent := Elkies28.K28Q000.datum021.exponent
  root0 := Elkies28.K28Q000.datum021.root
  root1 := Elkies28.K28Q000.datum022.root
  root2 := Elkies28.K28Q000.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17438, by decide⟩ ⟨17439, by decide⟩ ⟨17440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136561) = [(17438, 2), (17439, 2), (17440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum021 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum022 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum023 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum021 (mem087 Elkies28.K28Q000.datum021 hm0) ⟨17438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum022 (mem087 Elkies28.K28Q000.datum022 hm1) ⟨17439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum023 (mem087 Elkies28.K28Q000.datum023 hm2) ⟨17440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136561

namespace Row136562
local instance : Fact (Nat.Prime 192833) := ⟨Elkies28.K28Q000.datum026.prime⟩
noncomputable def split : SplitData 192833 where
  t0 := Elkies28.K28Q000.datum026.translatedRoot
  t1 := Elkies28.K28Q000.datum027.translatedRoot
  t2 := Elkies28.K28Q000.datum028.translatedRoot
  exponent := Elkies28.K28Q000.datum026.exponent
  root0 := Elkies28.K28Q000.datum026.root
  root1 := Elkies28.K28Q000.datum027.root
  root2 := Elkies28.K28Q000.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17443, by decide⟩ ⟨17444, by decide⟩ ⟨17445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136562) = [(17443, 2), (17444, 2), (17445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum026 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum027 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum028 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum026 (mem087 Elkies28.K28Q000.datum026 hm0) ⟨17443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum027 (mem087 Elkies28.K28Q000.datum027 hm1) ⟨17444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum028 (mem087 Elkies28.K28Q000.datum028 hm2) ⟨17445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136562

namespace Row136563
local instance : Fact (Nat.Prime 192883) := ⟨Elkies28.K28Q000.datum031.prime⟩
noncomputable def split : SplitData 192883 where
  t0 := Elkies28.K28Q000.datum031.translatedRoot
  t1 := Elkies28.K28Q000.datum032.translatedRoot
  t2 := Elkies28.K28Q000.datum033.translatedRoot
  exponent := Elkies28.K28Q000.datum031.exponent
  root0 := Elkies28.K28Q000.datum031.root
  root1 := Elkies28.K28Q000.datum032.root
  root2 := Elkies28.K28Q000.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17448, by decide⟩ ⟨17449, by decide⟩ ⟨17450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136563) = [(17448, 2), (17449, 2), (17450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum031 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum032 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum033 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum031 (mem087 Elkies28.K28Q000.datum031 hm0) ⟨17448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum032 (mem087 Elkies28.K28Q000.datum032 hm1) ⟨17449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum033 (mem087 Elkies28.K28Q000.datum033 hm2) ⟨17450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136563

namespace Row136564
local instance : Fact (Nat.Prime 192887) := ⟨Elkies28.K28Q000.datum034.prime⟩
noncomputable def split : SplitData 192887 where
  t0 := Elkies28.K28Q000.datum034.translatedRoot
  t1 := Elkies28.K28Q000.datum035.translatedRoot
  t2 := Elkies28.K28Q000.datum036.translatedRoot
  exponent := Elkies28.K28Q000.datum034.exponent
  root0 := Elkies28.K28Q000.datum034.root
  root1 := Elkies28.K28Q000.datum035.root
  root2 := Elkies28.K28Q000.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17451, by decide⟩ ⟨17452, by decide⟩ ⟨17453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136564) = [(17451, 2), (17452, 2), (17453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum034 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum035 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum036 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum034 (mem087 Elkies28.K28Q000.datum034 hm0) ⟨17451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum035 (mem087 Elkies28.K28Q000.datum035 hm1) ⟨17452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum036 (mem087 Elkies28.K28Q000.datum036 hm2) ⟨17453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136564

namespace Row136565
local instance : Fact (Nat.Prime 192971) := ⟨Elkies28.K28Q000.datum040.prime⟩
noncomputable def split : SplitData 192971 where
  t0 := Elkies28.K28Q000.datum040.translatedRoot
  t1 := Elkies28.K28Q000.datum041.translatedRoot
  t2 := Elkies28.K28Q000.datum042.translatedRoot
  exponent := Elkies28.K28Q000.datum040.exponent
  root0 := Elkies28.K28Q000.datum040.root
  root1 := Elkies28.K28Q000.datum041.root
  root2 := Elkies28.K28Q000.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17457, by decide⟩ ⟨17458, by decide⟩ ⟨17459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136565) = [(17457, 2), (17458, 2), (17459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum040 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum041 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum042 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum040 (mem087 Elkies28.K28Q000.datum040 hm0) ⟨17457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum041 (mem087 Elkies28.K28Q000.datum041 hm1) ⟨17458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum042 (mem087 Elkies28.K28Q000.datum042 hm2) ⟨17459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136565

namespace Row136566
local instance : Fact (Nat.Prime 192977) := ⟨Elkies28.K28Q000.datum043.prime⟩
noncomputable def split : SplitData 192977 where
  t0 := Elkies28.K28Q000.datum043.translatedRoot
  t1 := Elkies28.K28Q000.datum044.translatedRoot
  t2 := Elkies28.K28Q000.datum045.translatedRoot
  exponent := Elkies28.K28Q000.datum043.exponent
  root0 := Elkies28.K28Q000.datum043.root
  root1 := Elkies28.K28Q000.datum044.root
  root2 := Elkies28.K28Q000.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17460, by decide⟩ ⟨17461, by decide⟩ ⟨17462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136566) = [(17460, 2), (17461, 2), (17462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum043 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum044 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum045 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum043 (mem087 Elkies28.K28Q000.datum043 hm0) ⟨17460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum044 (mem087 Elkies28.K28Q000.datum044 hm1) ⟨17461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum045 (mem087 Elkies28.K28Q000.datum045 hm2) ⟨17462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136566

namespace Row136567
local instance : Fact (Nat.Prime 193153) := ⟨Elkies28.K28Q000.datum054.prime⟩
noncomputable def split : SplitData 193153 where
  t0 := Elkies28.K28Q000.datum054.translatedRoot
  t1 := Elkies28.K28Q000.datum055.translatedRoot
  t2 := Elkies28.K28Q000.datum056.translatedRoot
  exponent := Elkies28.K28Q000.datum054.exponent
  root0 := Elkies28.K28Q000.datum054.root
  root1 := Elkies28.K28Q000.datum055.root
  root2 := Elkies28.K28Q000.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17471, by decide⟩ ⟨17472, by decide⟩ ⟨17473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136567) = [(17471, 2), (17472, 2), (17473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum054 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum055 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum056 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum054 (mem087 Elkies28.K28Q000.datum054 hm0) ⟨17471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum055 (mem087 Elkies28.K28Q000.datum055 hm1) ⟨17472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum056 (mem087 Elkies28.K28Q000.datum056 hm2) ⟨17473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136567

namespace Row136568
local instance : Fact (Nat.Prime 193181) := ⟨Elkies28.K28Q000.datum058.prime⟩
noncomputable def split : SplitData 193181 where
  t0 := Elkies28.K28Q000.datum058.translatedRoot
  t1 := Elkies28.K28Q000.datum059.translatedRoot
  t2 := Elkies28.K28Q000.datum060.translatedRoot
  exponent := Elkies28.K28Q000.datum058.exponent
  root0 := Elkies28.K28Q000.datum058.root
  root1 := Elkies28.K28Q000.datum059.root
  root2 := Elkies28.K28Q000.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17475, by decide⟩ ⟨17476, by decide⟩ ⟨17477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136568) = [(17475, 2), (17476, 2), (17477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum058 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum059 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum060 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum058 (mem087 Elkies28.K28Q000.datum058 hm0) ⟨17475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum059 (mem087 Elkies28.K28Q000.datum059 hm1) ⟨17476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum060 (mem087 Elkies28.K28Q000.datum060 hm2) ⟨17477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136568

namespace Row136569
local instance : Fact (Nat.Prime 193301) := ⟨Elkies28.K28Q000.datum067.prime⟩
noncomputable def split : SplitData 193301 where
  t0 := Elkies28.K28Q000.datum067.translatedRoot
  t1 := Elkies28.K28Q000.datum068.translatedRoot
  t2 := Elkies28.K28Q000.datum069.translatedRoot
  exponent := Elkies28.K28Q000.datum067.exponent
  root0 := Elkies28.K28Q000.datum067.root
  root1 := Elkies28.K28Q000.datum068.root
  root2 := Elkies28.K28Q000.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17484, by decide⟩ ⟨17485, by decide⟩ ⟨17486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136569) = [(17484, 2), (17485, 2), (17486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum067 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum068 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum069 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum067 (mem087 Elkies28.K28Q000.datum067 hm0) ⟨17484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum068 (mem087 Elkies28.K28Q000.datum068 hm1) ⟨17485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum069 (mem087 Elkies28.K28Q000.datum069 hm2) ⟨17486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136569

namespace Row136570
local instance : Fact (Nat.Prime 193337) := ⟨Elkies28.K28Q000.datum070.prime⟩
noncomputable def split : SplitData 193337 where
  t0 := Elkies28.K28Q000.datum070.translatedRoot
  t1 := Elkies28.K28Q000.datum071.translatedRoot
  t2 := Elkies28.K28Q000.datum072.translatedRoot
  exponent := Elkies28.K28Q000.datum070.exponent
  root0 := Elkies28.K28Q000.datum070.root
  root1 := Elkies28.K28Q000.datum071.root
  root2 := Elkies28.K28Q000.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17487, by decide⟩ ⟨17488, by decide⟩ ⟨17489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136570) = [(17487, 2), (17488, 2), (17489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum070 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum071 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum072 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum070 (mem087 Elkies28.K28Q000.datum070 hm0) ⟨17487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum071 (mem087 Elkies28.K28Q000.datum071 hm1) ⟨17488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum072 (mem087 Elkies28.K28Q000.datum072 hm2) ⟨17489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136570

namespace Row136571
local instance : Fact (Nat.Prime 193373) := ⟨Elkies28.K28Q000.datum074.prime⟩
noncomputable def split : SplitData 193373 where
  t0 := Elkies28.K28Q000.datum074.translatedRoot
  t1 := Elkies28.K28Q000.datum075.translatedRoot
  t2 := Elkies28.K28Q000.datum076.translatedRoot
  exponent := Elkies28.K28Q000.datum074.exponent
  root0 := Elkies28.K28Q000.datum074.root
  root1 := Elkies28.K28Q000.datum075.root
  root2 := Elkies28.K28Q000.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17491, by decide⟩ ⟨17492, by decide⟩ ⟨17493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136571) = [(17491, 2), (17492, 2), (17493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum074 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum075 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum076 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum074 (mem087 Elkies28.K28Q000.datum074 hm0) ⟨17491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum075 (mem087 Elkies28.K28Q000.datum075 hm1) ⟨17492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum076 (mem087 Elkies28.K28Q000.datum076 hm2) ⟨17493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136571

namespace Row136572
local instance : Fact (Nat.Prime 193619) := ⟨Elkies28.K28Q000.datum087.prime⟩
noncomputable def split : SplitData 193619 where
  t0 := Elkies28.K28Q000.datum087.translatedRoot
  t1 := Elkies28.K28Q000.datum088.translatedRoot
  t2 := Elkies28.K28Q000.datum089.translatedRoot
  exponent := Elkies28.K28Q000.datum087.exponent
  root0 := Elkies28.K28Q000.datum087.root
  root1 := Elkies28.K28Q000.datum088.root
  root2 := Elkies28.K28Q000.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17504, by decide⟩ ⟨17505, by decide⟩ ⟨17506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136572) = [(17504, 2), (17505, 2), (17506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum087 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum088 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum089 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum087 (mem087 Elkies28.K28Q000.datum087 hm0) ⟨17504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum088 (mem087 Elkies28.K28Q000.datum088 hm1) ⟨17505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum089 (mem087 Elkies28.K28Q000.datum089 hm2) ⟨17506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136572

namespace Row136573
local instance : Fact (Nat.Prime 193703) := ⟨Elkies28.K28Q000.datum093.prime⟩
noncomputable def split : SplitData 193703 where
  t0 := Elkies28.K28Q000.datum093.translatedRoot
  t1 := Elkies28.K28Q000.datum094.translatedRoot
  t2 := Elkies28.K28Q000.datum095.translatedRoot
  exponent := Elkies28.K28Q000.datum093.exponent
  root0 := Elkies28.K28Q000.datum093.root
  root1 := Elkies28.K28Q000.datum094.root
  root2 := Elkies28.K28Q000.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17510, by decide⟩ ⟨17511, by decide⟩ ⟨17512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136573) = [(17510, 2), (17511, 2), (17512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum093 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum094 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum095 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum093 (mem087 Elkies28.K28Q000.datum093 hm0) ⟨17510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum094 (mem087 Elkies28.K28Q000.datum094 hm1) ⟨17511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum095 (mem087 Elkies28.K28Q000.datum095 hm2) ⟨17512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136573

namespace Row136574
local instance : Fact (Nat.Prime 193727) := ⟨Elkies28.K28Q000.datum096.prime⟩
noncomputable def split : SplitData 193727 where
  t0 := Elkies28.K28Q000.datum096.translatedRoot
  t1 := Elkies28.K28Q000.datum097.translatedRoot
  t2 := Elkies28.K28Q000.datum098.translatedRoot
  exponent := Elkies28.K28Q000.datum096.exponent
  root0 := Elkies28.K28Q000.datum096.root
  root1 := Elkies28.K28Q000.datum097.root
  root2 := Elkies28.K28Q000.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17513, by decide⟩ ⟨17514, by decide⟩ ⟨17515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136574) = [(17513, 2), (17514, 2), (17515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum096 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum097 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum098 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum096 (mem087 Elkies28.K28Q000.datum096 hm0) ⟨17513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum097 (mem087 Elkies28.K28Q000.datum097 hm1) ⟨17514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum098 (mem087 Elkies28.K28Q000.datum098 hm2) ⟨17515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136574

namespace Row136575
local instance : Fact (Nat.Prime 193771) := ⟨Elkies28.K28Q000.datum100.prime⟩
noncomputable def split : SplitData 193771 where
  t0 := Elkies28.K28Q000.datum100.translatedRoot
  t1 := Elkies28.K28Q000.datum101.translatedRoot
  t2 := Elkies28.K28Q000.datum102.translatedRoot
  exponent := Elkies28.K28Q000.datum100.exponent
  root0 := Elkies28.K28Q000.datum100.root
  root1 := Elkies28.K28Q000.datum101.root
  root2 := Elkies28.K28Q000.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17517, by decide⟩ ⟨17518, by decide⟩ ⟨17519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136575) = [(17517, 2), (17518, 2), (17519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum100 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum101 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum102 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum100 (mem087 Elkies28.K28Q000.datum100 hm0) ⟨17517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum101 (mem087 Elkies28.K28Q000.datum101 hm1) ⟨17518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum102 (mem087 Elkies28.K28Q000.datum102 hm2) ⟨17519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136575

namespace Row136576
local instance : Fact (Nat.Prime 193957) := ⟨Elkies28.K28Q000.datum115.prime⟩
noncomputable def split : SplitData 193957 where
  t0 := Elkies28.K28Q000.datum115.translatedRoot
  t1 := Elkies28.K28Q000.datum116.translatedRoot
  t2 := Elkies28.K28Q000.datum117.translatedRoot
  exponent := Elkies28.K28Q000.datum115.exponent
  root0 := Elkies28.K28Q000.datum115.root
  root1 := Elkies28.K28Q000.datum116.root
  root2 := Elkies28.K28Q000.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17532, by decide⟩ ⟨17533, by decide⟩ ⟨17534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136576) = [(17532, 2), (17533, 2), (17534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum115 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum116 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum117 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum115 (mem087 Elkies28.K28Q000.datum115 hm0) ⟨17532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum116 (mem087 Elkies28.K28Q000.datum116 hm1) ⟨17533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum117 (mem087 Elkies28.K28Q000.datum117 hm2) ⟨17534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136576

namespace Row136577
local instance : Fact (Nat.Prime 194017) := ⟨Elkies28.K28Q000.datum120.prime⟩
noncomputable def split : SplitData 194017 where
  t0 := Elkies28.K28Q000.datum120.translatedRoot
  t1 := Elkies28.K28Q000.datum121.translatedRoot
  t2 := Elkies28.K28Q000.datum122.translatedRoot
  exponent := Elkies28.K28Q000.datum120.exponent
  root0 := Elkies28.K28Q000.datum120.root
  root1 := Elkies28.K28Q000.datum121.root
  root2 := Elkies28.K28Q000.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17537, by decide⟩ ⟨17538, by decide⟩ ⟨17539, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136577) = [(17537, 2), (17538, 2), (17539, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum120 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum121 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum122 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum120 (mem087 Elkies28.K28Q000.datum120 hm0) ⟨17537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum121 (mem087 Elkies28.K28Q000.datum121 hm1) ⟨17538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum122 (mem087 Elkies28.K28Q000.datum122 hm2) ⟨17539, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136577

namespace Row136578
local instance : Fact (Nat.Prime 194431) := ⟨Elkies28.K28Q000.datum135.prime⟩
noncomputable def split : SplitData 194431 where
  t0 := Elkies28.K28Q000.datum135.translatedRoot
  t1 := Elkies28.K28Q000.datum136.translatedRoot
  t2 := Elkies28.K28Q000.datum137.translatedRoot
  exponent := Elkies28.K28Q000.datum135.exponent
  root0 := Elkies28.K28Q000.datum135.root
  root1 := Elkies28.K28Q000.datum136.root
  root2 := Elkies28.K28Q000.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17552, by decide⟩ ⟨17553, by decide⟩ ⟨17554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136578) = [(17552, 2), (17553, 2), (17554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum135 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum136 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum137 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum135 (mem087 Elkies28.K28Q000.datum135 hm0) ⟨17552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum136 (mem087 Elkies28.K28Q000.datum136 hm1) ⟨17553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum137 (mem087 Elkies28.K28Q000.datum137 hm2) ⟨17554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136578

namespace Row136579
local instance : Fact (Nat.Prime 194479) := ⟨Elkies28.K28Q000.datum140.prime⟩
noncomputable def split : SplitData 194479 where
  t0 := Elkies28.K28Q000.datum140.translatedRoot
  t1 := Elkies28.K28Q000.datum141.translatedRoot
  t2 := Elkies28.K28Q000.datum142.translatedRoot
  exponent := Elkies28.K28Q000.datum140.exponent
  root0 := Elkies28.K28Q000.datum140.root
  root1 := Elkies28.K28Q000.datum141.root
  root2 := Elkies28.K28Q000.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17557, by decide⟩ ⟨17558, by decide⟩ ⟨17559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136579) = [(17557, 2), (17558, 2), (17559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum140 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum141 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum142 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum140 (mem087 Elkies28.K28Q000.datum140 hm0) ⟨17557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum141 (mem087 Elkies28.K28Q000.datum141 hm1) ⟨17558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum142 (mem087 Elkies28.K28Q000.datum142 hm2) ⟨17559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136579

namespace Row136580
local instance : Fact (Nat.Prime 194659) := ⟨Elkies28.K28Q000.datum146.prime⟩
noncomputable def split : SplitData 194659 where
  t0 := Elkies28.K28Q000.datum146.translatedRoot
  t1 := Elkies28.K28Q000.datum147.translatedRoot
  t2 := Elkies28.K28Q000.datum148.translatedRoot
  exponent := Elkies28.K28Q000.datum146.exponent
  root0 := Elkies28.K28Q000.datum146.root
  root1 := Elkies28.K28Q000.datum147.root
  root2 := Elkies28.K28Q000.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17563, by decide⟩ ⟨17564, by decide⟩ ⟨17565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136580) = [(17563, 2), (17564, 2), (17565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum146 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum147 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum148 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum146 (mem087 Elkies28.K28Q000.datum146 hm0) ⟨17563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum147 (mem087 Elkies28.K28Q000.datum147 hm1) ⟨17564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum148 (mem087 Elkies28.K28Q000.datum148 hm2) ⟨17565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136580

namespace Row136581
local instance : Fact (Nat.Prime 194681) := ⟨Elkies28.K28Q000.datum150.prime⟩
noncomputable def split : SplitData 194681 where
  t0 := Elkies28.K28Q000.datum150.translatedRoot
  t1 := Elkies28.K28Q000.datum151.translatedRoot
  t2 := Elkies28.K28Q000.datum152.translatedRoot
  exponent := Elkies28.K28Q000.datum150.exponent
  root0 := Elkies28.K28Q000.datum150.root
  root1 := Elkies28.K28Q000.datum151.root
  root2 := Elkies28.K28Q000.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17567, by decide⟩ ⟨17568, by decide⟩ ⟨17569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136581) = [(17567, 2), (17568, 2), (17569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum150 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum151 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum152 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum150 (mem087 Elkies28.K28Q000.datum150 hm0) ⟨17567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum151 (mem087 Elkies28.K28Q000.datum151 hm1) ⟨17568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum152 (mem087 Elkies28.K28Q000.datum152 hm2) ⟨17569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136581

namespace Row136582
local instance : Fact (Nat.Prime 194723) := ⟨Elkies28.K28Q000.datum156.prime⟩
noncomputable def split : SplitData 194723 where
  t0 := Elkies28.K28Q000.datum156.translatedRoot
  t1 := Elkies28.K28Q000.datum157.translatedRoot
  t2 := Elkies28.K28Q000.datum158.translatedRoot
  exponent := Elkies28.K28Q000.datum156.exponent
  root0 := Elkies28.K28Q000.datum156.root
  root1 := Elkies28.K28Q000.datum157.root
  root2 := Elkies28.K28Q000.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17573, by decide⟩ ⟨17574, by decide⟩ ⟨17575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136582) = [(17573, 2), (17574, 2), (17575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum156 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum157 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum158 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum156 (mem087 Elkies28.K28Q000.datum156 hm0) ⟨17573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum157 (mem087 Elkies28.K28Q000.datum157 hm1) ⟨17574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum158 (mem087 Elkies28.K28Q000.datum158 hm2) ⟨17575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136582

namespace Row136583
local instance : Fact (Nat.Prime 194749) := ⟨Elkies28.K28Q000.datum160.prime⟩
noncomputable def split : SplitData 194749 where
  t0 := Elkies28.K28Q000.datum160.translatedRoot
  t1 := Elkies28.K28Q000.datum161.translatedRoot
  t2 := Elkies28.K28Q000.datum162.translatedRoot
  exponent := Elkies28.K28Q000.datum160.exponent
  root0 := Elkies28.K28Q000.datum160.root
  root1 := Elkies28.K28Q000.datum161.root
  root2 := Elkies28.K28Q000.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17577, by decide⟩ ⟨17578, by decide⟩ ⟨17579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136583) = [(17577, 2), (17578, 2), (17579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum160 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum161 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum162 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum160 (mem087 Elkies28.K28Q000.datum160 hm0) ⟨17577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum161 (mem087 Elkies28.K28Q000.datum161 hm1) ⟨17578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum162 (mem087 Elkies28.K28Q000.datum162 hm2) ⟨17579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136583

namespace Row136584
local instance : Fact (Nat.Prime 194771) := ⟨Elkies28.K28Q000.datum163.prime⟩
noncomputable def split : SplitData 194771 where
  t0 := Elkies28.K28Q000.datum163.translatedRoot
  t1 := Elkies28.K28Q000.datum164.translatedRoot
  t2 := Elkies28.K28Q000.datum165.translatedRoot
  exponent := Elkies28.K28Q000.datum163.exponent
  root0 := Elkies28.K28Q000.datum163.root
  root1 := Elkies28.K28Q000.datum164.root
  root2 := Elkies28.K28Q000.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17580, by decide⟩ ⟨17581, by decide⟩ ⟨17582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136584) = [(17580, 2), (17581, 2), (17582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum163 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum164 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum165 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum163 (mem087 Elkies28.K28Q000.datum163 hm0) ⟨17580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum164 (mem087 Elkies28.K28Q000.datum164 hm1) ⟨17581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum165 (mem087 Elkies28.K28Q000.datum165 hm2) ⟨17582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136584

namespace Row136585
local instance : Fact (Nat.Prime 194813) := ⟨Elkies28.K28Q000.datum166.prime⟩
noncomputable def split : SplitData 194813 where
  t0 := Elkies28.K28Q000.datum166.translatedRoot
  t1 := Elkies28.K28Q000.datum167.translatedRoot
  t2 := Elkies28.K28Q000.datum168.translatedRoot
  exponent := Elkies28.K28Q000.datum166.exponent
  root0 := Elkies28.K28Q000.datum166.root
  root1 := Elkies28.K28Q000.datum167.root
  root2 := Elkies28.K28Q000.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17583, by decide⟩ ⟨17584, by decide⟩ ⟨17585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136585) = [(17583, 2), (17584, 2), (17585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum166 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum167 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum168 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum166 (mem087 Elkies28.K28Q000.datum166 hm0) ⟨17583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum167 (mem087 Elkies28.K28Q000.datum167 hm1) ⟨17584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum168 (mem087 Elkies28.K28Q000.datum168 hm2) ⟨17585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136585

namespace Row136586
local instance : Fact (Nat.Prime 194819) := ⟨Elkies28.K28Q000.datum169.prime⟩
noncomputable def split : SplitData 194819 where
  t0 := Elkies28.K28Q000.datum169.translatedRoot
  t1 := Elkies28.K28Q000.datum170.translatedRoot
  t2 := Elkies28.K28Q000.datum171.translatedRoot
  exponent := Elkies28.K28Q000.datum169.exponent
  root0 := Elkies28.K28Q000.datum169.root
  root1 := Elkies28.K28Q000.datum170.root
  root2 := Elkies28.K28Q000.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17586, by decide⟩ ⟨17587, by decide⟩ ⟨17588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136586) = [(17586, 2), (17587, 2), (17588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum169 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum170 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum171 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum169 (mem087 Elkies28.K28Q000.datum169 hm0) ⟨17586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum170 (mem087 Elkies28.K28Q000.datum170 hm1) ⟨17587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum171 (mem087 Elkies28.K28Q000.datum171 hm2) ⟨17588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136586

namespace Row136587
local instance : Fact (Nat.Prime 194977) := ⟨Elkies28.K28Q000.datum179.prime⟩
noncomputable def split : SplitData 194977 where
  t0 := Elkies28.K28Q000.datum179.translatedRoot
  t1 := Elkies28.K28Q000.datum180.translatedRoot
  t2 := Elkies28.K28Q000.datum181.translatedRoot
  exponent := Elkies28.K28Q000.datum179.exponent
  root0 := Elkies28.K28Q000.datum179.root
  root1 := Elkies28.K28Q000.datum180.root
  root2 := Elkies28.K28Q000.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17596, by decide⟩ ⟨17597, by decide⟩ ⟨17598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136587) = [(17596, 2), (17597, 2), (17598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum179 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum180 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum181 ∈ Elkies28.K28C087.rawData := by simp [Elkies28.K28C087.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum179 (mem087 Elkies28.K28Q000.datum179 hm0) ⟨17596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum180 (mem087 Elkies28.K28Q000.datum180 hm1) ⟨17597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum181 (mem087 Elkies28.K28Q000.datum181 hm2) ⟨17598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136587

namespace Row136588
local instance : Fact (Nat.Prime 195053) := ⟨Elkies28.K28Q000.datum186.prime⟩
noncomputable def split : SplitData 195053 where
  t0 := Elkies28.K28Q000.datum186.translatedRoot
  t1 := Elkies28.K28Q000.datum187.translatedRoot
  t2 := Elkies28.K28Q000.datum188.translatedRoot
  exponent := Elkies28.K28Q000.datum186.exponent
  root0 := Elkies28.K28Q000.datum186.root
  root1 := Elkies28.K28Q000.datum187.root
  root2 := Elkies28.K28Q000.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17603, by decide⟩ ⟨17604, by decide⟩ ⟨17605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136588) = [(17603, 2), (17604, 2), (17605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum186 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum187 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum188 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum186 (mem088 Elkies28.K28Q000.datum186 hm0) ⟨17603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum187 (mem088 Elkies28.K28Q000.datum187 hm1) ⟨17604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum188 (mem088 Elkies28.K28Q000.datum188 hm2) ⟨17605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136588

namespace Row136589
local instance : Fact (Nat.Prime 195127) := ⟨Elkies28.K28Q000.datum192.prime⟩
noncomputable def split : SplitData 195127 where
  t0 := Elkies28.K28Q000.datum192.translatedRoot
  t1 := Elkies28.K28Q000.datum193.translatedRoot
  t2 := Elkies28.K28Q000.datum194.translatedRoot
  exponent := Elkies28.K28Q000.datum192.exponent
  root0 := Elkies28.K28Q000.datum192.root
  root1 := Elkies28.K28Q000.datum193.root
  root2 := Elkies28.K28Q000.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17609, by decide⟩ ⟨17610, by decide⟩ ⟨17611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136589) = [(17609, 2), (17610, 2), (17611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum192 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum193 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum194 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum192 (mem088 Elkies28.K28Q000.datum192 hm0) ⟨17609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum193 (mem088 Elkies28.K28Q000.datum193 hm1) ⟨17610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum194 (mem088 Elkies28.K28Q000.datum194 hm2) ⟨17611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136589

namespace Row136590
local instance : Fact (Nat.Prime 195157) := ⟨Elkies28.K28Q000.datum195.prime⟩
noncomputable def split : SplitData 195157 where
  t0 := Elkies28.K28Q000.datum195.translatedRoot
  t1 := Elkies28.K28Q000.datum196.translatedRoot
  t2 := Elkies28.K28Q000.datum197.translatedRoot
  exponent := Elkies28.K28Q000.datum195.exponent
  root0 := Elkies28.K28Q000.datum195.root
  root1 := Elkies28.K28Q000.datum196.root
  root2 := Elkies28.K28Q000.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17612, by decide⟩ ⟨17613, by decide⟩ ⟨17614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136590) = [(17612, 2), (17613, 2), (17614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum195 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum196 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum197 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum195 (mem088 Elkies28.K28Q000.datum195 hm0) ⟨17612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum196 (mem088 Elkies28.K28Q000.datum196 hm1) ⟨17613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum197 (mem088 Elkies28.K28Q000.datum197 hm2) ⟨17614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136590

namespace Row136591
local instance : Fact (Nat.Prime 195203) := ⟨Elkies28.K28Q000.datum200.prime⟩
noncomputable def split : SplitData 195203 where
  t0 := Elkies28.K28Q000.datum200.translatedRoot
  t1 := Elkies28.K28Q000.datum201.translatedRoot
  t2 := Elkies28.K28Q000.datum202.translatedRoot
  exponent := Elkies28.K28Q000.datum200.exponent
  root0 := Elkies28.K28Q000.datum200.root
  root1 := Elkies28.K28Q000.datum201.root
  root2 := Elkies28.K28Q000.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17617, by decide⟩ ⟨17618, by decide⟩ ⟨17619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136591) = [(17617, 2), (17618, 2), (17619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum200 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum201 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum202 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum200 (mem088 Elkies28.K28Q000.datum200 hm0) ⟨17617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum201 (mem088 Elkies28.K28Q000.datum201 hm1) ⟨17618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum202 (mem088 Elkies28.K28Q000.datum202 hm2) ⟨17619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136591

namespace Row136592
local instance : Fact (Nat.Prime 195259) := ⟨Elkies28.K28Q000.datum205.prime⟩
noncomputable def split : SplitData 195259 where
  t0 := Elkies28.K28Q000.datum205.translatedRoot
  t1 := Elkies28.K28Q000.datum206.translatedRoot
  t2 := Elkies28.K28Q000.datum207.translatedRoot
  exponent := Elkies28.K28Q000.datum205.exponent
  root0 := Elkies28.K28Q000.datum205.root
  root1 := Elkies28.K28Q000.datum206.root
  root2 := Elkies28.K28Q000.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17622, by decide⟩ ⟨17623, by decide⟩ ⟨17624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136592) = [(17622, 2), (17623, 2), (17624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum205 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum206 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum207 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum205 (mem088 Elkies28.K28Q000.datum205 hm0) ⟨17622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum206 (mem088 Elkies28.K28Q000.datum206 hm1) ⟨17623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum207 (mem088 Elkies28.K28Q000.datum207 hm2) ⟨17624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136592

namespace Row136593
local instance : Fact (Nat.Prime 195389) := ⟨Elkies28.K28Q000.datum214.prime⟩
noncomputable def split : SplitData 195389 where
  t0 := Elkies28.K28Q000.datum214.translatedRoot
  t1 := Elkies28.K28Q000.datum215.translatedRoot
  t2 := Elkies28.K28Q000.datum216.translatedRoot
  exponent := Elkies28.K28Q000.datum214.exponent
  root0 := Elkies28.K28Q000.datum214.root
  root1 := Elkies28.K28Q000.datum215.root
  root2 := Elkies28.K28Q000.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17631, by decide⟩ ⟨17632, by decide⟩ ⟨17633, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136593) = [(17631, 2), (17632, 2), (17633, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum214 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum215 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum216 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum214 (mem088 Elkies28.K28Q000.datum214 hm0) ⟨17631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum215 (mem088 Elkies28.K28Q000.datum215 hm1) ⟨17632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum216 (mem088 Elkies28.K28Q000.datum216 hm2) ⟨17633, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136593

namespace Row136594
local instance : Fact (Nat.Prime 195413) := ⟨Elkies28.K28Q000.datum218.prime⟩
noncomputable def split : SplitData 195413 where
  t0 := Elkies28.K28Q000.datum218.translatedRoot
  t1 := Elkies28.K28Q000.datum219.translatedRoot
  t2 := Elkies28.K28Q000.datum220.translatedRoot
  exponent := Elkies28.K28Q000.datum218.exponent
  root0 := Elkies28.K28Q000.datum218.root
  root1 := Elkies28.K28Q000.datum219.root
  root2 := Elkies28.K28Q000.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17635, by decide⟩ ⟨17636, by decide⟩ ⟨17637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136594) = [(17635, 2), (17636, 2), (17637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum218 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum219 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum220 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum218 (mem088 Elkies28.K28Q000.datum218 hm0) ⟨17635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum219 (mem088 Elkies28.K28Q000.datum219 hm1) ⟨17636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum220 (mem088 Elkies28.K28Q000.datum220 hm2) ⟨17637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136594

namespace Row136595
local instance : Fact (Nat.Prime 195457) := ⟨Elkies28.K28Q000.datum222.prime⟩
noncomputable def split : SplitData 195457 where
  t0 := Elkies28.K28Q000.datum222.translatedRoot
  t1 := Elkies28.K28Q000.datum223.translatedRoot
  t2 := Elkies28.K28Q000.datum224.translatedRoot
  exponent := Elkies28.K28Q000.datum222.exponent
  root0 := Elkies28.K28Q000.datum222.root
  root1 := Elkies28.K28Q000.datum223.root
  root2 := Elkies28.K28Q000.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17639, by decide⟩ ⟨17640, by decide⟩ ⟨17641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136595) = [(17639, 2), (17640, 2), (17641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum222 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum223 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum224 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum222 (mem088 Elkies28.K28Q000.datum222 hm0) ⟨17639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum223 (mem088 Elkies28.K28Q000.datum223 hm1) ⟨17640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum224 (mem088 Elkies28.K28Q000.datum224 hm2) ⟨17641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136595

namespace Row136596
local instance : Fact (Nat.Prime 195539) := ⟨Elkies28.K28Q000.datum227.prime⟩
noncomputable def split : SplitData 195539 where
  t0 := Elkies28.K28Q000.datum227.translatedRoot
  t1 := Elkies28.K28Q000.datum228.translatedRoot
  t2 := Elkies28.K28Q000.datum229.translatedRoot
  exponent := Elkies28.K28Q000.datum227.exponent
  root0 := Elkies28.K28Q000.datum227.root
  root1 := Elkies28.K28Q000.datum228.root
  root2 := Elkies28.K28Q000.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17644, by decide⟩ ⟨17645, by decide⟩ ⟨17646, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136596) = [(17644, 2), (17645, 2), (17646, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum227 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum228 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum229 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum227 (mem088 Elkies28.K28Q000.datum227 hm0) ⟨17644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum228 (mem088 Elkies28.K28Q000.datum228 hm1) ⟨17645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum229 (mem088 Elkies28.K28Q000.datum229 hm2) ⟨17646, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136596

namespace Row136597
local instance : Fact (Nat.Prime 195541) := ⟨Elkies28.K28Q000.datum230.prime⟩
noncomputable def split : SplitData 195541 where
  t0 := Elkies28.K28Q000.datum230.translatedRoot
  t1 := Elkies28.K28Q000.datum231.translatedRoot
  t2 := Elkies28.K28Q000.datum232.translatedRoot
  exponent := Elkies28.K28Q000.datum230.exponent
  root0 := Elkies28.K28Q000.datum230.root
  root1 := Elkies28.K28Q000.datum231.root
  root2 := Elkies28.K28Q000.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17647, by decide⟩ ⟨17648, by decide⟩ ⟨17649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136597) = [(17647, 2), (17648, 2), (17649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum230 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum231 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum232 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum230 (mem088 Elkies28.K28Q000.datum230 hm0) ⟨17647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum231 (mem088 Elkies28.K28Q000.datum231 hm1) ⟨17648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum232 (mem088 Elkies28.K28Q000.datum232 hm2) ⟨17649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136597

namespace Row136598
local instance : Fact (Nat.Prime 195659) := ⟨Elkies28.K28Q000.datum235.prime⟩
noncomputable def split : SplitData 195659 where
  t0 := Elkies28.K28Q000.datum235.translatedRoot
  t1 := Elkies28.K28Q000.datum236.translatedRoot
  t2 := Elkies28.K28Q000.datum237.translatedRoot
  exponent := Elkies28.K28Q000.datum235.exponent
  root0 := Elkies28.K28Q000.datum235.root
  root1 := Elkies28.K28Q000.datum236.root
  root2 := Elkies28.K28Q000.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17652, by decide⟩ ⟨17653, by decide⟩ ⟨17654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136598) = [(17652, 2), (17653, 2), (17654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum235 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum236 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum237 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum235 (mem088 Elkies28.K28Q000.datum235 hm0) ⟨17652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum236 (mem088 Elkies28.K28Q000.datum236 hm1) ⟨17653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum237 (mem088 Elkies28.K28Q000.datum237 hm2) ⟨17654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136598

namespace Row136599
local instance : Fact (Nat.Prime 195787) := ⟨Elkies28.K28Q000.datum247.prime⟩
noncomputable def split : SplitData 195787 where
  t0 := Elkies28.K28Q000.datum247.translatedRoot
  t1 := Elkies28.K28Q000.datum248.translatedRoot
  t2 := Elkies28.K28Q000.datum249.translatedRoot
  exponent := Elkies28.K28Q000.datum247.exponent
  root0 := Elkies28.K28Q000.datum247.root
  root1 := Elkies28.K28Q000.datum248.root
  root2 := Elkies28.K28Q000.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17664, by decide⟩ ⟨17665, by decide⟩ ⟨17666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136599) = [(17664, 2), (17665, 2), (17666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum247 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum248 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum249 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum247 (mem088 Elkies28.K28Q000.datum247 hm0) ⟨17664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum248 (mem088 Elkies28.K28Q000.datum248 hm1) ⟨17665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum249 (mem088 Elkies28.K28Q000.datum249 hm2) ⟨17666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136599

namespace Row136600
local instance : Fact (Nat.Prime 195791) := ⟨Elkies28.K28Q000.datum250.prime⟩
noncomputable def split : SplitData 195791 where
  t0 := Elkies28.K28Q000.datum250.translatedRoot
  t1 := Elkies28.K28Q000.datum251.translatedRoot
  t2 := Elkies28.K28Q000.datum252.translatedRoot
  exponent := Elkies28.K28Q000.datum250.exponent
  root0 := Elkies28.K28Q000.datum250.root
  root1 := Elkies28.K28Q000.datum251.root
  root2 := Elkies28.K28Q000.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17667, by decide⟩ ⟨17668, by decide⟩ ⟨17669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136600) = [(17667, 2), (17668, 2), (17669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum250 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum251 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum252 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum250 (mem088 Elkies28.K28Q000.datum250 hm0) ⟨17667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum251 (mem088 Elkies28.K28Q000.datum251 hm1) ⟨17668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum252 (mem088 Elkies28.K28Q000.datum252 hm2) ⟨17669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136600

namespace Row136601
local instance : Fact (Nat.Prime 195977) := ⟨Elkies28.K28Q000.datum263.prime⟩
noncomputable def split : SplitData 195977 where
  t0 := Elkies28.K28Q000.datum263.translatedRoot
  t1 := Elkies28.K28Q000.datum264.translatedRoot
  t2 := Elkies28.K28Q000.datum265.translatedRoot
  exponent := Elkies28.K28Q000.datum263.exponent
  root0 := Elkies28.K28Q000.datum263.root
  root1 := Elkies28.K28Q000.datum264.root
  root2 := Elkies28.K28Q000.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17680, by decide⟩ ⟨17681, by decide⟩ ⟨17682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136601) = [(17680, 2), (17681, 2), (17682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum263 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum264 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum265 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum263 (mem088 Elkies28.K28Q000.datum263 hm0) ⟨17680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum264 (mem088 Elkies28.K28Q000.datum264 hm1) ⟨17681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum265 (mem088 Elkies28.K28Q000.datum265 hm2) ⟨17682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136601

namespace Row136602
local instance : Fact (Nat.Prime 195991) := ⟨Elkies28.K28Q000.datum266.prime⟩
noncomputable def split : SplitData 195991 where
  t0 := Elkies28.K28Q000.datum266.translatedRoot
  t1 := Elkies28.K28Q000.datum267.translatedRoot
  t2 := Elkies28.K28Q000.datum268.translatedRoot
  exponent := Elkies28.K28Q000.datum266.exponent
  root0 := Elkies28.K28Q000.datum266.root
  root1 := Elkies28.K28Q000.datum267.root
  root2 := Elkies28.K28Q000.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17683, by decide⟩ ⟨17684, by decide⟩ ⟨17685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136602) = [(17683, 2), (17684, 2), (17685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum266 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum267 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum268 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum266 (mem088 Elkies28.K28Q000.datum266 hm0) ⟨17683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum267 (mem088 Elkies28.K28Q000.datum267 hm1) ⟨17684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum268 (mem088 Elkies28.K28Q000.datum268 hm2) ⟨17685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136602

namespace Row136603
local instance : Fact (Nat.Prime 195997) := ⟨Elkies28.K28Q000.datum269.prime⟩
noncomputable def split : SplitData 195997 where
  t0 := Elkies28.K28Q000.datum269.translatedRoot
  t1 := Elkies28.K28Q000.datum270.translatedRoot
  t2 := Elkies28.K28Q000.datum271.translatedRoot
  exponent := Elkies28.K28Q000.datum269.exponent
  root0 := Elkies28.K28Q000.datum269.root
  root1 := Elkies28.K28Q000.datum270.root
  root2 := Elkies28.K28Q000.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17686, by decide⟩ ⟨17687, by decide⟩ ⟨17688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136603) = [(17686, 2), (17687, 2), (17688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum269 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum270 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum271 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum269 (mem088 Elkies28.K28Q000.datum269 hm0) ⟨17686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum270 (mem088 Elkies28.K28Q000.datum270 hm1) ⟨17687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum271 (mem088 Elkies28.K28Q000.datum271 hm2) ⟨17688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136603

namespace Row136604
local instance : Fact (Nat.Prime 196039) := ⟨Elkies28.K28Q000.datum272.prime⟩
noncomputable def split : SplitData 196039 where
  t0 := Elkies28.K28Q000.datum272.translatedRoot
  t1 := Elkies28.K28Q000.datum273.translatedRoot
  t2 := Elkies28.K28Q000.datum274.translatedRoot
  exponent := Elkies28.K28Q000.datum272.exponent
  root0 := Elkies28.K28Q000.datum272.root
  root1 := Elkies28.K28Q000.datum273.root
  root2 := Elkies28.K28Q000.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17689, by decide⟩ ⟨17690, by decide⟩ ⟨17691, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136604) = [(17689, 2), (17690, 2), (17691, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum272 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum273 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum274 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum272 (mem088 Elkies28.K28Q000.datum272 hm0) ⟨17689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum273 (mem088 Elkies28.K28Q000.datum273 hm1) ⟨17690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum274 (mem088 Elkies28.K28Q000.datum274 hm2) ⟨17691, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136604

namespace Row136605
local instance : Fact (Nat.Prime 196043) := ⟨Elkies28.K28Q000.datum275.prime⟩
noncomputable def split : SplitData 196043 where
  t0 := Elkies28.K28Q000.datum275.translatedRoot
  t1 := Elkies28.K28Q000.datum276.translatedRoot
  t2 := Elkies28.K28Q000.datum277.translatedRoot
  exponent := Elkies28.K28Q000.datum275.exponent
  root0 := Elkies28.K28Q000.datum275.root
  root1 := Elkies28.K28Q000.datum276.root
  root2 := Elkies28.K28Q000.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17692, by decide⟩ ⟨17693, by decide⟩ ⟨17694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136605) = [(17692, 2), (17693, 2), (17694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum275 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum276 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum277 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum275 (mem088 Elkies28.K28Q000.datum275 hm0) ⟨17692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum276 (mem088 Elkies28.K28Q000.datum276 hm1) ⟨17693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum277 (mem088 Elkies28.K28Q000.datum277 hm2) ⟨17694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136605

namespace Row136606
local instance : Fact (Nat.Prime 196159) := ⟨Elkies28.K28Q000.datum281.prime⟩
noncomputable def split : SplitData 196159 where
  t0 := Elkies28.K28Q000.datum281.translatedRoot
  t1 := Elkies28.K28Q000.datum282.translatedRoot
  t2 := Elkies28.K28Q000.datum283.translatedRoot
  exponent := Elkies28.K28Q000.datum281.exponent
  root0 := Elkies28.K28Q000.datum281.root
  root1 := Elkies28.K28Q000.datum282.root
  root2 := Elkies28.K28Q000.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17698, by decide⟩ ⟨17699, by decide⟩ ⟨17700, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136606) = [(17698, 2), (17699, 2), (17700, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum281 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum282 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum283 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum281 (mem088 Elkies28.K28Q000.datum281 hm0) ⟨17698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum282 (mem088 Elkies28.K28Q000.datum282 hm1) ⟨17699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum283 (mem088 Elkies28.K28Q000.datum283 hm2) ⟨17700, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136606

namespace Row136607
local instance : Fact (Nat.Prime 196181) := ⟨Elkies28.K28Q000.datum286.prime⟩
noncomputable def split : SplitData 196181 where
  t0 := Elkies28.K28Q000.datum286.translatedRoot
  t1 := Elkies28.K28Q000.datum287.translatedRoot
  t2 := Elkies28.K28Q000.datum288.translatedRoot
  exponent := Elkies28.K28Q000.datum286.exponent
  root0 := Elkies28.K28Q000.datum286.root
  root1 := Elkies28.K28Q000.datum287.root
  root2 := Elkies28.K28Q000.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17703, by decide⟩ ⟨17704, by decide⟩ ⟨17705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136607) = [(17703, 2), (17704, 2), (17705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum286 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum287 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum288 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum286 (mem088 Elkies28.K28Q000.datum286 hm0) ⟨17703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum287 (mem088 Elkies28.K28Q000.datum287 hm1) ⟨17704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum288 (mem088 Elkies28.K28Q000.datum288 hm2) ⟨17705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136607

namespace Row136608
local instance : Fact (Nat.Prime 196277) := ⟨Elkies28.K28Q000.datum290.prime⟩
noncomputable def split : SplitData 196277 where
  t0 := Elkies28.K28Q000.datum290.translatedRoot
  t1 := Elkies28.K28Q000.datum291.translatedRoot
  t2 := Elkies28.K28Q000.datum292.translatedRoot
  exponent := Elkies28.K28Q000.datum290.exponent
  root0 := Elkies28.K28Q000.datum290.root
  root1 := Elkies28.K28Q000.datum291.root
  root2 := Elkies28.K28Q000.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17707, by decide⟩ ⟨17708, by decide⟩ ⟨17709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136608) = [(17707, 2), (17708, 2), (17709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum290 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum291 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum292 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum290 (mem088 Elkies28.K28Q000.datum290 hm0) ⟨17707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum291 (mem088 Elkies28.K28Q000.datum291 hm1) ⟨17708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum292 (mem088 Elkies28.K28Q000.datum292 hm2) ⟨17709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136608

namespace Row136609
local instance : Fact (Nat.Prime 196459) := ⟨Elkies28.K28Q000.datum298.prime⟩
noncomputable def split : SplitData 196459 where
  t0 := Elkies28.K28Q000.datum298.translatedRoot
  t1 := Elkies28.K28Q000.datum299.translatedRoot
  t2 := Elkies28.K28Q000.datum300.translatedRoot
  exponent := Elkies28.K28Q000.datum298.exponent
  root0 := Elkies28.K28Q000.datum298.root
  root1 := Elkies28.K28Q000.datum299.root
  root2 := Elkies28.K28Q000.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17715, by decide⟩ ⟨17716, by decide⟩ ⟨17717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136609) = [(17715, 2), (17716, 2), (17717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum298 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum299 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum300 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum298 (mem088 Elkies28.K28Q000.datum298 hm0) ⟨17715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum299 (mem088 Elkies28.K28Q000.datum299 hm1) ⟨17716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum300 (mem088 Elkies28.K28Q000.datum300 hm2) ⟨17717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136609

namespace Row136610
local instance : Fact (Nat.Prime 196499) := ⟨Elkies28.K28Q000.datum301.prime⟩
noncomputable def split : SplitData 196499 where
  t0 := Elkies28.K28Q000.datum301.translatedRoot
  t1 := Elkies28.K28Q000.datum302.translatedRoot
  t2 := Elkies28.K28Q000.datum303.translatedRoot
  exponent := Elkies28.K28Q000.datum301.exponent
  root0 := Elkies28.K28Q000.datum301.root
  root1 := Elkies28.K28Q000.datum302.root
  root2 := Elkies28.K28Q000.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17718, by decide⟩ ⟨17719, by decide⟩ ⟨17720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136610) = [(17718, 2), (17719, 2), (17720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum301 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum302 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum303 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum301 (mem088 Elkies28.K28Q000.datum301 hm0) ⟨17718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum302 (mem088 Elkies28.K28Q000.datum302 hm1) ⟨17719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum303 (mem088 Elkies28.K28Q000.datum303 hm2) ⟨17720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136610

namespace Row136611
local instance : Fact (Nat.Prime 196519) := ⟨Elkies28.K28Q000.datum305.prime⟩
noncomputable def split : SplitData 196519 where
  t0 := Elkies28.K28Q000.datum305.translatedRoot
  t1 := Elkies28.K28Q000.datum306.translatedRoot
  t2 := Elkies28.K28Q000.datum307.translatedRoot
  exponent := Elkies28.K28Q000.datum305.exponent
  root0 := Elkies28.K28Q000.datum305.root
  root1 := Elkies28.K28Q000.datum306.root
  root2 := Elkies28.K28Q000.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17722, by decide⟩ ⟨17723, by decide⟩ ⟨17724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136611) = [(17722, 2), (17723, 2), (17724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum305 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum306 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum307 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum305 (mem088 Elkies28.K28Q000.datum305 hm0) ⟨17722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum306 (mem088 Elkies28.K28Q000.datum306 hm1) ⟨17723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum307 (mem088 Elkies28.K28Q000.datum307 hm2) ⟨17724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136611

namespace Row136612
local instance : Fact (Nat.Prime 196583) := ⟨Elkies28.K28Q000.datum312.prime⟩
noncomputable def split : SplitData 196583 where
  t0 := Elkies28.K28Q000.datum312.translatedRoot
  t1 := Elkies28.K28Q000.datum313.translatedRoot
  t2 := Elkies28.K28Q000.datum314.translatedRoot
  exponent := Elkies28.K28Q000.datum312.exponent
  root0 := Elkies28.K28Q000.datum312.root
  root1 := Elkies28.K28Q000.datum313.root
  root2 := Elkies28.K28Q000.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17729, by decide⟩ ⟨17730, by decide⟩ ⟨17731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136612) = [(17729, 2), (17730, 2), (17731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum312 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum313 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum314 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum312 (mem088 Elkies28.K28Q000.datum312 hm0) ⟨17729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum313 (mem088 Elkies28.K28Q000.datum313 hm1) ⟨17730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum314 (mem088 Elkies28.K28Q000.datum314 hm2) ⟨17731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136612

namespace Row136613
local instance : Fact (Nat.Prime 196817) := ⟨Elkies28.K28Q000.datum325.prime⟩
noncomputable def split : SplitData 196817 where
  t0 := Elkies28.K28Q000.datum325.translatedRoot
  t1 := Elkies28.K28Q000.datum326.translatedRoot
  t2 := Elkies28.K28Q000.datum327.translatedRoot
  exponent := Elkies28.K28Q000.datum325.exponent
  root0 := Elkies28.K28Q000.datum325.root
  root1 := Elkies28.K28Q000.datum326.root
  root2 := Elkies28.K28Q000.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17742, by decide⟩ ⟨17743, by decide⟩ ⟨17744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136613) = [(17742, 2), (17743, 2), (17744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum325 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum326 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum327 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum325 (mem088 Elkies28.K28Q000.datum325 hm0) ⟨17742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum326 (mem088 Elkies28.K28Q000.datum326 hm1) ⟨17743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum327 (mem088 Elkies28.K28Q000.datum327 hm2) ⟨17744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136613

namespace Row136614
local instance : Fact (Nat.Prime 196871) := ⟨Elkies28.K28Q000.datum329.prime⟩
noncomputable def split : SplitData 196871 where
  t0 := Elkies28.K28Q000.datum329.translatedRoot
  t1 := Elkies28.K28Q000.datum330.translatedRoot
  t2 := Elkies28.K28Q000.datum331.translatedRoot
  exponent := Elkies28.K28Q000.datum329.exponent
  root0 := Elkies28.K28Q000.datum329.root
  root1 := Elkies28.K28Q000.datum330.root
  root2 := Elkies28.K28Q000.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17746, by decide⟩ ⟨17747, by decide⟩ ⟨17748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136614) = [(17746, 2), (17747, 2), (17748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum329 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum330 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum331 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum329 (mem088 Elkies28.K28Q000.datum329 hm0) ⟨17746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum330 (mem088 Elkies28.K28Q000.datum330 hm1) ⟨17747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum331 (mem088 Elkies28.K28Q000.datum331 hm2) ⟨17748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136614

namespace Row136615
local instance : Fact (Nat.Prime 196873) := ⟨Elkies28.K28Q000.datum332.prime⟩
noncomputable def split : SplitData 196873 where
  t0 := Elkies28.K28Q000.datum332.translatedRoot
  t1 := Elkies28.K28Q000.datum333.translatedRoot
  t2 := Elkies28.K28Q000.datum334.translatedRoot
  exponent := Elkies28.K28Q000.datum332.exponent
  root0 := Elkies28.K28Q000.datum332.root
  root1 := Elkies28.K28Q000.datum333.root
  root2 := Elkies28.K28Q000.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17749, by decide⟩ ⟨17750, by decide⟩ ⟨17751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136615) = [(17749, 2), (17750, 2), (17751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum332 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum333 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum334 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum332 (mem088 Elkies28.K28Q000.datum332 hm0) ⟨17749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum333 (mem088 Elkies28.K28Q000.datum333 hm1) ⟨17750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum334 (mem088 Elkies28.K28Q000.datum334 hm2) ⟨17751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136615

namespace Row136616
local instance : Fact (Nat.Prime 196901) := ⟨Elkies28.K28Q000.datum335.prime⟩
noncomputable def split : SplitData 196901 where
  t0 := Elkies28.K28Q000.datum335.translatedRoot
  t1 := Elkies28.K28Q000.datum336.translatedRoot
  t2 := Elkies28.K28Q000.datum337.translatedRoot
  exponent := Elkies28.K28Q000.datum335.exponent
  root0 := Elkies28.K28Q000.datum335.root
  root1 := Elkies28.K28Q000.datum336.root
  root2 := Elkies28.K28Q000.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17752, by decide⟩ ⟨17753, by decide⟩ ⟨17754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136616) = [(17752, 2), (17753, 2), (17754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum335 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum336 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum337 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum335 (mem088 Elkies28.K28Q000.datum335 hm0) ⟨17752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum336 (mem088 Elkies28.K28Q000.datum336 hm1) ⟨17753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum337 (mem088 Elkies28.K28Q000.datum337 hm2) ⟨17754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136616

namespace Row136617
local instance : Fact (Nat.Prime 196919) := ⟨Elkies28.K28Q000.datum339.prime⟩
noncomputable def split : SplitData 196919 where
  t0 := Elkies28.K28Q000.datum339.translatedRoot
  t1 := Elkies28.K28Q000.datum340.translatedRoot
  t2 := Elkies28.K28Q000.datum341.translatedRoot
  exponent := Elkies28.K28Q000.datum339.exponent
  root0 := Elkies28.K28Q000.datum339.root
  root1 := Elkies28.K28Q000.datum340.root
  root2 := Elkies28.K28Q000.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17756, by decide⟩ ⟨17757, by decide⟩ ⟨17758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136617) = [(17756, 2), (17757, 2), (17758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum339 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum340 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum341 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum339 (mem088 Elkies28.K28Q000.datum339 hm0) ⟨17756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum340 (mem088 Elkies28.K28Q000.datum340 hm1) ⟨17757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum341 (mem088 Elkies28.K28Q000.datum341 hm2) ⟨17758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136617

namespace Row136618
local instance : Fact (Nat.Prime 196991) := ⟨Elkies28.K28Q000.datum342.prime⟩
noncomputable def split : SplitData 196991 where
  t0 := Elkies28.K28Q000.datum342.translatedRoot
  t1 := Elkies28.K28Q000.datum343.translatedRoot
  t2 := Elkies28.K28Q000.datum344.translatedRoot
  exponent := Elkies28.K28Q000.datum342.exponent
  root0 := Elkies28.K28Q000.datum342.root
  root1 := Elkies28.K28Q000.datum343.root
  root2 := Elkies28.K28Q000.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17759, by decide⟩ ⟨17760, by decide⟩ ⟨17761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136618) = [(17759, 2), (17760, 2), (17761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum342 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum343 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum344 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum342 (mem088 Elkies28.K28Q000.datum342 hm0) ⟨17759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum343 (mem088 Elkies28.K28Q000.datum343 hm1) ⟨17760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum344 (mem088 Elkies28.K28Q000.datum344 hm2) ⟨17761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136618

namespace Row136619
local instance : Fact (Nat.Prime 197023) := ⟨Elkies28.K28Q000.datum348.prime⟩
noncomputable def split : SplitData 197023 where
  t0 := Elkies28.K28Q000.datum348.translatedRoot
  t1 := Elkies28.K28Q000.datum349.translatedRoot
  t2 := Elkies28.K28Q000.datum350.translatedRoot
  exponent := Elkies28.K28Q000.datum348.exponent
  root0 := Elkies28.K28Q000.datum348.root
  root1 := Elkies28.K28Q000.datum349.root
  root2 := Elkies28.K28Q000.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17765, by decide⟩ ⟨17766, by decide⟩ ⟨17767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136619) = [(17765, 2), (17766, 2), (17767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum348 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum349 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum350 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum348 (mem088 Elkies28.K28Q000.datum348 hm0) ⟨17765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum349 (mem088 Elkies28.K28Q000.datum349 hm1) ⟨17766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum350 (mem088 Elkies28.K28Q000.datum350 hm2) ⟨17767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136619

namespace Row136620
local instance : Fact (Nat.Prime 197033) := ⟨Elkies28.K28Q000.datum351.prime⟩
noncomputable def split : SplitData 197033 where
  t0 := Elkies28.K28Q000.datum351.translatedRoot
  t1 := Elkies28.K28Q000.datum352.translatedRoot
  t2 := Elkies28.K28Q000.datum353.translatedRoot
  exponent := Elkies28.K28Q000.datum351.exponent
  root0 := Elkies28.K28Q000.datum351.root
  root1 := Elkies28.K28Q000.datum352.root
  root2 := Elkies28.K28Q000.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17768, by decide⟩ ⟨17769, by decide⟩ ⟨17770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136620) = [(17768, 2), (17769, 2), (17770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum351 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum352 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum353 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum351 (mem088 Elkies28.K28Q000.datum351 hm0) ⟨17768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum352 (mem088 Elkies28.K28Q000.datum352 hm1) ⟨17769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum353 (mem088 Elkies28.K28Q000.datum353 hm2) ⟨17770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136620

namespace Row136621
local instance : Fact (Nat.Prime 197243) := ⟨Elkies28.K28Q000.datum364.prime⟩
noncomputable def split : SplitData 197243 where
  t0 := Elkies28.K28Q000.datum364.translatedRoot
  t1 := Elkies28.K28Q000.datum365.translatedRoot
  t2 := Elkies28.K28Q000.datum366.translatedRoot
  exponent := Elkies28.K28Q000.datum364.exponent
  root0 := Elkies28.K28Q000.datum364.root
  root1 := Elkies28.K28Q000.datum365.root
  root2 := Elkies28.K28Q000.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17781, by decide⟩ ⟨17782, by decide⟩ ⟨17783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136621) = [(17781, 2), (17782, 2), (17783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum364 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum365 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum366 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum364 (mem088 Elkies28.K28Q000.datum364 hm0) ⟨17781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum365 (mem088 Elkies28.K28Q000.datum365 hm1) ⟨17782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum366 (mem088 Elkies28.K28Q000.datum366 hm2) ⟨17783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136621

namespace Row136622
local instance : Fact (Nat.Prime 197261) := ⟨Elkies28.K28Q000.datum368.prime⟩
noncomputable def split : SplitData 197261 where
  t0 := Elkies28.K28Q000.datum368.translatedRoot
  t1 := Elkies28.K28Q000.datum369.translatedRoot
  t2 := Elkies28.K28Q000.datum370.translatedRoot
  exponent := Elkies28.K28Q000.datum368.exponent
  root0 := Elkies28.K28Q000.datum368.root
  root1 := Elkies28.K28Q000.datum369.root
  root2 := Elkies28.K28Q000.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17785, by decide⟩ ⟨17786, by decide⟩ ⟨17787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136622) = [(17785, 2), (17786, 2), (17787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum368 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum369 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum370 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum368 (mem088 Elkies28.K28Q000.datum368 hm0) ⟨17785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum369 (mem088 Elkies28.K28Q000.datum369 hm1) ⟨17786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum370 (mem088 Elkies28.K28Q000.datum370 hm2) ⟨17787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136622

namespace Row136623
local instance : Fact (Nat.Prime 197279) := ⟨Elkies28.K28Q000.datum371.prime⟩
noncomputable def split : SplitData 197279 where
  t0 := Elkies28.K28Q000.datum371.translatedRoot
  t1 := Elkies28.K28Q000.datum372.translatedRoot
  t2 := Elkies28.K28Q000.datum373.translatedRoot
  exponent := Elkies28.K28Q000.datum371.exponent
  root0 := Elkies28.K28Q000.datum371.root
  root1 := Elkies28.K28Q000.datum372.root
  root2 := Elkies28.K28Q000.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17788, by decide⟩ ⟨17789, by decide⟩ ⟨17790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136623) = [(17788, 2), (17789, 2), (17790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum371 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum372 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum373 ∈ Elkies28.K28C088.rawData := by simp [Elkies28.K28C088.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum371 (mem088 Elkies28.K28Q000.datum371 hm0) ⟨17788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum372 (mem088 Elkies28.K28Q000.datum372 hm1) ⟨17789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum373 (mem088 Elkies28.K28Q000.datum373 hm2) ⟨17790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136623

namespace Row136624
local instance : Fact (Nat.Prime 197567) := ⟨Elkies28.K28Q000.datum388.prime⟩
noncomputable def split : SplitData 197567 where
  t0 := Elkies28.K28Q000.datum388.translatedRoot
  t1 := Elkies28.K28Q000.datum389.translatedRoot
  t2 := Elkies28.K28Q000.datum390.translatedRoot
  exponent := Elkies28.K28Q000.datum388.exponent
  root0 := Elkies28.K28Q000.datum388.root
  root1 := Elkies28.K28Q000.datum389.root
  root2 := Elkies28.K28Q000.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17805, by decide⟩ ⟨17806, by decide⟩ ⟨17807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136624) = [(17805, 2), (17806, 2), (17807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum388 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum389 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum390 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum388 (mem089 Elkies28.K28Q000.datum388 hm0) ⟨17805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum389 (mem089 Elkies28.K28Q000.datum389 hm1) ⟨17806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum390 (mem089 Elkies28.K28Q000.datum390 hm2) ⟨17807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136624

namespace Row136625
local instance : Fact (Nat.Prime 197609) := ⟨Elkies28.K28Q000.datum394.prime⟩
noncomputable def split : SplitData 197609 where
  t0 := Elkies28.K28Q000.datum394.translatedRoot
  t1 := Elkies28.K28Q000.datum395.translatedRoot
  t2 := Elkies28.K28Q000.datum396.translatedRoot
  exponent := Elkies28.K28Q000.datum394.exponent
  root0 := Elkies28.K28Q000.datum394.root
  root1 := Elkies28.K28Q000.datum395.root
  root2 := Elkies28.K28Q000.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17811, by decide⟩ ⟨17812, by decide⟩ ⟨17813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136625) = [(17811, 2), (17812, 2), (17813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum394 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum395 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum396 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q000.datum394 (mem089 Elkies28.K28Q000.datum394 hm0) ⟨17811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum395 (mem089 Elkies28.K28Q000.datum395 hm1) ⟨17812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q000.datum396 (mem089 Elkies28.K28Q000.datum396 hm2) ⟨17813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136625

namespace Row136626
local instance : Fact (Nat.Prime 197699) := ⟨Elkies28.K28Q001.datum000.prime⟩
noncomputable def split : SplitData 197699 where
  t0 := Elkies28.K28Q001.datum000.translatedRoot
  t1 := Elkies28.K28Q001.datum001.translatedRoot
  t2 := Elkies28.K28Q001.datum002.translatedRoot
  exponent := Elkies28.K28Q001.datum000.exponent
  root0 := Elkies28.K28Q001.datum000.root
  root1 := Elkies28.K28Q001.datum001.root
  root2 := Elkies28.K28Q001.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17817, by decide⟩ ⟨17818, by decide⟩ ⟨17819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136626) = [(17817, 2), (17818, 2), (17819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum000 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum001 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum002 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum000 (mem089 Elkies28.K28Q001.datum000 hm0) ⟨17817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum001 (mem089 Elkies28.K28Q001.datum001 hm1) ⟨17818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum002 (mem089 Elkies28.K28Q001.datum002 hm2) ⟨17819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136626

namespace Row136627
local instance : Fact (Nat.Prime 197711) := ⟨Elkies28.K28Q001.datum003.prime⟩
noncomputable def split : SplitData 197711 where
  t0 := Elkies28.K28Q001.datum003.translatedRoot
  t1 := Elkies28.K28Q001.datum004.translatedRoot
  t2 := Elkies28.K28Q001.datum005.translatedRoot
  exponent := Elkies28.K28Q001.datum003.exponent
  root0 := Elkies28.K28Q001.datum003.root
  root1 := Elkies28.K28Q001.datum004.root
  root2 := Elkies28.K28Q001.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17820, by decide⟩ ⟨17821, by decide⟩ ⟨17822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136627) = [(17820, 2), (17821, 2), (17822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum003 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum004 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum005 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum003 (mem089 Elkies28.K28Q001.datum003 hm0) ⟨17820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum004 (mem089 Elkies28.K28Q001.datum004 hm1) ⟨17821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum005 (mem089 Elkies28.K28Q001.datum005 hm2) ⟨17822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136627

namespace Row136628
local instance : Fact (Nat.Prime 197759) := ⟨Elkies28.K28Q001.datum009.prime⟩
noncomputable def split : SplitData 197759 where
  t0 := Elkies28.K28Q001.datum009.translatedRoot
  t1 := Elkies28.K28Q001.datum010.translatedRoot
  t2 := Elkies28.K28Q001.datum011.translatedRoot
  exponent := Elkies28.K28Q001.datum009.exponent
  root0 := Elkies28.K28Q001.datum009.root
  root1 := Elkies28.K28Q001.datum010.root
  root2 := Elkies28.K28Q001.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17826, by decide⟩ ⟨17827, by decide⟩ ⟨17828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136628) = [(17826, 2), (17827, 2), (17828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum009 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum010 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum011 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum009 (mem089 Elkies28.K28Q001.datum009 hm0) ⟨17826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum010 (mem089 Elkies28.K28Q001.datum010 hm1) ⟨17827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum011 (mem089 Elkies28.K28Q001.datum011 hm2) ⟨17828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136628

namespace Row136629
local instance : Fact (Nat.Prime 197959) := ⟨Elkies28.K28Q001.datum022.prime⟩
noncomputable def split : SplitData 197959 where
  t0 := Elkies28.K28Q001.datum022.translatedRoot
  t1 := Elkies28.K28Q001.datum023.translatedRoot
  t2 := Elkies28.K28Q001.datum024.translatedRoot
  exponent := Elkies28.K28Q001.datum022.exponent
  root0 := Elkies28.K28Q001.datum022.root
  root1 := Elkies28.K28Q001.datum023.root
  root2 := Elkies28.K28Q001.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17839, by decide⟩ ⟨17840, by decide⟩ ⟨17841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136629) = [(17839, 2), (17840, 2), (17841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum022 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum023 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum024 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum022 (mem089 Elkies28.K28Q001.datum022 hm0) ⟨17839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum023 (mem089 Elkies28.K28Q001.datum023 hm1) ⟨17840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum024 (mem089 Elkies28.K28Q001.datum024 hm2) ⟨17841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136629

namespace Row136630
local instance : Fact (Nat.Prime 198013) := ⟨Elkies28.K28Q001.datum025.prime⟩
noncomputable def split : SplitData 198013 where
  t0 := Elkies28.K28Q001.datum025.translatedRoot
  t1 := Elkies28.K28Q001.datum026.translatedRoot
  t2 := Elkies28.K28Q001.datum027.translatedRoot
  exponent := Elkies28.K28Q001.datum025.exponent
  root0 := Elkies28.K28Q001.datum025.root
  root1 := Elkies28.K28Q001.datum026.root
  root2 := Elkies28.K28Q001.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17842, by decide⟩ ⟨17843, by decide⟩ ⟨17844, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136630) = [(17842, 2), (17843, 2), (17844, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum025 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum026 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum027 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum025 (mem089 Elkies28.K28Q001.datum025 hm0) ⟨17842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum026 (mem089 Elkies28.K28Q001.datum026 hm1) ⟨17843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum027 (mem089 Elkies28.K28Q001.datum027 hm2) ⟨17844, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136630

namespace Row136631
local instance : Fact (Nat.Prime 198017) := ⟨Elkies28.K28Q001.datum028.prime⟩
noncomputable def split : SplitData 198017 where
  t0 := Elkies28.K28Q001.datum028.translatedRoot
  t1 := Elkies28.K28Q001.datum029.translatedRoot
  t2 := Elkies28.K28Q001.datum030.translatedRoot
  exponent := Elkies28.K28Q001.datum028.exponent
  root0 := Elkies28.K28Q001.datum028.root
  root1 := Elkies28.K28Q001.datum029.root
  root2 := Elkies28.K28Q001.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17845, by decide⟩ ⟨17846, by decide⟩ ⟨17847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136631) = [(17845, 2), (17846, 2), (17847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum028 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum029 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum030 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum028 (mem089 Elkies28.K28Q001.datum028 hm0) ⟨17845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum029 (mem089 Elkies28.K28Q001.datum029 hm1) ⟨17846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum030 (mem089 Elkies28.K28Q001.datum030 hm2) ⟨17847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136631

namespace Row136632
local instance : Fact (Nat.Prime 198043) := ⟨Elkies28.K28Q001.datum032.prime⟩
noncomputable def split : SplitData 198043 where
  t0 := Elkies28.K28Q001.datum032.translatedRoot
  t1 := Elkies28.K28Q001.datum033.translatedRoot
  t2 := Elkies28.K28Q001.datum034.translatedRoot
  exponent := Elkies28.K28Q001.datum032.exponent
  root0 := Elkies28.K28Q001.datum032.root
  root1 := Elkies28.K28Q001.datum033.root
  root2 := Elkies28.K28Q001.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17849, by decide⟩ ⟨17850, by decide⟩ ⟨17851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136632) = [(17849, 2), (17850, 2), (17851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum032 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum033 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum034 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum032 (mem089 Elkies28.K28Q001.datum032 hm0) ⟨17849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum033 (mem089 Elkies28.K28Q001.datum033 hm1) ⟨17850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum034 (mem089 Elkies28.K28Q001.datum034 hm2) ⟨17851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136632

namespace Row136633
local instance : Fact (Nat.Prime 198259) := ⟨Elkies28.K28Q001.datum049.prime⟩
noncomputable def split : SplitData 198259 where
  t0 := Elkies28.K28Q001.datum049.translatedRoot
  t1 := Elkies28.K28Q001.datum050.translatedRoot
  t2 := Elkies28.K28Q001.datum051.translatedRoot
  exponent := Elkies28.K28Q001.datum049.exponent
  root0 := Elkies28.K28Q001.datum049.root
  root1 := Elkies28.K28Q001.datum050.root
  root2 := Elkies28.K28Q001.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17866, by decide⟩ ⟨17867, by decide⟩ ⟨17868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136633) = [(17866, 2), (17867, 2), (17868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum049 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum050 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum051 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum049 (mem089 Elkies28.K28Q001.datum049 hm0) ⟨17866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum050 (mem089 Elkies28.K28Q001.datum050 hm1) ⟨17867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum051 (mem089 Elkies28.K28Q001.datum051 hm2) ⟨17868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136633

namespace Row136634
local instance : Fact (Nat.Prime 198277) := ⟨Elkies28.K28Q001.datum052.prime⟩
noncomputable def split : SplitData 198277 where
  t0 := Elkies28.K28Q001.datum052.translatedRoot
  t1 := Elkies28.K28Q001.datum053.translatedRoot
  t2 := Elkies28.K28Q001.datum054.translatedRoot
  exponent := Elkies28.K28Q001.datum052.exponent
  root0 := Elkies28.K28Q001.datum052.root
  root1 := Elkies28.K28Q001.datum053.root
  root2 := Elkies28.K28Q001.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17869, by decide⟩ ⟨17870, by decide⟩ ⟨17871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136634) = [(17869, 2), (17870, 2), (17871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum052 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum053 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum054 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum052 (mem089 Elkies28.K28Q001.datum052 hm0) ⟨17869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum053 (mem089 Elkies28.K28Q001.datum053 hm1) ⟨17870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum054 (mem089 Elkies28.K28Q001.datum054 hm2) ⟨17871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136634

namespace Row136635
local instance : Fact (Nat.Prime 198313) := ⟨Elkies28.K28Q001.datum057.prime⟩
noncomputable def split : SplitData 198313 where
  t0 := Elkies28.K28Q001.datum057.translatedRoot
  t1 := Elkies28.K28Q001.datum058.translatedRoot
  t2 := Elkies28.K28Q001.datum059.translatedRoot
  exponent := Elkies28.K28Q001.datum057.exponent
  root0 := Elkies28.K28Q001.datum057.root
  root1 := Elkies28.K28Q001.datum058.root
  root2 := Elkies28.K28Q001.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17874, by decide⟩ ⟨17875, by decide⟩ ⟨17876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136635) = [(17874, 2), (17875, 2), (17876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum057 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum058 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum059 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum057 (mem089 Elkies28.K28Q001.datum057 hm0) ⟨17874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum058 (mem089 Elkies28.K28Q001.datum058 hm1) ⟨17875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum059 (mem089 Elkies28.K28Q001.datum059 hm2) ⟨17876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136635

namespace Row136636
local instance : Fact (Nat.Prime 198397) := ⟨Elkies28.K28Q001.datum063.prime⟩
noncomputable def split : SplitData 198397 where
  t0 := Elkies28.K28Q001.datum063.translatedRoot
  t1 := Elkies28.K28Q001.datum064.translatedRoot
  t2 := Elkies28.K28Q001.datum065.translatedRoot
  exponent := Elkies28.K28Q001.datum063.exponent
  root0 := Elkies28.K28Q001.datum063.root
  root1 := Elkies28.K28Q001.datum064.root
  root2 := Elkies28.K28Q001.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17880, by decide⟩ ⟨17881, by decide⟩ ⟨17882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136636) = [(17880, 2), (17881, 2), (17882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum063 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum064 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum065 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum063 (mem089 Elkies28.K28Q001.datum063 hm0) ⟨17880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum064 (mem089 Elkies28.K28Q001.datum064 hm1) ⟨17881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum065 (mem089 Elkies28.K28Q001.datum065 hm2) ⟨17882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136636

namespace Row136637
local instance : Fact (Nat.Prime 198427) := ⟨Elkies28.K28Q001.datum067.prime⟩
noncomputable def split : SplitData 198427 where
  t0 := Elkies28.K28Q001.datum067.translatedRoot
  t1 := Elkies28.K28Q001.datum068.translatedRoot
  t2 := Elkies28.K28Q001.datum069.translatedRoot
  exponent := Elkies28.K28Q001.datum067.exponent
  root0 := Elkies28.K28Q001.datum067.root
  root1 := Elkies28.K28Q001.datum068.root
  root2 := Elkies28.K28Q001.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17884, by decide⟩ ⟨17885, by decide⟩ ⟨17886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136637) = [(17884, 2), (17885, 2), (17886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum067 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum068 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum069 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum067 (mem089 Elkies28.K28Q001.datum067 hm0) ⟨17884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum068 (mem089 Elkies28.K28Q001.datum068 hm1) ⟨17885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum069 (mem089 Elkies28.K28Q001.datum069 hm2) ⟨17886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136637

namespace Row136638
local instance : Fact (Nat.Prime 198463) := ⟨Elkies28.K28Q001.datum071.prime⟩
noncomputable def split : SplitData 198463 where
  t0 := Elkies28.K28Q001.datum071.translatedRoot
  t1 := Elkies28.K28Q001.datum072.translatedRoot
  t2 := Elkies28.K28Q001.datum073.translatedRoot
  exponent := Elkies28.K28Q001.datum071.exponent
  root0 := Elkies28.K28Q001.datum071.root
  root1 := Elkies28.K28Q001.datum072.root
  root2 := Elkies28.K28Q001.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17888, by decide⟩ ⟨17889, by decide⟩ ⟨17890, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136638) = [(17888, 2), (17889, 2), (17890, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum071 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum072 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum073 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum071 (mem089 Elkies28.K28Q001.datum071 hm0) ⟨17888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum072 (mem089 Elkies28.K28Q001.datum072 hm1) ⟨17889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum073 (mem089 Elkies28.K28Q001.datum073 hm2) ⟨17890, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136638

namespace Row136639
local instance : Fact (Nat.Prime 198469) := ⟨Elkies28.K28Q001.datum074.prime⟩
noncomputable def split : SplitData 198469 where
  t0 := Elkies28.K28Q001.datum074.translatedRoot
  t1 := Elkies28.K28Q001.datum075.translatedRoot
  t2 := Elkies28.K28Q001.datum076.translatedRoot
  exponent := Elkies28.K28Q001.datum074.exponent
  root0 := Elkies28.K28Q001.datum074.root
  root1 := Elkies28.K28Q001.datum075.root
  root2 := Elkies28.K28Q001.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17891, by decide⟩ ⟨17892, by decide⟩ ⟨17893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136639) = [(17891, 2), (17892, 2), (17893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum074 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum075 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum076 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum074 (mem089 Elkies28.K28Q001.datum074 hm0) ⟨17891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum075 (mem089 Elkies28.K28Q001.datum075 hm1) ⟨17892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum076 (mem089 Elkies28.K28Q001.datum076 hm2) ⟨17893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136639

namespace Row136640
local instance : Fact (Nat.Prime 198589) := ⟨Elkies28.K28Q001.datum079.prime⟩
noncomputable def split : SplitData 198589 where
  t0 := Elkies28.K28Q001.datum079.translatedRoot
  t1 := Elkies28.K28Q001.datum080.translatedRoot
  t2 := Elkies28.K28Q001.datum081.translatedRoot
  exponent := Elkies28.K28Q001.datum079.exponent
  root0 := Elkies28.K28Q001.datum079.root
  root1 := Elkies28.K28Q001.datum080.root
  root2 := Elkies28.K28Q001.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17896, by decide⟩ ⟨17897, by decide⟩ ⟨17898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136640) = [(17896, 2), (17897, 2), (17898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum079 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum080 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum081 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum079 (mem089 Elkies28.K28Q001.datum079 hm0) ⟨17896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum080 (mem089 Elkies28.K28Q001.datum080 hm1) ⟨17897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum081 (mem089 Elkies28.K28Q001.datum081 hm2) ⟨17898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136640

namespace Row136641
local instance : Fact (Nat.Prime 198599) := ⟨Elkies28.K28Q001.datum082.prime⟩
noncomputable def split : SplitData 198599 where
  t0 := Elkies28.K28Q001.datum082.translatedRoot
  t1 := Elkies28.K28Q001.datum083.translatedRoot
  t2 := Elkies28.K28Q001.datum084.translatedRoot
  exponent := Elkies28.K28Q001.datum082.exponent
  root0 := Elkies28.K28Q001.datum082.root
  root1 := Elkies28.K28Q001.datum083.root
  root2 := Elkies28.K28Q001.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17899, by decide⟩ ⟨17900, by decide⟩ ⟨17901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136641) = [(17899, 2), (17900, 2), (17901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum082 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum083 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum084 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum082 (mem089 Elkies28.K28Q001.datum082 hm0) ⟨17899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum083 (mem089 Elkies28.K28Q001.datum083 hm1) ⟨17900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum084 (mem089 Elkies28.K28Q001.datum084 hm2) ⟨17901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136641

namespace Row136642
local instance : Fact (Nat.Prime 198623) := ⟨Elkies28.K28Q001.datum085.prime⟩
noncomputable def split : SplitData 198623 where
  t0 := Elkies28.K28Q001.datum085.translatedRoot
  t1 := Elkies28.K28Q001.datum086.translatedRoot
  t2 := Elkies28.K28Q001.datum087.translatedRoot
  exponent := Elkies28.K28Q001.datum085.exponent
  root0 := Elkies28.K28Q001.datum085.root
  root1 := Elkies28.K28Q001.datum086.root
  root2 := Elkies28.K28Q001.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17902, by decide⟩ ⟨17903, by decide⟩ ⟨17904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136642) = [(17902, 2), (17903, 2), (17904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum085 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum086 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum087 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum085 (mem089 Elkies28.K28Q001.datum085 hm0) ⟨17902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum086 (mem089 Elkies28.K28Q001.datum086 hm1) ⟨17903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum087 (mem089 Elkies28.K28Q001.datum087 hm2) ⟨17904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136642

namespace Row136643
local instance : Fact (Nat.Prime 198769) := ⟨Elkies28.K28Q001.datum095.prime⟩
noncomputable def split : SplitData 198769 where
  t0 := Elkies28.K28Q001.datum095.translatedRoot
  t1 := Elkies28.K28Q001.datum096.translatedRoot
  t2 := Elkies28.K28Q001.datum097.translatedRoot
  exponent := Elkies28.K28Q001.datum095.exponent
  root0 := Elkies28.K28Q001.datum095.root
  root1 := Elkies28.K28Q001.datum096.root
  root2 := Elkies28.K28Q001.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17912, by decide⟩ ⟨17913, by decide⟩ ⟨17914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136643) = [(17912, 2), (17913, 2), (17914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum095 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum096 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum097 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum095 (mem089 Elkies28.K28Q001.datum095 hm0) ⟨17912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum096 (mem089 Elkies28.K28Q001.datum096 hm1) ⟨17913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum097 (mem089 Elkies28.K28Q001.datum097 hm2) ⟨17914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136643

namespace Row136644
local instance : Fact (Nat.Prime 198851) := ⟨Elkies28.K28Q001.datum103.prime⟩
noncomputable def split : SplitData 198851 where
  t0 := Elkies28.K28Q001.datum103.translatedRoot
  t1 := Elkies28.K28Q001.datum104.translatedRoot
  t2 := Elkies28.K28Q001.datum105.translatedRoot
  exponent := Elkies28.K28Q001.datum103.exponent
  root0 := Elkies28.K28Q001.datum103.root
  root1 := Elkies28.K28Q001.datum104.root
  root2 := Elkies28.K28Q001.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17920, by decide⟩ ⟨17921, by decide⟩ ⟨17922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136644) = [(17920, 2), (17921, 2), (17922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum103 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum104 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum105 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum103 (mem089 Elkies28.K28Q001.datum103 hm0) ⟨17920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum104 (mem089 Elkies28.K28Q001.datum104 hm1) ⟨17921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum105 (mem089 Elkies28.K28Q001.datum105 hm2) ⟨17922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136644

namespace Row136645
local instance : Fact (Nat.Prime 198899) := ⟨Elkies28.K28Q001.datum106.prime⟩
noncomputable def split : SplitData 198899 where
  t0 := Elkies28.K28Q001.datum106.translatedRoot
  t1 := Elkies28.K28Q001.datum107.translatedRoot
  t2 := Elkies28.K28Q001.datum108.translatedRoot
  exponent := Elkies28.K28Q001.datum106.exponent
  root0 := Elkies28.K28Q001.datum106.root
  root1 := Elkies28.K28Q001.datum107.root
  root2 := Elkies28.K28Q001.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17923, by decide⟩ ⟨17924, by decide⟩ ⟨17925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136645) = [(17923, 2), (17924, 2), (17925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum106 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum107 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum108 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum106 (mem089 Elkies28.K28Q001.datum106 hm0) ⟨17923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum107 (mem089 Elkies28.K28Q001.datum107 hm1) ⟨17924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum108 (mem089 Elkies28.K28Q001.datum108 hm2) ⟨17925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136645

namespace Row136646
local instance : Fact (Nat.Prime 198943) := ⟨Elkies28.K28Q001.datum112.prime⟩
noncomputable def split : SplitData 198943 where
  t0 := Elkies28.K28Q001.datum112.translatedRoot
  t1 := Elkies28.K28Q001.datum113.translatedRoot
  t2 := Elkies28.K28Q001.datum114.translatedRoot
  exponent := Elkies28.K28Q001.datum112.exponent
  root0 := Elkies28.K28Q001.datum112.root
  root1 := Elkies28.K28Q001.datum113.root
  root2 := Elkies28.K28Q001.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17929, by decide⟩ ⟨17930, by decide⟩ ⟨17931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136646) = [(17929, 2), (17930, 2), (17931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum112 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum113 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum114 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum112 (mem089 Elkies28.K28Q001.datum112 hm0) ⟨17929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum113 (mem089 Elkies28.K28Q001.datum113 hm1) ⟨17930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum114 (mem089 Elkies28.K28Q001.datum114 hm2) ⟨17931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136646

namespace Row136647
local instance : Fact (Nat.Prime 198959) := ⟨Elkies28.K28Q001.datum116.prime⟩
noncomputable def split : SplitData 198959 where
  t0 := Elkies28.K28Q001.datum116.translatedRoot
  t1 := Elkies28.K28Q001.datum117.translatedRoot
  t2 := Elkies28.K28Q001.datum118.translatedRoot
  exponent := Elkies28.K28Q001.datum116.exponent
  root0 := Elkies28.K28Q001.datum116.root
  root1 := Elkies28.K28Q001.datum117.root
  root2 := Elkies28.K28Q001.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨17933, by decide⟩ ⟨17934, by decide⟩ ⟨17935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136647) = [(17933, 2), (17934, 2), (17935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum116 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum117 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q001.datum118 ∈ Elkies28.K28C089.rawData := by simp [Elkies28.K28C089.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q001.datum116 (mem089 Elkies28.K28Q001.datum116 hm0) ⟨17933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum117 (mem089 Elkies28.K28Q001.datum117 hm1) ⟨17934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q001.datum118 (mem089 Elkies28.K28Q001.datum118 hm2) ⟨17935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136647

def part000 : List (Fin 149155) := [rowFin 136548, rowFin 136549, rowFin 136550, rowFin 136551, rowFin 136552, rowFin 136553, rowFin 136554, rowFin 136555, rowFin 136556, rowFin 136557]

def part001 : List (Fin 149155) := [rowFin 136558, rowFin 136559, rowFin 136560, rowFin 136561, rowFin 136562, rowFin 136563, rowFin 136564, rowFin 136565, rowFin 136566, rowFin 136567]

def part002 : List (Fin 149155) := [rowFin 136568, rowFin 136569, rowFin 136570, rowFin 136571, rowFin 136572, rowFin 136573, rowFin 136574, rowFin 136575, rowFin 136576, rowFin 136577]

def part003 : List (Fin 149155) := [rowFin 136578, rowFin 136579, rowFin 136580, rowFin 136581, rowFin 136582, rowFin 136583, rowFin 136584, rowFin 136585, rowFin 136586, rowFin 136587]

def part004 : List (Fin 149155) := [rowFin 136588, rowFin 136589, rowFin 136590, rowFin 136591, rowFin 136592, rowFin 136593, rowFin 136594, rowFin 136595, rowFin 136596, rowFin 136597]

def part005 : List (Fin 149155) := [rowFin 136598, rowFin 136599, rowFin 136600, rowFin 136601, rowFin 136602, rowFin 136603, rowFin 136604, rowFin 136605, rowFin 136606, rowFin 136607]

def part006 : List (Fin 149155) := [rowFin 136608, rowFin 136609, rowFin 136610, rowFin 136611, rowFin 136612, rowFin 136613, rowFin 136614, rowFin 136615, rowFin 136616, rowFin 136617]

def part007 : List (Fin 149155) := [rowFin 136618, rowFin 136619, rowFin 136620, rowFin 136621, rowFin 136622, rowFin 136623, rowFin 136624, rowFin 136625, rowFin 136626, rowFin 136627]

def part008 : List (Fin 149155) := [rowFin 136628, rowFin 136629, rowFin 136630, rowFin 136631, rowFin 136632, rowFin 136633, rowFin 136634, rowFin 136635, rowFin 136636, rowFin 136637]

def part009 : List (Fin 149155) := [rowFin 136638, rowFin 136639, rowFin 136640, rowFin 136641, rowFin 136642, rowFin 136643, rowFin 136644, rowFin 136645, rowFin 136646, rowFin 136647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136548.done (And.intro Row136549.done (And.intro Row136550.done (And.intro Row136551.done (And.intro Row136552.done (And.intro Row136553.done (And.intro Row136554.done (And.intro Row136555.done (And.intro Row136556.done (Row136557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136558.done (And.intro Row136559.done (And.intro Row136560.done (And.intro Row136561.done (And.intro Row136562.done (And.intro Row136563.done (And.intro Row136564.done (And.intro Row136565.done (And.intro Row136566.done (Row136567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136568.done (And.intro Row136569.done (And.intro Row136570.done (And.intro Row136571.done (And.intro Row136572.done (And.intro Row136573.done (And.intro Row136574.done (And.intro Row136575.done (And.intro Row136576.done (Row136577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136578.done (And.intro Row136579.done (And.intro Row136580.done (And.intro Row136581.done (And.intro Row136582.done (And.intro Row136583.done (And.intro Row136584.done (And.intro Row136585.done (And.intro Row136586.done (Row136587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136588.done (And.intro Row136589.done (And.intro Row136590.done (And.intro Row136591.done (And.intro Row136592.done (And.intro Row136593.done (And.intro Row136594.done (And.intro Row136595.done (And.intro Row136596.done (Row136597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136598.done (And.intro Row136599.done (And.intro Row136600.done (And.intro Row136601.done (And.intro Row136602.done (And.intro Row136603.done (And.intro Row136604.done (And.intro Row136605.done (And.intro Row136606.done (Row136607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136608.done (And.intro Row136609.done (And.intro Row136610.done (And.intro Row136611.done (And.intro Row136612.done (And.intro Row136613.done (And.intro Row136614.done (And.intro Row136615.done (And.intro Row136616.done (Row136617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136618.done (And.intro Row136619.done (And.intro Row136620.done (And.intro Row136621.done (And.intro Row136622.done (And.intro Row136623.done (And.intro Row136624.done (And.intro Row136625.done (And.intro Row136626.done (Row136627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136628.done (And.intro Row136629.done (And.intro Row136630.done (And.intro Row136631.done (And.intro Row136632.done (And.intro Row136633.done (And.intro Row136634.done (And.intro Row136635.done (And.intro Row136636.done (Row136637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136638.done (And.intro Row136639.done (And.intro Row136640.done (And.intro Row136641.done (And.intro Row136642.done (And.intro Row136643.done (And.intro Row136644.done (And.intro Row136645.done (And.intro Row136646.done (Row136647.done)))))))))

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
end Elkies28.ScalarShards.G030
