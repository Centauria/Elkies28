import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z016
import roots.K28Z017

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G108
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem321 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C321.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem322 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C322.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem323 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C323.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem324 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C324.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N040.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row144348
local instance : Fact (Nat.Prime 806761) := ⟨Elkies28.K28Z016.datum824.prime⟩
noncomputable def split : SplitData 806761 where
  t0 := Elkies28.K28Z016.datum824.translatedRoot
  t1 := Elkies28.K28Z016.datum825.translatedRoot
  t2 := Elkies28.K28Z016.datum826.translatedRoot
  exponent := Elkies28.K28Z016.datum824.exponent
  root0 := Elkies28.K28Z016.datum824.root
  root1 := Elkies28.K28Z016.datum825.root
  root2 := Elkies28.K28Z016.datum826.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64241, by decide⟩ ⟨64242, by decide⟩ ⟨64243, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144348) = [(64241, 2), (64242, 2), (64243, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum824 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum825 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum826 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum824 (mem321 Elkies28.K28Z016.datum824 hm0) ⟨64241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum825 (mem321 Elkies28.K28Z016.datum825 hm1) ⟨64242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum826 (mem321 Elkies28.K28Z016.datum826 hm2) ⟨64243, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144348

namespace Row144349
local instance : Fact (Nat.Prime 806807) := ⟨Elkies28.K28Z016.datum831.prime⟩
noncomputable def split : SplitData 806807 where
  t0 := Elkies28.K28Z016.datum831.translatedRoot
  t1 := Elkies28.K28Z016.datum832.translatedRoot
  t2 := Elkies28.K28Z016.datum833.translatedRoot
  exponent := Elkies28.K28Z016.datum831.exponent
  root0 := Elkies28.K28Z016.datum831.root
  root1 := Elkies28.K28Z016.datum832.root
  root2 := Elkies28.K28Z016.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64248, by decide⟩ ⟨64249, by decide⟩ ⟨64250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144349) = [(64248, 2), (64249, 2), (64250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum831 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum832 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum833 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum831 (mem321 Elkies28.K28Z016.datum831 hm0) ⟨64248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum832 (mem321 Elkies28.K28Z016.datum832 hm1) ⟨64249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum833 (mem321 Elkies28.K28Z016.datum833 hm2) ⟨64250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144349

namespace Row144350
local instance : Fact (Nat.Prime 806893) := ⟨Elkies28.K28Z016.datum836.prime⟩
noncomputable def split : SplitData 806893 where
  t0 := Elkies28.K28Z016.datum836.translatedRoot
  t1 := Elkies28.K28Z016.datum837.translatedRoot
  t2 := Elkies28.K28Z016.datum838.translatedRoot
  exponent := Elkies28.K28Z016.datum836.exponent
  root0 := Elkies28.K28Z016.datum836.root
  root1 := Elkies28.K28Z016.datum837.root
  root2 := Elkies28.K28Z016.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64253, by decide⟩ ⟨64254, by decide⟩ ⟨64255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144350) = [(64253, 2), (64254, 2), (64255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum836 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum837 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum838 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum836 (mem321 Elkies28.K28Z016.datum836 hm0) ⟨64253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum837 (mem321 Elkies28.K28Z016.datum837 hm1) ⟨64254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum838 (mem321 Elkies28.K28Z016.datum838 hm2) ⟨64255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144350

namespace Row144351
local instance : Fact (Nat.Prime 806951) := ⟨Elkies28.K28Z016.datum843.prime⟩
noncomputable def split : SplitData 806951 where
  t0 := Elkies28.K28Z016.datum843.translatedRoot
  t1 := Elkies28.K28Z016.datum844.translatedRoot
  t2 := Elkies28.K28Z016.datum845.translatedRoot
  exponent := Elkies28.K28Z016.datum843.exponent
  root0 := Elkies28.K28Z016.datum843.root
  root1 := Elkies28.K28Z016.datum844.root
  root2 := Elkies28.K28Z016.datum845.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64260, by decide⟩ ⟨64261, by decide⟩ ⟨64262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144351) = [(64260, 2), (64261, 2), (64262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum843 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum844 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum845 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum843 (mem321 Elkies28.K28Z016.datum843 hm0) ⟨64260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum844 (mem321 Elkies28.K28Z016.datum844 hm1) ⟨64261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum845 (mem321 Elkies28.K28Z016.datum845 hm2) ⟨64262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144351

namespace Row144352
local instance : Fact (Nat.Prime 807011) := ⟨Elkies28.K28Z016.datum846.prime⟩
noncomputable def split : SplitData 807011 where
  t0 := Elkies28.K28Z016.datum846.translatedRoot
  t1 := Elkies28.K28Z016.datum847.translatedRoot
  t2 := Elkies28.K28Z016.datum848.translatedRoot
  exponent := Elkies28.K28Z016.datum846.exponent
  root0 := Elkies28.K28Z016.datum846.root
  root1 := Elkies28.K28Z016.datum847.root
  root2 := Elkies28.K28Z016.datum848.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64263, by decide⟩ ⟨64264, by decide⟩ ⟨64265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144352) = [(64263, 2), (64264, 2), (64265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum846 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum848 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum846 (mem321 Elkies28.K28Z016.datum846 hm0) ⟨64263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum847 (mem321 Elkies28.K28Z016.datum847 hm1) ⟨64264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum848 (mem321 Elkies28.K28Z016.datum848 hm2) ⟨64265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144352

namespace Row144353
local instance : Fact (Nat.Prime 807077) := ⟨Elkies28.K28Z016.datum850.prime⟩
noncomputable def split : SplitData 807077 where
  t0 := Elkies28.K28Z016.datum850.translatedRoot
  t1 := Elkies28.K28Z016.datum851.translatedRoot
  t2 := Elkies28.K28Z016.datum852.translatedRoot
  exponent := Elkies28.K28Z016.datum850.exponent
  root0 := Elkies28.K28Z016.datum850.root
  root1 := Elkies28.K28Z016.datum851.root
  root2 := Elkies28.K28Z016.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64267, by decide⟩ ⟨64268, by decide⟩ ⟨64269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144353) = [(64267, 2), (64268, 2), (64269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum850 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum851 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum852 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum850 (mem321 Elkies28.K28Z016.datum850 hm0) ⟨64267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum851 (mem321 Elkies28.K28Z016.datum851 hm1) ⟨64268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum852 (mem321 Elkies28.K28Z016.datum852 hm2) ⟨64269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144353

namespace Row144354
local instance : Fact (Nat.Prime 807181) := ⟨Elkies28.K28Z016.datum858.prime⟩
noncomputable def split : SplitData 807181 where
  t0 := Elkies28.K28Z016.datum858.translatedRoot
  t1 := Elkies28.K28Z016.datum859.translatedRoot
  t2 := Elkies28.K28Z016.datum860.translatedRoot
  exponent := Elkies28.K28Z016.datum858.exponent
  root0 := Elkies28.K28Z016.datum858.root
  root1 := Elkies28.K28Z016.datum859.root
  root2 := Elkies28.K28Z016.datum860.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64275, by decide⟩ ⟨64276, by decide⟩ ⟨64277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144354) = [(64275, 2), (64276, 2), (64277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum858 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum859 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum860 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum858 (mem321 Elkies28.K28Z016.datum858 hm0) ⟨64275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum859 (mem321 Elkies28.K28Z016.datum859 hm1) ⟨64276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum860 (mem321 Elkies28.K28Z016.datum860 hm2) ⟨64277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144354

namespace Row144355
local instance : Fact (Nat.Prime 807379) := ⟨Elkies28.K28Z016.datum867.prime⟩
noncomputable def split : SplitData 807379 where
  t0 := Elkies28.K28Z016.datum867.translatedRoot
  t1 := Elkies28.K28Z016.datum868.translatedRoot
  t2 := Elkies28.K28Z016.datum869.translatedRoot
  exponent := Elkies28.K28Z016.datum867.exponent
  root0 := Elkies28.K28Z016.datum867.root
  root1 := Elkies28.K28Z016.datum868.root
  root2 := Elkies28.K28Z016.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64284, by decide⟩ ⟨64285, by decide⟩ ⟨64286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144355) = [(64284, 2), (64285, 2), (64286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum867 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum868 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum869 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum867 (mem321 Elkies28.K28Z016.datum867 hm0) ⟨64284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum868 (mem321 Elkies28.K28Z016.datum868 hm1) ⟨64285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum869 (mem321 Elkies28.K28Z016.datum869 hm2) ⟨64286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144355

namespace Row144356
local instance : Fact (Nat.Prime 807539) := ⟨Elkies28.K28Z016.datum879.prime⟩
noncomputable def split : SplitData 807539 where
  t0 := Elkies28.K28Z016.datum879.translatedRoot
  t1 := Elkies28.K28Z016.datum880.translatedRoot
  t2 := Elkies28.K28Z016.datum881.translatedRoot
  exponent := Elkies28.K28Z016.datum879.exponent
  root0 := Elkies28.K28Z016.datum879.root
  root1 := Elkies28.K28Z016.datum880.root
  root2 := Elkies28.K28Z016.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64296, by decide⟩ ⟨64297, by decide⟩ ⟨64298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144356) = [(64296, 2), (64297, 2), (64298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum879 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum880 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum881 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum879 (mem321 Elkies28.K28Z016.datum879 hm0) ⟨64296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum880 (mem321 Elkies28.K28Z016.datum880 hm1) ⟨64297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum881 (mem321 Elkies28.K28Z016.datum881 hm2) ⟨64298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144356

namespace Row144357
local instance : Fact (Nat.Prime 807731) := ⟨Elkies28.K28Z016.datum890.prime⟩
noncomputable def split : SplitData 807731 where
  t0 := Elkies28.K28Z016.datum890.translatedRoot
  t1 := Elkies28.K28Z016.datum891.translatedRoot
  t2 := Elkies28.K28Z016.datum892.translatedRoot
  exponent := Elkies28.K28Z016.datum890.exponent
  root0 := Elkies28.K28Z016.datum890.root
  root1 := Elkies28.K28Z016.datum891.root
  root2 := Elkies28.K28Z016.datum892.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64307, by decide⟩ ⟨64308, by decide⟩ ⟨64309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144357) = [(64307, 2), (64308, 2), (64309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum890 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum891 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum892 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum890 (mem321 Elkies28.K28Z016.datum890 hm0) ⟨64307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum891 (mem321 Elkies28.K28Z016.datum891 hm1) ⟨64308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum892 (mem321 Elkies28.K28Z016.datum892 hm2) ⟨64309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144357

namespace Row144358
local instance : Fact (Nat.Prime 807757) := ⟨Elkies28.K28Z016.datum895.prime⟩
noncomputable def split : SplitData 807757 where
  t0 := Elkies28.K28Z016.datum895.translatedRoot
  t1 := Elkies28.K28Z016.datum896.translatedRoot
  t2 := Elkies28.K28Z016.datum897.translatedRoot
  exponent := Elkies28.K28Z016.datum895.exponent
  root0 := Elkies28.K28Z016.datum895.root
  root1 := Elkies28.K28Z016.datum896.root
  root2 := Elkies28.K28Z016.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64312, by decide⟩ ⟨64313, by decide⟩ ⟨64314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144358) = [(64312, 2), (64313, 2), (64314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum895 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum896 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum897 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum895 (mem321 Elkies28.K28Z016.datum895 hm0) ⟨64312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum896 (mem321 Elkies28.K28Z016.datum896 hm1) ⟨64313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum897 (mem321 Elkies28.K28Z016.datum897 hm2) ⟨64314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144358

namespace Row144359
local instance : Fact (Nat.Prime 807809) := ⟨Elkies28.K28Z016.datum899.prime⟩
noncomputable def split : SplitData 807809 where
  t0 := Elkies28.K28Z016.datum899.translatedRoot
  t1 := Elkies28.K28Z016.datum900.translatedRoot
  t2 := Elkies28.K28Z016.datum901.translatedRoot
  exponent := Elkies28.K28Z016.datum899.exponent
  root0 := Elkies28.K28Z016.datum899.root
  root1 := Elkies28.K28Z016.datum900.root
  root2 := Elkies28.K28Z016.datum901.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64316, by decide⟩ ⟨64317, by decide⟩ ⟨64318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144359) = [(64316, 2), (64317, 2), (64318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum899 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum900 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum901 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum899 (mem321 Elkies28.K28Z016.datum899 hm0) ⟨64316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum900 (mem321 Elkies28.K28Z016.datum900 hm1) ⟨64317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum901 (mem321 Elkies28.K28Z016.datum901 hm2) ⟨64318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144359

namespace Row144360
local instance : Fact (Nat.Prime 807949) := ⟨Elkies28.K28Z016.datum906.prime⟩
noncomputable def split : SplitData 807949 where
  t0 := Elkies28.K28Z016.datum906.translatedRoot
  t1 := Elkies28.K28Z016.datum907.translatedRoot
  t2 := Elkies28.K28Z016.datum908.translatedRoot
  exponent := Elkies28.K28Z016.datum906.exponent
  root0 := Elkies28.K28Z016.datum906.root
  root1 := Elkies28.K28Z016.datum907.root
  root2 := Elkies28.K28Z016.datum908.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64323, by decide⟩ ⟨64324, by decide⟩ ⟨64325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144360) = [(64323, 2), (64324, 2), (64325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum906 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum907 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum908 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum906 (mem321 Elkies28.K28Z016.datum906 hm0) ⟨64323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum907 (mem321 Elkies28.K28Z016.datum907 hm1) ⟨64324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum908 (mem321 Elkies28.K28Z016.datum908 hm2) ⟨64325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144360

namespace Row144361
local instance : Fact (Nat.Prime 807997) := ⟨Elkies28.K28Z016.datum910.prime⟩
noncomputable def split : SplitData 807997 where
  t0 := Elkies28.K28Z016.datum910.translatedRoot
  t1 := Elkies28.K28Z016.datum911.translatedRoot
  t2 := Elkies28.K28Z016.datum912.translatedRoot
  exponent := Elkies28.K28Z016.datum910.exponent
  root0 := Elkies28.K28Z016.datum910.root
  root1 := Elkies28.K28Z016.datum911.root
  root2 := Elkies28.K28Z016.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64327, by decide⟩ ⟨64328, by decide⟩ ⟨64329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144361) = [(64327, 2), (64328, 2), (64329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum910 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum911 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum912 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum910 (mem321 Elkies28.K28Z016.datum910 hm0) ⟨64327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum911 (mem321 Elkies28.K28Z016.datum911 hm1) ⟨64328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum912 (mem321 Elkies28.K28Z016.datum912 hm2) ⟨64329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144361

namespace Row144362
local instance : Fact (Nat.Prime 808021) := ⟨Elkies28.K28Z016.datum913.prime⟩
noncomputable def split : SplitData 808021 where
  t0 := Elkies28.K28Z016.datum913.translatedRoot
  t1 := Elkies28.K28Z016.datum914.translatedRoot
  t2 := Elkies28.K28Z016.datum915.translatedRoot
  exponent := Elkies28.K28Z016.datum913.exponent
  root0 := Elkies28.K28Z016.datum913.root
  root1 := Elkies28.K28Z016.datum914.root
  root2 := Elkies28.K28Z016.datum915.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64330, by decide⟩ ⟨64331, by decide⟩ ⟨64332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144362) = [(64330, 2), (64331, 2), (64332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum913 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum914 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum915 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum913 (mem321 Elkies28.K28Z016.datum913 hm0) ⟨64330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum914 (mem321 Elkies28.K28Z016.datum914 hm1) ⟨64331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum915 (mem321 Elkies28.K28Z016.datum915 hm2) ⟨64332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144362

namespace Row144363
local instance : Fact (Nat.Prime 808039) := ⟨Elkies28.K28Z016.datum916.prime⟩
noncomputable def split : SplitData 808039 where
  t0 := Elkies28.K28Z016.datum916.translatedRoot
  t1 := Elkies28.K28Z016.datum917.translatedRoot
  t2 := Elkies28.K28Z016.datum918.translatedRoot
  exponent := Elkies28.K28Z016.datum916.exponent
  root0 := Elkies28.K28Z016.datum916.root
  root1 := Elkies28.K28Z016.datum917.root
  root2 := Elkies28.K28Z016.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64333, by decide⟩ ⟨64334, by decide⟩ ⟨64335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144363) = [(64333, 2), (64334, 2), (64335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum916 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum917 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum918 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum916 (mem321 Elkies28.K28Z016.datum916 hm0) ⟨64333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum917 (mem321 Elkies28.K28Z016.datum917 hm1) ⟨64334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum918 (mem321 Elkies28.K28Z016.datum918 hm2) ⟨64335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144363

namespace Row144364
local instance : Fact (Nat.Prime 808147) := ⟨Elkies28.K28Z016.datum921.prime⟩
noncomputable def split : SplitData 808147 where
  t0 := Elkies28.K28Z016.datum921.translatedRoot
  t1 := Elkies28.K28Z016.datum922.translatedRoot
  t2 := Elkies28.K28Z016.datum923.translatedRoot
  exponent := Elkies28.K28Z016.datum921.exponent
  root0 := Elkies28.K28Z016.datum921.root
  root1 := Elkies28.K28Z016.datum922.root
  root2 := Elkies28.K28Z016.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64338, by decide⟩ ⟨64339, by decide⟩ ⟨64340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144364) = [(64338, 2), (64339, 2), (64340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum921 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum922 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum923 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum921 (mem321 Elkies28.K28Z016.datum921 hm0) ⟨64338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum922 (mem321 Elkies28.K28Z016.datum922 hm1) ⟨64339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum923 (mem321 Elkies28.K28Z016.datum923 hm2) ⟨64340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144364

namespace Row144365
local instance : Fact (Nat.Prime 808351) := ⟨Elkies28.K28Z016.datum930.prime⟩
noncomputable def split : SplitData 808351 where
  t0 := Elkies28.K28Z016.datum930.translatedRoot
  t1 := Elkies28.K28Z016.datum931.translatedRoot
  t2 := Elkies28.K28Z016.datum932.translatedRoot
  exponent := Elkies28.K28Z016.datum930.exponent
  root0 := Elkies28.K28Z016.datum930.root
  root1 := Elkies28.K28Z016.datum931.root
  root2 := Elkies28.K28Z016.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64347, by decide⟩ ⟨64348, by decide⟩ ⟨64349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144365) = [(64347, 2), (64348, 2), (64349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum930 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum931 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum932 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum930 (mem321 Elkies28.K28Z016.datum930 hm0) ⟨64347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum931 (mem321 Elkies28.K28Z016.datum931 hm1) ⟨64348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum932 (mem321 Elkies28.K28Z016.datum932 hm2) ⟨64349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144365

namespace Row144366
local instance : Fact (Nat.Prime 808417) := ⟨Elkies28.K28Z016.datum938.prime⟩
noncomputable def split : SplitData 808417 where
  t0 := Elkies28.K28Z016.datum938.translatedRoot
  t1 := Elkies28.K28Z016.datum939.translatedRoot
  t2 := Elkies28.K28Z016.datum940.translatedRoot
  exponent := Elkies28.K28Z016.datum938.exponent
  root0 := Elkies28.K28Z016.datum938.root
  root1 := Elkies28.K28Z016.datum939.root
  root2 := Elkies28.K28Z016.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64355, by decide⟩ ⟨64356, by decide⟩ ⟨64357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144366) = [(64355, 2), (64356, 2), (64357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum938 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum939 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum940 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum938 (mem321 Elkies28.K28Z016.datum938 hm0) ⟨64355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum939 (mem321 Elkies28.K28Z016.datum939 hm1) ⟨64356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum940 (mem321 Elkies28.K28Z016.datum940 hm2) ⟨64357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144366

namespace Row144367
local instance : Fact (Nat.Prime 808439) := ⟨Elkies28.K28Z016.datum941.prime⟩
noncomputable def split : SplitData 808439 where
  t0 := Elkies28.K28Z016.datum941.translatedRoot
  t1 := Elkies28.K28Z016.datum942.translatedRoot
  t2 := Elkies28.K28Z016.datum943.translatedRoot
  exponent := Elkies28.K28Z016.datum941.exponent
  root0 := Elkies28.K28Z016.datum941.root
  root1 := Elkies28.K28Z016.datum942.root
  root2 := Elkies28.K28Z016.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64358, by decide⟩ ⟨64359, by decide⟩ ⟨64360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144367) = [(64358, 2), (64359, 2), (64360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum941 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum942 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum943 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum941 (mem321 Elkies28.K28Z016.datum941 hm0) ⟨64358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum942 (mem321 Elkies28.K28Z016.datum942 hm1) ⟨64359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum943 (mem321 Elkies28.K28Z016.datum943 hm2) ⟨64360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144367

namespace Row144368
local instance : Fact (Nat.Prime 808589) := ⟨Elkies28.K28Z016.datum947.prime⟩
noncomputable def split : SplitData 808589 where
  t0 := Elkies28.K28Z016.datum947.translatedRoot
  t1 := Elkies28.K28Z016.datum948.translatedRoot
  t2 := Elkies28.K28Z016.datum949.translatedRoot
  exponent := Elkies28.K28Z016.datum947.exponent
  root0 := Elkies28.K28Z016.datum947.root
  root1 := Elkies28.K28Z016.datum948.root
  root2 := Elkies28.K28Z016.datum949.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64364, by decide⟩ ⟨64365, by decide⟩ ⟨64366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144368) = [(64364, 2), (64365, 2), (64366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum947 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum948 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum949 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum947 (mem321 Elkies28.K28Z016.datum947 hm0) ⟨64364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum948 (mem321 Elkies28.K28Z016.datum948 hm1) ⟨64365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum949 (mem321 Elkies28.K28Z016.datum949 hm2) ⟨64366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144368

namespace Row144369
local instance : Fact (Nat.Prime 808733) := ⟨Elkies28.K28Z016.datum957.prime⟩
noncomputable def split : SplitData 808733 where
  t0 := Elkies28.K28Z016.datum957.translatedRoot
  t1 := Elkies28.K28Z016.datum958.translatedRoot
  t2 := Elkies28.K28Z016.datum959.translatedRoot
  exponent := Elkies28.K28Z016.datum957.exponent
  root0 := Elkies28.K28Z016.datum957.root
  root1 := Elkies28.K28Z016.datum958.root
  root2 := Elkies28.K28Z016.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64374, by decide⟩ ⟨64375, by decide⟩ ⟨64376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144369) = [(64374, 2), (64375, 2), (64376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum957 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum958 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum959 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum957 (mem321 Elkies28.K28Z016.datum957 hm0) ⟨64374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum958 (mem321 Elkies28.K28Z016.datum958 hm1) ⟨64375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum959 (mem321 Elkies28.K28Z016.datum959 hm2) ⟨64376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144369

namespace Row144370
local instance : Fact (Nat.Prime 808777) := ⟨Elkies28.K28Z016.datum964.prime⟩
noncomputable def split : SplitData 808777 where
  t0 := Elkies28.K28Z016.datum964.translatedRoot
  t1 := Elkies28.K28Z016.datum965.translatedRoot
  t2 := Elkies28.K28Z016.datum966.translatedRoot
  exponent := Elkies28.K28Z016.datum964.exponent
  root0 := Elkies28.K28Z016.datum964.root
  root1 := Elkies28.K28Z016.datum965.root
  root2 := Elkies28.K28Z016.datum966.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64381, by decide⟩ ⟨64382, by decide⟩ ⟨64383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144370) = [(64381, 2), (64382, 2), (64383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum964 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum965 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum966 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum964 (mem321 Elkies28.K28Z016.datum964 hm0) ⟨64381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum965 (mem321 Elkies28.K28Z016.datum965 hm1) ⟨64382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum966 (mem321 Elkies28.K28Z016.datum966 hm2) ⟨64383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144370

namespace Row144371
local instance : Fact (Nat.Prime 808793) := ⟨Elkies28.K28Z016.datum968.prime⟩
noncomputable def split : SplitData 808793 where
  t0 := Elkies28.K28Z016.datum968.translatedRoot
  t1 := Elkies28.K28Z016.datum969.translatedRoot
  t2 := Elkies28.K28Z016.datum970.translatedRoot
  exponent := Elkies28.K28Z016.datum968.exponent
  root0 := Elkies28.K28Z016.datum968.root
  root1 := Elkies28.K28Z016.datum969.root
  root2 := Elkies28.K28Z016.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64385, by decide⟩ ⟨64386, by decide⟩ ⟨64387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144371) = [(64385, 2), (64386, 2), (64387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum968 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum969 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum970 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum968 (mem321 Elkies28.K28Z016.datum968 hm0) ⟨64385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum969 (mem321 Elkies28.K28Z016.datum969 hm1) ⟨64386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum970 (mem321 Elkies28.K28Z016.datum970 hm2) ⟨64387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144371

namespace Row144372
local instance : Fact (Nat.Prime 808837) := ⟨Elkies28.K28Z016.datum971.prime⟩
noncomputable def split : SplitData 808837 where
  t0 := Elkies28.K28Z016.datum971.translatedRoot
  t1 := Elkies28.K28Z016.datum972.translatedRoot
  t2 := Elkies28.K28Z016.datum973.translatedRoot
  exponent := Elkies28.K28Z016.datum971.exponent
  root0 := Elkies28.K28Z016.datum971.root
  root1 := Elkies28.K28Z016.datum972.root
  root2 := Elkies28.K28Z016.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64388, by decide⟩ ⟨64389, by decide⟩ ⟨64390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144372) = [(64388, 2), (64389, 2), (64390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum971 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum972 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum973 ∈ Elkies28.K28C321.rawData := by simp [Elkies28.K28C321.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum971 (mem321 Elkies28.K28Z016.datum971 hm0) ⟨64388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum972 (mem321 Elkies28.K28Z016.datum972 hm1) ⟨64389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum973 (mem321 Elkies28.K28Z016.datum973 hm2) ⟨64390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144372

namespace Row144373
local instance : Fact (Nat.Prime 809201) := ⟨Elkies28.K28Z016.datum988.prime⟩
noncomputable def split : SplitData 809201 where
  t0 := Elkies28.K28Z016.datum988.translatedRoot
  t1 := Elkies28.K28Z016.datum989.translatedRoot
  t2 := Elkies28.K28Z016.datum990.translatedRoot
  exponent := Elkies28.K28Z016.datum988.exponent
  root0 := Elkies28.K28Z016.datum988.root
  root1 := Elkies28.K28Z016.datum989.root
  root2 := Elkies28.K28Z016.datum990.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64405, by decide⟩ ⟨64406, by decide⟩ ⟨64407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144373) = [(64405, 2), (64406, 2), (64407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum988 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum989 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum990 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum988 (mem322 Elkies28.K28Z016.datum988 hm0) ⟨64405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum989 (mem322 Elkies28.K28Z016.datum989 hm1) ⟨64406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum990 (mem322 Elkies28.K28Z016.datum990 hm2) ⟨64407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144373

namespace Row144374
local instance : Fact (Nat.Prime 809261) := ⟨Elkies28.K28Z016.datum991.prime⟩
noncomputable def split : SplitData 809261 where
  t0 := Elkies28.K28Z016.datum991.translatedRoot
  t1 := Elkies28.K28Z016.datum992.translatedRoot
  t2 := Elkies28.K28Z016.datum993.translatedRoot
  exponent := Elkies28.K28Z016.datum991.exponent
  root0 := Elkies28.K28Z016.datum991.root
  root1 := Elkies28.K28Z016.datum992.root
  root2 := Elkies28.K28Z016.datum993.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64408, by decide⟩ ⟨64409, by decide⟩ ⟨64410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144374) = [(64408, 2), (64409, 2), (64410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum991 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum992 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum993 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum991 (mem322 Elkies28.K28Z016.datum991 hm0) ⟨64408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum992 (mem322 Elkies28.K28Z016.datum992 hm1) ⟨64409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum993 (mem322 Elkies28.K28Z016.datum993 hm2) ⟨64410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144374

namespace Row144375
local instance : Fact (Nat.Prime 809297) := ⟨Elkies28.K28Z016.datum995.prime⟩
noncomputable def split : SplitData 809297 where
  t0 := Elkies28.K28Z016.datum995.translatedRoot
  t1 := Elkies28.K28Z016.datum996.translatedRoot
  t2 := Elkies28.K28Z016.datum997.translatedRoot
  exponent := Elkies28.K28Z016.datum995.exponent
  root0 := Elkies28.K28Z016.datum995.root
  root1 := Elkies28.K28Z016.datum996.root
  root2 := Elkies28.K28Z016.datum997.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64412, by decide⟩ ⟨64413, by decide⟩ ⟨64414, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144375) = [(64412, 2), (64413, 2), (64414, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum995 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum996 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum997 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum995 (mem322 Elkies28.K28Z016.datum995 hm0) ⟨64412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum996 (mem322 Elkies28.K28Z016.datum996 hm1) ⟨64413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z016.datum997 (mem322 Elkies28.K28Z016.datum997 hm2) ⟨64414, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144375

namespace Row144376
local instance : Fact (Nat.Prime 809323) := ⟨Elkies28.K28Z016.datum999.prime⟩
noncomputable def split : SplitData 809323 where
  t0 := Elkies28.K28Z016.datum999.translatedRoot
  t1 := Elkies28.K28Z017.datum000.translatedRoot
  t2 := Elkies28.K28Z017.datum001.translatedRoot
  exponent := Elkies28.K28Z016.datum999.exponent
  root0 := Elkies28.K28Z016.datum999.root
  root1 := Elkies28.K28Z017.datum000.root
  root2 := Elkies28.K28Z017.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64416, by decide⟩ ⟨64417, by decide⟩ ⟨64418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144376) = [(64416, 2), (64417, 2), (64418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum999 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum000 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum001 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z016.datum999 (mem322 Elkies28.K28Z016.datum999 hm0) ⟨64416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum000 (mem322 Elkies28.K28Z017.datum000 hm1) ⟨64417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum001 (mem322 Elkies28.K28Z017.datum001 hm2) ⟨64418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144376

namespace Row144377
local instance : Fact (Nat.Prime 809407) := ⟨Elkies28.K28Z017.datum006.prime⟩
noncomputable def split : SplitData 809407 where
  t0 := Elkies28.K28Z017.datum006.translatedRoot
  t1 := Elkies28.K28Z017.datum007.translatedRoot
  t2 := Elkies28.K28Z017.datum008.translatedRoot
  exponent := Elkies28.K28Z017.datum006.exponent
  root0 := Elkies28.K28Z017.datum006.root
  root1 := Elkies28.K28Z017.datum007.root
  root2 := Elkies28.K28Z017.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64423, by decide⟩ ⟨64424, by decide⟩ ⟨64425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144377) = [(64423, 2), (64424, 2), (64425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum006 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum007 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum008 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum006 (mem322 Elkies28.K28Z017.datum006 hm0) ⟨64423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum007 (mem322 Elkies28.K28Z017.datum007 hm1) ⟨64424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum008 (mem322 Elkies28.K28Z017.datum008 hm2) ⟨64425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144377

namespace Row144378
local instance : Fact (Nat.Prime 809527) := ⟨Elkies28.K28Z017.datum011.prime⟩
noncomputable def split : SplitData 809527 where
  t0 := Elkies28.K28Z017.datum011.translatedRoot
  t1 := Elkies28.K28Z017.datum012.translatedRoot
  t2 := Elkies28.K28Z017.datum013.translatedRoot
  exponent := Elkies28.K28Z017.datum011.exponent
  root0 := Elkies28.K28Z017.datum011.root
  root1 := Elkies28.K28Z017.datum012.root
  root2 := Elkies28.K28Z017.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64428, by decide⟩ ⟨64429, by decide⟩ ⟨64430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144378) = [(64428, 2), (64429, 2), (64430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum011 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum012 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum013 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum011 (mem322 Elkies28.K28Z017.datum011 hm0) ⟨64428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum012 (mem322 Elkies28.K28Z017.datum012 hm1) ⟨64429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum013 (mem322 Elkies28.K28Z017.datum013 hm2) ⟨64430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144378

namespace Row144379
local instance : Fact (Nat.Prime 809741) := ⟨Elkies28.K28Z017.datum021.prime⟩
noncomputable def split : SplitData 809741 where
  t0 := Elkies28.K28Z017.datum021.translatedRoot
  t1 := Elkies28.K28Z017.datum022.translatedRoot
  t2 := Elkies28.K28Z017.datum023.translatedRoot
  exponent := Elkies28.K28Z017.datum021.exponent
  root0 := Elkies28.K28Z017.datum021.root
  root1 := Elkies28.K28Z017.datum022.root
  root2 := Elkies28.K28Z017.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64438, by decide⟩ ⟨64439, by decide⟩ ⟨64440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144379) = [(64438, 2), (64439, 2), (64440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum021 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum022 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum023 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum021 (mem322 Elkies28.K28Z017.datum021 hm0) ⟨64438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum022 (mem322 Elkies28.K28Z017.datum022 hm1) ⟨64439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum023 (mem322 Elkies28.K28Z017.datum023 hm2) ⟨64440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144379

namespace Row144380
local instance : Fact (Nat.Prime 809843) := ⟨Elkies28.K28Z017.datum029.prime⟩
noncomputable def split : SplitData 809843 where
  t0 := Elkies28.K28Z017.datum029.translatedRoot
  t1 := Elkies28.K28Z017.datum030.translatedRoot
  t2 := Elkies28.K28Z017.datum031.translatedRoot
  exponent := Elkies28.K28Z017.datum029.exponent
  root0 := Elkies28.K28Z017.datum029.root
  root1 := Elkies28.K28Z017.datum030.root
  root2 := Elkies28.K28Z017.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64446, by decide⟩ ⟨64447, by decide⟩ ⟨64448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144380) = [(64446, 2), (64447, 2), (64448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum029 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum030 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum031 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum029 (mem322 Elkies28.K28Z017.datum029 hm0) ⟨64446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum030 (mem322 Elkies28.K28Z017.datum030 hm1) ⟨64447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum031 (mem322 Elkies28.K28Z017.datum031 hm2) ⟨64448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144380

namespace Row144381
local instance : Fact (Nat.Prime 809903) := ⟨Elkies28.K28Z017.datum033.prime⟩
noncomputable def split : SplitData 809903 where
  t0 := Elkies28.K28Z017.datum033.translatedRoot
  t1 := Elkies28.K28Z017.datum034.translatedRoot
  t2 := Elkies28.K28Z017.datum035.translatedRoot
  exponent := Elkies28.K28Z017.datum033.exponent
  root0 := Elkies28.K28Z017.datum033.root
  root1 := Elkies28.K28Z017.datum034.root
  root2 := Elkies28.K28Z017.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64450, by decide⟩ ⟨64451, by decide⟩ ⟨64452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144381) = [(64450, 2), (64451, 2), (64452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum033 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum034 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum035 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum033 (mem322 Elkies28.K28Z017.datum033 hm0) ⟨64450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum034 (mem322 Elkies28.K28Z017.datum034 hm1) ⟨64451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum035 (mem322 Elkies28.K28Z017.datum035 hm2) ⟨64452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144381

namespace Row144382
local instance : Fact (Nat.Prime 809917) := ⟨Elkies28.K28Z017.datum037.prime⟩
noncomputable def split : SplitData 809917 where
  t0 := Elkies28.K28Z017.datum037.translatedRoot
  t1 := Elkies28.K28Z017.datum038.translatedRoot
  t2 := Elkies28.K28Z017.datum039.translatedRoot
  exponent := Elkies28.K28Z017.datum037.exponent
  root0 := Elkies28.K28Z017.datum037.root
  root1 := Elkies28.K28Z017.datum038.root
  root2 := Elkies28.K28Z017.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64454, by decide⟩ ⟨64455, by decide⟩ ⟨64456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144382) = [(64454, 2), (64455, 2), (64456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum037 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum038 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum039 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum037 (mem322 Elkies28.K28Z017.datum037 hm0) ⟨64454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum038 (mem322 Elkies28.K28Z017.datum038 hm1) ⟨64455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum039 (mem322 Elkies28.K28Z017.datum039 hm2) ⟨64456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144382

namespace Row144383
local instance : Fact (Nat.Prime 809993) := ⟨Elkies28.K28Z017.datum042.prime⟩
noncomputable def split : SplitData 809993 where
  t0 := Elkies28.K28Z017.datum042.translatedRoot
  t1 := Elkies28.K28Z017.datum043.translatedRoot
  t2 := Elkies28.K28Z017.datum044.translatedRoot
  exponent := Elkies28.K28Z017.datum042.exponent
  root0 := Elkies28.K28Z017.datum042.root
  root1 := Elkies28.K28Z017.datum043.root
  root2 := Elkies28.K28Z017.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64459, by decide⟩ ⟨64460, by decide⟩ ⟨64461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144383) = [(64459, 2), (64460, 2), (64461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum042 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum043 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum044 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum042 (mem322 Elkies28.K28Z017.datum042 hm0) ⟨64459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum043 (mem322 Elkies28.K28Z017.datum043 hm1) ⟨64460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum044 (mem322 Elkies28.K28Z017.datum044 hm2) ⟨64461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144383

namespace Row144384
local instance : Fact (Nat.Prime 810059) := ⟨Elkies28.K28Z017.datum048.prime⟩
noncomputable def split : SplitData 810059 where
  t0 := Elkies28.K28Z017.datum048.translatedRoot
  t1 := Elkies28.K28Z017.datum049.translatedRoot
  t2 := Elkies28.K28Z017.datum050.translatedRoot
  exponent := Elkies28.K28Z017.datum048.exponent
  root0 := Elkies28.K28Z017.datum048.root
  root1 := Elkies28.K28Z017.datum049.root
  root2 := Elkies28.K28Z017.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64465, by decide⟩ ⟨64466, by decide⟩ ⟨64467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144384) = [(64465, 2), (64466, 2), (64467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum048 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum049 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum050 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum048 (mem322 Elkies28.K28Z017.datum048 hm0) ⟨64465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum049 (mem322 Elkies28.K28Z017.datum049 hm1) ⟨64466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum050 (mem322 Elkies28.K28Z017.datum050 hm2) ⟨64467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144384

namespace Row144385
local instance : Fact (Nat.Prime 810071) := ⟨Elkies28.K28Z017.datum051.prime⟩
noncomputable def split : SplitData 810071 where
  t0 := Elkies28.K28Z017.datum051.translatedRoot
  t1 := Elkies28.K28Z017.datum052.translatedRoot
  t2 := Elkies28.K28Z017.datum053.translatedRoot
  exponent := Elkies28.K28Z017.datum051.exponent
  root0 := Elkies28.K28Z017.datum051.root
  root1 := Elkies28.K28Z017.datum052.root
  root2 := Elkies28.K28Z017.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64468, by decide⟩ ⟨64469, by decide⟩ ⟨64470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144385) = [(64468, 2), (64469, 2), (64470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum051 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum052 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum053 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum051 (mem322 Elkies28.K28Z017.datum051 hm0) ⟨64468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum052 (mem322 Elkies28.K28Z017.datum052 hm1) ⟨64469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum053 (mem322 Elkies28.K28Z017.datum053 hm2) ⟨64470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144385

namespace Row144386
local instance : Fact (Nat.Prime 810209) := ⟨Elkies28.K28Z017.datum059.prime⟩
noncomputable def split : SplitData 810209 where
  t0 := Elkies28.K28Z017.datum059.translatedRoot
  t1 := Elkies28.K28Z017.datum060.translatedRoot
  t2 := Elkies28.K28Z017.datum061.translatedRoot
  exponent := Elkies28.K28Z017.datum059.exponent
  root0 := Elkies28.K28Z017.datum059.root
  root1 := Elkies28.K28Z017.datum060.root
  root2 := Elkies28.K28Z017.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64476, by decide⟩ ⟨64477, by decide⟩ ⟨64478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144386) = [(64476, 2), (64477, 2), (64478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum059 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum060 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum061 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum059 (mem322 Elkies28.K28Z017.datum059 hm0) ⟨64476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum060 (mem322 Elkies28.K28Z017.datum060 hm1) ⟨64477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum061 (mem322 Elkies28.K28Z017.datum061 hm2) ⟨64478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144386

namespace Row144387
local instance : Fact (Nat.Prime 810253) := ⟨Elkies28.K28Z017.datum063.prime⟩
noncomputable def split : SplitData 810253 where
  t0 := Elkies28.K28Z017.datum063.translatedRoot
  t1 := Elkies28.K28Z017.datum064.translatedRoot
  t2 := Elkies28.K28Z017.datum065.translatedRoot
  exponent := Elkies28.K28Z017.datum063.exponent
  root0 := Elkies28.K28Z017.datum063.root
  root1 := Elkies28.K28Z017.datum064.root
  root2 := Elkies28.K28Z017.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64480, by decide⟩ ⟨64481, by decide⟩ ⟨64482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144387) = [(64480, 2), (64481, 2), (64482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum063 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum064 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum065 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum063 (mem322 Elkies28.K28Z017.datum063 hm0) ⟨64480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum064 (mem322 Elkies28.K28Z017.datum064 hm1) ⟨64481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum065 (mem322 Elkies28.K28Z017.datum065 hm2) ⟨64482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144387

namespace Row144388
local instance : Fact (Nat.Prime 810307) := ⟨Elkies28.K28Z017.datum069.prime⟩
noncomputable def split : SplitData 810307 where
  t0 := Elkies28.K28Z017.datum069.translatedRoot
  t1 := Elkies28.K28Z017.datum070.translatedRoot
  t2 := Elkies28.K28Z017.datum071.translatedRoot
  exponent := Elkies28.K28Z017.datum069.exponent
  root0 := Elkies28.K28Z017.datum069.root
  root1 := Elkies28.K28Z017.datum070.root
  root2 := Elkies28.K28Z017.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64486, by decide⟩ ⟨64487, by decide⟩ ⟨64488, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144388) = [(64486, 2), (64487, 2), (64488, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum069 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum070 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum071 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum069 (mem322 Elkies28.K28Z017.datum069 hm0) ⟨64486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum070 (mem322 Elkies28.K28Z017.datum070 hm1) ⟨64487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum071 (mem322 Elkies28.K28Z017.datum071 hm2) ⟨64488, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144388

namespace Row144389
local instance : Fact (Nat.Prime 810427) := ⟨Elkies28.K28Z017.datum078.prime⟩
noncomputable def split : SplitData 810427 where
  t0 := Elkies28.K28Z017.datum078.translatedRoot
  t1 := Elkies28.K28Z017.datum079.translatedRoot
  t2 := Elkies28.K28Z017.datum080.translatedRoot
  exponent := Elkies28.K28Z017.datum078.exponent
  root0 := Elkies28.K28Z017.datum078.root
  root1 := Elkies28.K28Z017.datum079.root
  root2 := Elkies28.K28Z017.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64495, by decide⟩ ⟨64496, by decide⟩ ⟨64497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144389) = [(64495, 2), (64496, 2), (64497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum078 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum079 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum080 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum078 (mem322 Elkies28.K28Z017.datum078 hm0) ⟨64495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum079 (mem322 Elkies28.K28Z017.datum079 hm1) ⟨64496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum080 (mem322 Elkies28.K28Z017.datum080 hm2) ⟨64497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144389

namespace Row144390
local instance : Fact (Nat.Prime 810437) := ⟨Elkies28.K28Z017.datum081.prime⟩
noncomputable def split : SplitData 810437 where
  t0 := Elkies28.K28Z017.datum081.translatedRoot
  t1 := Elkies28.K28Z017.datum082.translatedRoot
  t2 := Elkies28.K28Z017.datum083.translatedRoot
  exponent := Elkies28.K28Z017.datum081.exponent
  root0 := Elkies28.K28Z017.datum081.root
  root1 := Elkies28.K28Z017.datum082.root
  root2 := Elkies28.K28Z017.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64498, by decide⟩ ⟨64499, by decide⟩ ⟨64500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144390) = [(64498, 2), (64499, 2), (64500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum081 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum082 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum083 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum081 (mem322 Elkies28.K28Z017.datum081 hm0) ⟨64498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum082 (mem322 Elkies28.K28Z017.datum082 hm1) ⟨64499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum083 (mem322 Elkies28.K28Z017.datum083 hm2) ⟨64500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144390

namespace Row144391
local instance : Fact (Nat.Prime 810443) := ⟨Elkies28.K28Z017.datum084.prime⟩
noncomputable def split : SplitData 810443 where
  t0 := Elkies28.K28Z017.datum084.translatedRoot
  t1 := Elkies28.K28Z017.datum085.translatedRoot
  t2 := Elkies28.K28Z017.datum086.translatedRoot
  exponent := Elkies28.K28Z017.datum084.exponent
  root0 := Elkies28.K28Z017.datum084.root
  root1 := Elkies28.K28Z017.datum085.root
  root2 := Elkies28.K28Z017.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64501, by decide⟩ ⟨64502, by decide⟩ ⟨64503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144391) = [(64501, 2), (64502, 2), (64503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum084 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum085 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum086 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum084 (mem322 Elkies28.K28Z017.datum084 hm0) ⟨64501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum085 (mem322 Elkies28.K28Z017.datum085 hm1) ⟨64502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum086 (mem322 Elkies28.K28Z017.datum086 hm2) ⟨64503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144391

namespace Row144392
local instance : Fact (Nat.Prime 810533) := ⟨Elkies28.K28Z017.datum092.prime⟩
noncomputable def split : SplitData 810533 where
  t0 := Elkies28.K28Z017.datum092.translatedRoot
  t1 := Elkies28.K28Z017.datum093.translatedRoot
  t2 := Elkies28.K28Z017.datum094.translatedRoot
  exponent := Elkies28.K28Z017.datum092.exponent
  root0 := Elkies28.K28Z017.datum092.root
  root1 := Elkies28.K28Z017.datum093.root
  root2 := Elkies28.K28Z017.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64509, by decide⟩ ⟨64510, by decide⟩ ⟨64511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144392) = [(64509, 2), (64510, 2), (64511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum092 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum093 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum094 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum092 (mem322 Elkies28.K28Z017.datum092 hm0) ⟨64509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum093 (mem322 Elkies28.K28Z017.datum093 hm1) ⟨64510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum094 (mem322 Elkies28.K28Z017.datum094 hm2) ⟨64511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144392

namespace Row144393
local instance : Fact (Nat.Prime 810541) := ⟨Elkies28.K28Z017.datum096.prime⟩
noncomputable def split : SplitData 810541 where
  t0 := Elkies28.K28Z017.datum096.translatedRoot
  t1 := Elkies28.K28Z017.datum097.translatedRoot
  t2 := Elkies28.K28Z017.datum098.translatedRoot
  exponent := Elkies28.K28Z017.datum096.exponent
  root0 := Elkies28.K28Z017.datum096.root
  root1 := Elkies28.K28Z017.datum097.root
  root2 := Elkies28.K28Z017.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64513, by decide⟩ ⟨64514, by decide⟩ ⟨64515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144393) = [(64513, 2), (64514, 2), (64515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum096 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum097 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum098 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum096 (mem322 Elkies28.K28Z017.datum096 hm0) ⟨64513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum097 (mem322 Elkies28.K28Z017.datum097 hm1) ⟨64514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum098 (mem322 Elkies28.K28Z017.datum098 hm2) ⟨64515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144393

namespace Row144394
local instance : Fact (Nat.Prime 810547) := ⟨Elkies28.K28Z017.datum099.prime⟩
noncomputable def split : SplitData 810547 where
  t0 := Elkies28.K28Z017.datum099.translatedRoot
  t1 := Elkies28.K28Z017.datum100.translatedRoot
  t2 := Elkies28.K28Z017.datum101.translatedRoot
  exponent := Elkies28.K28Z017.datum099.exponent
  root0 := Elkies28.K28Z017.datum099.root
  root1 := Elkies28.K28Z017.datum100.root
  root2 := Elkies28.K28Z017.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64516, by decide⟩ ⟨64517, by decide⟩ ⟨64518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144394) = [(64516, 2), (64517, 2), (64518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum099 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum100 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum101 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum099 (mem322 Elkies28.K28Z017.datum099 hm0) ⟨64516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum100 (mem322 Elkies28.K28Z017.datum100 hm1) ⟨64517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum101 (mem322 Elkies28.K28Z017.datum101 hm2) ⟨64518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144394

namespace Row144395
local instance : Fact (Nat.Prime 810697) := ⟨Elkies28.K28Z017.datum110.prime⟩
noncomputable def split : SplitData 810697 where
  t0 := Elkies28.K28Z017.datum110.translatedRoot
  t1 := Elkies28.K28Z017.datum111.translatedRoot
  t2 := Elkies28.K28Z017.datum112.translatedRoot
  exponent := Elkies28.K28Z017.datum110.exponent
  root0 := Elkies28.K28Z017.datum110.root
  root1 := Elkies28.K28Z017.datum111.root
  root2 := Elkies28.K28Z017.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64527, by decide⟩ ⟨64528, by decide⟩ ⟨64529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144395) = [(64527, 2), (64528, 2), (64529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum110 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum111 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum112 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum110 (mem322 Elkies28.K28Z017.datum110 hm0) ⟨64527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum111 (mem322 Elkies28.K28Z017.datum111 hm1) ⟨64528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum112 (mem322 Elkies28.K28Z017.datum112 hm2) ⟨64529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144395

namespace Row144396
local instance : Fact (Nat.Prime 810737) := ⟨Elkies28.K28Z017.datum113.prime⟩
noncomputable def split : SplitData 810737 where
  t0 := Elkies28.K28Z017.datum113.translatedRoot
  t1 := Elkies28.K28Z017.datum114.translatedRoot
  t2 := Elkies28.K28Z017.datum115.translatedRoot
  exponent := Elkies28.K28Z017.datum113.exponent
  root0 := Elkies28.K28Z017.datum113.root
  root1 := Elkies28.K28Z017.datum114.root
  root2 := Elkies28.K28Z017.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64530, by decide⟩ ⟨64531, by decide⟩ ⟨64532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144396) = [(64530, 2), (64531, 2), (64532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum113 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum114 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum115 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum113 (mem322 Elkies28.K28Z017.datum113 hm0) ⟨64530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum114 (mem322 Elkies28.K28Z017.datum114 hm1) ⟨64531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum115 (mem322 Elkies28.K28Z017.datum115 hm2) ⟨64532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144396

namespace Row144397
local instance : Fact (Nat.Prime 810809) := ⟨Elkies28.K28Z017.datum118.prime⟩
noncomputable def split : SplitData 810809 where
  t0 := Elkies28.K28Z017.datum118.translatedRoot
  t1 := Elkies28.K28Z017.datum119.translatedRoot
  t2 := Elkies28.K28Z017.datum120.translatedRoot
  exponent := Elkies28.K28Z017.datum118.exponent
  root0 := Elkies28.K28Z017.datum118.root
  root1 := Elkies28.K28Z017.datum119.root
  root2 := Elkies28.K28Z017.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64535, by decide⟩ ⟨64536, by decide⟩ ⟨64537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144397) = [(64535, 2), (64536, 2), (64537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum118 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum119 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum120 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum118 (mem322 Elkies28.K28Z017.datum118 hm0) ⟨64535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum119 (mem322 Elkies28.K28Z017.datum119 hm1) ⟨64536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum120 (mem322 Elkies28.K28Z017.datum120 hm2) ⟨64537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144397

namespace Row144398
local instance : Fact (Nat.Prime 810871) := ⟨Elkies28.K28Z017.datum122.prime⟩
noncomputable def split : SplitData 810871 where
  t0 := Elkies28.K28Z017.datum122.translatedRoot
  t1 := Elkies28.K28Z017.datum123.translatedRoot
  t2 := Elkies28.K28Z017.datum124.translatedRoot
  exponent := Elkies28.K28Z017.datum122.exponent
  root0 := Elkies28.K28Z017.datum122.root
  root1 := Elkies28.K28Z017.datum123.root
  root2 := Elkies28.K28Z017.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64539, by decide⟩ ⟨64540, by decide⟩ ⟨64541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144398) = [(64539, 2), (64540, 2), (64541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum122 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum123 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum124 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum122 (mem322 Elkies28.K28Z017.datum122 hm0) ⟨64539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum123 (mem322 Elkies28.K28Z017.datum123 hm1) ⟨64540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum124 (mem322 Elkies28.K28Z017.datum124 hm2) ⟨64541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144398

namespace Row144399
local instance : Fact (Nat.Prime 810907) := ⟨Elkies28.K28Z017.datum126.prime⟩
noncomputable def split : SplitData 810907 where
  t0 := Elkies28.K28Z017.datum126.translatedRoot
  t1 := Elkies28.K28Z017.datum127.translatedRoot
  t2 := Elkies28.K28Z017.datum128.translatedRoot
  exponent := Elkies28.K28Z017.datum126.exponent
  root0 := Elkies28.K28Z017.datum126.root
  root1 := Elkies28.K28Z017.datum127.root
  root2 := Elkies28.K28Z017.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64543, by decide⟩ ⟨64544, by decide⟩ ⟨64545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144399) = [(64543, 2), (64544, 2), (64545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum126 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum127 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum128 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum126 (mem322 Elkies28.K28Z017.datum126 hm0) ⟨64543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum127 (mem322 Elkies28.K28Z017.datum127 hm1) ⟨64544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum128 (mem322 Elkies28.K28Z017.datum128 hm2) ⟨64545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144399

namespace Row144400
local instance : Fact (Nat.Prime 810941) := ⟨Elkies28.K28Z017.datum129.prime⟩
noncomputable def split : SplitData 810941 where
  t0 := Elkies28.K28Z017.datum129.translatedRoot
  t1 := Elkies28.K28Z017.datum130.translatedRoot
  t2 := Elkies28.K28Z017.datum131.translatedRoot
  exponent := Elkies28.K28Z017.datum129.exponent
  root0 := Elkies28.K28Z017.datum129.root
  root1 := Elkies28.K28Z017.datum130.root
  root2 := Elkies28.K28Z017.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64546, by decide⟩ ⟨64547, by decide⟩ ⟨64548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144400) = [(64546, 2), (64547, 2), (64548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum129 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum130 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum131 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum129 (mem322 Elkies28.K28Z017.datum129 hm0) ⟨64546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum130 (mem322 Elkies28.K28Z017.datum130 hm1) ⟨64547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum131 (mem322 Elkies28.K28Z017.datum131 hm2) ⟨64548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144400

namespace Row144401
local instance : Fact (Nat.Prime 811081) := ⟨Elkies28.K28Z017.datum138.prime⟩
noncomputable def split : SplitData 811081 where
  t0 := Elkies28.K28Z017.datum138.translatedRoot
  t1 := Elkies28.K28Z017.datum139.translatedRoot
  t2 := Elkies28.K28Z017.datum140.translatedRoot
  exponent := Elkies28.K28Z017.datum138.exponent
  root0 := Elkies28.K28Z017.datum138.root
  root1 := Elkies28.K28Z017.datum139.root
  root2 := Elkies28.K28Z017.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64555, by decide⟩ ⟨64556, by decide⟩ ⟨64557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144401) = [(64555, 2), (64556, 2), (64557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum138 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum139 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum140 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum138 (mem322 Elkies28.K28Z017.datum138 hm0) ⟨64555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum139 (mem322 Elkies28.K28Z017.datum139 hm1) ⟨64556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum140 (mem322 Elkies28.K28Z017.datum140 hm2) ⟨64557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144401

namespace Row144402
local instance : Fact (Nat.Prime 811163) := ⟨Elkies28.K28Z017.datum145.prime⟩
noncomputable def split : SplitData 811163 where
  t0 := Elkies28.K28Z017.datum145.translatedRoot
  t1 := Elkies28.K28Z017.datum146.translatedRoot
  t2 := Elkies28.K28Z017.datum147.translatedRoot
  exponent := Elkies28.K28Z017.datum145.exponent
  root0 := Elkies28.K28Z017.datum145.root
  root1 := Elkies28.K28Z017.datum146.root
  root2 := Elkies28.K28Z017.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64562, by decide⟩ ⟨64563, by decide⟩ ⟨64564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144402) = [(64562, 2), (64563, 2), (64564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum145 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum146 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum147 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum145 (mem322 Elkies28.K28Z017.datum145 hm0) ⟨64562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum146 (mem322 Elkies28.K28Z017.datum146 hm1) ⟨64563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum147 (mem322 Elkies28.K28Z017.datum147 hm2) ⟨64564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144402

namespace Row144403
local instance : Fact (Nat.Prime 811493) := ⟨Elkies28.K28Z017.datum162.prime⟩
noncomputable def split : SplitData 811493 where
  t0 := Elkies28.K28Z017.datum162.translatedRoot
  t1 := Elkies28.K28Z017.datum163.translatedRoot
  t2 := Elkies28.K28Z017.datum164.translatedRoot
  exponent := Elkies28.K28Z017.datum162.exponent
  root0 := Elkies28.K28Z017.datum162.root
  root1 := Elkies28.K28Z017.datum163.root
  root2 := Elkies28.K28Z017.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64579, by decide⟩ ⟨64580, by decide⟩ ⟨64581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144403) = [(64579, 2), (64580, 2), (64581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum162 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum163 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum164 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum162 (mem322 Elkies28.K28Z017.datum162 hm0) ⟨64579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum163 (mem322 Elkies28.K28Z017.datum163 hm1) ⟨64580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum164 (mem322 Elkies28.K28Z017.datum164 hm2) ⟨64581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144403

namespace Row144404
local instance : Fact (Nat.Prime 811553) := ⟨Elkies28.K28Z017.datum167.prime⟩
noncomputable def split : SplitData 811553 where
  t0 := Elkies28.K28Z017.datum167.translatedRoot
  t1 := Elkies28.K28Z017.datum168.translatedRoot
  t2 := Elkies28.K28Z017.datum169.translatedRoot
  exponent := Elkies28.K28Z017.datum167.exponent
  root0 := Elkies28.K28Z017.datum167.root
  root1 := Elkies28.K28Z017.datum168.root
  root2 := Elkies28.K28Z017.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64584, by decide⟩ ⟨64585, by decide⟩ ⟨64586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144404) = [(64584, 2), (64585, 2), (64586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum167 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum168 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum169 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum167 (mem322 Elkies28.K28Z017.datum167 hm0) ⟨64584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum168 (mem322 Elkies28.K28Z017.datum168 hm1) ⟨64585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum169 (mem322 Elkies28.K28Z017.datum169 hm2) ⟨64586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144404

namespace Row144405
local instance : Fact (Nat.Prime 811703) := ⟨Elkies28.K28Z017.datum176.prime⟩
noncomputable def split : SplitData 811703 where
  t0 := Elkies28.K28Z017.datum176.translatedRoot
  t1 := Elkies28.K28Z017.datum177.translatedRoot
  t2 := Elkies28.K28Z017.datum178.translatedRoot
  exponent := Elkies28.K28Z017.datum176.exponent
  root0 := Elkies28.K28Z017.datum176.root
  root1 := Elkies28.K28Z017.datum177.root
  root2 := Elkies28.K28Z017.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64593, by decide⟩ ⟨64594, by decide⟩ ⟨64595, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144405) = [(64593, 2), (64594, 2), (64595, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum176 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum177 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum178 ∈ Elkies28.K28C322.rawData := by simp [Elkies28.K28C322.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum176 (mem322 Elkies28.K28Z017.datum176 hm0) ⟨64593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum177 (mem322 Elkies28.K28Z017.datum177 hm1) ⟨64594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum178 (mem322 Elkies28.K28Z017.datum178 hm2) ⟨64595, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144405

namespace Row144406
local instance : Fact (Nat.Prime 811861) := ⟨Elkies28.K28Z017.datum184.prime⟩
noncomputable def split : SplitData 811861 where
  t0 := Elkies28.K28Z017.datum184.translatedRoot
  t1 := Elkies28.K28Z017.datum185.translatedRoot
  t2 := Elkies28.K28Z017.datum186.translatedRoot
  exponent := Elkies28.K28Z017.datum184.exponent
  root0 := Elkies28.K28Z017.datum184.root
  root1 := Elkies28.K28Z017.datum185.root
  root2 := Elkies28.K28Z017.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64601, by decide⟩ ⟨64602, by decide⟩ ⟨64603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144406) = [(64601, 2), (64602, 2), (64603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum184 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum185 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum186 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum184 (mem323 Elkies28.K28Z017.datum184 hm0) ⟨64601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum185 (mem323 Elkies28.K28Z017.datum185 hm1) ⟨64602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum186 (mem323 Elkies28.K28Z017.datum186 hm2) ⟨64603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144406

namespace Row144407
local instance : Fact (Nat.Prime 811957) := ⟨Elkies28.K28Z017.datum188.prime⟩
noncomputable def split : SplitData 811957 where
  t0 := Elkies28.K28Z017.datum188.translatedRoot
  t1 := Elkies28.K28Z017.datum189.translatedRoot
  t2 := Elkies28.K28Z017.datum190.translatedRoot
  exponent := Elkies28.K28Z017.datum188.exponent
  root0 := Elkies28.K28Z017.datum188.root
  root1 := Elkies28.K28Z017.datum189.root
  root2 := Elkies28.K28Z017.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64605, by decide⟩ ⟨64606, by decide⟩ ⟨64607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144407) = [(64605, 2), (64606, 2), (64607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum188 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum189 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum190 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum188 (mem323 Elkies28.K28Z017.datum188 hm0) ⟨64605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum189 (mem323 Elkies28.K28Z017.datum189 hm1) ⟨64606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum190 (mem323 Elkies28.K28Z017.datum190 hm2) ⟨64607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144407

namespace Row144408
local instance : Fact (Nat.Prime 811981) := ⟨Elkies28.K28Z017.datum192.prime⟩
noncomputable def split : SplitData 811981 where
  t0 := Elkies28.K28Z017.datum192.translatedRoot
  t1 := Elkies28.K28Z017.datum193.translatedRoot
  t2 := Elkies28.K28Z017.datum194.translatedRoot
  exponent := Elkies28.K28Z017.datum192.exponent
  root0 := Elkies28.K28Z017.datum192.root
  root1 := Elkies28.K28Z017.datum193.root
  root2 := Elkies28.K28Z017.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64609, by decide⟩ ⟨64610, by decide⟩ ⟨64611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144408) = [(64609, 2), (64610, 2), (64611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum192 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum193 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum194 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum192 (mem323 Elkies28.K28Z017.datum192 hm0) ⟨64609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum193 (mem323 Elkies28.K28Z017.datum193 hm1) ⟨64610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum194 (mem323 Elkies28.K28Z017.datum194 hm2) ⟨64611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144408

namespace Row144409
local instance : Fact (Nat.Prime 812051) := ⟨Elkies28.K28Z017.datum198.prime⟩
noncomputable def split : SplitData 812051 where
  t0 := Elkies28.K28Z017.datum198.translatedRoot
  t1 := Elkies28.K28Z017.datum199.translatedRoot
  t2 := Elkies28.K28Z017.datum200.translatedRoot
  exponent := Elkies28.K28Z017.datum198.exponent
  root0 := Elkies28.K28Z017.datum198.root
  root1 := Elkies28.K28Z017.datum199.root
  root2 := Elkies28.K28Z017.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64615, by decide⟩ ⟨64616, by decide⟩ ⟨64617, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144409) = [(64615, 2), (64616, 2), (64617, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum198 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum199 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum200 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum198 (mem323 Elkies28.K28Z017.datum198 hm0) ⟨64615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum199 (mem323 Elkies28.K28Z017.datum199 hm1) ⟨64616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum200 (mem323 Elkies28.K28Z017.datum200 hm2) ⟨64617, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144409

namespace Row144410
local instance : Fact (Nat.Prime 812309) := ⟨Elkies28.K28Z017.datum213.prime⟩
noncomputable def split : SplitData 812309 where
  t0 := Elkies28.K28Z017.datum213.translatedRoot
  t1 := Elkies28.K28Z017.datum214.translatedRoot
  t2 := Elkies28.K28Z017.datum215.translatedRoot
  exponent := Elkies28.K28Z017.datum213.exponent
  root0 := Elkies28.K28Z017.datum213.root
  root1 := Elkies28.K28Z017.datum214.root
  root2 := Elkies28.K28Z017.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64630, by decide⟩ ⟨64631, by decide⟩ ⟨64632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144410) = [(64630, 2), (64631, 2), (64632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum213 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum214 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum215 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum213 (mem323 Elkies28.K28Z017.datum213 hm0) ⟨64630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum214 (mem323 Elkies28.K28Z017.datum214 hm1) ⟨64631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum215 (mem323 Elkies28.K28Z017.datum215 hm2) ⟨64632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144410

namespace Row144411
local instance : Fact (Nat.Prime 812353) := ⟨Elkies28.K28Z017.datum218.prime⟩
noncomputable def split : SplitData 812353 where
  t0 := Elkies28.K28Z017.datum218.translatedRoot
  t1 := Elkies28.K28Z017.datum219.translatedRoot
  t2 := Elkies28.K28Z017.datum220.translatedRoot
  exponent := Elkies28.K28Z017.datum218.exponent
  root0 := Elkies28.K28Z017.datum218.root
  root1 := Elkies28.K28Z017.datum219.root
  root2 := Elkies28.K28Z017.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64635, by decide⟩ ⟨64636, by decide⟩ ⟨64637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144411) = [(64635, 2), (64636, 2), (64637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum218 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum219 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum220 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum218 (mem323 Elkies28.K28Z017.datum218 hm0) ⟨64635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum219 (mem323 Elkies28.K28Z017.datum219 hm1) ⟨64636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum220 (mem323 Elkies28.K28Z017.datum220 hm2) ⟨64637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144411

namespace Row144412
local instance : Fact (Nat.Prime 812387) := ⟨Elkies28.K28Z017.datum223.prime⟩
noncomputable def split : SplitData 812387 where
  t0 := Elkies28.K28Z017.datum223.translatedRoot
  t1 := Elkies28.K28Z017.datum224.translatedRoot
  t2 := Elkies28.K28Z017.datum225.translatedRoot
  exponent := Elkies28.K28Z017.datum223.exponent
  root0 := Elkies28.K28Z017.datum223.root
  root1 := Elkies28.K28Z017.datum224.root
  root2 := Elkies28.K28Z017.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64640, by decide⟩ ⟨64641, by decide⟩ ⟨64642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144412) = [(64640, 2), (64641, 2), (64642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum223 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum224 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum225 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum223 (mem323 Elkies28.K28Z017.datum223 hm0) ⟨64640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum224 (mem323 Elkies28.K28Z017.datum224 hm1) ⟨64641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum225 (mem323 Elkies28.K28Z017.datum225 hm2) ⟨64642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144412

namespace Row144413
local instance : Fact (Nat.Prime 812501) := ⟨Elkies28.K28Z017.datum230.prime⟩
noncomputable def split : SplitData 812501 where
  t0 := Elkies28.K28Z017.datum230.translatedRoot
  t1 := Elkies28.K28Z017.datum231.translatedRoot
  t2 := Elkies28.K28Z017.datum232.translatedRoot
  exponent := Elkies28.K28Z017.datum230.exponent
  root0 := Elkies28.K28Z017.datum230.root
  root1 := Elkies28.K28Z017.datum231.root
  root2 := Elkies28.K28Z017.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64647, by decide⟩ ⟨64648, by decide⟩ ⟨64649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144413) = [(64647, 2), (64648, 2), (64649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum230 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum231 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum232 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum230 (mem323 Elkies28.K28Z017.datum230 hm0) ⟨64647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum231 (mem323 Elkies28.K28Z017.datum231 hm1) ⟨64648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum232 (mem323 Elkies28.K28Z017.datum232 hm2) ⟨64649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144413

namespace Row144414
local instance : Fact (Nat.Prime 812633) := ⟨Elkies28.K28Z017.datum236.prime⟩
noncomputable def split : SplitData 812633 where
  t0 := Elkies28.K28Z017.datum236.translatedRoot
  t1 := Elkies28.K28Z017.datum237.translatedRoot
  t2 := Elkies28.K28Z017.datum238.translatedRoot
  exponent := Elkies28.K28Z017.datum236.exponent
  root0 := Elkies28.K28Z017.datum236.root
  root1 := Elkies28.K28Z017.datum237.root
  root2 := Elkies28.K28Z017.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64653, by decide⟩ ⟨64654, by decide⟩ ⟨64655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144414) = [(64653, 2), (64654, 2), (64655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum236 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum237 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum238 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum236 (mem323 Elkies28.K28Z017.datum236 hm0) ⟨64653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum237 (mem323 Elkies28.K28Z017.datum237 hm1) ⟨64654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum238 (mem323 Elkies28.K28Z017.datum238 hm2) ⟨64655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144414

namespace Row144415
local instance : Fact (Nat.Prime 812711) := ⟨Elkies28.K28Z017.datum244.prime⟩
noncomputable def split : SplitData 812711 where
  t0 := Elkies28.K28Z017.datum244.translatedRoot
  t1 := Elkies28.K28Z017.datum245.translatedRoot
  t2 := Elkies28.K28Z017.datum246.translatedRoot
  exponent := Elkies28.K28Z017.datum244.exponent
  root0 := Elkies28.K28Z017.datum244.root
  root1 := Elkies28.K28Z017.datum245.root
  root2 := Elkies28.K28Z017.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64661, by decide⟩ ⟨64662, by decide⟩ ⟨64663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144415) = [(64661, 2), (64662, 2), (64663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum244 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum245 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum246 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum244 (mem323 Elkies28.K28Z017.datum244 hm0) ⟨64661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum245 (mem323 Elkies28.K28Z017.datum245 hm1) ⟨64662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum246 (mem323 Elkies28.K28Z017.datum246 hm2) ⟨64663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144415

namespace Row144416
local instance : Fact (Nat.Prime 812807) := ⟨Elkies28.K28Z017.datum250.prime⟩
noncomputable def split : SplitData 812807 where
  t0 := Elkies28.K28Z017.datum250.translatedRoot
  t1 := Elkies28.K28Z017.datum251.translatedRoot
  t2 := Elkies28.K28Z017.datum252.translatedRoot
  exponent := Elkies28.K28Z017.datum250.exponent
  root0 := Elkies28.K28Z017.datum250.root
  root1 := Elkies28.K28Z017.datum251.root
  root2 := Elkies28.K28Z017.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64667, by decide⟩ ⟨64668, by decide⟩ ⟨64669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144416) = [(64667, 2), (64668, 2), (64669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum250 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum251 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum252 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum250 (mem323 Elkies28.K28Z017.datum250 hm0) ⟨64667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum251 (mem323 Elkies28.K28Z017.datum251 hm1) ⟨64668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum252 (mem323 Elkies28.K28Z017.datum252 hm2) ⟨64669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144416

namespace Row144417
local instance : Fact (Nat.Prime 812921) := ⟨Elkies28.K28Z017.datum254.prime⟩
noncomputable def split : SplitData 812921 where
  t0 := Elkies28.K28Z017.datum254.translatedRoot
  t1 := Elkies28.K28Z017.datum255.translatedRoot
  t2 := Elkies28.K28Z017.datum256.translatedRoot
  exponent := Elkies28.K28Z017.datum254.exponent
  root0 := Elkies28.K28Z017.datum254.root
  root1 := Elkies28.K28Z017.datum255.root
  root2 := Elkies28.K28Z017.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64671, by decide⟩ ⟨64672, by decide⟩ ⟨64673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144417) = [(64671, 2), (64672, 2), (64673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum254 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum255 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum256 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum254 (mem323 Elkies28.K28Z017.datum254 hm0) ⟨64671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum255 (mem323 Elkies28.K28Z017.datum255 hm1) ⟨64672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum256 (mem323 Elkies28.K28Z017.datum256 hm2) ⟨64673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144417

namespace Row144418
local instance : Fact (Nat.Prime 813091) := ⟨Elkies28.K28Z017.datum264.prime⟩
noncomputable def split : SplitData 813091 where
  t0 := Elkies28.K28Z017.datum264.translatedRoot
  t1 := Elkies28.K28Z017.datum265.translatedRoot
  t2 := Elkies28.K28Z017.datum266.translatedRoot
  exponent := Elkies28.K28Z017.datum264.exponent
  root0 := Elkies28.K28Z017.datum264.root
  root1 := Elkies28.K28Z017.datum265.root
  root2 := Elkies28.K28Z017.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64681, by decide⟩ ⟨64682, by decide⟩ ⟨64683, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144418) = [(64681, 2), (64682, 2), (64683, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum264 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum265 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum266 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum264 (mem323 Elkies28.K28Z017.datum264 hm0) ⟨64681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum265 (mem323 Elkies28.K28Z017.datum265 hm1) ⟨64682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum266 (mem323 Elkies28.K28Z017.datum266 hm2) ⟨64683, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144418

namespace Row144419
local instance : Fact (Nat.Prime 813287) := ⟨Elkies28.K28Z017.datum278.prime⟩
noncomputable def split : SplitData 813287 where
  t0 := Elkies28.K28Z017.datum278.translatedRoot
  t1 := Elkies28.K28Z017.datum279.translatedRoot
  t2 := Elkies28.K28Z017.datum280.translatedRoot
  exponent := Elkies28.K28Z017.datum278.exponent
  root0 := Elkies28.K28Z017.datum278.root
  root1 := Elkies28.K28Z017.datum279.root
  root2 := Elkies28.K28Z017.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64695, by decide⟩ ⟨64696, by decide⟩ ⟨64697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144419) = [(64695, 2), (64696, 2), (64697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum278 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum279 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum280 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum278 (mem323 Elkies28.K28Z017.datum278 hm0) ⟨64695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum279 (mem323 Elkies28.K28Z017.datum279 hm1) ⟨64696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum280 (mem323 Elkies28.K28Z017.datum280 hm2) ⟨64697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144419

namespace Row144420
local instance : Fact (Nat.Prime 813401) := ⟨Elkies28.K28Z017.datum283.prime⟩
noncomputable def split : SplitData 813401 where
  t0 := Elkies28.K28Z017.datum283.translatedRoot
  t1 := Elkies28.K28Z017.datum284.translatedRoot
  t2 := Elkies28.K28Z017.datum285.translatedRoot
  exponent := Elkies28.K28Z017.datum283.exponent
  root0 := Elkies28.K28Z017.datum283.root
  root1 := Elkies28.K28Z017.datum284.root
  root2 := Elkies28.K28Z017.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64700, by decide⟩ ⟨64701, by decide⟩ ⟨64702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144420) = [(64700, 2), (64701, 2), (64702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum283 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum284 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum285 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum283 (mem323 Elkies28.K28Z017.datum283 hm0) ⟨64700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum284 (mem323 Elkies28.K28Z017.datum284 hm1) ⟨64701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum285 (mem323 Elkies28.K28Z017.datum285 hm2) ⟨64702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144420

namespace Row144421
local instance : Fact (Nat.Prime 813541) := ⟨Elkies28.K28Z017.datum290.prime⟩
noncomputable def split : SplitData 813541 where
  t0 := Elkies28.K28Z017.datum290.translatedRoot
  t1 := Elkies28.K28Z017.datum291.translatedRoot
  t2 := Elkies28.K28Z017.datum292.translatedRoot
  exponent := Elkies28.K28Z017.datum290.exponent
  root0 := Elkies28.K28Z017.datum290.root
  root1 := Elkies28.K28Z017.datum291.root
  root2 := Elkies28.K28Z017.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64707, by decide⟩ ⟨64708, by decide⟩ ⟨64709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144421) = [(64707, 2), (64708, 2), (64709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum290 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum291 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum292 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum290 (mem323 Elkies28.K28Z017.datum290 hm0) ⟨64707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum291 (mem323 Elkies28.K28Z017.datum291 hm1) ⟨64708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum292 (mem323 Elkies28.K28Z017.datum292 hm2) ⟨64709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144421

namespace Row144422
local instance : Fact (Nat.Prime 813721) := ⟨Elkies28.K28Z017.datum300.prime⟩
noncomputable def split : SplitData 813721 where
  t0 := Elkies28.K28Z017.datum300.translatedRoot
  t1 := Elkies28.K28Z017.datum301.translatedRoot
  t2 := Elkies28.K28Z017.datum302.translatedRoot
  exponent := Elkies28.K28Z017.datum300.exponent
  root0 := Elkies28.K28Z017.datum300.root
  root1 := Elkies28.K28Z017.datum301.root
  root2 := Elkies28.K28Z017.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64717, by decide⟩ ⟨64718, by decide⟩ ⟨64719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144422) = [(64717, 2), (64718, 2), (64719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum300 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum301 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum302 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum300 (mem323 Elkies28.K28Z017.datum300 hm0) ⟨64717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum301 (mem323 Elkies28.K28Z017.datum301 hm1) ⟨64718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum302 (mem323 Elkies28.K28Z017.datum302 hm2) ⟨64719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144422

namespace Row144423
local instance : Fact (Nat.Prime 813833) := ⟨Elkies28.K28Z017.datum307.prime⟩
noncomputable def split : SplitData 813833 where
  t0 := Elkies28.K28Z017.datum307.translatedRoot
  t1 := Elkies28.K28Z017.datum308.translatedRoot
  t2 := Elkies28.K28Z017.datum309.translatedRoot
  exponent := Elkies28.K28Z017.datum307.exponent
  root0 := Elkies28.K28Z017.datum307.root
  root1 := Elkies28.K28Z017.datum308.root
  root2 := Elkies28.K28Z017.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64724, by decide⟩ ⟨64725, by decide⟩ ⟨64726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144423) = [(64724, 2), (64725, 2), (64726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum307 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum308 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum309 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum307 (mem323 Elkies28.K28Z017.datum307 hm0) ⟨64724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum308 (mem323 Elkies28.K28Z017.datum308 hm1) ⟨64725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum309 (mem323 Elkies28.K28Z017.datum309 hm2) ⟨64726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144423

namespace Row144424
local instance : Fact (Nat.Prime 813847) := ⟨Elkies28.K28Z017.datum310.prime⟩
noncomputable def split : SplitData 813847 where
  t0 := Elkies28.K28Z017.datum310.translatedRoot
  t1 := Elkies28.K28Z017.datum311.translatedRoot
  t2 := Elkies28.K28Z017.datum312.translatedRoot
  exponent := Elkies28.K28Z017.datum310.exponent
  root0 := Elkies28.K28Z017.datum310.root
  root1 := Elkies28.K28Z017.datum311.root
  root2 := Elkies28.K28Z017.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64727, by decide⟩ ⟨64728, by decide⟩ ⟨64729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144424) = [(64727, 2), (64728, 2), (64729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum310 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum311 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum312 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum310 (mem323 Elkies28.K28Z017.datum310 hm0) ⟨64727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum311 (mem323 Elkies28.K28Z017.datum311 hm1) ⟨64728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum312 (mem323 Elkies28.K28Z017.datum312 hm2) ⟨64729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144424

namespace Row144425
local instance : Fact (Nat.Prime 813863) := ⟨Elkies28.K28Z017.datum313.prime⟩
noncomputable def split : SplitData 813863 where
  t0 := Elkies28.K28Z017.datum313.translatedRoot
  t1 := Elkies28.K28Z017.datum314.translatedRoot
  t2 := Elkies28.K28Z017.datum315.translatedRoot
  exponent := Elkies28.K28Z017.datum313.exponent
  root0 := Elkies28.K28Z017.datum313.root
  root1 := Elkies28.K28Z017.datum314.root
  root2 := Elkies28.K28Z017.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64730, by decide⟩ ⟨64731, by decide⟩ ⟨64732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144425) = [(64730, 2), (64731, 2), (64732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum313 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum314 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum315 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum313 (mem323 Elkies28.K28Z017.datum313 hm0) ⟨64730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum314 (mem323 Elkies28.K28Z017.datum314 hm1) ⟨64731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum315 (mem323 Elkies28.K28Z017.datum315 hm2) ⟨64732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144425

namespace Row144426
local instance : Fact (Nat.Prime 813931) := ⟨Elkies28.K28Z017.datum318.prime⟩
noncomputable def split : SplitData 813931 where
  t0 := Elkies28.K28Z017.datum318.translatedRoot
  t1 := Elkies28.K28Z017.datum319.translatedRoot
  t2 := Elkies28.K28Z017.datum320.translatedRoot
  exponent := Elkies28.K28Z017.datum318.exponent
  root0 := Elkies28.K28Z017.datum318.root
  root1 := Elkies28.K28Z017.datum319.root
  root2 := Elkies28.K28Z017.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64735, by decide⟩ ⟨64736, by decide⟩ ⟨64737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144426) = [(64735, 2), (64736, 2), (64737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum318 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum319 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum320 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum318 (mem323 Elkies28.K28Z017.datum318 hm0) ⟨64735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum319 (mem323 Elkies28.K28Z017.datum319 hm1) ⟨64736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum320 (mem323 Elkies28.K28Z017.datum320 hm2) ⟨64737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144426

namespace Row144427
local instance : Fact (Nat.Prime 814013) := ⟨Elkies28.K28Z017.datum324.prime⟩
noncomputable def split : SplitData 814013 where
  t0 := Elkies28.K28Z017.datum324.translatedRoot
  t1 := Elkies28.K28Z017.datum325.translatedRoot
  t2 := Elkies28.K28Z017.datum326.translatedRoot
  exponent := Elkies28.K28Z017.datum324.exponent
  root0 := Elkies28.K28Z017.datum324.root
  root1 := Elkies28.K28Z017.datum325.root
  root2 := Elkies28.K28Z017.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64741, by decide⟩ ⟨64742, by decide⟩ ⟨64743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144427) = [(64741, 2), (64742, 2), (64743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum324 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum325 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum326 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum324 (mem323 Elkies28.K28Z017.datum324 hm0) ⟨64741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum325 (mem323 Elkies28.K28Z017.datum325 hm1) ⟨64742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum326 (mem323 Elkies28.K28Z017.datum326 hm2) ⟨64743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144427

namespace Row144428
local instance : Fact (Nat.Prime 814213) := ⟨Elkies28.K28Z017.datum338.prime⟩
noncomputable def split : SplitData 814213 where
  t0 := Elkies28.K28Z017.datum338.translatedRoot
  t1 := Elkies28.K28Z017.datum339.translatedRoot
  t2 := Elkies28.K28Z017.datum340.translatedRoot
  exponent := Elkies28.K28Z017.datum338.exponent
  root0 := Elkies28.K28Z017.datum338.root
  root1 := Elkies28.K28Z017.datum339.root
  root2 := Elkies28.K28Z017.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64755, by decide⟩ ⟨64756, by decide⟩ ⟨64757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144428) = [(64755, 2), (64756, 2), (64757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum338 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum339 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum340 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum338 (mem323 Elkies28.K28Z017.datum338 hm0) ⟨64755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum339 (mem323 Elkies28.K28Z017.datum339 hm1) ⟨64756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum340 (mem323 Elkies28.K28Z017.datum340 hm2) ⟨64757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144428

namespace Row144429
local instance : Fact (Nat.Prime 814399) := ⟨Elkies28.K28Z017.datum347.prime⟩
noncomputable def split : SplitData 814399 where
  t0 := Elkies28.K28Z017.datum347.translatedRoot
  t1 := Elkies28.K28Z017.datum348.translatedRoot
  t2 := Elkies28.K28Z017.datum349.translatedRoot
  exponent := Elkies28.K28Z017.datum347.exponent
  root0 := Elkies28.K28Z017.datum347.root
  root1 := Elkies28.K28Z017.datum348.root
  root2 := Elkies28.K28Z017.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64764, by decide⟩ ⟨64765, by decide⟩ ⟨64766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144429) = [(64764, 2), (64765, 2), (64766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum347 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum348 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum349 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum347 (mem323 Elkies28.K28Z017.datum347 hm0) ⟨64764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum348 (mem323 Elkies28.K28Z017.datum348 hm1) ⟨64765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum349 (mem323 Elkies28.K28Z017.datum349 hm2) ⟨64766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144429

namespace Row144430
local instance : Fact (Nat.Prime 814631) := ⟨Elkies28.K28Z017.datum363.prime⟩
noncomputable def split : SplitData 814631 where
  t0 := Elkies28.K28Z017.datum363.translatedRoot
  t1 := Elkies28.K28Z017.datum364.translatedRoot
  t2 := Elkies28.K28Z017.datum365.translatedRoot
  exponent := Elkies28.K28Z017.datum363.exponent
  root0 := Elkies28.K28Z017.datum363.root
  root1 := Elkies28.K28Z017.datum364.root
  root2 := Elkies28.K28Z017.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64780, by decide⟩ ⟨64781, by decide⟩ ⟨64782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144430) = [(64780, 2), (64781, 2), (64782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum363 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum364 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum365 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum363 (mem323 Elkies28.K28Z017.datum363 hm0) ⟨64780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum364 (mem323 Elkies28.K28Z017.datum364 hm1) ⟨64781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum365 (mem323 Elkies28.K28Z017.datum365 hm2) ⟨64782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144430

namespace Row144431
local instance : Fact (Nat.Prime 814741) := ⟨Elkies28.K28Z017.datum371.prime⟩
noncomputable def split : SplitData 814741 where
  t0 := Elkies28.K28Z017.datum371.translatedRoot
  t1 := Elkies28.K28Z017.datum372.translatedRoot
  t2 := Elkies28.K28Z017.datum373.translatedRoot
  exponent := Elkies28.K28Z017.datum371.exponent
  root0 := Elkies28.K28Z017.datum371.root
  root1 := Elkies28.K28Z017.datum372.root
  root2 := Elkies28.K28Z017.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64788, by decide⟩ ⟨64789, by decide⟩ ⟨64790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144431) = [(64788, 2), (64789, 2), (64790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum371 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum372 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum373 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum371 (mem323 Elkies28.K28Z017.datum371 hm0) ⟨64788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum372 (mem323 Elkies28.K28Z017.datum372 hm1) ⟨64789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum373 (mem323 Elkies28.K28Z017.datum373 hm2) ⟨64790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144431

namespace Row144432
local instance : Fact (Nat.Prime 814747) := ⟨Elkies28.K28Z017.datum374.prime⟩
noncomputable def split : SplitData 814747 where
  t0 := Elkies28.K28Z017.datum374.translatedRoot
  t1 := Elkies28.K28Z017.datum375.translatedRoot
  t2 := Elkies28.K28Z017.datum376.translatedRoot
  exponent := Elkies28.K28Z017.datum374.exponent
  root0 := Elkies28.K28Z017.datum374.root
  root1 := Elkies28.K28Z017.datum375.root
  root2 := Elkies28.K28Z017.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64791, by decide⟩ ⟨64792, by decide⟩ ⟨64793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144432) = [(64791, 2), (64792, 2), (64793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum374 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum375 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum376 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum374 (mem323 Elkies28.K28Z017.datum374 hm0) ⟨64791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum375 (mem323 Elkies28.K28Z017.datum375 hm1) ⟨64792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum376 (mem323 Elkies28.K28Z017.datum376 hm2) ⟨64793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144432

namespace Row144433
local instance : Fact (Nat.Prime 814771) := ⟨Elkies28.K28Z017.datum378.prime⟩
noncomputable def split : SplitData 814771 where
  t0 := Elkies28.K28Z017.datum378.translatedRoot
  t1 := Elkies28.K28Z017.datum379.translatedRoot
  t2 := Elkies28.K28Z017.datum380.translatedRoot
  exponent := Elkies28.K28Z017.datum378.exponent
  root0 := Elkies28.K28Z017.datum378.root
  root1 := Elkies28.K28Z017.datum379.root
  root2 := Elkies28.K28Z017.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64795, by decide⟩ ⟨64796, by decide⟩ ⟨64797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144433) = [(64795, 2), (64796, 2), (64797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum378 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum379 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum380 ∈ Elkies28.K28C323.rawData := by simp [Elkies28.K28C323.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum378 (mem323 Elkies28.K28Z017.datum378 hm0) ⟨64795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum379 (mem323 Elkies28.K28Z017.datum379 hm1) ⟨64796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum380 (mem323 Elkies28.K28Z017.datum380 hm2) ⟨64797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144433

namespace Row144434
local instance : Fact (Nat.Prime 814841) := ⟨Elkies28.K28Z017.datum383.prime⟩
noncomputable def split : SplitData 814841 where
  t0 := Elkies28.K28Z017.datum383.translatedRoot
  t1 := Elkies28.K28Z017.datum384.translatedRoot
  t2 := Elkies28.K28Z017.datum385.translatedRoot
  exponent := Elkies28.K28Z017.datum383.exponent
  root0 := Elkies28.K28Z017.datum383.root
  root1 := Elkies28.K28Z017.datum384.root
  root2 := Elkies28.K28Z017.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64800, by decide⟩ ⟨64801, by decide⟩ ⟨64802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144434) = [(64800, 2), (64801, 2), (64802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum383 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum384 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum385 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum383 (mem324 Elkies28.K28Z017.datum383 hm0) ⟨64800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum384 (mem324 Elkies28.K28Z017.datum384 hm1) ⟨64801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum385 (mem324 Elkies28.K28Z017.datum385 hm2) ⟨64802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144434

namespace Row144435
local instance : Fact (Nat.Prime 814901) := ⟨Elkies28.K28Z017.datum388.prime⟩
noncomputable def split : SplitData 814901 where
  t0 := Elkies28.K28Z017.datum388.translatedRoot
  t1 := Elkies28.K28Z017.datum389.translatedRoot
  t2 := Elkies28.K28Z017.datum390.translatedRoot
  exponent := Elkies28.K28Z017.datum388.exponent
  root0 := Elkies28.K28Z017.datum388.root
  root1 := Elkies28.K28Z017.datum389.root
  root2 := Elkies28.K28Z017.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64805, by decide⟩ ⟨64806, by decide⟩ ⟨64807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144435) = [(64805, 2), (64806, 2), (64807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum388 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum389 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum390 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum388 (mem324 Elkies28.K28Z017.datum388 hm0) ⟨64805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum389 (mem324 Elkies28.K28Z017.datum389 hm1) ⟨64806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum390 (mem324 Elkies28.K28Z017.datum390 hm2) ⟨64807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144435

namespace Row144436
local instance : Fact (Nat.Prime 814943) := ⟨Elkies28.K28Z017.datum394.prime⟩
noncomputable def split : SplitData 814943 where
  t0 := Elkies28.K28Z017.datum394.translatedRoot
  t1 := Elkies28.K28Z017.datum395.translatedRoot
  t2 := Elkies28.K28Z017.datum396.translatedRoot
  exponent := Elkies28.K28Z017.datum394.exponent
  root0 := Elkies28.K28Z017.datum394.root
  root1 := Elkies28.K28Z017.datum395.root
  root2 := Elkies28.K28Z017.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64811, by decide⟩ ⟨64812, by decide⟩ ⟨64813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144436) = [(64811, 2), (64812, 2), (64813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum394 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum395 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum396 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum394 (mem324 Elkies28.K28Z017.datum394 hm0) ⟨64811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum395 (mem324 Elkies28.K28Z017.datum395 hm1) ⟨64812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum396 (mem324 Elkies28.K28Z017.datum396 hm2) ⟨64813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144436

namespace Row144437
local instance : Fact (Nat.Prime 814949) := ⟨Elkies28.K28Z017.datum397.prime⟩
noncomputable def split : SplitData 814949 where
  t0 := Elkies28.K28Z017.datum397.translatedRoot
  t1 := Elkies28.K28Z017.datum398.translatedRoot
  t2 := Elkies28.K28Z017.datum399.translatedRoot
  exponent := Elkies28.K28Z017.datum397.exponent
  root0 := Elkies28.K28Z017.datum397.root
  root1 := Elkies28.K28Z017.datum398.root
  root2 := Elkies28.K28Z017.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64814, by decide⟩ ⟨64815, by decide⟩ ⟨64816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144437) = [(64814, 2), (64815, 2), (64816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum397 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum398 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum399 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum397 (mem324 Elkies28.K28Z017.datum397 hm0) ⟨64814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum398 (mem324 Elkies28.K28Z017.datum398 hm1) ⟨64815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum399 (mem324 Elkies28.K28Z017.datum399 hm2) ⟨64816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144437

namespace Row144438
local instance : Fact (Nat.Prime 815401) := ⟨Elkies28.K28Z017.datum416.prime⟩
noncomputable def split : SplitData 815401 where
  t0 := Elkies28.K28Z017.datum416.translatedRoot
  t1 := Elkies28.K28Z017.datum417.translatedRoot
  t2 := Elkies28.K28Z017.datum418.translatedRoot
  exponent := Elkies28.K28Z017.datum416.exponent
  root0 := Elkies28.K28Z017.datum416.root
  root1 := Elkies28.K28Z017.datum417.root
  root2 := Elkies28.K28Z017.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64833, by decide⟩ ⟨64834, by decide⟩ ⟨64835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144438) = [(64833, 2), (64834, 2), (64835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum416 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum417 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum418 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum416 (mem324 Elkies28.K28Z017.datum416 hm0) ⟨64833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum417 (mem324 Elkies28.K28Z017.datum417 hm1) ⟨64834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum418 (mem324 Elkies28.K28Z017.datum418 hm2) ⟨64835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144438

namespace Row144439
local instance : Fact (Nat.Prime 815569) := ⟨Elkies28.K28Z017.datum426.prime⟩
noncomputable def split : SplitData 815569 where
  t0 := Elkies28.K28Z017.datum426.translatedRoot
  t1 := Elkies28.K28Z017.datum427.translatedRoot
  t2 := Elkies28.K28Z017.datum428.translatedRoot
  exponent := Elkies28.K28Z017.datum426.exponent
  root0 := Elkies28.K28Z017.datum426.root
  root1 := Elkies28.K28Z017.datum427.root
  root2 := Elkies28.K28Z017.datum428.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64843, by decide⟩ ⟨64844, by decide⟩ ⟨64845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144439) = [(64843, 2), (64844, 2), (64845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum426 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum427 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum428 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum426 (mem324 Elkies28.K28Z017.datum426 hm0) ⟨64843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum427 (mem324 Elkies28.K28Z017.datum427 hm1) ⟨64844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum428 (mem324 Elkies28.K28Z017.datum428 hm2) ⟨64845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144439

namespace Row144440
local instance : Fact (Nat.Prime 815653) := ⟨Elkies28.K28Z017.datum432.prime⟩
noncomputable def split : SplitData 815653 where
  t0 := Elkies28.K28Z017.datum432.translatedRoot
  t1 := Elkies28.K28Z017.datum433.translatedRoot
  t2 := Elkies28.K28Z017.datum434.translatedRoot
  exponent := Elkies28.K28Z017.datum432.exponent
  root0 := Elkies28.K28Z017.datum432.root
  root1 := Elkies28.K28Z017.datum433.root
  root2 := Elkies28.K28Z017.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64849, by decide⟩ ⟨64850, by decide⟩ ⟨64851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144440) = [(64849, 2), (64850, 2), (64851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum432 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum433 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum434 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum432 (mem324 Elkies28.K28Z017.datum432 hm0) ⟨64849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum433 (mem324 Elkies28.K28Z017.datum433 hm1) ⟨64850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum434 (mem324 Elkies28.K28Z017.datum434 hm2) ⟨64851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144440

namespace Row144441
local instance : Fact (Nat.Prime 815693) := ⟨Elkies28.K28Z017.datum436.prime⟩
noncomputable def split : SplitData 815693 where
  t0 := Elkies28.K28Z017.datum436.translatedRoot
  t1 := Elkies28.K28Z017.datum437.translatedRoot
  t2 := Elkies28.K28Z017.datum438.translatedRoot
  exponent := Elkies28.K28Z017.datum436.exponent
  root0 := Elkies28.K28Z017.datum436.root
  root1 := Elkies28.K28Z017.datum437.root
  root2 := Elkies28.K28Z017.datum438.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64853, by decide⟩ ⟨64854, by decide⟩ ⟨64855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144441) = [(64853, 2), (64854, 2), (64855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum436 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum437 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum438 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum436 (mem324 Elkies28.K28Z017.datum436 hm0) ⟨64853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum437 (mem324 Elkies28.K28Z017.datum437 hm1) ⟨64854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum438 (mem324 Elkies28.K28Z017.datum438 hm2) ⟨64855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144441

namespace Row144442
local instance : Fact (Nat.Prime 815809) := ⟨Elkies28.K28Z017.datum440.prime⟩
noncomputable def split : SplitData 815809 where
  t0 := Elkies28.K28Z017.datum440.translatedRoot
  t1 := Elkies28.K28Z017.datum441.translatedRoot
  t2 := Elkies28.K28Z017.datum442.translatedRoot
  exponent := Elkies28.K28Z017.datum440.exponent
  root0 := Elkies28.K28Z017.datum440.root
  root1 := Elkies28.K28Z017.datum441.root
  root2 := Elkies28.K28Z017.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64857, by decide⟩ ⟨64858, by decide⟩ ⟨64859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144442) = [(64857, 2), (64858, 2), (64859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum440 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum441 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum442 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum440 (mem324 Elkies28.K28Z017.datum440 hm0) ⟨64857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum441 (mem324 Elkies28.K28Z017.datum441 hm1) ⟨64858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum442 (mem324 Elkies28.K28Z017.datum442 hm2) ⟨64859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144442

namespace Row144443
local instance : Fact (Nat.Prime 815821) := ⟨Elkies28.K28Z017.datum444.prime⟩
noncomputable def split : SplitData 815821 where
  t0 := Elkies28.K28Z017.datum444.translatedRoot
  t1 := Elkies28.K28Z017.datum445.translatedRoot
  t2 := Elkies28.K28Z017.datum446.translatedRoot
  exponent := Elkies28.K28Z017.datum444.exponent
  root0 := Elkies28.K28Z017.datum444.root
  root1 := Elkies28.K28Z017.datum445.root
  root2 := Elkies28.K28Z017.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64861, by decide⟩ ⟨64862, by decide⟩ ⟨64863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144443) = [(64861, 2), (64862, 2), (64863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum444 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum445 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum446 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum444 (mem324 Elkies28.K28Z017.datum444 hm0) ⟨64861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum445 (mem324 Elkies28.K28Z017.datum445 hm1) ⟨64862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum446 (mem324 Elkies28.K28Z017.datum446 hm2) ⟨64863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144443

namespace Row144444
local instance : Fact (Nat.Prime 815963) := ⟨Elkies28.K28Z017.datum453.prime⟩
noncomputable def split : SplitData 815963 where
  t0 := Elkies28.K28Z017.datum453.translatedRoot
  t1 := Elkies28.K28Z017.datum454.translatedRoot
  t2 := Elkies28.K28Z017.datum455.translatedRoot
  exponent := Elkies28.K28Z017.datum453.exponent
  root0 := Elkies28.K28Z017.datum453.root
  root1 := Elkies28.K28Z017.datum454.root
  root2 := Elkies28.K28Z017.datum455.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64870, by decide⟩ ⟨64871, by decide⟩ ⟨64872, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144444) = [(64870, 2), (64871, 2), (64872, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum453 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum454 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum455 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum453 (mem324 Elkies28.K28Z017.datum453 hm0) ⟨64870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum454 (mem324 Elkies28.K28Z017.datum454 hm1) ⟨64871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum455 (mem324 Elkies28.K28Z017.datum455 hm2) ⟨64872, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144444

namespace Row144445
local instance : Fact (Nat.Prime 816019) := ⟨Elkies28.K28Z017.datum458.prime⟩
noncomputable def split : SplitData 816019 where
  t0 := Elkies28.K28Z017.datum458.translatedRoot
  t1 := Elkies28.K28Z017.datum459.translatedRoot
  t2 := Elkies28.K28Z017.datum460.translatedRoot
  exponent := Elkies28.K28Z017.datum458.exponent
  root0 := Elkies28.K28Z017.datum458.root
  root1 := Elkies28.K28Z017.datum459.root
  root2 := Elkies28.K28Z017.datum460.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64875, by decide⟩ ⟨64876, by decide⟩ ⟨64877, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144445) = [(64875, 2), (64876, 2), (64877, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum458 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum459 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum460 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum458 (mem324 Elkies28.K28Z017.datum458 hm0) ⟨64875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum459 (mem324 Elkies28.K28Z017.datum459 hm1) ⟨64876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum460 (mem324 Elkies28.K28Z017.datum460 hm2) ⟨64877, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144445

namespace Row144446
local instance : Fact (Nat.Prime 816077) := ⟨Elkies28.K28Z017.datum463.prime⟩
noncomputable def split : SplitData 816077 where
  t0 := Elkies28.K28Z017.datum463.translatedRoot
  t1 := Elkies28.K28Z017.datum464.translatedRoot
  t2 := Elkies28.K28Z017.datum465.translatedRoot
  exponent := Elkies28.K28Z017.datum463.exponent
  root0 := Elkies28.K28Z017.datum463.root
  root1 := Elkies28.K28Z017.datum464.root
  root2 := Elkies28.K28Z017.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64880, by decide⟩ ⟨64881, by decide⟩ ⟨64882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144446) = [(64880, 2), (64881, 2), (64882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum463 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum464 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum465 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum463 (mem324 Elkies28.K28Z017.datum463 hm0) ⟨64880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum464 (mem324 Elkies28.K28Z017.datum464 hm1) ⟨64881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum465 (mem324 Elkies28.K28Z017.datum465 hm2) ⟨64882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144446

namespace Row144447
local instance : Fact (Nat.Prime 816091) := ⟨Elkies28.K28Z017.datum466.prime⟩
noncomputable def split : SplitData 816091 where
  t0 := Elkies28.K28Z017.datum466.translatedRoot
  t1 := Elkies28.K28Z017.datum467.translatedRoot
  t2 := Elkies28.K28Z017.datum468.translatedRoot
  exponent := Elkies28.K28Z017.datum466.exponent
  root0 := Elkies28.K28Z017.datum466.root
  root1 := Elkies28.K28Z017.datum467.root
  root2 := Elkies28.K28Z017.datum468.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 144447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨64883, by decide⟩ ⟨64884, by decide⟩ ⟨64885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 144447) = [(64883, 2), (64884, 2), (64885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum466 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum467 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z017.datum468 ∈ Elkies28.K28C324.rawData := by simp [Elkies28.K28C324.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z017.datum466 (mem324 Elkies28.K28Z017.datum466 hm0) ⟨64883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum467 (mem324 Elkies28.K28Z017.datum467 hm1) ⟨64884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z017.datum468 (mem324 Elkies28.K28Z017.datum468 hm2) ⟨64885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row144447

def part000 : List (Fin 149155) := [rowFin 144348, rowFin 144349, rowFin 144350, rowFin 144351, rowFin 144352, rowFin 144353, rowFin 144354, rowFin 144355, rowFin 144356, rowFin 144357]

def part001 : List (Fin 149155) := [rowFin 144358, rowFin 144359, rowFin 144360, rowFin 144361, rowFin 144362, rowFin 144363, rowFin 144364, rowFin 144365, rowFin 144366, rowFin 144367]

def part002 : List (Fin 149155) := [rowFin 144368, rowFin 144369, rowFin 144370, rowFin 144371, rowFin 144372, rowFin 144373, rowFin 144374, rowFin 144375, rowFin 144376, rowFin 144377]

def part003 : List (Fin 149155) := [rowFin 144378, rowFin 144379, rowFin 144380, rowFin 144381, rowFin 144382, rowFin 144383, rowFin 144384, rowFin 144385, rowFin 144386, rowFin 144387]

def part004 : List (Fin 149155) := [rowFin 144388, rowFin 144389, rowFin 144390, rowFin 144391, rowFin 144392, rowFin 144393, rowFin 144394, rowFin 144395, rowFin 144396, rowFin 144397]

def part005 : List (Fin 149155) := [rowFin 144398, rowFin 144399, rowFin 144400, rowFin 144401, rowFin 144402, rowFin 144403, rowFin 144404, rowFin 144405, rowFin 144406, rowFin 144407]

def part006 : List (Fin 149155) := [rowFin 144408, rowFin 144409, rowFin 144410, rowFin 144411, rowFin 144412, rowFin 144413, rowFin 144414, rowFin 144415, rowFin 144416, rowFin 144417]

def part007 : List (Fin 149155) := [rowFin 144418, rowFin 144419, rowFin 144420, rowFin 144421, rowFin 144422, rowFin 144423, rowFin 144424, rowFin 144425, rowFin 144426, rowFin 144427]

def part008 : List (Fin 149155) := [rowFin 144428, rowFin 144429, rowFin 144430, rowFin 144431, rowFin 144432, rowFin 144433, rowFin 144434, rowFin 144435, rowFin 144436, rowFin 144437]

def part009 : List (Fin 149155) := [rowFin 144438, rowFin 144439, rowFin 144440, rowFin 144441, rowFin 144442, rowFin 144443, rowFin 144444, rowFin 144445, rowFin 144446, rowFin 144447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144348.done (And.intro Row144349.done (And.intro Row144350.done (And.intro Row144351.done (And.intro Row144352.done (And.intro Row144353.done (And.intro Row144354.done (And.intro Row144355.done (And.intro Row144356.done (Row144357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144358.done (And.intro Row144359.done (And.intro Row144360.done (And.intro Row144361.done (And.intro Row144362.done (And.intro Row144363.done (And.intro Row144364.done (And.intro Row144365.done (And.intro Row144366.done (Row144367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144368.done (And.intro Row144369.done (And.intro Row144370.done (And.intro Row144371.done (And.intro Row144372.done (And.intro Row144373.done (And.intro Row144374.done (And.intro Row144375.done (And.intro Row144376.done (Row144377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144378.done (And.intro Row144379.done (And.intro Row144380.done (And.intro Row144381.done (And.intro Row144382.done (And.intro Row144383.done (And.intro Row144384.done (And.intro Row144385.done (And.intro Row144386.done (Row144387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144388.done (And.intro Row144389.done (And.intro Row144390.done (And.intro Row144391.done (And.intro Row144392.done (And.intro Row144393.done (And.intro Row144394.done (And.intro Row144395.done (And.intro Row144396.done (Row144397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144398.done (And.intro Row144399.done (And.intro Row144400.done (And.intro Row144401.done (And.intro Row144402.done (And.intro Row144403.done (And.intro Row144404.done (And.intro Row144405.done (And.intro Row144406.done (Row144407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144408.done (And.intro Row144409.done (And.intro Row144410.done (And.intro Row144411.done (And.intro Row144412.done (And.intro Row144413.done (And.intro Row144414.done (And.intro Row144415.done (And.intro Row144416.done (Row144417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144418.done (And.intro Row144419.done (And.intro Row144420.done (And.intro Row144421.done (And.intro Row144422.done (And.intro Row144423.done (And.intro Row144424.done (And.intro Row144425.done (And.intro Row144426.done (Row144427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144428.done (And.intro Row144429.done (And.intro Row144430.done (And.intro Row144431.done (And.intro Row144432.done (And.intro Row144433.done (And.intro Row144434.done (And.intro Row144435.done (And.intro Row144436.done (Row144437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row144438.done (And.intro Row144439.done (And.intro Row144440.done (And.intro Row144441.done (And.intro Row144442.done (And.intro Row144443.done (And.intro Row144444.done (And.intro Row144445.done (And.intro Row144446.done (Row144447.done)))))))))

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
end Elkies28.ScalarShards.G108
