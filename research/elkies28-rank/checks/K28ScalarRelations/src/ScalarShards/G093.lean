import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z007
import roots.K28Z008

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G093
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem276 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C276.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem277 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C277.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem278 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C278.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem279 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C279.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))

namespace Row142848
local instance : Fact (Nat.Prime 685459) := ⟨Elkies28.K28Z007.datum845.prime⟩
noncomputable def split : SplitData 685459 where
  t0 := Elkies28.K28Z007.datum845.translatedRoot
  t1 := Elkies28.K28Z007.datum846.translatedRoot
  t2 := Elkies28.K28Z007.datum847.translatedRoot
  exponent := Elkies28.K28Z007.datum845.exponent
  root0 := Elkies28.K28Z007.datum845.root
  root1 := Elkies28.K28Z007.datum846.root
  root2 := Elkies28.K28Z007.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55262, by decide⟩ ⟨55263, by decide⟩ ⟨55264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142848) = [(55262, 2), (55263, 2), (55264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum845 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum846 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum847 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum845 (mem276 Elkies28.K28Z007.datum845 hm0) ⟨55262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum846 (mem276 Elkies28.K28Z007.datum846 hm1) ⟨55263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum847 (mem276 Elkies28.K28Z007.datum847 hm2) ⟨55264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142848

namespace Row142849
local instance : Fact (Nat.Prime 685493) := ⟨Elkies28.K28Z007.datum849.prime⟩
noncomputable def split : SplitData 685493 where
  t0 := Elkies28.K28Z007.datum849.translatedRoot
  t1 := Elkies28.K28Z007.datum850.translatedRoot
  t2 := Elkies28.K28Z007.datum851.translatedRoot
  exponent := Elkies28.K28Z007.datum849.exponent
  root0 := Elkies28.K28Z007.datum849.root
  root1 := Elkies28.K28Z007.datum850.root
  root2 := Elkies28.K28Z007.datum851.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55266, by decide⟩ ⟨55267, by decide⟩ ⟨55268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142849) = [(55266, 2), (55267, 2), (55268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum849 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum850 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum851 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum849 (mem276 Elkies28.K28Z007.datum849 hm0) ⟨55266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum850 (mem276 Elkies28.K28Z007.datum850 hm1) ⟨55267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum851 (mem276 Elkies28.K28Z007.datum851 hm2) ⟨55268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142849

namespace Row142850
local instance : Fact (Nat.Prime 685819) := ⟨Elkies28.K28Z007.datum867.prime⟩
noncomputable def split : SplitData 685819 where
  t0 := Elkies28.K28Z007.datum867.translatedRoot
  t1 := Elkies28.K28Z007.datum868.translatedRoot
  t2 := Elkies28.K28Z007.datum869.translatedRoot
  exponent := Elkies28.K28Z007.datum867.exponent
  root0 := Elkies28.K28Z007.datum867.root
  root1 := Elkies28.K28Z007.datum868.root
  root2 := Elkies28.K28Z007.datum869.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55284, by decide⟩ ⟨55285, by decide⟩ ⟨55286, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142850) = [(55284, 2), (55285, 2), (55286, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum867 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum868 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum869 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum867 (mem276 Elkies28.K28Z007.datum867 hm0) ⟨55284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum868 (mem276 Elkies28.K28Z007.datum868 hm1) ⟨55285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum869 (mem276 Elkies28.K28Z007.datum869 hm2) ⟨55286, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142850

namespace Row142851
local instance : Fact (Nat.Prime 685849) := ⟨Elkies28.K28Z007.datum870.prime⟩
noncomputable def split : SplitData 685849 where
  t0 := Elkies28.K28Z007.datum870.translatedRoot
  t1 := Elkies28.K28Z007.datum871.translatedRoot
  t2 := Elkies28.K28Z007.datum872.translatedRoot
  exponent := Elkies28.K28Z007.datum870.exponent
  root0 := Elkies28.K28Z007.datum870.root
  root1 := Elkies28.K28Z007.datum871.root
  root2 := Elkies28.K28Z007.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55287, by decide⟩ ⟨55288, by decide⟩ ⟨55289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142851) = [(55287, 2), (55288, 2), (55289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum870 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum871 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum872 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum870 (mem276 Elkies28.K28Z007.datum870 hm0) ⟨55287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum871 (mem276 Elkies28.K28Z007.datum871 hm1) ⟨55288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum872 (mem276 Elkies28.K28Z007.datum872 hm2) ⟨55289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142851

namespace Row142852
local instance : Fact (Nat.Prime 685991) := ⟨Elkies28.K28Z007.datum875.prime⟩
noncomputable def split : SplitData 685991 where
  t0 := Elkies28.K28Z007.datum875.translatedRoot
  t1 := Elkies28.K28Z007.datum876.translatedRoot
  t2 := Elkies28.K28Z007.datum877.translatedRoot
  exponent := Elkies28.K28Z007.datum875.exponent
  root0 := Elkies28.K28Z007.datum875.root
  root1 := Elkies28.K28Z007.datum876.root
  root2 := Elkies28.K28Z007.datum877.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55292, by decide⟩ ⟨55293, by decide⟩ ⟨55294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142852) = [(55292, 2), (55293, 2), (55294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum875 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum876 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum877 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum875 (mem276 Elkies28.K28Z007.datum875 hm0) ⟨55292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum876 (mem276 Elkies28.K28Z007.datum876 hm1) ⟨55293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum877 (mem276 Elkies28.K28Z007.datum877 hm2) ⟨55294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142852

namespace Row142853
local instance : Fact (Nat.Prime 686003) := ⟨Elkies28.K28Z007.datum878.prime⟩
noncomputable def split : SplitData 686003 where
  t0 := Elkies28.K28Z007.datum878.translatedRoot
  t1 := Elkies28.K28Z007.datum879.translatedRoot
  t2 := Elkies28.K28Z007.datum880.translatedRoot
  exponent := Elkies28.K28Z007.datum878.exponent
  root0 := Elkies28.K28Z007.datum878.root
  root1 := Elkies28.K28Z007.datum879.root
  root2 := Elkies28.K28Z007.datum880.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55295, by decide⟩ ⟨55296, by decide⟩ ⟨55297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142853) = [(55295, 2), (55296, 2), (55297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum878 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum879 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum880 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum878 (mem276 Elkies28.K28Z007.datum878 hm0) ⟨55295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum879 (mem276 Elkies28.K28Z007.datum879 hm1) ⟨55296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum880 (mem276 Elkies28.K28Z007.datum880 hm2) ⟨55297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142853

namespace Row142854
local instance : Fact (Nat.Prime 686099) := ⟨Elkies28.K28Z007.datum887.prime⟩
noncomputable def split : SplitData 686099 where
  t0 := Elkies28.K28Z007.datum887.translatedRoot
  t1 := Elkies28.K28Z007.datum888.translatedRoot
  t2 := Elkies28.K28Z007.datum889.translatedRoot
  exponent := Elkies28.K28Z007.datum887.exponent
  root0 := Elkies28.K28Z007.datum887.root
  root1 := Elkies28.K28Z007.datum888.root
  root2 := Elkies28.K28Z007.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55304, by decide⟩ ⟨55305, by decide⟩ ⟨55306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142854) = [(55304, 2), (55305, 2), (55306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum887 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum888 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum889 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum887 (mem276 Elkies28.K28Z007.datum887 hm0) ⟨55304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum888 (mem276 Elkies28.K28Z007.datum888 hm1) ⟨55305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum889 (mem276 Elkies28.K28Z007.datum889 hm2) ⟨55306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142854

namespace Row142855
local instance : Fact (Nat.Prime 686173) := ⟨Elkies28.K28Z007.datum894.prime⟩
noncomputable def split : SplitData 686173 where
  t0 := Elkies28.K28Z007.datum894.translatedRoot
  t1 := Elkies28.K28Z007.datum895.translatedRoot
  t2 := Elkies28.K28Z007.datum896.translatedRoot
  exponent := Elkies28.K28Z007.datum894.exponent
  root0 := Elkies28.K28Z007.datum894.root
  root1 := Elkies28.K28Z007.datum895.root
  root2 := Elkies28.K28Z007.datum896.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55311, by decide⟩ ⟨55312, by decide⟩ ⟨55313, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142855) = [(55311, 2), (55312, 2), (55313, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum894 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum895 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum896 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum894 (mem276 Elkies28.K28Z007.datum894 hm0) ⟨55311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum895 (mem276 Elkies28.K28Z007.datum895 hm1) ⟨55312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum896 (mem276 Elkies28.K28Z007.datum896 hm2) ⟨55313, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142855

namespace Row142856
local instance : Fact (Nat.Prime 686177) := ⟨Elkies28.K28Z007.datum897.prime⟩
noncomputable def split : SplitData 686177 where
  t0 := Elkies28.K28Z007.datum897.translatedRoot
  t1 := Elkies28.K28Z007.datum898.translatedRoot
  t2 := Elkies28.K28Z007.datum899.translatedRoot
  exponent := Elkies28.K28Z007.datum897.exponent
  root0 := Elkies28.K28Z007.datum897.root
  root1 := Elkies28.K28Z007.datum898.root
  root2 := Elkies28.K28Z007.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55314, by decide⟩ ⟨55315, by decide⟩ ⟨55316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142856) = [(55314, 2), (55315, 2), (55316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum897 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum898 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum899 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum897 (mem276 Elkies28.K28Z007.datum897 hm0) ⟨55314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum898 (mem276 Elkies28.K28Z007.datum898 hm1) ⟨55315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum899 (mem276 Elkies28.K28Z007.datum899 hm2) ⟨55316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142856

namespace Row142857
local instance : Fact (Nat.Prime 686267) := ⟨Elkies28.K28Z007.datum900.prime⟩
noncomputable def split : SplitData 686267 where
  t0 := Elkies28.K28Z007.datum900.translatedRoot
  t1 := Elkies28.K28Z007.datum901.translatedRoot
  t2 := Elkies28.K28Z007.datum902.translatedRoot
  exponent := Elkies28.K28Z007.datum900.exponent
  root0 := Elkies28.K28Z007.datum900.root
  root1 := Elkies28.K28Z007.datum901.root
  root2 := Elkies28.K28Z007.datum902.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55317, by decide⟩ ⟨55318, by decide⟩ ⟨55319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142857) = [(55317, 2), (55318, 2), (55319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum900 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum901 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum902 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum900 (mem276 Elkies28.K28Z007.datum900 hm0) ⟨55317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum901 (mem276 Elkies28.K28Z007.datum901 hm1) ⟨55318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum902 (mem276 Elkies28.K28Z007.datum902 hm2) ⟨55319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142857

namespace Row142858
local instance : Fact (Nat.Prime 686339) := ⟨Elkies28.K28Z007.datum907.prime⟩
noncomputable def split : SplitData 686339 where
  t0 := Elkies28.K28Z007.datum907.translatedRoot
  t1 := Elkies28.K28Z007.datum908.translatedRoot
  t2 := Elkies28.K28Z007.datum909.translatedRoot
  exponent := Elkies28.K28Z007.datum907.exponent
  root0 := Elkies28.K28Z007.datum907.root
  root1 := Elkies28.K28Z007.datum908.root
  root2 := Elkies28.K28Z007.datum909.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55324, by decide⟩ ⟨55325, by decide⟩ ⟨55326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142858) = [(55324, 2), (55325, 2), (55326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum907 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum908 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum909 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum907 (mem276 Elkies28.K28Z007.datum907 hm0) ⟨55324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum908 (mem276 Elkies28.K28Z007.datum908 hm1) ⟨55325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum909 (mem276 Elkies28.K28Z007.datum909 hm2) ⟨55326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142858

namespace Row142859
local instance : Fact (Nat.Prime 686417) := ⟨Elkies28.K28Z007.datum911.prime⟩
noncomputable def split : SplitData 686417 where
  t0 := Elkies28.K28Z007.datum911.translatedRoot
  t1 := Elkies28.K28Z007.datum912.translatedRoot
  t2 := Elkies28.K28Z007.datum913.translatedRoot
  exponent := Elkies28.K28Z007.datum911.exponent
  root0 := Elkies28.K28Z007.datum911.root
  root1 := Elkies28.K28Z007.datum912.root
  root2 := Elkies28.K28Z007.datum913.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55328, by decide⟩ ⟨55329, by decide⟩ ⟨55330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142859) = [(55328, 2), (55329, 2), (55330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum911 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum912 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum913 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum911 (mem276 Elkies28.K28Z007.datum911 hm0) ⟨55328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum912 (mem276 Elkies28.K28Z007.datum912 hm1) ⟨55329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum913 (mem276 Elkies28.K28Z007.datum913 hm2) ⟨55330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142859

namespace Row142860
local instance : Fact (Nat.Prime 686453) := ⟨Elkies28.K28Z007.datum916.prime⟩
noncomputable def split : SplitData 686453 where
  t0 := Elkies28.K28Z007.datum916.translatedRoot
  t1 := Elkies28.K28Z007.datum917.translatedRoot
  t2 := Elkies28.K28Z007.datum918.translatedRoot
  exponent := Elkies28.K28Z007.datum916.exponent
  root0 := Elkies28.K28Z007.datum916.root
  root1 := Elkies28.K28Z007.datum917.root
  root2 := Elkies28.K28Z007.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55333, by decide⟩ ⟨55334, by decide⟩ ⟨55335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142860) = [(55333, 2), (55334, 2), (55335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum916 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum917 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum918 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum916 (mem276 Elkies28.K28Z007.datum916 hm0) ⟨55333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum917 (mem276 Elkies28.K28Z007.datum917 hm1) ⟨55334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum918 (mem276 Elkies28.K28Z007.datum918 hm2) ⟨55335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142860

namespace Row142861
local instance : Fact (Nat.Prime 686671) := ⟨Elkies28.K28Z007.datum925.prime⟩
noncomputable def split : SplitData 686671 where
  t0 := Elkies28.K28Z007.datum925.translatedRoot
  t1 := Elkies28.K28Z007.datum926.translatedRoot
  t2 := Elkies28.K28Z007.datum927.translatedRoot
  exponent := Elkies28.K28Z007.datum925.exponent
  root0 := Elkies28.K28Z007.datum925.root
  root1 := Elkies28.K28Z007.datum926.root
  root2 := Elkies28.K28Z007.datum927.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55342, by decide⟩ ⟨55343, by decide⟩ ⟨55344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142861) = [(55342, 2), (55343, 2), (55344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum925 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum926 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum927 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum925 (mem276 Elkies28.K28Z007.datum925 hm0) ⟨55342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum926 (mem276 Elkies28.K28Z007.datum926 hm1) ⟨55343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum927 (mem276 Elkies28.K28Z007.datum927 hm2) ⟨55344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142861

namespace Row142862
local instance : Fact (Nat.Prime 686729) := ⟨Elkies28.K28Z007.datum928.prime⟩
noncomputable def split : SplitData 686729 where
  t0 := Elkies28.K28Z007.datum928.translatedRoot
  t1 := Elkies28.K28Z007.datum929.translatedRoot
  t2 := Elkies28.K28Z007.datum930.translatedRoot
  exponent := Elkies28.K28Z007.datum928.exponent
  root0 := Elkies28.K28Z007.datum928.root
  root1 := Elkies28.K28Z007.datum929.root
  root2 := Elkies28.K28Z007.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55345, by decide⟩ ⟨55346, by decide⟩ ⟨55347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142862) = [(55345, 2), (55346, 2), (55347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum928 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum929 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum930 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum928 (mem276 Elkies28.K28Z007.datum928 hm0) ⟨55345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum929 (mem276 Elkies28.K28Z007.datum929 hm1) ⟨55346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum930 (mem276 Elkies28.K28Z007.datum930 hm2) ⟨55347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142862

namespace Row142863
local instance : Fact (Nat.Prime 686789) := ⟨Elkies28.K28Z007.datum934.prime⟩
noncomputable def split : SplitData 686789 where
  t0 := Elkies28.K28Z007.datum934.translatedRoot
  t1 := Elkies28.K28Z007.datum935.translatedRoot
  t2 := Elkies28.K28Z007.datum936.translatedRoot
  exponent := Elkies28.K28Z007.datum934.exponent
  root0 := Elkies28.K28Z007.datum934.root
  root1 := Elkies28.K28Z007.datum935.root
  root2 := Elkies28.K28Z007.datum936.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55351, by decide⟩ ⟨55352, by decide⟩ ⟨55353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142863) = [(55351, 2), (55352, 2), (55353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum934 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum935 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum936 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum934 (mem276 Elkies28.K28Z007.datum934 hm0) ⟨55351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum935 (mem276 Elkies28.K28Z007.datum935 hm1) ⟨55352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum936 (mem276 Elkies28.K28Z007.datum936 hm2) ⟨55353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142863

namespace Row142864
local instance : Fact (Nat.Prime 686977) := ⟨Elkies28.K28Z007.datum948.prime⟩
noncomputable def split : SplitData 686977 where
  t0 := Elkies28.K28Z007.datum948.translatedRoot
  t1 := Elkies28.K28Z007.datum949.translatedRoot
  t2 := Elkies28.K28Z007.datum950.translatedRoot
  exponent := Elkies28.K28Z007.datum948.exponent
  root0 := Elkies28.K28Z007.datum948.root
  root1 := Elkies28.K28Z007.datum949.root
  root2 := Elkies28.K28Z007.datum950.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55365, by decide⟩ ⟨55366, by decide⟩ ⟨55367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142864) = [(55365, 2), (55366, 2), (55367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum948 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum949 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum950 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum948 (mem276 Elkies28.K28Z007.datum948 hm0) ⟨55365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum949 (mem276 Elkies28.K28Z007.datum949 hm1) ⟨55366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum950 (mem276 Elkies28.K28Z007.datum950 hm2) ⟨55367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142864

namespace Row142865
local instance : Fact (Nat.Prime 687013) := ⟨Elkies28.K28Z007.datum952.prime⟩
noncomputable def split : SplitData 687013 where
  t0 := Elkies28.K28Z007.datum952.translatedRoot
  t1 := Elkies28.K28Z007.datum953.translatedRoot
  t2 := Elkies28.K28Z007.datum954.translatedRoot
  exponent := Elkies28.K28Z007.datum952.exponent
  root0 := Elkies28.K28Z007.datum952.root
  root1 := Elkies28.K28Z007.datum953.root
  root2 := Elkies28.K28Z007.datum954.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55369, by decide⟩ ⟨55370, by decide⟩ ⟨55371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142865) = [(55369, 2), (55370, 2), (55371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum952 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum953 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum954 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum952 (mem276 Elkies28.K28Z007.datum952 hm0) ⟨55369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum953 (mem276 Elkies28.K28Z007.datum953 hm1) ⟨55370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum954 (mem276 Elkies28.K28Z007.datum954 hm2) ⟨55371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142865

namespace Row142866
local instance : Fact (Nat.Prime 687017) := ⟨Elkies28.K28Z007.datum955.prime⟩
noncomputable def split : SplitData 687017 where
  t0 := Elkies28.K28Z007.datum955.translatedRoot
  t1 := Elkies28.K28Z007.datum956.translatedRoot
  t2 := Elkies28.K28Z007.datum957.translatedRoot
  exponent := Elkies28.K28Z007.datum955.exponent
  root0 := Elkies28.K28Z007.datum955.root
  root1 := Elkies28.K28Z007.datum956.root
  root2 := Elkies28.K28Z007.datum957.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55372, by decide⟩ ⟨55373, by decide⟩ ⟨55374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142866) = [(55372, 2), (55373, 2), (55374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum955 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum956 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum957 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum955 (mem276 Elkies28.K28Z007.datum955 hm0) ⟨55372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum956 (mem276 Elkies28.K28Z007.datum956 hm1) ⟨55373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum957 (mem276 Elkies28.K28Z007.datum957 hm2) ⟨55374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142866

namespace Row142867
local instance : Fact (Nat.Prime 687031) := ⟨Elkies28.K28Z007.datum959.prime⟩
noncomputable def split : SplitData 687031 where
  t0 := Elkies28.K28Z007.datum959.translatedRoot
  t1 := Elkies28.K28Z007.datum960.translatedRoot
  t2 := Elkies28.K28Z007.datum961.translatedRoot
  exponent := Elkies28.K28Z007.datum959.exponent
  root0 := Elkies28.K28Z007.datum959.root
  root1 := Elkies28.K28Z007.datum960.root
  root2 := Elkies28.K28Z007.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55376, by decide⟩ ⟨55377, by decide⟩ ⟨55378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142867) = [(55376, 2), (55377, 2), (55378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum959 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum960 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum961 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum959 (mem276 Elkies28.K28Z007.datum959 hm0) ⟨55376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum960 (mem276 Elkies28.K28Z007.datum960 hm1) ⟨55377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum961 (mem276 Elkies28.K28Z007.datum961 hm2) ⟨55378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142867

namespace Row142868
local instance : Fact (Nat.Prime 687041) := ⟨Elkies28.K28Z007.datum962.prime⟩
noncomputable def split : SplitData 687041 where
  t0 := Elkies28.K28Z007.datum962.translatedRoot
  t1 := Elkies28.K28Z007.datum963.translatedRoot
  t2 := Elkies28.K28Z007.datum964.translatedRoot
  exponent := Elkies28.K28Z007.datum962.exponent
  root0 := Elkies28.K28Z007.datum962.root
  root1 := Elkies28.K28Z007.datum963.root
  root2 := Elkies28.K28Z007.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55379, by decide⟩ ⟨55380, by decide⟩ ⟨55381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142868) = [(55379, 2), (55380, 2), (55381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum962 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum963 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum964 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum962 (mem276 Elkies28.K28Z007.datum962 hm0) ⟨55379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum963 (mem276 Elkies28.K28Z007.datum963 hm1) ⟨55380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum964 (mem276 Elkies28.K28Z007.datum964 hm2) ⟨55381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142868

namespace Row142869
local instance : Fact (Nat.Prime 687107) := ⟨Elkies28.K28Z007.datum967.prime⟩
noncomputable def split : SplitData 687107 where
  t0 := Elkies28.K28Z007.datum967.translatedRoot
  t1 := Elkies28.K28Z007.datum968.translatedRoot
  t2 := Elkies28.K28Z007.datum969.translatedRoot
  exponent := Elkies28.K28Z007.datum967.exponent
  root0 := Elkies28.K28Z007.datum967.root
  root1 := Elkies28.K28Z007.datum968.root
  root2 := Elkies28.K28Z007.datum969.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55384, by decide⟩ ⟨55385, by decide⟩ ⟨55386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142869) = [(55384, 2), (55385, 2), (55386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum967 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum968 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum969 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum967 (mem276 Elkies28.K28Z007.datum967 hm0) ⟨55384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum968 (mem276 Elkies28.K28Z007.datum968 hm1) ⟨55385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum969 (mem276 Elkies28.K28Z007.datum969 hm2) ⟨55386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142869

namespace Row142870
local instance : Fact (Nat.Prime 687151) := ⟨Elkies28.K28Z007.datum971.prime⟩
noncomputable def split : SplitData 687151 where
  t0 := Elkies28.K28Z007.datum971.translatedRoot
  t1 := Elkies28.K28Z007.datum972.translatedRoot
  t2 := Elkies28.K28Z007.datum973.translatedRoot
  exponent := Elkies28.K28Z007.datum971.exponent
  root0 := Elkies28.K28Z007.datum971.root
  root1 := Elkies28.K28Z007.datum972.root
  root2 := Elkies28.K28Z007.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55388, by decide⟩ ⟨55389, by decide⟩ ⟨55390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142870) = [(55388, 2), (55389, 2), (55390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum971 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum972 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum973 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum971 (mem276 Elkies28.K28Z007.datum971 hm0) ⟨55388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum972 (mem276 Elkies28.K28Z007.datum972 hm1) ⟨55389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum973 (mem276 Elkies28.K28Z007.datum973 hm2) ⟨55390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142870

namespace Row142871
local instance : Fact (Nat.Prime 687299) := ⟨Elkies28.K28Z007.datum978.prime⟩
noncomputable def split : SplitData 687299 where
  t0 := Elkies28.K28Z007.datum978.translatedRoot
  t1 := Elkies28.K28Z007.datum979.translatedRoot
  t2 := Elkies28.K28Z007.datum980.translatedRoot
  exponent := Elkies28.K28Z007.datum978.exponent
  root0 := Elkies28.K28Z007.datum978.root
  root1 := Elkies28.K28Z007.datum979.root
  root2 := Elkies28.K28Z007.datum980.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55395, by decide⟩ ⟨55396, by decide⟩ ⟨55397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142871) = [(55395, 2), (55396, 2), (55397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum978 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum979 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum980 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum978 (mem276 Elkies28.K28Z007.datum978 hm0) ⟨55395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum979 (mem276 Elkies28.K28Z007.datum979 hm1) ⟨55396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum980 (mem276 Elkies28.K28Z007.datum980 hm2) ⟨55397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142871

namespace Row142872
local instance : Fact (Nat.Prime 687383) := ⟨Elkies28.K28Z007.datum986.prime⟩
noncomputable def split : SplitData 687383 where
  t0 := Elkies28.K28Z007.datum986.translatedRoot
  t1 := Elkies28.K28Z007.datum987.translatedRoot
  t2 := Elkies28.K28Z007.datum988.translatedRoot
  exponent := Elkies28.K28Z007.datum986.exponent
  root0 := Elkies28.K28Z007.datum986.root
  root1 := Elkies28.K28Z007.datum987.root
  root2 := Elkies28.K28Z007.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55403, by decide⟩ ⟨55404, by decide⟩ ⟨55405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142872) = [(55403, 2), (55404, 2), (55405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum986 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum987 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum988 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum986 (mem277 Elkies28.K28Z007.datum986 hm0) ⟨55403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum987 (mem277 Elkies28.K28Z007.datum987 hm1) ⟨55404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum988 (mem277 Elkies28.K28Z007.datum988 hm2) ⟨55405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142872

namespace Row142873
local instance : Fact (Nat.Prime 687443) := ⟨Elkies28.K28Z007.datum993.prime⟩
noncomputable def split : SplitData 687443 where
  t0 := Elkies28.K28Z007.datum993.translatedRoot
  t1 := Elkies28.K28Z007.datum994.translatedRoot
  t2 := Elkies28.K28Z007.datum995.translatedRoot
  exponent := Elkies28.K28Z007.datum993.exponent
  root0 := Elkies28.K28Z007.datum993.root
  root1 := Elkies28.K28Z007.datum994.root
  root2 := Elkies28.K28Z007.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55410, by decide⟩ ⟨55411, by decide⟩ ⟨55412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142873) = [(55410, 2), (55411, 2), (55412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum993 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum994 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum995 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum993 (mem277 Elkies28.K28Z007.datum993 hm0) ⟨55410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum994 (mem277 Elkies28.K28Z007.datum994 hm1) ⟨55411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum995 (mem277 Elkies28.K28Z007.datum995 hm2) ⟨55412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142873

namespace Row142874
local instance : Fact (Nat.Prime 687461) := ⟨Elkies28.K28Z007.datum996.prime⟩
noncomputable def split : SplitData 687461 where
  t0 := Elkies28.K28Z007.datum996.translatedRoot
  t1 := Elkies28.K28Z007.datum997.translatedRoot
  t2 := Elkies28.K28Z007.datum998.translatedRoot
  exponent := Elkies28.K28Z007.datum996.exponent
  root0 := Elkies28.K28Z007.datum996.root
  root1 := Elkies28.K28Z007.datum997.root
  root2 := Elkies28.K28Z007.datum998.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55413, by decide⟩ ⟨55414, by decide⟩ ⟨55415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142874) = [(55413, 2), (55414, 2), (55415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum996 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum997 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum998 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum996 (mem277 Elkies28.K28Z007.datum996 hm0) ⟨55413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum997 (mem277 Elkies28.K28Z007.datum997 hm1) ⟨55414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum998 (mem277 Elkies28.K28Z007.datum998 hm2) ⟨55415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142874

namespace Row142875
local instance : Fact (Nat.Prime 687499) := ⟨Elkies28.K28Z008.datum000.prime⟩
noncomputable def split : SplitData 687499 where
  t0 := Elkies28.K28Z008.datum000.translatedRoot
  t1 := Elkies28.K28Z008.datum001.translatedRoot
  t2 := Elkies28.K28Z008.datum002.translatedRoot
  exponent := Elkies28.K28Z008.datum000.exponent
  root0 := Elkies28.K28Z008.datum000.root
  root1 := Elkies28.K28Z008.datum001.root
  root2 := Elkies28.K28Z008.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55417, by decide⟩ ⟨55418, by decide⟩ ⟨55419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142875) = [(55417, 2), (55418, 2), (55419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum000 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum001 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum002 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum000 (mem277 Elkies28.K28Z008.datum000 hm0) ⟨55417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum001 (mem277 Elkies28.K28Z008.datum001 hm1) ⟨55418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum002 (mem277 Elkies28.K28Z008.datum002 hm2) ⟨55419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142875

namespace Row142876
local instance : Fact (Nat.Prime 687637) := ⟨Elkies28.K28Z008.datum009.prime⟩
noncomputable def split : SplitData 687637 where
  t0 := Elkies28.K28Z008.datum009.translatedRoot
  t1 := Elkies28.K28Z008.datum010.translatedRoot
  t2 := Elkies28.K28Z008.datum011.translatedRoot
  exponent := Elkies28.K28Z008.datum009.exponent
  root0 := Elkies28.K28Z008.datum009.root
  root1 := Elkies28.K28Z008.datum010.root
  root2 := Elkies28.K28Z008.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55426, by decide⟩ ⟨55427, by decide⟩ ⟨55428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142876) = [(55426, 2), (55427, 2), (55428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum009 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum010 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum011 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum009 (mem277 Elkies28.K28Z008.datum009 hm0) ⟨55426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum010 (mem277 Elkies28.K28Z008.datum010 hm1) ⟨55427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum011 (mem277 Elkies28.K28Z008.datum011 hm2) ⟨55428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142876

namespace Row142877
local instance : Fact (Nat.Prime 687679) := ⟨Elkies28.K28Z008.datum014.prime⟩
noncomputable def split : SplitData 687679 where
  t0 := Elkies28.K28Z008.datum014.translatedRoot
  t1 := Elkies28.K28Z008.datum015.translatedRoot
  t2 := Elkies28.K28Z008.datum016.translatedRoot
  exponent := Elkies28.K28Z008.datum014.exponent
  root0 := Elkies28.K28Z008.datum014.root
  root1 := Elkies28.K28Z008.datum015.root
  root2 := Elkies28.K28Z008.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55431, by decide⟩ ⟨55432, by decide⟩ ⟨55433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142877) = [(55431, 2), (55432, 2), (55433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum014 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum015 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum016 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum014 (mem277 Elkies28.K28Z008.datum014 hm0) ⟨55431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum015 (mem277 Elkies28.K28Z008.datum015 hm1) ⟨55432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum016 (mem277 Elkies28.K28Z008.datum016 hm2) ⟨55433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142877

namespace Row142878
local instance : Fact (Nat.Prime 687779) := ⟨Elkies28.K28Z008.datum024.prime⟩
noncomputable def split : SplitData 687779 where
  t0 := Elkies28.K28Z008.datum024.translatedRoot
  t1 := Elkies28.K28Z008.datum025.translatedRoot
  t2 := Elkies28.K28Z008.datum026.translatedRoot
  exponent := Elkies28.K28Z008.datum024.exponent
  root0 := Elkies28.K28Z008.datum024.root
  root1 := Elkies28.K28Z008.datum025.root
  root2 := Elkies28.K28Z008.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55441, by decide⟩ ⟨55442, by decide⟩ ⟨55443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142878) = [(55441, 2), (55442, 2), (55443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum024 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum025 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum026 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum024 (mem277 Elkies28.K28Z008.datum024 hm0) ⟨55441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum025 (mem277 Elkies28.K28Z008.datum025 hm1) ⟨55442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum026 (mem277 Elkies28.K28Z008.datum026 hm2) ⟨55443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142878

namespace Row142879
local instance : Fact (Nat.Prime 687823) := ⟨Elkies28.K28Z008.datum028.prime⟩
noncomputable def split : SplitData 687823 where
  t0 := Elkies28.K28Z008.datum028.translatedRoot
  t1 := Elkies28.K28Z008.datum029.translatedRoot
  t2 := Elkies28.K28Z008.datum030.translatedRoot
  exponent := Elkies28.K28Z008.datum028.exponent
  root0 := Elkies28.K28Z008.datum028.root
  root1 := Elkies28.K28Z008.datum029.root
  root2 := Elkies28.K28Z008.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55445, by decide⟩ ⟨55446, by decide⟩ ⟨55447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142879) = [(55445, 2), (55446, 2), (55447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum028 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum029 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum030 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum028 (mem277 Elkies28.K28Z008.datum028 hm0) ⟨55445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum029 (mem277 Elkies28.K28Z008.datum029 hm1) ⟨55446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum030 (mem277 Elkies28.K28Z008.datum030 hm2) ⟨55447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142879

namespace Row142880
local instance : Fact (Nat.Prime 687847) := ⟨Elkies28.K28Z008.datum032.prime⟩
noncomputable def split : SplitData 687847 where
  t0 := Elkies28.K28Z008.datum032.translatedRoot
  t1 := Elkies28.K28Z008.datum033.translatedRoot
  t2 := Elkies28.K28Z008.datum034.translatedRoot
  exponent := Elkies28.K28Z008.datum032.exponent
  root0 := Elkies28.K28Z008.datum032.root
  root1 := Elkies28.K28Z008.datum033.root
  root2 := Elkies28.K28Z008.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55449, by decide⟩ ⟨55450, by decide⟩ ⟨55451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142880) = [(55449, 2), (55450, 2), (55451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum032 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum033 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum034 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum032 (mem277 Elkies28.K28Z008.datum032 hm0) ⟨55449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum033 (mem277 Elkies28.K28Z008.datum033 hm1) ⟨55450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum034 (mem277 Elkies28.K28Z008.datum034 hm2) ⟨55451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142880

namespace Row142881
local instance : Fact (Nat.Prime 687893) := ⟨Elkies28.K28Z008.datum035.prime⟩
noncomputable def split : SplitData 687893 where
  t0 := Elkies28.K28Z008.datum035.translatedRoot
  t1 := Elkies28.K28Z008.datum036.translatedRoot
  t2 := Elkies28.K28Z008.datum037.translatedRoot
  exponent := Elkies28.K28Z008.datum035.exponent
  root0 := Elkies28.K28Z008.datum035.root
  root1 := Elkies28.K28Z008.datum036.root
  root2 := Elkies28.K28Z008.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55452, by decide⟩ ⟨55453, by decide⟩ ⟨55454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142881) = [(55452, 2), (55453, 2), (55454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum035 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum036 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum037 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum035 (mem277 Elkies28.K28Z008.datum035 hm0) ⟨55452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum036 (mem277 Elkies28.K28Z008.datum036 hm1) ⟨55453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum037 (mem277 Elkies28.K28Z008.datum037 hm2) ⟨55454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142881

namespace Row142882
local instance : Fact (Nat.Prime 687931) := ⟨Elkies28.K28Z008.datum041.prime⟩
noncomputable def split : SplitData 687931 where
  t0 := Elkies28.K28Z008.datum041.translatedRoot
  t1 := Elkies28.K28Z008.datum042.translatedRoot
  t2 := Elkies28.K28Z008.datum043.translatedRoot
  exponent := Elkies28.K28Z008.datum041.exponent
  root0 := Elkies28.K28Z008.datum041.root
  root1 := Elkies28.K28Z008.datum042.root
  root2 := Elkies28.K28Z008.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55458, by decide⟩ ⟨55459, by decide⟩ ⟨55460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142882) = [(55458, 2), (55459, 2), (55460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum041 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum042 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum043 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum041 (mem277 Elkies28.K28Z008.datum041 hm0) ⟨55458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum042 (mem277 Elkies28.K28Z008.datum042 hm1) ⟨55459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum043 (mem277 Elkies28.K28Z008.datum043 hm2) ⟨55460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142882

namespace Row142883
local instance : Fact (Nat.Prime 688027) := ⟨Elkies28.K28Z008.datum048.prime⟩
noncomputable def split : SplitData 688027 where
  t0 := Elkies28.K28Z008.datum048.translatedRoot
  t1 := Elkies28.K28Z008.datum049.translatedRoot
  t2 := Elkies28.K28Z008.datum050.translatedRoot
  exponent := Elkies28.K28Z008.datum048.exponent
  root0 := Elkies28.K28Z008.datum048.root
  root1 := Elkies28.K28Z008.datum049.root
  root2 := Elkies28.K28Z008.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55465, by decide⟩ ⟨55466, by decide⟩ ⟨55467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142883) = [(55465, 2), (55466, 2), (55467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum048 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum049 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum050 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum048 (mem277 Elkies28.K28Z008.datum048 hm0) ⟨55465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum049 (mem277 Elkies28.K28Z008.datum049 hm1) ⟨55466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum050 (mem277 Elkies28.K28Z008.datum050 hm2) ⟨55467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142883

namespace Row142884
local instance : Fact (Nat.Prime 688097) := ⟨Elkies28.K28Z008.datum054.prime⟩
noncomputable def split : SplitData 688097 where
  t0 := Elkies28.K28Z008.datum054.translatedRoot
  t1 := Elkies28.K28Z008.datum055.translatedRoot
  t2 := Elkies28.K28Z008.datum056.translatedRoot
  exponent := Elkies28.K28Z008.datum054.exponent
  root0 := Elkies28.K28Z008.datum054.root
  root1 := Elkies28.K28Z008.datum055.root
  root2 := Elkies28.K28Z008.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55471, by decide⟩ ⟨55472, by decide⟩ ⟨55473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142884) = [(55471, 2), (55472, 2), (55473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum054 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum055 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum056 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum054 (mem277 Elkies28.K28Z008.datum054 hm0) ⟨55471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum055 (mem277 Elkies28.K28Z008.datum055 hm1) ⟨55472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum056 (mem277 Elkies28.K28Z008.datum056 hm2) ⟨55473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142884

namespace Row142885
local instance : Fact (Nat.Prime 688201) := ⟨Elkies28.K28Z008.datum061.prime⟩
noncomputable def split : SplitData 688201 where
  t0 := Elkies28.K28Z008.datum061.translatedRoot
  t1 := Elkies28.K28Z008.datum062.translatedRoot
  t2 := Elkies28.K28Z008.datum063.translatedRoot
  exponent := Elkies28.K28Z008.datum061.exponent
  root0 := Elkies28.K28Z008.datum061.root
  root1 := Elkies28.K28Z008.datum062.root
  root2 := Elkies28.K28Z008.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55478, by decide⟩ ⟨55479, by decide⟩ ⟨55480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142885) = [(55478, 2), (55479, 2), (55480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum061 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum062 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum063 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum061 (mem277 Elkies28.K28Z008.datum061 hm0) ⟨55478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum062 (mem277 Elkies28.K28Z008.datum062 hm1) ⟨55479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum063 (mem277 Elkies28.K28Z008.datum063 hm2) ⟨55480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142885

namespace Row142886
local instance : Fact (Nat.Prime 688249) := ⟨Elkies28.K28Z008.datum065.prime⟩
noncomputable def split : SplitData 688249 where
  t0 := Elkies28.K28Z008.datum065.translatedRoot
  t1 := Elkies28.K28Z008.datum066.translatedRoot
  t2 := Elkies28.K28Z008.datum067.translatedRoot
  exponent := Elkies28.K28Z008.datum065.exponent
  root0 := Elkies28.K28Z008.datum065.root
  root1 := Elkies28.K28Z008.datum066.root
  root2 := Elkies28.K28Z008.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55482, by decide⟩ ⟨55483, by decide⟩ ⟨55484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142886) = [(55482, 2), (55483, 2), (55484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum065 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum066 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum067 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum065 (mem277 Elkies28.K28Z008.datum065 hm0) ⟨55482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum066 (mem277 Elkies28.K28Z008.datum066 hm1) ⟨55483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum067 (mem277 Elkies28.K28Z008.datum067 hm2) ⟨55484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142886

namespace Row142887
local instance : Fact (Nat.Prime 688433) := ⟨Elkies28.K28Z008.datum072.prime⟩
noncomputable def split : SplitData 688433 where
  t0 := Elkies28.K28Z008.datum072.translatedRoot
  t1 := Elkies28.K28Z008.datum073.translatedRoot
  t2 := Elkies28.K28Z008.datum074.translatedRoot
  exponent := Elkies28.K28Z008.datum072.exponent
  root0 := Elkies28.K28Z008.datum072.root
  root1 := Elkies28.K28Z008.datum073.root
  root2 := Elkies28.K28Z008.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55489, by decide⟩ ⟨55490, by decide⟩ ⟨55491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142887) = [(55489, 2), (55490, 2), (55491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum072 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum073 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum074 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum072 (mem277 Elkies28.K28Z008.datum072 hm0) ⟨55489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum073 (mem277 Elkies28.K28Z008.datum073 hm1) ⟨55490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum074 (mem277 Elkies28.K28Z008.datum074 hm2) ⟨55491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142887

namespace Row142888
local instance : Fact (Nat.Prime 688669) := ⟨Elkies28.K28Z008.datum088.prime⟩
noncomputable def split : SplitData 688669 where
  t0 := Elkies28.K28Z008.datum088.translatedRoot
  t1 := Elkies28.K28Z008.datum089.translatedRoot
  t2 := Elkies28.K28Z008.datum090.translatedRoot
  exponent := Elkies28.K28Z008.datum088.exponent
  root0 := Elkies28.K28Z008.datum088.root
  root1 := Elkies28.K28Z008.datum089.root
  root2 := Elkies28.K28Z008.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55505, by decide⟩ ⟨55506, by decide⟩ ⟨55507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142888) = [(55505, 2), (55506, 2), (55507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum088 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum089 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum090 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum088 (mem277 Elkies28.K28Z008.datum088 hm0) ⟨55505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum089 (mem277 Elkies28.K28Z008.datum089 hm1) ⟨55506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum090 (mem277 Elkies28.K28Z008.datum090 hm2) ⟨55507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142888

namespace Row142889
local instance : Fact (Nat.Prime 688697) := ⟨Elkies28.K28Z008.datum092.prime⟩
noncomputable def split : SplitData 688697 where
  t0 := Elkies28.K28Z008.datum092.translatedRoot
  t1 := Elkies28.K28Z008.datum093.translatedRoot
  t2 := Elkies28.K28Z008.datum094.translatedRoot
  exponent := Elkies28.K28Z008.datum092.exponent
  root0 := Elkies28.K28Z008.datum092.root
  root1 := Elkies28.K28Z008.datum093.root
  root2 := Elkies28.K28Z008.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55509, by decide⟩ ⟨55510, by decide⟩ ⟨55511, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142889) = [(55509, 2), (55510, 2), (55511, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum092 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum093 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum094 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum092 (mem277 Elkies28.K28Z008.datum092 hm0) ⟨55509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum093 (mem277 Elkies28.K28Z008.datum093 hm1) ⟨55510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum094 (mem277 Elkies28.K28Z008.datum094 hm2) ⟨55511, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142889

namespace Row142890
local instance : Fact (Nat.Prime 688741) := ⟨Elkies28.K28Z008.datum098.prime⟩
noncomputable def split : SplitData 688741 where
  t0 := Elkies28.K28Z008.datum098.translatedRoot
  t1 := Elkies28.K28Z008.datum099.translatedRoot
  t2 := Elkies28.K28Z008.datum100.translatedRoot
  exponent := Elkies28.K28Z008.datum098.exponent
  root0 := Elkies28.K28Z008.datum098.root
  root1 := Elkies28.K28Z008.datum099.root
  root2 := Elkies28.K28Z008.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55515, by decide⟩ ⟨55516, by decide⟩ ⟨55517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142890) = [(55515, 2), (55516, 2), (55517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum098 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum099 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum100 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum098 (mem277 Elkies28.K28Z008.datum098 hm0) ⟨55515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum099 (mem277 Elkies28.K28Z008.datum099 hm1) ⟨55516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum100 (mem277 Elkies28.K28Z008.datum100 hm2) ⟨55517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142890

namespace Row142891
local instance : Fact (Nat.Prime 688763) := ⟨Elkies28.K28Z008.datum103.prime⟩
noncomputable def split : SplitData 688763 where
  t0 := Elkies28.K28Z008.datum103.translatedRoot
  t1 := Elkies28.K28Z008.datum104.translatedRoot
  t2 := Elkies28.K28Z008.datum105.translatedRoot
  exponent := Elkies28.K28Z008.datum103.exponent
  root0 := Elkies28.K28Z008.datum103.root
  root1 := Elkies28.K28Z008.datum104.root
  root2 := Elkies28.K28Z008.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55520, by decide⟩ ⟨55521, by decide⟩ ⟨55522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142891) = [(55520, 2), (55521, 2), (55522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum103 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum104 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum105 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum103 (mem277 Elkies28.K28Z008.datum103 hm0) ⟨55520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum104 (mem277 Elkies28.K28Z008.datum104 hm1) ⟨55521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum105 (mem277 Elkies28.K28Z008.datum105 hm2) ⟨55522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142891

namespace Row142892
local instance : Fact (Nat.Prime 688783) := ⟨Elkies28.K28Z008.datum106.prime⟩
noncomputable def split : SplitData 688783 where
  t0 := Elkies28.K28Z008.datum106.translatedRoot
  t1 := Elkies28.K28Z008.datum107.translatedRoot
  t2 := Elkies28.K28Z008.datum108.translatedRoot
  exponent := Elkies28.K28Z008.datum106.exponent
  root0 := Elkies28.K28Z008.datum106.root
  root1 := Elkies28.K28Z008.datum107.root
  root2 := Elkies28.K28Z008.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55523, by decide⟩ ⟨55524, by decide⟩ ⟨55525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142892) = [(55523, 2), (55524, 2), (55525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum106 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum107 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum108 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum106 (mem277 Elkies28.K28Z008.datum106 hm0) ⟨55523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum107 (mem277 Elkies28.K28Z008.datum107 hm1) ⟨55524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum108 (mem277 Elkies28.K28Z008.datum108 hm2) ⟨55525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142892

namespace Row142893
local instance : Fact (Nat.Prime 688889) := ⟨Elkies28.K28Z008.datum111.prime⟩
noncomputable def split : SplitData 688889 where
  t0 := Elkies28.K28Z008.datum111.translatedRoot
  t1 := Elkies28.K28Z008.datum112.translatedRoot
  t2 := Elkies28.K28Z008.datum113.translatedRoot
  exponent := Elkies28.K28Z008.datum111.exponent
  root0 := Elkies28.K28Z008.datum111.root
  root1 := Elkies28.K28Z008.datum112.root
  root2 := Elkies28.K28Z008.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55528, by decide⟩ ⟨55529, by decide⟩ ⟨55530, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142893) = [(55528, 2), (55529, 2), (55530, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum111 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum112 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum113 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum111 (mem277 Elkies28.K28Z008.datum111 hm0) ⟨55528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum112 (mem277 Elkies28.K28Z008.datum112 hm1) ⟨55529, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum113 (mem277 Elkies28.K28Z008.datum113 hm2) ⟨55530, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142893

namespace Row142894
local instance : Fact (Nat.Prime 688999) := ⟨Elkies28.K28Z008.datum118.prime⟩
noncomputable def split : SplitData 688999 where
  t0 := Elkies28.K28Z008.datum118.translatedRoot
  t1 := Elkies28.K28Z008.datum119.translatedRoot
  t2 := Elkies28.K28Z008.datum120.translatedRoot
  exponent := Elkies28.K28Z008.datum118.exponent
  root0 := Elkies28.K28Z008.datum118.root
  root1 := Elkies28.K28Z008.datum119.root
  root2 := Elkies28.K28Z008.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55535, by decide⟩ ⟨55536, by decide⟩ ⟨55537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142894) = [(55535, 2), (55536, 2), (55537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum118 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum119 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum120 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum118 (mem277 Elkies28.K28Z008.datum118 hm0) ⟨55535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum119 (mem277 Elkies28.K28Z008.datum119 hm1) ⟨55536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum120 (mem277 Elkies28.K28Z008.datum120 hm2) ⟨55537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142894

namespace Row142895
local instance : Fact (Nat.Prime 689077) := ⟨Elkies28.K28Z008.datum125.prime⟩
noncomputable def split : SplitData 689077 where
  t0 := Elkies28.K28Z008.datum125.translatedRoot
  t1 := Elkies28.K28Z008.datum126.translatedRoot
  t2 := Elkies28.K28Z008.datum127.translatedRoot
  exponent := Elkies28.K28Z008.datum125.exponent
  root0 := Elkies28.K28Z008.datum125.root
  root1 := Elkies28.K28Z008.datum126.root
  root2 := Elkies28.K28Z008.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55542, by decide⟩ ⟨55543, by decide⟩ ⟨55544, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142895) = [(55542, 2), (55543, 2), (55544, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum125 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum126 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum127 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum125 (mem277 Elkies28.K28Z008.datum125 hm0) ⟨55542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum126 (mem277 Elkies28.K28Z008.datum126 hm1) ⟨55543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum127 (mem277 Elkies28.K28Z008.datum127 hm2) ⟨55544, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142895

namespace Row142896
local instance : Fact (Nat.Prime 689201) := ⟨Elkies28.K28Z008.datum134.prime⟩
noncomputable def split : SplitData 689201 where
  t0 := Elkies28.K28Z008.datum134.translatedRoot
  t1 := Elkies28.K28Z008.datum135.translatedRoot
  t2 := Elkies28.K28Z008.datum136.translatedRoot
  exponent := Elkies28.K28Z008.datum134.exponent
  root0 := Elkies28.K28Z008.datum134.root
  root1 := Elkies28.K28Z008.datum135.root
  root2 := Elkies28.K28Z008.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55551, by decide⟩ ⟨55552, by decide⟩ ⟨55553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142896) = [(55551, 2), (55552, 2), (55553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum134 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum135 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum136 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum134 (mem277 Elkies28.K28Z008.datum134 hm0) ⟨55551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum135 (mem277 Elkies28.K28Z008.datum135 hm1) ⟨55552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum136 (mem277 Elkies28.K28Z008.datum136 hm2) ⟨55553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142896

namespace Row142897
local instance : Fact (Nat.Prime 689341) := ⟨Elkies28.K28Z008.datum144.prime⟩
noncomputable def split : SplitData 689341 where
  t0 := Elkies28.K28Z008.datum144.translatedRoot
  t1 := Elkies28.K28Z008.datum145.translatedRoot
  t2 := Elkies28.K28Z008.datum146.translatedRoot
  exponent := Elkies28.K28Z008.datum144.exponent
  root0 := Elkies28.K28Z008.datum144.root
  root1 := Elkies28.K28Z008.datum145.root
  root2 := Elkies28.K28Z008.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55561, by decide⟩ ⟨55562, by decide⟩ ⟨55563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142897) = [(55561, 2), (55562, 2), (55563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum144 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum145 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum146 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum144 (mem277 Elkies28.K28Z008.datum144 hm0) ⟨55561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum145 (mem277 Elkies28.K28Z008.datum145 hm1) ⟨55562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum146 (mem277 Elkies28.K28Z008.datum146 hm2) ⟨55563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142897

namespace Row142898
local instance : Fact (Nat.Prime 689369) := ⟨Elkies28.K28Z008.datum148.prime⟩
noncomputable def split : SplitData 689369 where
  t0 := Elkies28.K28Z008.datum148.translatedRoot
  t1 := Elkies28.K28Z008.datum149.translatedRoot
  t2 := Elkies28.K28Z008.datum150.translatedRoot
  exponent := Elkies28.K28Z008.datum148.exponent
  root0 := Elkies28.K28Z008.datum148.root
  root1 := Elkies28.K28Z008.datum149.root
  root2 := Elkies28.K28Z008.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55565, by decide⟩ ⟨55566, by decide⟩ ⟨55567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142898) = [(55565, 2), (55566, 2), (55567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum148 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum149 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum150 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum148 (mem277 Elkies28.K28Z008.datum148 hm0) ⟨55565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum149 (mem277 Elkies28.K28Z008.datum149 hm1) ⟨55566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum150 (mem277 Elkies28.K28Z008.datum150 hm2) ⟨55567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142898

namespace Row142899
local instance : Fact (Nat.Prime 689461) := ⟨Elkies28.K28Z008.datum155.prime⟩
noncomputable def split : SplitData 689461 where
  t0 := Elkies28.K28Z008.datum155.translatedRoot
  t1 := Elkies28.K28Z008.datum156.translatedRoot
  t2 := Elkies28.K28Z008.datum157.translatedRoot
  exponent := Elkies28.K28Z008.datum155.exponent
  root0 := Elkies28.K28Z008.datum155.root
  root1 := Elkies28.K28Z008.datum156.root
  root2 := Elkies28.K28Z008.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55572, by decide⟩ ⟨55573, by decide⟩ ⟨55574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142899) = [(55572, 2), (55573, 2), (55574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum155 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum156 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum157 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum155 (mem277 Elkies28.K28Z008.datum155 hm0) ⟨55572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum156 (mem277 Elkies28.K28Z008.datum156 hm1) ⟨55573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum157 (mem277 Elkies28.K28Z008.datum157 hm2) ⟨55574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142899

namespace Row142900
local instance : Fact (Nat.Prime 689693) := ⟨Elkies28.K28Z008.datum168.prime⟩
noncomputable def split : SplitData 689693 where
  t0 := Elkies28.K28Z008.datum168.translatedRoot
  t1 := Elkies28.K28Z008.datum169.translatedRoot
  t2 := Elkies28.K28Z008.datum170.translatedRoot
  exponent := Elkies28.K28Z008.datum168.exponent
  root0 := Elkies28.K28Z008.datum168.root
  root1 := Elkies28.K28Z008.datum169.root
  root2 := Elkies28.K28Z008.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55585, by decide⟩ ⟨55586, by decide⟩ ⟨55587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142900) = [(55585, 2), (55586, 2), (55587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum168 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum169 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum170 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum168 (mem277 Elkies28.K28Z008.datum168 hm0) ⟨55585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum169 (mem277 Elkies28.K28Z008.datum169 hm1) ⟨55586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum170 (mem277 Elkies28.K28Z008.datum170 hm2) ⟨55587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142900

namespace Row142901
local instance : Fact (Nat.Prime 689699) := ⟨Elkies28.K28Z008.datum171.prime⟩
noncomputable def split : SplitData 689699 where
  t0 := Elkies28.K28Z008.datum171.translatedRoot
  t1 := Elkies28.K28Z008.datum172.translatedRoot
  t2 := Elkies28.K28Z008.datum173.translatedRoot
  exponent := Elkies28.K28Z008.datum171.exponent
  root0 := Elkies28.K28Z008.datum171.root
  root1 := Elkies28.K28Z008.datum172.root
  root2 := Elkies28.K28Z008.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55588, by decide⟩ ⟨55589, by decide⟩ ⟨55590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142901) = [(55588, 2), (55589, 2), (55590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum171 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum172 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum173 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum171 (mem277 Elkies28.K28Z008.datum171 hm0) ⟨55588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum172 (mem277 Elkies28.K28Z008.datum172 hm1) ⟨55589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum173 (mem277 Elkies28.K28Z008.datum173 hm2) ⟨55590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142901

namespace Row142902
local instance : Fact (Nat.Prime 689713) := ⟨Elkies28.K28Z008.datum174.prime⟩
noncomputable def split : SplitData 689713 where
  t0 := Elkies28.K28Z008.datum174.translatedRoot
  t1 := Elkies28.K28Z008.datum175.translatedRoot
  t2 := Elkies28.K28Z008.datum176.translatedRoot
  exponent := Elkies28.K28Z008.datum174.exponent
  root0 := Elkies28.K28Z008.datum174.root
  root1 := Elkies28.K28Z008.datum175.root
  root2 := Elkies28.K28Z008.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55591, by decide⟩ ⟨55592, by decide⟩ ⟨55593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142902) = [(55591, 2), (55592, 2), (55593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum174 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum175 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum176 ∈ Elkies28.K28C277.rawData := by simp [Elkies28.K28C277.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum174 (mem277 Elkies28.K28Z008.datum174 hm0) ⟨55591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum175 (mem277 Elkies28.K28Z008.datum175 hm1) ⟨55592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum176 (mem277 Elkies28.K28Z008.datum176 hm2) ⟨55593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142902

namespace Row142903
local instance : Fact (Nat.Prime 689869) := ⟨Elkies28.K28Z008.datum186.prime⟩
noncomputable def split : SplitData 689869 where
  t0 := Elkies28.K28Z008.datum186.translatedRoot
  t1 := Elkies28.K28Z008.datum187.translatedRoot
  t2 := Elkies28.K28Z008.datum188.translatedRoot
  exponent := Elkies28.K28Z008.datum186.exponent
  root0 := Elkies28.K28Z008.datum186.root
  root1 := Elkies28.K28Z008.datum187.root
  root2 := Elkies28.K28Z008.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55603, by decide⟩ ⟨55604, by decide⟩ ⟨55605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142903) = [(55603, 2), (55604, 2), (55605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum186 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum187 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum188 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum186 (mem278 Elkies28.K28Z008.datum186 hm0) ⟨55603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum187 (mem278 Elkies28.K28Z008.datum187 hm1) ⟨55604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum188 (mem278 Elkies28.K28Z008.datum188 hm2) ⟨55605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142903

namespace Row142904
local instance : Fact (Nat.Prime 689957) := ⟨Elkies28.K28Z008.datum195.prime⟩
noncomputable def split : SplitData 689957 where
  t0 := Elkies28.K28Z008.datum195.translatedRoot
  t1 := Elkies28.K28Z008.datum196.translatedRoot
  t2 := Elkies28.K28Z008.datum197.translatedRoot
  exponent := Elkies28.K28Z008.datum195.exponent
  root0 := Elkies28.K28Z008.datum195.root
  root1 := Elkies28.K28Z008.datum196.root
  root2 := Elkies28.K28Z008.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55612, by decide⟩ ⟨55613, by decide⟩ ⟨55614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142904) = [(55612, 2), (55613, 2), (55614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum195 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum196 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum197 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum195 (mem278 Elkies28.K28Z008.datum195 hm0) ⟨55612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum196 (mem278 Elkies28.K28Z008.datum196 hm1) ⟨55613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum197 (mem278 Elkies28.K28Z008.datum197 hm2) ⟨55614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142904

namespace Row142905
local instance : Fact (Nat.Prime 689981) := ⟨Elkies28.K28Z008.datum200.prime⟩
noncomputable def split : SplitData 689981 where
  t0 := Elkies28.K28Z008.datum200.translatedRoot
  t1 := Elkies28.K28Z008.datum201.translatedRoot
  t2 := Elkies28.K28Z008.datum202.translatedRoot
  exponent := Elkies28.K28Z008.datum200.exponent
  root0 := Elkies28.K28Z008.datum200.root
  root1 := Elkies28.K28Z008.datum201.root
  root2 := Elkies28.K28Z008.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55617, by decide⟩ ⟨55618, by decide⟩ ⟨55619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142905) = [(55617, 2), (55618, 2), (55619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum200 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum201 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum202 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum200 (mem278 Elkies28.K28Z008.datum200 hm0) ⟨55617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum201 (mem278 Elkies28.K28Z008.datum201 hm1) ⟨55618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum202 (mem278 Elkies28.K28Z008.datum202 hm2) ⟨55619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142905

namespace Row142906
local instance : Fact (Nat.Prime 690037) := ⟨Elkies28.K28Z008.datum204.prime⟩
noncomputable def split : SplitData 690037 where
  t0 := Elkies28.K28Z008.datum204.translatedRoot
  t1 := Elkies28.K28Z008.datum205.translatedRoot
  t2 := Elkies28.K28Z008.datum206.translatedRoot
  exponent := Elkies28.K28Z008.datum204.exponent
  root0 := Elkies28.K28Z008.datum204.root
  root1 := Elkies28.K28Z008.datum205.root
  root2 := Elkies28.K28Z008.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55621, by decide⟩ ⟨55622, by decide⟩ ⟨55623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142906) = [(55621, 2), (55622, 2), (55623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum204 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum205 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum206 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum204 (mem278 Elkies28.K28Z008.datum204 hm0) ⟨55621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum205 (mem278 Elkies28.K28Z008.datum205 hm1) ⟨55622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum206 (mem278 Elkies28.K28Z008.datum206 hm2) ⟨55623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142906

namespace Row142907
local instance : Fact (Nat.Prime 690233) := ⟨Elkies28.K28Z008.datum213.prime⟩
noncomputable def split : SplitData 690233 where
  t0 := Elkies28.K28Z008.datum213.translatedRoot
  t1 := Elkies28.K28Z008.datum214.translatedRoot
  t2 := Elkies28.K28Z008.datum215.translatedRoot
  exponent := Elkies28.K28Z008.datum213.exponent
  root0 := Elkies28.K28Z008.datum213.root
  root1 := Elkies28.K28Z008.datum214.root
  root2 := Elkies28.K28Z008.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55630, by decide⟩ ⟨55631, by decide⟩ ⟨55632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142907) = [(55630, 2), (55631, 2), (55632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum213 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum214 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum215 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum213 (mem278 Elkies28.K28Z008.datum213 hm0) ⟨55630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum214 (mem278 Elkies28.K28Z008.datum214 hm1) ⟨55631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum215 (mem278 Elkies28.K28Z008.datum215 hm2) ⟨55632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142907

namespace Row142908
local instance : Fact (Nat.Prime 690367) := ⟨Elkies28.K28Z008.datum221.prime⟩
noncomputable def split : SplitData 690367 where
  t0 := Elkies28.K28Z008.datum221.translatedRoot
  t1 := Elkies28.K28Z008.datum222.translatedRoot
  t2 := Elkies28.K28Z008.datum223.translatedRoot
  exponent := Elkies28.K28Z008.datum221.exponent
  root0 := Elkies28.K28Z008.datum221.root
  root1 := Elkies28.K28Z008.datum222.root
  root2 := Elkies28.K28Z008.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55638, by decide⟩ ⟨55639, by decide⟩ ⟨55640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142908) = [(55638, 2), (55639, 2), (55640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum221 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum222 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum223 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum221 (mem278 Elkies28.K28Z008.datum221 hm0) ⟨55638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum222 (mem278 Elkies28.K28Z008.datum222 hm1) ⟨55639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum223 (mem278 Elkies28.K28Z008.datum223 hm2) ⟨55640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142908

namespace Row142909
local instance : Fact (Nat.Prime 690427) := ⟨Elkies28.K28Z008.datum228.prime⟩
noncomputable def split : SplitData 690427 where
  t0 := Elkies28.K28Z008.datum228.translatedRoot
  t1 := Elkies28.K28Z008.datum229.translatedRoot
  t2 := Elkies28.K28Z008.datum230.translatedRoot
  exponent := Elkies28.K28Z008.datum228.exponent
  root0 := Elkies28.K28Z008.datum228.root
  root1 := Elkies28.K28Z008.datum229.root
  root2 := Elkies28.K28Z008.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55645, by decide⟩ ⟨55646, by decide⟩ ⟨55647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142909) = [(55645, 2), (55646, 2), (55647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum228 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum229 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum230 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum228 (mem278 Elkies28.K28Z008.datum228 hm0) ⟨55645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum229 (mem278 Elkies28.K28Z008.datum229 hm1) ⟨55646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum230 (mem278 Elkies28.K28Z008.datum230 hm2) ⟨55647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142909

namespace Row142910
local instance : Fact (Nat.Prime 690439) := ⟨Elkies28.K28Z008.datum231.prime⟩
noncomputable def split : SplitData 690439 where
  t0 := Elkies28.K28Z008.datum231.translatedRoot
  t1 := Elkies28.K28Z008.datum232.translatedRoot
  t2 := Elkies28.K28Z008.datum233.translatedRoot
  exponent := Elkies28.K28Z008.datum231.exponent
  root0 := Elkies28.K28Z008.datum231.root
  root1 := Elkies28.K28Z008.datum232.root
  root2 := Elkies28.K28Z008.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55648, by decide⟩ ⟨55649, by decide⟩ ⟨55650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142910) = [(55648, 2), (55649, 2), (55650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum231 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum232 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum233 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum231 (mem278 Elkies28.K28Z008.datum231 hm0) ⟨55648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum232 (mem278 Elkies28.K28Z008.datum232 hm1) ⟨55649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum233 (mem278 Elkies28.K28Z008.datum233 hm2) ⟨55650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142910

namespace Row142911
local instance : Fact (Nat.Prime 690583) := ⟨Elkies28.K28Z008.datum240.prime⟩
noncomputable def split : SplitData 690583 where
  t0 := Elkies28.K28Z008.datum240.translatedRoot
  t1 := Elkies28.K28Z008.datum241.translatedRoot
  t2 := Elkies28.K28Z008.datum242.translatedRoot
  exponent := Elkies28.K28Z008.datum240.exponent
  root0 := Elkies28.K28Z008.datum240.root
  root1 := Elkies28.K28Z008.datum241.root
  root2 := Elkies28.K28Z008.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55657, by decide⟩ ⟨55658, by decide⟩ ⟨55659, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142911) = [(55657, 2), (55658, 2), (55659, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum240 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum241 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum242 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum240 (mem278 Elkies28.K28Z008.datum240 hm0) ⟨55657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum241 (mem278 Elkies28.K28Z008.datum241 hm1) ⟨55658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum242 (mem278 Elkies28.K28Z008.datum242 hm2) ⟨55659, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142911

namespace Row142912
local instance : Fact (Nat.Prime 690589) := ⟨Elkies28.K28Z008.datum243.prime⟩
noncomputable def split : SplitData 690589 where
  t0 := Elkies28.K28Z008.datum243.translatedRoot
  t1 := Elkies28.K28Z008.datum244.translatedRoot
  t2 := Elkies28.K28Z008.datum245.translatedRoot
  exponent := Elkies28.K28Z008.datum243.exponent
  root0 := Elkies28.K28Z008.datum243.root
  root1 := Elkies28.K28Z008.datum244.root
  root2 := Elkies28.K28Z008.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55660, by decide⟩ ⟨55661, by decide⟩ ⟨55662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142912) = [(55660, 2), (55661, 2), (55662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum243 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum244 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum245 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum243 (mem278 Elkies28.K28Z008.datum243 hm0) ⟨55660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum244 (mem278 Elkies28.K28Z008.datum244 hm1) ⟨55661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum245 (mem278 Elkies28.K28Z008.datum245 hm2) ⟨55662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142912

namespace Row142913
local instance : Fact (Nat.Prime 690661) := ⟨Elkies28.K28Z008.datum249.prime⟩
noncomputable def split : SplitData 690661 where
  t0 := Elkies28.K28Z008.datum249.translatedRoot
  t1 := Elkies28.K28Z008.datum250.translatedRoot
  t2 := Elkies28.K28Z008.datum251.translatedRoot
  exponent := Elkies28.K28Z008.datum249.exponent
  root0 := Elkies28.K28Z008.datum249.root
  root1 := Elkies28.K28Z008.datum250.root
  root2 := Elkies28.K28Z008.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55666, by decide⟩ ⟨55667, by decide⟩ ⟨55668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142913) = [(55666, 2), (55667, 2), (55668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum249 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum250 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum251 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum249 (mem278 Elkies28.K28Z008.datum249 hm0) ⟨55666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum250 (mem278 Elkies28.K28Z008.datum250 hm1) ⟨55667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum251 (mem278 Elkies28.K28Z008.datum251 hm2) ⟨55668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142913

namespace Row142914
local instance : Fact (Nat.Prime 690871) := ⟨Elkies28.K28Z008.datum260.prime⟩
noncomputable def split : SplitData 690871 where
  t0 := Elkies28.K28Z008.datum260.translatedRoot
  t1 := Elkies28.K28Z008.datum261.translatedRoot
  t2 := Elkies28.K28Z008.datum262.translatedRoot
  exponent := Elkies28.K28Z008.datum260.exponent
  root0 := Elkies28.K28Z008.datum260.root
  root1 := Elkies28.K28Z008.datum261.root
  root2 := Elkies28.K28Z008.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55677, by decide⟩ ⟨55678, by decide⟩ ⟨55679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142914) = [(55677, 2), (55678, 2), (55679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum260 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum261 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum262 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum260 (mem278 Elkies28.K28Z008.datum260 hm0) ⟨55677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum261 (mem278 Elkies28.K28Z008.datum261 hm1) ⟨55678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum262 (mem278 Elkies28.K28Z008.datum262 hm2) ⟨55679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142914

namespace Row142915
local instance : Fact (Nat.Prime 690887) := ⟨Elkies28.K28Z008.datum263.prime⟩
noncomputable def split : SplitData 690887 where
  t0 := Elkies28.K28Z008.datum263.translatedRoot
  t1 := Elkies28.K28Z008.datum264.translatedRoot
  t2 := Elkies28.K28Z008.datum265.translatedRoot
  exponent := Elkies28.K28Z008.datum263.exponent
  root0 := Elkies28.K28Z008.datum263.root
  root1 := Elkies28.K28Z008.datum264.root
  root2 := Elkies28.K28Z008.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55680, by decide⟩ ⟨55681, by decide⟩ ⟨55682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142915) = [(55680, 2), (55681, 2), (55682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum263 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum264 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum265 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum263 (mem278 Elkies28.K28Z008.datum263 hm0) ⟨55680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum264 (mem278 Elkies28.K28Z008.datum264 hm1) ⟨55681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum265 (mem278 Elkies28.K28Z008.datum265 hm2) ⟨55682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142915

namespace Row142916
local instance : Fact (Nat.Prime 690919) := ⟨Elkies28.K28Z008.datum267.prime⟩
noncomputable def split : SplitData 690919 where
  t0 := Elkies28.K28Z008.datum267.translatedRoot
  t1 := Elkies28.K28Z008.datum268.translatedRoot
  t2 := Elkies28.K28Z008.datum269.translatedRoot
  exponent := Elkies28.K28Z008.datum267.exponent
  root0 := Elkies28.K28Z008.datum267.root
  root1 := Elkies28.K28Z008.datum268.root
  root2 := Elkies28.K28Z008.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55684, by decide⟩ ⟨55685, by decide⟩ ⟨55686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142916) = [(55684, 2), (55685, 2), (55686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum267 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum268 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum269 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum267 (mem278 Elkies28.K28Z008.datum267 hm0) ⟨55684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum268 (mem278 Elkies28.K28Z008.datum268 hm1) ⟨55685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum269 (mem278 Elkies28.K28Z008.datum269 hm2) ⟨55686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142916

namespace Row142917
local instance : Fact (Nat.Prime 690953) := ⟨Elkies28.K28Z008.datum271.prime⟩
noncomputable def split : SplitData 690953 where
  t0 := Elkies28.K28Z008.datum271.translatedRoot
  t1 := Elkies28.K28Z008.datum272.translatedRoot
  t2 := Elkies28.K28Z008.datum273.translatedRoot
  exponent := Elkies28.K28Z008.datum271.exponent
  root0 := Elkies28.K28Z008.datum271.root
  root1 := Elkies28.K28Z008.datum272.root
  root2 := Elkies28.K28Z008.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55688, by decide⟩ ⟨55689, by decide⟩ ⟨55690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142917) = [(55688, 2), (55689, 2), (55690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum271 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum272 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum273 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum271 (mem278 Elkies28.K28Z008.datum271 hm0) ⟨55688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum272 (mem278 Elkies28.K28Z008.datum272 hm1) ⟨55689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum273 (mem278 Elkies28.K28Z008.datum273 hm2) ⟨55690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142917

namespace Row142918
local instance : Fact (Nat.Prime 691151) := ⟨Elkies28.K28Z008.datum283.prime⟩
noncomputable def split : SplitData 691151 where
  t0 := Elkies28.K28Z008.datum283.translatedRoot
  t1 := Elkies28.K28Z008.datum284.translatedRoot
  t2 := Elkies28.K28Z008.datum285.translatedRoot
  exponent := Elkies28.K28Z008.datum283.exponent
  root0 := Elkies28.K28Z008.datum283.root
  root1 := Elkies28.K28Z008.datum284.root
  root2 := Elkies28.K28Z008.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55700, by decide⟩ ⟨55701, by decide⟩ ⟨55702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142918) = [(55700, 2), (55701, 2), (55702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum283 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum284 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum285 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum283 (mem278 Elkies28.K28Z008.datum283 hm0) ⟨55700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum284 (mem278 Elkies28.K28Z008.datum284 hm1) ⟨55701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum285 (mem278 Elkies28.K28Z008.datum285 hm2) ⟨55702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142918

namespace Row142919
local instance : Fact (Nat.Prime 691183) := ⟨Elkies28.K28Z008.datum287.prime⟩
noncomputable def split : SplitData 691183 where
  t0 := Elkies28.K28Z008.datum287.translatedRoot
  t1 := Elkies28.K28Z008.datum288.translatedRoot
  t2 := Elkies28.K28Z008.datum289.translatedRoot
  exponent := Elkies28.K28Z008.datum287.exponent
  root0 := Elkies28.K28Z008.datum287.root
  root1 := Elkies28.K28Z008.datum288.root
  root2 := Elkies28.K28Z008.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55704, by decide⟩ ⟨55705, by decide⟩ ⟨55706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142919) = [(55704, 2), (55705, 2), (55706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum287 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum288 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum289 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum287 (mem278 Elkies28.K28Z008.datum287 hm0) ⟨55704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum288 (mem278 Elkies28.K28Z008.datum288 hm1) ⟨55705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum289 (mem278 Elkies28.K28Z008.datum289 hm2) ⟨55706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142919

namespace Row142920
local instance : Fact (Nat.Prime 691309) := ⟨Elkies28.K28Z008.datum294.prime⟩
noncomputable def split : SplitData 691309 where
  t0 := Elkies28.K28Z008.datum294.translatedRoot
  t1 := Elkies28.K28Z008.datum295.translatedRoot
  t2 := Elkies28.K28Z008.datum296.translatedRoot
  exponent := Elkies28.K28Z008.datum294.exponent
  root0 := Elkies28.K28Z008.datum294.root
  root1 := Elkies28.K28Z008.datum295.root
  root2 := Elkies28.K28Z008.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55711, by decide⟩ ⟨55712, by decide⟩ ⟨55713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142920) = [(55711, 2), (55712, 2), (55713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum294 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum295 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum296 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum294 (mem278 Elkies28.K28Z008.datum294 hm0) ⟨55711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum295 (mem278 Elkies28.K28Z008.datum295 hm1) ⟨55712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum296 (mem278 Elkies28.K28Z008.datum296 hm2) ⟨55713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142920

namespace Row142921
local instance : Fact (Nat.Prime 691343) := ⟨Elkies28.K28Z008.datum298.prime⟩
noncomputable def split : SplitData 691343 where
  t0 := Elkies28.K28Z008.datum298.translatedRoot
  t1 := Elkies28.K28Z008.datum299.translatedRoot
  t2 := Elkies28.K28Z008.datum300.translatedRoot
  exponent := Elkies28.K28Z008.datum298.exponent
  root0 := Elkies28.K28Z008.datum298.root
  root1 := Elkies28.K28Z008.datum299.root
  root2 := Elkies28.K28Z008.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55715, by decide⟩ ⟨55716, by decide⟩ ⟨55717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142921) = [(55715, 2), (55716, 2), (55717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum298 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum299 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum300 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum298 (mem278 Elkies28.K28Z008.datum298 hm0) ⟨55715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum299 (mem278 Elkies28.K28Z008.datum299 hm1) ⟨55716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum300 (mem278 Elkies28.K28Z008.datum300 hm2) ⟨55717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142921

namespace Row142922
local instance : Fact (Nat.Prime 691409) := ⟨Elkies28.K28Z008.datum304.prime⟩
noncomputable def split : SplitData 691409 where
  t0 := Elkies28.K28Z008.datum304.translatedRoot
  t1 := Elkies28.K28Z008.datum305.translatedRoot
  t2 := Elkies28.K28Z008.datum306.translatedRoot
  exponent := Elkies28.K28Z008.datum304.exponent
  root0 := Elkies28.K28Z008.datum304.root
  root1 := Elkies28.K28Z008.datum305.root
  root2 := Elkies28.K28Z008.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55721, by decide⟩ ⟨55722, by decide⟩ ⟨55723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142922) = [(55721, 2), (55722, 2), (55723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum304 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum305 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum306 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum304 (mem278 Elkies28.K28Z008.datum304 hm0) ⟨55721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum305 (mem278 Elkies28.K28Z008.datum305 hm1) ⟨55722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum306 (mem278 Elkies28.K28Z008.datum306 hm2) ⟨55723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142922

namespace Row142923
local instance : Fact (Nat.Prime 691489) := ⟨Elkies28.K28Z008.datum308.prime⟩
noncomputable def split : SplitData 691489 where
  t0 := Elkies28.K28Z008.datum308.translatedRoot
  t1 := Elkies28.K28Z008.datum309.translatedRoot
  t2 := Elkies28.K28Z008.datum310.translatedRoot
  exponent := Elkies28.K28Z008.datum308.exponent
  root0 := Elkies28.K28Z008.datum308.root
  root1 := Elkies28.K28Z008.datum309.root
  root2 := Elkies28.K28Z008.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55725, by decide⟩ ⟨55726, by decide⟩ ⟨55727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142923) = [(55725, 2), (55726, 2), (55727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum308 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum309 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum310 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum308 (mem278 Elkies28.K28Z008.datum308 hm0) ⟨55725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum309 (mem278 Elkies28.K28Z008.datum309 hm1) ⟨55726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum310 (mem278 Elkies28.K28Z008.datum310 hm2) ⟨55727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142923

namespace Row142924
local instance : Fact (Nat.Prime 691499) := ⟨Elkies28.K28Z008.datum311.prime⟩
noncomputable def split : SplitData 691499 where
  t0 := Elkies28.K28Z008.datum311.translatedRoot
  t1 := Elkies28.K28Z008.datum312.translatedRoot
  t2 := Elkies28.K28Z008.datum313.translatedRoot
  exponent := Elkies28.K28Z008.datum311.exponent
  root0 := Elkies28.K28Z008.datum311.root
  root1 := Elkies28.K28Z008.datum312.root
  root2 := Elkies28.K28Z008.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55728, by decide⟩ ⟨55729, by decide⟩ ⟨55730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142924) = [(55728, 2), (55729, 2), (55730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum311 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum312 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum313 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum311 (mem278 Elkies28.K28Z008.datum311 hm0) ⟨55728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum312 (mem278 Elkies28.K28Z008.datum312 hm1) ⟨55729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum313 (mem278 Elkies28.K28Z008.datum313 hm2) ⟨55730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142924

namespace Row142925
local instance : Fact (Nat.Prime 691687) := ⟨Elkies28.K28Z008.datum320.prime⟩
noncomputable def split : SplitData 691687 where
  t0 := Elkies28.K28Z008.datum320.translatedRoot
  t1 := Elkies28.K28Z008.datum321.translatedRoot
  t2 := Elkies28.K28Z008.datum322.translatedRoot
  exponent := Elkies28.K28Z008.datum320.exponent
  root0 := Elkies28.K28Z008.datum320.root
  root1 := Elkies28.K28Z008.datum321.root
  root2 := Elkies28.K28Z008.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55737, by decide⟩ ⟨55738, by decide⟩ ⟨55739, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142925) = [(55737, 2), (55738, 2), (55739, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum320 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum321 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum322 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum320 (mem278 Elkies28.K28Z008.datum320 hm0) ⟨55737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum321 (mem278 Elkies28.K28Z008.datum321 hm1) ⟨55738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum322 (mem278 Elkies28.K28Z008.datum322 hm2) ⟨55739, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142925

namespace Row142926
local instance : Fact (Nat.Prime 691697) := ⟨Elkies28.K28Z008.datum323.prime⟩
noncomputable def split : SplitData 691697 where
  t0 := Elkies28.K28Z008.datum323.translatedRoot
  t1 := Elkies28.K28Z008.datum324.translatedRoot
  t2 := Elkies28.K28Z008.datum325.translatedRoot
  exponent := Elkies28.K28Z008.datum323.exponent
  root0 := Elkies28.K28Z008.datum323.root
  root1 := Elkies28.K28Z008.datum324.root
  root2 := Elkies28.K28Z008.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55740, by decide⟩ ⟨55741, by decide⟩ ⟨55742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142926) = [(55740, 2), (55741, 2), (55742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum323 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum324 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum325 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum323 (mem278 Elkies28.K28Z008.datum323 hm0) ⟨55740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum324 (mem278 Elkies28.K28Z008.datum324 hm1) ⟨55741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum325 (mem278 Elkies28.K28Z008.datum325 hm2) ⟨55742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142926

namespace Row142927
local instance : Fact (Nat.Prime 691709) := ⟨Elkies28.K28Z008.datum326.prime⟩
noncomputable def split : SplitData 691709 where
  t0 := Elkies28.K28Z008.datum326.translatedRoot
  t1 := Elkies28.K28Z008.datum327.translatedRoot
  t2 := Elkies28.K28Z008.datum328.translatedRoot
  exponent := Elkies28.K28Z008.datum326.exponent
  root0 := Elkies28.K28Z008.datum326.root
  root1 := Elkies28.K28Z008.datum327.root
  root2 := Elkies28.K28Z008.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55743, by decide⟩ ⟨55744, by decide⟩ ⟨55745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142927) = [(55743, 2), (55744, 2), (55745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum326 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum327 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum328 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum326 (mem278 Elkies28.K28Z008.datum326 hm0) ⟨55743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum327 (mem278 Elkies28.K28Z008.datum327 hm1) ⟨55744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum328 (mem278 Elkies28.K28Z008.datum328 hm2) ⟨55745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142927

namespace Row142928
local instance : Fact (Nat.Prime 691891) := ⟨Elkies28.K28Z008.datum340.prime⟩
noncomputable def split : SplitData 691891 where
  t0 := Elkies28.K28Z008.datum340.translatedRoot
  t1 := Elkies28.K28Z008.datum341.translatedRoot
  t2 := Elkies28.K28Z008.datum342.translatedRoot
  exponent := Elkies28.K28Z008.datum340.exponent
  root0 := Elkies28.K28Z008.datum340.root
  root1 := Elkies28.K28Z008.datum341.root
  root2 := Elkies28.K28Z008.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55757, by decide⟩ ⟨55758, by decide⟩ ⟨55759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142928) = [(55757, 2), (55758, 2), (55759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum340 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum341 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum342 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum340 (mem278 Elkies28.K28Z008.datum340 hm0) ⟨55757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum341 (mem278 Elkies28.K28Z008.datum341 hm1) ⟨55758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum342 (mem278 Elkies28.K28Z008.datum342 hm2) ⟨55759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142928

namespace Row142929
local instance : Fact (Nat.Prime 691897) := ⟨Elkies28.K28Z008.datum343.prime⟩
noncomputable def split : SplitData 691897 where
  t0 := Elkies28.K28Z008.datum343.translatedRoot
  t1 := Elkies28.K28Z008.datum344.translatedRoot
  t2 := Elkies28.K28Z008.datum345.translatedRoot
  exponent := Elkies28.K28Z008.datum343.exponent
  root0 := Elkies28.K28Z008.datum343.root
  root1 := Elkies28.K28Z008.datum344.root
  root2 := Elkies28.K28Z008.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55760, by decide⟩ ⟨55761, by decide⟩ ⟨55762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142929) = [(55760, 2), (55761, 2), (55762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum343 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum344 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum345 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum343 (mem278 Elkies28.K28Z008.datum343 hm0) ⟨55760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum344 (mem278 Elkies28.K28Z008.datum344 hm1) ⟨55761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum345 (mem278 Elkies28.K28Z008.datum345 hm2) ⟨55762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142929

namespace Row142930
local instance : Fact (Nat.Prime 691919) := ⟨Elkies28.K28Z008.datum347.prime⟩
noncomputable def split : SplitData 691919 where
  t0 := Elkies28.K28Z008.datum347.translatedRoot
  t1 := Elkies28.K28Z008.datum348.translatedRoot
  t2 := Elkies28.K28Z008.datum349.translatedRoot
  exponent := Elkies28.K28Z008.datum347.exponent
  root0 := Elkies28.K28Z008.datum347.root
  root1 := Elkies28.K28Z008.datum348.root
  root2 := Elkies28.K28Z008.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55764, by decide⟩ ⟨55765, by decide⟩ ⟨55766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142930) = [(55764, 2), (55765, 2), (55766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum347 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum348 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum349 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum347 (mem278 Elkies28.K28Z008.datum347 hm0) ⟨55764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum348 (mem278 Elkies28.K28Z008.datum348 hm1) ⟨55765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum349 (mem278 Elkies28.K28Z008.datum349 hm2) ⟨55766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142930

namespace Row142931
local instance : Fact (Nat.Prime 691997) := ⟨Elkies28.K28Z008.datum352.prime⟩
noncomputable def split : SplitData 691997 where
  t0 := Elkies28.K28Z008.datum352.translatedRoot
  t1 := Elkies28.K28Z008.datum353.translatedRoot
  t2 := Elkies28.K28Z008.datum354.translatedRoot
  exponent := Elkies28.K28Z008.datum352.exponent
  root0 := Elkies28.K28Z008.datum352.root
  root1 := Elkies28.K28Z008.datum353.root
  root2 := Elkies28.K28Z008.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55769, by decide⟩ ⟨55770, by decide⟩ ⟨55771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142931) = [(55769, 2), (55770, 2), (55771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum352 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum353 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum354 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum352 (mem278 Elkies28.K28Z008.datum352 hm0) ⟨55769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum353 (mem278 Elkies28.K28Z008.datum353 hm1) ⟨55770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum354 (mem278 Elkies28.K28Z008.datum354 hm2) ⟨55771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142931

namespace Row142932
local instance : Fact (Nat.Prime 692051) := ⟨Elkies28.K28Z008.datum356.prime⟩
noncomputable def split : SplitData 692051 where
  t0 := Elkies28.K28Z008.datum356.translatedRoot
  t1 := Elkies28.K28Z008.datum357.translatedRoot
  t2 := Elkies28.K28Z008.datum358.translatedRoot
  exponent := Elkies28.K28Z008.datum356.exponent
  root0 := Elkies28.K28Z008.datum356.root
  root1 := Elkies28.K28Z008.datum357.root
  root2 := Elkies28.K28Z008.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55773, by decide⟩ ⟨55774, by decide⟩ ⟨55775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142932) = [(55773, 2), (55774, 2), (55775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum356 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum357 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum358 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum356 (mem278 Elkies28.K28Z008.datum356 hm0) ⟨55773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum357 (mem278 Elkies28.K28Z008.datum357 hm1) ⟨55774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum358 (mem278 Elkies28.K28Z008.datum358 hm2) ⟨55775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142932

namespace Row142933
local instance : Fact (Nat.Prime 692089) := ⟨Elkies28.K28Z008.datum360.prime⟩
noncomputable def split : SplitData 692089 where
  t0 := Elkies28.K28Z008.datum360.translatedRoot
  t1 := Elkies28.K28Z008.datum361.translatedRoot
  t2 := Elkies28.K28Z008.datum362.translatedRoot
  exponent := Elkies28.K28Z008.datum360.exponent
  root0 := Elkies28.K28Z008.datum360.root
  root1 := Elkies28.K28Z008.datum361.root
  root2 := Elkies28.K28Z008.datum362.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55777, by decide⟩ ⟨55778, by decide⟩ ⟨55779, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142933) = [(55777, 2), (55778, 2), (55779, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum360 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum361 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum362 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum360 (mem278 Elkies28.K28Z008.datum360 hm0) ⟨55777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum361 (mem278 Elkies28.K28Z008.datum361 hm1) ⟨55778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum362 (mem278 Elkies28.K28Z008.datum362 hm2) ⟨55779, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142933

namespace Row142934
local instance : Fact (Nat.Prime 692299) := ⟨Elkies28.K28Z008.datum373.prime⟩
noncomputable def split : SplitData 692299 where
  t0 := Elkies28.K28Z008.datum373.translatedRoot
  t1 := Elkies28.K28Z008.datum374.translatedRoot
  t2 := Elkies28.K28Z008.datum375.translatedRoot
  exponent := Elkies28.K28Z008.datum373.exponent
  root0 := Elkies28.K28Z008.datum373.root
  root1 := Elkies28.K28Z008.datum374.root
  root2 := Elkies28.K28Z008.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55790, by decide⟩ ⟨55791, by decide⟩ ⟨55792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142934) = [(55790, 2), (55791, 2), (55792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum373 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum374 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum375 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum373 (mem278 Elkies28.K28Z008.datum373 hm0) ⟨55790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum374 (mem278 Elkies28.K28Z008.datum374 hm1) ⟨55791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum375 (mem278 Elkies28.K28Z008.datum375 hm2) ⟨55792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142934

namespace Row142935
local instance : Fact (Nat.Prime 692389) := ⟨Elkies28.K28Z008.datum382.prime⟩
noncomputable def split : SplitData 692389 where
  t0 := Elkies28.K28Z008.datum382.translatedRoot
  t1 := Elkies28.K28Z008.datum383.translatedRoot
  t2 := Elkies28.K28Z008.datum384.translatedRoot
  exponent := Elkies28.K28Z008.datum382.exponent
  root0 := Elkies28.K28Z008.datum382.root
  root1 := Elkies28.K28Z008.datum383.root
  root2 := Elkies28.K28Z008.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55799, by decide⟩ ⟨55800, by decide⟩ ⟨55801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142935) = [(55799, 2), (55800, 2), (55801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum382 ∈ Elkies28.K28C278.rawData := by simp [Elkies28.K28C278.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum383 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum384 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum382 (mem278 Elkies28.K28Z008.datum382 hm0) ⟨55799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum383 (mem279 Elkies28.K28Z008.datum383 hm1) ⟨55800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum384 (mem279 Elkies28.K28Z008.datum384 hm2) ⟨55801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142935

namespace Row142936
local instance : Fact (Nat.Prime 692401) := ⟨Elkies28.K28Z008.datum386.prime⟩
noncomputable def split : SplitData 692401 where
  t0 := Elkies28.K28Z008.datum386.translatedRoot
  t1 := Elkies28.K28Z008.datum387.translatedRoot
  t2 := Elkies28.K28Z008.datum388.translatedRoot
  exponent := Elkies28.K28Z008.datum386.exponent
  root0 := Elkies28.K28Z008.datum386.root
  root1 := Elkies28.K28Z008.datum387.root
  root2 := Elkies28.K28Z008.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55803, by decide⟩ ⟨55804, by decide⟩ ⟨55805, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142936) = [(55803, 2), (55804, 2), (55805, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum386 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum387 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum388 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum386 (mem279 Elkies28.K28Z008.datum386 hm0) ⟨55803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum387 (mem279 Elkies28.K28Z008.datum387 hm1) ⟨55804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum388 (mem279 Elkies28.K28Z008.datum388 hm2) ⟨55805, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142936

namespace Row142937
local instance : Fact (Nat.Prime 692407) := ⟨Elkies28.K28Z008.datum389.prime⟩
noncomputable def split : SplitData 692407 where
  t0 := Elkies28.K28Z008.datum389.translatedRoot
  t1 := Elkies28.K28Z008.datum390.translatedRoot
  t2 := Elkies28.K28Z008.datum391.translatedRoot
  exponent := Elkies28.K28Z008.datum389.exponent
  root0 := Elkies28.K28Z008.datum389.root
  root1 := Elkies28.K28Z008.datum390.root
  root2 := Elkies28.K28Z008.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55806, by decide⟩ ⟨55807, by decide⟩ ⟨55808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142937) = [(55806, 2), (55807, 2), (55808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum389 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum390 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum391 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum389 (mem279 Elkies28.K28Z008.datum389 hm0) ⟨55806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum390 (mem279 Elkies28.K28Z008.datum390 hm1) ⟨55807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum391 (mem279 Elkies28.K28Z008.datum391 hm2) ⟨55808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142937

namespace Row142938
local instance : Fact (Nat.Prime 692539) := ⟨Elkies28.K28Z008.datum398.prime⟩
noncomputable def split : SplitData 692539 where
  t0 := Elkies28.K28Z008.datum398.translatedRoot
  t1 := Elkies28.K28Z008.datum399.translatedRoot
  t2 := Elkies28.K28Z008.datum400.translatedRoot
  exponent := Elkies28.K28Z008.datum398.exponent
  root0 := Elkies28.K28Z008.datum398.root
  root1 := Elkies28.K28Z008.datum399.root
  root2 := Elkies28.K28Z008.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55815, by decide⟩ ⟨55816, by decide⟩ ⟨55817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142938) = [(55815, 2), (55816, 2), (55817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum398 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum399 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum400 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum398 (mem279 Elkies28.K28Z008.datum398 hm0) ⟨55815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum399 (mem279 Elkies28.K28Z008.datum399 hm1) ⟨55816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum400 (mem279 Elkies28.K28Z008.datum400 hm2) ⟨55817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142938

namespace Row142939
local instance : Fact (Nat.Prime 692581) := ⟨Elkies28.K28Z008.datum402.prime⟩
noncomputable def split : SplitData 692581 where
  t0 := Elkies28.K28Z008.datum402.translatedRoot
  t1 := Elkies28.K28Z008.datum403.translatedRoot
  t2 := Elkies28.K28Z008.datum404.translatedRoot
  exponent := Elkies28.K28Z008.datum402.exponent
  root0 := Elkies28.K28Z008.datum402.root
  root1 := Elkies28.K28Z008.datum403.root
  root2 := Elkies28.K28Z008.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55819, by decide⟩ ⟨55820, by decide⟩ ⟨55821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142939) = [(55819, 2), (55820, 2), (55821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum402 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum403 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum404 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum402 (mem279 Elkies28.K28Z008.datum402 hm0) ⟨55819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum403 (mem279 Elkies28.K28Z008.datum403 hm1) ⟨55820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum404 (mem279 Elkies28.K28Z008.datum404 hm2) ⟨55821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142939

namespace Row142940
local instance : Fact (Nat.Prime 692821) := ⟨Elkies28.K28Z008.datum415.prime⟩
noncomputable def split : SplitData 692821 where
  t0 := Elkies28.K28Z008.datum415.translatedRoot
  t1 := Elkies28.K28Z008.datum416.translatedRoot
  t2 := Elkies28.K28Z008.datum417.translatedRoot
  exponent := Elkies28.K28Z008.datum415.exponent
  root0 := Elkies28.K28Z008.datum415.root
  root1 := Elkies28.K28Z008.datum416.root
  root2 := Elkies28.K28Z008.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55832, by decide⟩ ⟨55833, by decide⟩ ⟨55834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142940) = [(55832, 2), (55833, 2), (55834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum415 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum416 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum417 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum415 (mem279 Elkies28.K28Z008.datum415 hm0) ⟨55832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum416 (mem279 Elkies28.K28Z008.datum416 hm1) ⟨55833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum417 (mem279 Elkies28.K28Z008.datum417 hm2) ⟨55834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142940

namespace Row142941
local instance : Fact (Nat.Prime 692851) := ⟨Elkies28.K28Z008.datum418.prime⟩
noncomputable def split : SplitData 692851 where
  t0 := Elkies28.K28Z008.datum418.translatedRoot
  t1 := Elkies28.K28Z008.datum419.translatedRoot
  t2 := Elkies28.K28Z008.datum420.translatedRoot
  exponent := Elkies28.K28Z008.datum418.exponent
  root0 := Elkies28.K28Z008.datum418.root
  root1 := Elkies28.K28Z008.datum419.root
  root2 := Elkies28.K28Z008.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55835, by decide⟩ ⟨55836, by decide⟩ ⟨55837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142941) = [(55835, 2), (55836, 2), (55837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum418 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum419 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum420 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum418 (mem279 Elkies28.K28Z008.datum418 hm0) ⟨55835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum419 (mem279 Elkies28.K28Z008.datum419 hm1) ⟨55836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum420 (mem279 Elkies28.K28Z008.datum420 hm2) ⟨55837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142941

namespace Row142942
local instance : Fact (Nat.Prime 692917) := ⟨Elkies28.K28Z008.datum421.prime⟩
noncomputable def split : SplitData 692917 where
  t0 := Elkies28.K28Z008.datum421.translatedRoot
  t1 := Elkies28.K28Z008.datum422.translatedRoot
  t2 := Elkies28.K28Z008.datum423.translatedRoot
  exponent := Elkies28.K28Z008.datum421.exponent
  root0 := Elkies28.K28Z008.datum421.root
  root1 := Elkies28.K28Z008.datum422.root
  root2 := Elkies28.K28Z008.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55838, by decide⟩ ⟨55839, by decide⟩ ⟨55840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142942) = [(55838, 2), (55839, 2), (55840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum421 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum422 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum423 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum421 (mem279 Elkies28.K28Z008.datum421 hm0) ⟨55838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum422 (mem279 Elkies28.K28Z008.datum422 hm1) ⟨55839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum423 (mem279 Elkies28.K28Z008.datum423 hm2) ⟨55840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142942

namespace Row142943
local instance : Fact (Nat.Prime 693097) := ⟨Elkies28.K28Z008.datum431.prime⟩
noncomputable def split : SplitData 693097 where
  t0 := Elkies28.K28Z008.datum431.translatedRoot
  t1 := Elkies28.K28Z008.datum432.translatedRoot
  t2 := Elkies28.K28Z008.datum433.translatedRoot
  exponent := Elkies28.K28Z008.datum431.exponent
  root0 := Elkies28.K28Z008.datum431.root
  root1 := Elkies28.K28Z008.datum432.root
  root2 := Elkies28.K28Z008.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55848, by decide⟩ ⟨55849, by decide⟩ ⟨55850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142943) = [(55848, 2), (55849, 2), (55850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum431 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum432 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum433 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum431 (mem279 Elkies28.K28Z008.datum431 hm0) ⟨55848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum432 (mem279 Elkies28.K28Z008.datum432 hm1) ⟨55849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum433 (mem279 Elkies28.K28Z008.datum433 hm2) ⟨55850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142943

namespace Row142944
local instance : Fact (Nat.Prime 693283) := ⟨Elkies28.K28Z008.datum441.prime⟩
noncomputable def split : SplitData 693283 where
  t0 := Elkies28.K28Z008.datum441.translatedRoot
  t1 := Elkies28.K28Z008.datum442.translatedRoot
  t2 := Elkies28.K28Z008.datum443.translatedRoot
  exponent := Elkies28.K28Z008.datum441.exponent
  root0 := Elkies28.K28Z008.datum441.root
  root1 := Elkies28.K28Z008.datum442.root
  root2 := Elkies28.K28Z008.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55858, by decide⟩ ⟨55859, by decide⟩ ⟨55860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142944) = [(55858, 2), (55859, 2), (55860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum441 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum442 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum443 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum441 (mem279 Elkies28.K28Z008.datum441 hm0) ⟨55858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum442 (mem279 Elkies28.K28Z008.datum442 hm1) ⟨55859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum443 (mem279 Elkies28.K28Z008.datum443 hm2) ⟨55860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142944

namespace Row142945
local instance : Fact (Nat.Prime 693607) := ⟨Elkies28.K28Z008.datum456.prime⟩
noncomputable def split : SplitData 693607 where
  t0 := Elkies28.K28Z008.datum456.translatedRoot
  t1 := Elkies28.K28Z008.datum457.translatedRoot
  t2 := Elkies28.K28Z008.datum458.translatedRoot
  exponent := Elkies28.K28Z008.datum456.exponent
  root0 := Elkies28.K28Z008.datum456.root
  root1 := Elkies28.K28Z008.datum457.root
  root2 := Elkies28.K28Z008.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55873, by decide⟩ ⟨55874, by decide⟩ ⟨55875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142945) = [(55873, 2), (55874, 2), (55875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum456 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum457 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum458 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum456 (mem279 Elkies28.K28Z008.datum456 hm0) ⟨55873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum457 (mem279 Elkies28.K28Z008.datum457 hm1) ⟨55874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum458 (mem279 Elkies28.K28Z008.datum458 hm2) ⟨55875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142945

namespace Row142946
local instance : Fact (Nat.Prime 693701) := ⟨Elkies28.K28Z008.datum465.prime⟩
noncomputable def split : SplitData 693701 where
  t0 := Elkies28.K28Z008.datum465.translatedRoot
  t1 := Elkies28.K28Z008.datum466.translatedRoot
  t2 := Elkies28.K28Z008.datum467.translatedRoot
  exponent := Elkies28.K28Z008.datum465.exponent
  root0 := Elkies28.K28Z008.datum465.root
  root1 := Elkies28.K28Z008.datum466.root
  root2 := Elkies28.K28Z008.datum467.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55882, by decide⟩ ⟨55883, by decide⟩ ⟨55884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142946) = [(55882, 2), (55883, 2), (55884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum465 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum466 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum467 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum465 (mem279 Elkies28.K28Z008.datum465 hm0) ⟨55882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum466 (mem279 Elkies28.K28Z008.datum466 hm1) ⟨55883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum467 (mem279 Elkies28.K28Z008.datum467 hm2) ⟨55884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142946

namespace Row142947
local instance : Fact (Nat.Prime 693727) := ⟨Elkies28.K28Z008.datum468.prime⟩
noncomputable def split : SplitData 693727 where
  t0 := Elkies28.K28Z008.datum468.translatedRoot
  t1 := Elkies28.K28Z008.datum469.translatedRoot
  t2 := Elkies28.K28Z008.datum470.translatedRoot
  exponent := Elkies28.K28Z008.datum468.exponent
  root0 := Elkies28.K28Z008.datum468.root
  root1 := Elkies28.K28Z008.datum469.root
  root2 := Elkies28.K28Z008.datum470.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55885, by decide⟩ ⟨55886, by decide⟩ ⟨55887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142947) = [(55885, 2), (55886, 2), (55887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum468 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum469 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum470 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum468 (mem279 Elkies28.K28Z008.datum468 hm0) ⟨55885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum469 (mem279 Elkies28.K28Z008.datum469 hm1) ⟨55886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum470 (mem279 Elkies28.K28Z008.datum470 hm2) ⟨55887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142947

def part000 : List (Fin 149155) := [rowFin 142848, rowFin 142849, rowFin 142850, rowFin 142851, rowFin 142852, rowFin 142853, rowFin 142854, rowFin 142855, rowFin 142856, rowFin 142857]

def part001 : List (Fin 149155) := [rowFin 142858, rowFin 142859, rowFin 142860, rowFin 142861, rowFin 142862, rowFin 142863, rowFin 142864, rowFin 142865, rowFin 142866, rowFin 142867]

def part002 : List (Fin 149155) := [rowFin 142868, rowFin 142869, rowFin 142870, rowFin 142871, rowFin 142872, rowFin 142873, rowFin 142874, rowFin 142875, rowFin 142876, rowFin 142877]

def part003 : List (Fin 149155) := [rowFin 142878, rowFin 142879, rowFin 142880, rowFin 142881, rowFin 142882, rowFin 142883, rowFin 142884, rowFin 142885, rowFin 142886, rowFin 142887]

def part004 : List (Fin 149155) := [rowFin 142888, rowFin 142889, rowFin 142890, rowFin 142891, rowFin 142892, rowFin 142893, rowFin 142894, rowFin 142895, rowFin 142896, rowFin 142897]

def part005 : List (Fin 149155) := [rowFin 142898, rowFin 142899, rowFin 142900, rowFin 142901, rowFin 142902, rowFin 142903, rowFin 142904, rowFin 142905, rowFin 142906, rowFin 142907]

def part006 : List (Fin 149155) := [rowFin 142908, rowFin 142909, rowFin 142910, rowFin 142911, rowFin 142912, rowFin 142913, rowFin 142914, rowFin 142915, rowFin 142916, rowFin 142917]

def part007 : List (Fin 149155) := [rowFin 142918, rowFin 142919, rowFin 142920, rowFin 142921, rowFin 142922, rowFin 142923, rowFin 142924, rowFin 142925, rowFin 142926, rowFin 142927]

def part008 : List (Fin 149155) := [rowFin 142928, rowFin 142929, rowFin 142930, rowFin 142931, rowFin 142932, rowFin 142933, rowFin 142934, rowFin 142935, rowFin 142936, rowFin 142937]

def part009 : List (Fin 149155) := [rowFin 142938, rowFin 142939, rowFin 142940, rowFin 142941, rowFin 142942, rowFin 142943, rowFin 142944, rowFin 142945, rowFin 142946, rowFin 142947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142848.done (And.intro Row142849.done (And.intro Row142850.done (And.intro Row142851.done (And.intro Row142852.done (And.intro Row142853.done (And.intro Row142854.done (And.intro Row142855.done (And.intro Row142856.done (Row142857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142858.done (And.intro Row142859.done (And.intro Row142860.done (And.intro Row142861.done (And.intro Row142862.done (And.intro Row142863.done (And.intro Row142864.done (And.intro Row142865.done (And.intro Row142866.done (Row142867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142868.done (And.intro Row142869.done (And.intro Row142870.done (And.intro Row142871.done (And.intro Row142872.done (And.intro Row142873.done (And.intro Row142874.done (And.intro Row142875.done (And.intro Row142876.done (Row142877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142878.done (And.intro Row142879.done (And.intro Row142880.done (And.intro Row142881.done (And.intro Row142882.done (And.intro Row142883.done (And.intro Row142884.done (And.intro Row142885.done (And.intro Row142886.done (Row142887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142888.done (And.intro Row142889.done (And.intro Row142890.done (And.intro Row142891.done (And.intro Row142892.done (And.intro Row142893.done (And.intro Row142894.done (And.intro Row142895.done (And.intro Row142896.done (Row142897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142898.done (And.intro Row142899.done (And.intro Row142900.done (And.intro Row142901.done (And.intro Row142902.done (And.intro Row142903.done (And.intro Row142904.done (And.intro Row142905.done (And.intro Row142906.done (Row142907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142908.done (And.intro Row142909.done (And.intro Row142910.done (And.intro Row142911.done (And.intro Row142912.done (And.intro Row142913.done (And.intro Row142914.done (And.intro Row142915.done (And.intro Row142916.done (Row142917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142918.done (And.intro Row142919.done (And.intro Row142920.done (And.intro Row142921.done (And.intro Row142922.done (And.intro Row142923.done (And.intro Row142924.done (And.intro Row142925.done (And.intro Row142926.done (Row142927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142928.done (And.intro Row142929.done (And.intro Row142930.done (And.intro Row142931.done (And.intro Row142932.done (And.intro Row142933.done (And.intro Row142934.done (And.intro Row142935.done (And.intro Row142936.done (Row142937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142938.done (And.intro Row142939.done (And.intro Row142940.done (And.intro Row142941.done (And.intro Row142942.done (And.intro Row142943.done (And.intro Row142944.done (And.intro Row142945.done (And.intro Row142946.done (Row142947.done)))))))))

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
end Elkies28.ScalarShards.G093
