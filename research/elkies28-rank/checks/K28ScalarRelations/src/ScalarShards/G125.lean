import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z026
import roots.K28Z027

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G125
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem371 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C371.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem372 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C372.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem373 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C373.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem374 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C374.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))

namespace Row146048
local instance : Fact (Nat.Prime 941839) := ⟨Elkies28.K28Z026.datum845.prime⟩
noncomputable def split : SplitData 941839 where
  t0 := Elkies28.K28Z026.datum845.translatedRoot
  t1 := Elkies28.K28Z026.datum846.translatedRoot
  t2 := Elkies28.K28Z026.datum847.translatedRoot
  exponent := Elkies28.K28Z026.datum845.exponent
  root0 := Elkies28.K28Z026.datum845.root
  root1 := Elkies28.K28Z026.datum846.root
  root2 := Elkies28.K28Z026.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74262, by decide⟩ ⟨74263, by decide⟩ ⟨74264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146048) = [(74262, 2), (74263, 2), (74264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum845 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum846 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum847 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum845 (mem371 Elkies28.K28Z026.datum845 hm0) ⟨74262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum846 (mem371 Elkies28.K28Z026.datum846 hm1) ⟨74263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum847 (mem371 Elkies28.K28Z026.datum847 hm2) ⟨74264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146048

namespace Row146049
local instance : Fact (Nat.Prime 942037) := ⟨Elkies28.K28Z026.datum856.prime⟩
noncomputable def split : SplitData 942037 where
  t0 := Elkies28.K28Z026.datum856.translatedRoot
  t1 := Elkies28.K28Z026.datum857.translatedRoot
  t2 := Elkies28.K28Z026.datum858.translatedRoot
  exponent := Elkies28.K28Z026.datum856.exponent
  root0 := Elkies28.K28Z026.datum856.root
  root1 := Elkies28.K28Z026.datum857.root
  root2 := Elkies28.K28Z026.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74273, by decide⟩ ⟨74274, by decide⟩ ⟨74275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146049) = [(74273, 2), (74274, 2), (74275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum856 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum857 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum858 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum856 (mem371 Elkies28.K28Z026.datum856 hm0) ⟨74273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum857 (mem371 Elkies28.K28Z026.datum857 hm1) ⟨74274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum858 (mem371 Elkies28.K28Z026.datum858 hm2) ⟨74275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146049

namespace Row146050
local instance : Fact (Nat.Prime 942061) := ⟨Elkies28.K28Z026.datum861.prime⟩
noncomputable def split : SplitData 942061 where
  t0 := Elkies28.K28Z026.datum861.translatedRoot
  t1 := Elkies28.K28Z026.datum862.translatedRoot
  t2 := Elkies28.K28Z026.datum863.translatedRoot
  exponent := Elkies28.K28Z026.datum861.exponent
  root0 := Elkies28.K28Z026.datum861.root
  root1 := Elkies28.K28Z026.datum862.root
  root2 := Elkies28.K28Z026.datum863.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74278, by decide⟩ ⟨74279, by decide⟩ ⟨74280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146050) = [(74278, 2), (74279, 2), (74280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum861 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum862 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum863 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum861 (mem371 Elkies28.K28Z026.datum861 hm0) ⟨74278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum862 (mem371 Elkies28.K28Z026.datum862 hm1) ⟨74279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum863 (mem371 Elkies28.K28Z026.datum863 hm2) ⟨74280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146050

namespace Row146051
local instance : Fact (Nat.Prime 942199) := ⟨Elkies28.K28Z026.datum869.prime⟩
noncomputable def split : SplitData 942199 where
  t0 := Elkies28.K28Z026.datum869.translatedRoot
  t1 := Elkies28.K28Z026.datum870.translatedRoot
  t2 := Elkies28.K28Z026.datum871.translatedRoot
  exponent := Elkies28.K28Z026.datum869.exponent
  root0 := Elkies28.K28Z026.datum869.root
  root1 := Elkies28.K28Z026.datum870.root
  root2 := Elkies28.K28Z026.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74286, by decide⟩ ⟨74287, by decide⟩ ⟨74288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146051) = [(74286, 2), (74287, 2), (74288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum869 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum870 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum871 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum869 (mem371 Elkies28.K28Z026.datum869 hm0) ⟨74286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum870 (mem371 Elkies28.K28Z026.datum870 hm1) ⟨74287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum871 (mem371 Elkies28.K28Z026.datum871 hm2) ⟨74288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146051

namespace Row146052
local instance : Fact (Nat.Prime 942217) := ⟨Elkies28.K28Z026.datum872.prime⟩
noncomputable def split : SplitData 942217 where
  t0 := Elkies28.K28Z026.datum872.translatedRoot
  t1 := Elkies28.K28Z026.datum873.translatedRoot
  t2 := Elkies28.K28Z026.datum874.translatedRoot
  exponent := Elkies28.K28Z026.datum872.exponent
  root0 := Elkies28.K28Z026.datum872.root
  root1 := Elkies28.K28Z026.datum873.root
  root2 := Elkies28.K28Z026.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74289, by decide⟩ ⟨74290, by decide⟩ ⟨74291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146052) = [(74289, 2), (74290, 2), (74291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum872 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum873 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum874 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum872 (mem371 Elkies28.K28Z026.datum872 hm0) ⟨74289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum873 (mem371 Elkies28.K28Z026.datum873 hm1) ⟨74290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum874 (mem371 Elkies28.K28Z026.datum874 hm2) ⟨74291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146052

namespace Row146053
local instance : Fact (Nat.Prime 942257) := ⟨Elkies28.K28Z026.datum876.prime⟩
noncomputable def split : SplitData 942257 where
  t0 := Elkies28.K28Z026.datum876.translatedRoot
  t1 := Elkies28.K28Z026.datum877.translatedRoot
  t2 := Elkies28.K28Z026.datum878.translatedRoot
  exponent := Elkies28.K28Z026.datum876.exponent
  root0 := Elkies28.K28Z026.datum876.root
  root1 := Elkies28.K28Z026.datum877.root
  root2 := Elkies28.K28Z026.datum878.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74293, by decide⟩ ⟨74294, by decide⟩ ⟨74295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146053) = [(74293, 2), (74294, 2), (74295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum876 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum877 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum878 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum876 (mem371 Elkies28.K28Z026.datum876 hm0) ⟨74293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum877 (mem371 Elkies28.K28Z026.datum877 hm1) ⟨74294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum878 (mem371 Elkies28.K28Z026.datum878 hm2) ⟨74295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146053

namespace Row146054
local instance : Fact (Nat.Prime 942301) := ⟨Elkies28.K28Z026.datum879.prime⟩
noncomputable def split : SplitData 942301 where
  t0 := Elkies28.K28Z026.datum879.translatedRoot
  t1 := Elkies28.K28Z026.datum880.translatedRoot
  t2 := Elkies28.K28Z026.datum881.translatedRoot
  exponent := Elkies28.K28Z026.datum879.exponent
  root0 := Elkies28.K28Z026.datum879.root
  root1 := Elkies28.K28Z026.datum880.root
  root2 := Elkies28.K28Z026.datum881.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74296, by decide⟩ ⟨74297, by decide⟩ ⟨74298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146054) = [(74296, 2), (74297, 2), (74298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum879 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum880 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum881 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum879 (mem371 Elkies28.K28Z026.datum879 hm0) ⟨74296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum880 (mem371 Elkies28.K28Z026.datum880 hm1) ⟨74297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum881 (mem371 Elkies28.K28Z026.datum881 hm2) ⟨74298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146054

namespace Row146055
local instance : Fact (Nat.Prime 942371) := ⟨Elkies28.K28Z026.datum886.prime⟩
noncomputable def split : SplitData 942371 where
  t0 := Elkies28.K28Z026.datum886.translatedRoot
  t1 := Elkies28.K28Z026.datum887.translatedRoot
  t2 := Elkies28.K28Z026.datum888.translatedRoot
  exponent := Elkies28.K28Z026.datum886.exponent
  root0 := Elkies28.K28Z026.datum886.root
  root1 := Elkies28.K28Z026.datum887.root
  root2 := Elkies28.K28Z026.datum888.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74303, by decide⟩ ⟨74304, by decide⟩ ⟨74305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146055) = [(74303, 2), (74304, 2), (74305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum886 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum887 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum888 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum886 (mem371 Elkies28.K28Z026.datum886 hm0) ⟨74303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum887 (mem371 Elkies28.K28Z026.datum887 hm1) ⟨74304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum888 (mem371 Elkies28.K28Z026.datum888 hm2) ⟨74305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146055

namespace Row146056
local instance : Fact (Nat.Prime 942479) := ⟨Elkies28.K28Z026.datum893.prime⟩
noncomputable def split : SplitData 942479 where
  t0 := Elkies28.K28Z026.datum893.translatedRoot
  t1 := Elkies28.K28Z026.datum894.translatedRoot
  t2 := Elkies28.K28Z026.datum895.translatedRoot
  exponent := Elkies28.K28Z026.datum893.exponent
  root0 := Elkies28.K28Z026.datum893.root
  root1 := Elkies28.K28Z026.datum894.root
  root2 := Elkies28.K28Z026.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74310, by decide⟩ ⟨74311, by decide⟩ ⟨74312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146056) = [(74310, 2), (74311, 2), (74312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum893 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum894 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum895 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum893 (mem371 Elkies28.K28Z026.datum893 hm0) ⟨74310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum894 (mem371 Elkies28.K28Z026.datum894 hm1) ⟨74311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum895 (mem371 Elkies28.K28Z026.datum895 hm2) ⟨74312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146056

namespace Row146057
local instance : Fact (Nat.Prime 942509) := ⟨Elkies28.K28Z026.datum896.prime⟩
noncomputable def split : SplitData 942509 where
  t0 := Elkies28.K28Z026.datum896.translatedRoot
  t1 := Elkies28.K28Z026.datum897.translatedRoot
  t2 := Elkies28.K28Z026.datum898.translatedRoot
  exponent := Elkies28.K28Z026.datum896.exponent
  root0 := Elkies28.K28Z026.datum896.root
  root1 := Elkies28.K28Z026.datum897.root
  root2 := Elkies28.K28Z026.datum898.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74313, by decide⟩ ⟨74314, by decide⟩ ⟨74315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146057) = [(74313, 2), (74314, 2), (74315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum896 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum897 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum898 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum896 (mem371 Elkies28.K28Z026.datum896 hm0) ⟨74313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum897 (mem371 Elkies28.K28Z026.datum897 hm1) ⟨74314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum898 (mem371 Elkies28.K28Z026.datum898 hm2) ⟨74315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146057

namespace Row146058
local instance : Fact (Nat.Prime 942661) := ⟨Elkies28.K28Z026.datum902.prime⟩
noncomputable def split : SplitData 942661 where
  t0 := Elkies28.K28Z026.datum902.translatedRoot
  t1 := Elkies28.K28Z026.datum903.translatedRoot
  t2 := Elkies28.K28Z026.datum904.translatedRoot
  exponent := Elkies28.K28Z026.datum902.exponent
  root0 := Elkies28.K28Z026.datum902.root
  root1 := Elkies28.K28Z026.datum903.root
  root2 := Elkies28.K28Z026.datum904.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74319, by decide⟩ ⟨74320, by decide⟩ ⟨74321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146058) = [(74319, 2), (74320, 2), (74321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum902 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum903 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum904 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum902 (mem371 Elkies28.K28Z026.datum902 hm0) ⟨74319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum903 (mem371 Elkies28.K28Z026.datum903 hm1) ⟨74320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum904 (mem371 Elkies28.K28Z026.datum904 hm2) ⟨74321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146058

namespace Row146059
local instance : Fact (Nat.Prime 942691) := ⟨Elkies28.K28Z026.datum905.prime⟩
noncomputable def split : SplitData 942691 where
  t0 := Elkies28.K28Z026.datum905.translatedRoot
  t1 := Elkies28.K28Z026.datum906.translatedRoot
  t2 := Elkies28.K28Z026.datum907.translatedRoot
  exponent := Elkies28.K28Z026.datum905.exponent
  root0 := Elkies28.K28Z026.datum905.root
  root1 := Elkies28.K28Z026.datum906.root
  root2 := Elkies28.K28Z026.datum907.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74322, by decide⟩ ⟨74323, by decide⟩ ⟨74324, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146059) = [(74322, 2), (74323, 2), (74324, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum905 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum906 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum907 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum905 (mem371 Elkies28.K28Z026.datum905 hm0) ⟨74322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum906 (mem371 Elkies28.K28Z026.datum906 hm1) ⟨74323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum907 (mem371 Elkies28.K28Z026.datum907 hm2) ⟨74324, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146059

namespace Row146060
local instance : Fact (Nat.Prime 942763) := ⟨Elkies28.K28Z026.datum912.prime⟩
noncomputable def split : SplitData 942763 where
  t0 := Elkies28.K28Z026.datum912.translatedRoot
  t1 := Elkies28.K28Z026.datum913.translatedRoot
  t2 := Elkies28.K28Z026.datum914.translatedRoot
  exponent := Elkies28.K28Z026.datum912.exponent
  root0 := Elkies28.K28Z026.datum912.root
  root1 := Elkies28.K28Z026.datum913.root
  root2 := Elkies28.K28Z026.datum914.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74329, by decide⟩ ⟨74330, by decide⟩ ⟨74331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146060) = [(74329, 2), (74330, 2), (74331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum912 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum913 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum914 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum912 (mem371 Elkies28.K28Z026.datum912 hm0) ⟨74329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum913 (mem371 Elkies28.K28Z026.datum913 hm1) ⟨74330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum914 (mem371 Elkies28.K28Z026.datum914 hm2) ⟨74331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146060

namespace Row146061
local instance : Fact (Nat.Prime 942787) := ⟨Elkies28.K28Z026.datum916.prime⟩
noncomputable def split : SplitData 942787 where
  t0 := Elkies28.K28Z026.datum916.translatedRoot
  t1 := Elkies28.K28Z026.datum917.translatedRoot
  t2 := Elkies28.K28Z026.datum918.translatedRoot
  exponent := Elkies28.K28Z026.datum916.exponent
  root0 := Elkies28.K28Z026.datum916.root
  root1 := Elkies28.K28Z026.datum917.root
  root2 := Elkies28.K28Z026.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74333, by decide⟩ ⟨74334, by decide⟩ ⟨74335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146061) = [(74333, 2), (74334, 2), (74335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum916 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum917 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum918 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum916 (mem371 Elkies28.K28Z026.datum916 hm0) ⟨74333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum917 (mem371 Elkies28.K28Z026.datum917 hm1) ⟨74334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum918 (mem371 Elkies28.K28Z026.datum918 hm2) ⟨74335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146061

namespace Row146062
local instance : Fact (Nat.Prime 943009) := ⟨Elkies28.K28Z026.datum927.prime⟩
noncomputable def split : SplitData 943009 where
  t0 := Elkies28.K28Z026.datum927.translatedRoot
  t1 := Elkies28.K28Z026.datum928.translatedRoot
  t2 := Elkies28.K28Z026.datum929.translatedRoot
  exponent := Elkies28.K28Z026.datum927.exponent
  root0 := Elkies28.K28Z026.datum927.root
  root1 := Elkies28.K28Z026.datum928.root
  root2 := Elkies28.K28Z026.datum929.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74344, by decide⟩ ⟨74345, by decide⟩ ⟨74346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146062) = [(74344, 2), (74345, 2), (74346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum927 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum928 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum929 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum927 (mem371 Elkies28.K28Z026.datum927 hm0) ⟨74344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum928 (mem371 Elkies28.K28Z026.datum928 hm1) ⟨74345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum929 (mem371 Elkies28.K28Z026.datum929 hm2) ⟨74346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146062

namespace Row146063
local instance : Fact (Nat.Prime 943031) := ⟨Elkies28.K28Z026.datum931.prime⟩
noncomputable def split : SplitData 943031 where
  t0 := Elkies28.K28Z026.datum931.translatedRoot
  t1 := Elkies28.K28Z026.datum932.translatedRoot
  t2 := Elkies28.K28Z026.datum933.translatedRoot
  exponent := Elkies28.K28Z026.datum931.exponent
  root0 := Elkies28.K28Z026.datum931.root
  root1 := Elkies28.K28Z026.datum932.root
  root2 := Elkies28.K28Z026.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74348, by decide⟩ ⟨74349, by decide⟩ ⟨74350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146063) = [(74348, 2), (74349, 2), (74350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum931 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum932 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum933 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum931 (mem371 Elkies28.K28Z026.datum931 hm0) ⟨74348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum932 (mem371 Elkies28.K28Z026.datum932 hm1) ⟨74349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum933 (mem371 Elkies28.K28Z026.datum933 hm2) ⟨74350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146063

namespace Row146064
local instance : Fact (Nat.Prime 943213) := ⟨Elkies28.K28Z026.datum940.prime⟩
noncomputable def split : SplitData 943213 where
  t0 := Elkies28.K28Z026.datum940.translatedRoot
  t1 := Elkies28.K28Z026.datum941.translatedRoot
  t2 := Elkies28.K28Z026.datum942.translatedRoot
  exponent := Elkies28.K28Z026.datum940.exponent
  root0 := Elkies28.K28Z026.datum940.root
  root1 := Elkies28.K28Z026.datum941.root
  root2 := Elkies28.K28Z026.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74357, by decide⟩ ⟨74358, by decide⟩ ⟨74359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146064) = [(74357, 2), (74358, 2), (74359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum940 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum941 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum942 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum940 (mem371 Elkies28.K28Z026.datum940 hm0) ⟨74357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum941 (mem371 Elkies28.K28Z026.datum941 hm1) ⟨74358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum942 (mem371 Elkies28.K28Z026.datum942 hm2) ⟨74359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146064

namespace Row146065
local instance : Fact (Nat.Prime 943231) := ⟨Elkies28.K28Z026.datum944.prime⟩
noncomputable def split : SplitData 943231 where
  t0 := Elkies28.K28Z026.datum944.translatedRoot
  t1 := Elkies28.K28Z026.datum945.translatedRoot
  t2 := Elkies28.K28Z026.datum946.translatedRoot
  exponent := Elkies28.K28Z026.datum944.exponent
  root0 := Elkies28.K28Z026.datum944.root
  root1 := Elkies28.K28Z026.datum945.root
  root2 := Elkies28.K28Z026.datum946.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74361, by decide⟩ ⟨74362, by decide⟩ ⟨74363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146065) = [(74361, 2), (74362, 2), (74363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum944 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum945 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum946 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum944 (mem371 Elkies28.K28Z026.datum944 hm0) ⟨74361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum945 (mem371 Elkies28.K28Z026.datum945 hm1) ⟨74362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum946 (mem371 Elkies28.K28Z026.datum946 hm2) ⟨74363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146065

namespace Row146066
local instance : Fact (Nat.Prime 943363) := ⟨Elkies28.K28Z026.datum954.prime⟩
noncomputable def split : SplitData 943363 where
  t0 := Elkies28.K28Z026.datum954.translatedRoot
  t1 := Elkies28.K28Z026.datum955.translatedRoot
  t2 := Elkies28.K28Z026.datum956.translatedRoot
  exponent := Elkies28.K28Z026.datum954.exponent
  root0 := Elkies28.K28Z026.datum954.root
  root1 := Elkies28.K28Z026.datum955.root
  root2 := Elkies28.K28Z026.datum956.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74371, by decide⟩ ⟨74372, by decide⟩ ⟨74373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146066) = [(74371, 2), (74372, 2), (74373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum954 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum955 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum956 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum954 (mem371 Elkies28.K28Z026.datum954 hm0) ⟨74371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum955 (mem371 Elkies28.K28Z026.datum955 hm1) ⟨74372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum956 (mem371 Elkies28.K28Z026.datum956 hm2) ⟨74373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146066

namespace Row146067
local instance : Fact (Nat.Prime 943367) := ⟨Elkies28.K28Z026.datum957.prime⟩
noncomputable def split : SplitData 943367 where
  t0 := Elkies28.K28Z026.datum957.translatedRoot
  t1 := Elkies28.K28Z026.datum958.translatedRoot
  t2 := Elkies28.K28Z026.datum959.translatedRoot
  exponent := Elkies28.K28Z026.datum957.exponent
  root0 := Elkies28.K28Z026.datum957.root
  root1 := Elkies28.K28Z026.datum958.root
  root2 := Elkies28.K28Z026.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74374, by decide⟩ ⟨74375, by decide⟩ ⟨74376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146067) = [(74374, 2), (74375, 2), (74376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum957 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum958 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum959 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum957 (mem371 Elkies28.K28Z026.datum957 hm0) ⟨74374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum958 (mem371 Elkies28.K28Z026.datum958 hm1) ⟨74375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum959 (mem371 Elkies28.K28Z026.datum959 hm2) ⟨74376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146067

namespace Row146068
local instance : Fact (Nat.Prime 943543) := ⟨Elkies28.K28Z026.datum966.prime⟩
noncomputable def split : SplitData 943543 where
  t0 := Elkies28.K28Z026.datum966.translatedRoot
  t1 := Elkies28.K28Z026.datum967.translatedRoot
  t2 := Elkies28.K28Z026.datum968.translatedRoot
  exponent := Elkies28.K28Z026.datum966.exponent
  root0 := Elkies28.K28Z026.datum966.root
  root1 := Elkies28.K28Z026.datum967.root
  root2 := Elkies28.K28Z026.datum968.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74383, by decide⟩ ⟨74384, by decide⟩ ⟨74385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146068) = [(74383, 2), (74384, 2), (74385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum966 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum967 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum968 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum966 (mem371 Elkies28.K28Z026.datum966 hm0) ⟨74383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum967 (mem371 Elkies28.K28Z026.datum967 hm1) ⟨74384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum968 (mem371 Elkies28.K28Z026.datum968 hm2) ⟨74385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146068

namespace Row146069
local instance : Fact (Nat.Prime 943601) := ⟨Elkies28.K28Z026.datum971.prime⟩
noncomputable def split : SplitData 943601 where
  t0 := Elkies28.K28Z026.datum971.translatedRoot
  t1 := Elkies28.K28Z026.datum972.translatedRoot
  t2 := Elkies28.K28Z026.datum973.translatedRoot
  exponent := Elkies28.K28Z026.datum971.exponent
  root0 := Elkies28.K28Z026.datum971.root
  root1 := Elkies28.K28Z026.datum972.root
  root2 := Elkies28.K28Z026.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74388, by decide⟩ ⟨74389, by decide⟩ ⟨74390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146069) = [(74388, 2), (74389, 2), (74390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum971 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum972 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum973 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum971 (mem371 Elkies28.K28Z026.datum971 hm0) ⟨74388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum972 (mem371 Elkies28.K28Z026.datum972 hm1) ⟨74389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum973 (mem371 Elkies28.K28Z026.datum973 hm2) ⟨74390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146069

namespace Row146070
local instance : Fact (Nat.Prime 943769) := ⟨Elkies28.K28Z026.datum979.prime⟩
noncomputable def split : SplitData 943769 where
  t0 := Elkies28.K28Z026.datum979.translatedRoot
  t1 := Elkies28.K28Z026.datum980.translatedRoot
  t2 := Elkies28.K28Z026.datum981.translatedRoot
  exponent := Elkies28.K28Z026.datum979.exponent
  root0 := Elkies28.K28Z026.datum979.root
  root1 := Elkies28.K28Z026.datum980.root
  root2 := Elkies28.K28Z026.datum981.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74396, by decide⟩ ⟨74397, by decide⟩ ⟨74398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146070) = [(74396, 2), (74397, 2), (74398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum979 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum980 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum981 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum979 (mem371 Elkies28.K28Z026.datum979 hm0) ⟨74396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum980 (mem371 Elkies28.K28Z026.datum980 hm1) ⟨74397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum981 (mem371 Elkies28.K28Z026.datum981 hm2) ⟨74398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146070

namespace Row146071
local instance : Fact (Nat.Prime 943777) := ⟨Elkies28.K28Z026.datum982.prime⟩
noncomputable def split : SplitData 943777 where
  t0 := Elkies28.K28Z026.datum982.translatedRoot
  t1 := Elkies28.K28Z026.datum983.translatedRoot
  t2 := Elkies28.K28Z026.datum984.translatedRoot
  exponent := Elkies28.K28Z026.datum982.exponent
  root0 := Elkies28.K28Z026.datum982.root
  root1 := Elkies28.K28Z026.datum983.root
  root2 := Elkies28.K28Z026.datum984.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74399, by decide⟩ ⟨74400, by decide⟩ ⟨74401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146071) = [(74399, 2), (74400, 2), (74401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum982 ∈ Elkies28.K28C371.rawData := by simp [Elkies28.K28C371.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum983 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum984 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum982 (mem371 Elkies28.K28Z026.datum982 hm0) ⟨74399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum983 (mem372 Elkies28.K28Z026.datum983 hm1) ⟨74400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum984 (mem372 Elkies28.K28Z026.datum984 hm2) ⟨74401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146071

namespace Row146072
local instance : Fact (Nat.Prime 943819) := ⟨Elkies28.K28Z026.datum987.prime⟩
noncomputable def split : SplitData 943819 where
  t0 := Elkies28.K28Z026.datum987.translatedRoot
  t1 := Elkies28.K28Z026.datum988.translatedRoot
  t2 := Elkies28.K28Z026.datum989.translatedRoot
  exponent := Elkies28.K28Z026.datum987.exponent
  root0 := Elkies28.K28Z026.datum987.root
  root1 := Elkies28.K28Z026.datum988.root
  root2 := Elkies28.K28Z026.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74404, by decide⟩ ⟨74405, by decide⟩ ⟨74406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146072) = [(74404, 2), (74405, 2), (74406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum987 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum988 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum989 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum987 (mem372 Elkies28.K28Z026.datum987 hm0) ⟨74404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum988 (mem372 Elkies28.K28Z026.datum988 hm1) ⟨74405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum989 (mem372 Elkies28.K28Z026.datum989 hm2) ⟨74406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146072

namespace Row146073
local instance : Fact (Nat.Prime 943843) := ⟨Elkies28.K28Z026.datum992.prime⟩
noncomputable def split : SplitData 943843 where
  t0 := Elkies28.K28Z026.datum992.translatedRoot
  t1 := Elkies28.K28Z026.datum993.translatedRoot
  t2 := Elkies28.K28Z026.datum994.translatedRoot
  exponent := Elkies28.K28Z026.datum992.exponent
  root0 := Elkies28.K28Z026.datum992.root
  root1 := Elkies28.K28Z026.datum993.root
  root2 := Elkies28.K28Z026.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74409, by decide⟩ ⟨74410, by decide⟩ ⟨74411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146073) = [(74409, 2), (74410, 2), (74411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum992 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum993 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum994 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum992 (mem372 Elkies28.K28Z026.datum992 hm0) ⟨74409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum993 (mem372 Elkies28.K28Z026.datum993 hm1) ⟨74410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum994 (mem372 Elkies28.K28Z026.datum994 hm2) ⟨74411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146073

namespace Row146074
local instance : Fact (Nat.Prime 944179) := ⟨Elkies28.K28Z027.datum007.prime⟩
noncomputable def split : SplitData 944179 where
  t0 := Elkies28.K28Z027.datum007.translatedRoot
  t1 := Elkies28.K28Z027.datum008.translatedRoot
  t2 := Elkies28.K28Z027.datum009.translatedRoot
  exponent := Elkies28.K28Z027.datum007.exponent
  root0 := Elkies28.K28Z027.datum007.root
  root1 := Elkies28.K28Z027.datum008.root
  root2 := Elkies28.K28Z027.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74424, by decide⟩ ⟨74425, by decide⟩ ⟨74426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146074) = [(74424, 2), (74425, 2), (74426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum007 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum008 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum009 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum007 (mem372 Elkies28.K28Z027.datum007 hm0) ⟨74424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum008 (mem372 Elkies28.K28Z027.datum008 hm1) ⟨74425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum009 (mem372 Elkies28.K28Z027.datum009 hm2) ⟨74426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146074

namespace Row146075
local instance : Fact (Nat.Prime 944257) := ⟨Elkies28.K28Z027.datum012.prime⟩
noncomputable def split : SplitData 944257 where
  t0 := Elkies28.K28Z027.datum012.translatedRoot
  t1 := Elkies28.K28Z027.datum013.translatedRoot
  t2 := Elkies28.K28Z027.datum014.translatedRoot
  exponent := Elkies28.K28Z027.datum012.exponent
  root0 := Elkies28.K28Z027.datum012.root
  root1 := Elkies28.K28Z027.datum013.root
  root2 := Elkies28.K28Z027.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74429, by decide⟩ ⟨74430, by decide⟩ ⟨74431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146075) = [(74429, 2), (74430, 2), (74431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum012 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum013 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum014 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum012 (mem372 Elkies28.K28Z027.datum012 hm0) ⟨74429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum013 (mem372 Elkies28.K28Z027.datum013 hm1) ⟨74430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum014 (mem372 Elkies28.K28Z027.datum014 hm2) ⟨74431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146075

namespace Row146076
local instance : Fact (Nat.Prime 944369) := ⟨Elkies28.K28Z027.datum019.prime⟩
noncomputable def split : SplitData 944369 where
  t0 := Elkies28.K28Z027.datum019.translatedRoot
  t1 := Elkies28.K28Z027.datum020.translatedRoot
  t2 := Elkies28.K28Z027.datum021.translatedRoot
  exponent := Elkies28.K28Z027.datum019.exponent
  root0 := Elkies28.K28Z027.datum019.root
  root1 := Elkies28.K28Z027.datum020.root
  root2 := Elkies28.K28Z027.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74436, by decide⟩ ⟨74437, by decide⟩ ⟨74438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146076) = [(74436, 2), (74437, 2), (74438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum019 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum020 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum021 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum019 (mem372 Elkies28.K28Z027.datum019 hm0) ⟨74436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum020 (mem372 Elkies28.K28Z027.datum020 hm1) ⟨74437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum021 (mem372 Elkies28.K28Z027.datum021 hm2) ⟨74438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146076

namespace Row146077
local instance : Fact (Nat.Prime 944453) := ⟨Elkies28.K28Z027.datum025.prime⟩
noncomputable def split : SplitData 944453 where
  t0 := Elkies28.K28Z027.datum025.translatedRoot
  t1 := Elkies28.K28Z027.datum026.translatedRoot
  t2 := Elkies28.K28Z027.datum027.translatedRoot
  exponent := Elkies28.K28Z027.datum025.exponent
  root0 := Elkies28.K28Z027.datum025.root
  root1 := Elkies28.K28Z027.datum026.root
  root2 := Elkies28.K28Z027.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74442, by decide⟩ ⟨74443, by decide⟩ ⟨74444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146077) = [(74442, 2), (74443, 2), (74444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum025 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum026 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum027 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum025 (mem372 Elkies28.K28Z027.datum025 hm0) ⟨74442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum026 (mem372 Elkies28.K28Z027.datum026 hm1) ⟨74443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum027 (mem372 Elkies28.K28Z027.datum027 hm2) ⟨74444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146077

namespace Row146078
local instance : Fact (Nat.Prime 944467) := ⟨Elkies28.K28Z027.datum028.prime⟩
noncomputable def split : SplitData 944467 where
  t0 := Elkies28.K28Z027.datum028.translatedRoot
  t1 := Elkies28.K28Z027.datum029.translatedRoot
  t2 := Elkies28.K28Z027.datum030.translatedRoot
  exponent := Elkies28.K28Z027.datum028.exponent
  root0 := Elkies28.K28Z027.datum028.root
  root1 := Elkies28.K28Z027.datum029.root
  root2 := Elkies28.K28Z027.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74445, by decide⟩ ⟨74446, by decide⟩ ⟨74447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146078) = [(74445, 2), (74446, 2), (74447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum028 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum029 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum030 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum028 (mem372 Elkies28.K28Z027.datum028 hm0) ⟨74445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum029 (mem372 Elkies28.K28Z027.datum029 hm1) ⟨74446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum030 (mem372 Elkies28.K28Z027.datum030 hm2) ⟨74447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146078

namespace Row146079
local instance : Fact (Nat.Prime 944519) := ⟨Elkies28.K28Z027.datum033.prime⟩
noncomputable def split : SplitData 944519 where
  t0 := Elkies28.K28Z027.datum033.translatedRoot
  t1 := Elkies28.K28Z027.datum034.translatedRoot
  t2 := Elkies28.K28Z027.datum035.translatedRoot
  exponent := Elkies28.K28Z027.datum033.exponent
  root0 := Elkies28.K28Z027.datum033.root
  root1 := Elkies28.K28Z027.datum034.root
  root2 := Elkies28.K28Z027.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74450, by decide⟩ ⟨74451, by decide⟩ ⟨74452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146079) = [(74450, 2), (74451, 2), (74452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum033 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum034 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum035 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum033 (mem372 Elkies28.K28Z027.datum033 hm0) ⟨74450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum034 (mem372 Elkies28.K28Z027.datum034 hm1) ⟨74451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum035 (mem372 Elkies28.K28Z027.datum035 hm2) ⟨74452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146079

namespace Row146080
local instance : Fact (Nat.Prime 944687) := ⟨Elkies28.K28Z027.datum043.prime⟩
noncomputable def split : SplitData 944687 where
  t0 := Elkies28.K28Z027.datum043.translatedRoot
  t1 := Elkies28.K28Z027.datum044.translatedRoot
  t2 := Elkies28.K28Z027.datum045.translatedRoot
  exponent := Elkies28.K28Z027.datum043.exponent
  root0 := Elkies28.K28Z027.datum043.root
  root1 := Elkies28.K28Z027.datum044.root
  root2 := Elkies28.K28Z027.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74460, by decide⟩ ⟨74461, by decide⟩ ⟨74462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146080) = [(74460, 2), (74461, 2), (74462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum043 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum044 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum045 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum043 (mem372 Elkies28.K28Z027.datum043 hm0) ⟨74460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum044 (mem372 Elkies28.K28Z027.datum044 hm1) ⟨74461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum045 (mem372 Elkies28.K28Z027.datum045 hm2) ⟨74462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146080

namespace Row146081
local instance : Fact (Nat.Prime 944711) := ⟨Elkies28.K28Z027.datum047.prime⟩
noncomputable def split : SplitData 944711 where
  t0 := Elkies28.K28Z027.datum047.translatedRoot
  t1 := Elkies28.K28Z027.datum048.translatedRoot
  t2 := Elkies28.K28Z027.datum049.translatedRoot
  exponent := Elkies28.K28Z027.datum047.exponent
  root0 := Elkies28.K28Z027.datum047.root
  root1 := Elkies28.K28Z027.datum048.root
  root2 := Elkies28.K28Z027.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74464, by decide⟩ ⟨74465, by decide⟩ ⟨74466, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146081) = [(74464, 2), (74465, 2), (74466, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum047 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum048 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum049 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum047 (mem372 Elkies28.K28Z027.datum047 hm0) ⟨74464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum048 (mem372 Elkies28.K28Z027.datum048 hm1) ⟨74465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum049 (mem372 Elkies28.K28Z027.datum049 hm2) ⟨74466, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146081

namespace Row146082
local instance : Fact (Nat.Prime 944717) := ⟨Elkies28.K28Z027.datum050.prime⟩
noncomputable def split : SplitData 944717 where
  t0 := Elkies28.K28Z027.datum050.translatedRoot
  t1 := Elkies28.K28Z027.datum051.translatedRoot
  t2 := Elkies28.K28Z027.datum052.translatedRoot
  exponent := Elkies28.K28Z027.datum050.exponent
  root0 := Elkies28.K28Z027.datum050.root
  root1 := Elkies28.K28Z027.datum051.root
  root2 := Elkies28.K28Z027.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74467, by decide⟩ ⟨74468, by decide⟩ ⟨74469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146082) = [(74467, 2), (74468, 2), (74469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum050 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum051 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum052 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum050 (mem372 Elkies28.K28Z027.datum050 hm0) ⟨74467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum051 (mem372 Elkies28.K28Z027.datum051 hm1) ⟨74468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum052 (mem372 Elkies28.K28Z027.datum052 hm2) ⟨74469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146082

namespace Row146083
local instance : Fact (Nat.Prime 944729) := ⟨Elkies28.K28Z027.datum053.prime⟩
noncomputable def split : SplitData 944729 where
  t0 := Elkies28.K28Z027.datum053.translatedRoot
  t1 := Elkies28.K28Z027.datum054.translatedRoot
  t2 := Elkies28.K28Z027.datum055.translatedRoot
  exponent := Elkies28.K28Z027.datum053.exponent
  root0 := Elkies28.K28Z027.datum053.root
  root1 := Elkies28.K28Z027.datum054.root
  root2 := Elkies28.K28Z027.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74470, by decide⟩ ⟨74471, by decide⟩ ⟨74472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146083) = [(74470, 2), (74471, 2), (74472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum053 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum054 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum055 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum053 (mem372 Elkies28.K28Z027.datum053 hm0) ⟨74470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum054 (mem372 Elkies28.K28Z027.datum054 hm1) ⟨74471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum055 (mem372 Elkies28.K28Z027.datum055 hm2) ⟨74472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146083

namespace Row146084
local instance : Fact (Nat.Prime 944873) := ⟨Elkies28.K28Z027.datum061.prime⟩
noncomputable def split : SplitData 944873 where
  t0 := Elkies28.K28Z027.datum061.translatedRoot
  t1 := Elkies28.K28Z027.datum062.translatedRoot
  t2 := Elkies28.K28Z027.datum063.translatedRoot
  exponent := Elkies28.K28Z027.datum061.exponent
  root0 := Elkies28.K28Z027.datum061.root
  root1 := Elkies28.K28Z027.datum062.root
  root2 := Elkies28.K28Z027.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74478, by decide⟩ ⟨74479, by decide⟩ ⟨74480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146084) = [(74478, 2), (74479, 2), (74480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum061 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum062 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum063 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum061 (mem372 Elkies28.K28Z027.datum061 hm0) ⟨74478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum062 (mem372 Elkies28.K28Z027.datum062 hm1) ⟨74479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum063 (mem372 Elkies28.K28Z027.datum063 hm2) ⟨74480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146084

namespace Row146085
local instance : Fact (Nat.Prime 944897) := ⟨Elkies28.K28Z027.datum065.prime⟩
noncomputable def split : SplitData 944897 where
  t0 := Elkies28.K28Z027.datum065.translatedRoot
  t1 := Elkies28.K28Z027.datum066.translatedRoot
  t2 := Elkies28.K28Z027.datum067.translatedRoot
  exponent := Elkies28.K28Z027.datum065.exponent
  root0 := Elkies28.K28Z027.datum065.root
  root1 := Elkies28.K28Z027.datum066.root
  root2 := Elkies28.K28Z027.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74482, by decide⟩ ⟨74483, by decide⟩ ⟨74484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146085) = [(74482, 2), (74483, 2), (74484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum065 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum066 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum067 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum065 (mem372 Elkies28.K28Z027.datum065 hm0) ⟨74482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum066 (mem372 Elkies28.K28Z027.datum066 hm1) ⟨74483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum067 (mem372 Elkies28.K28Z027.datum067 hm2) ⟨74484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146085

namespace Row146086
local instance : Fact (Nat.Prime 944899) := ⟨Elkies28.K28Z027.datum068.prime⟩
noncomputable def split : SplitData 944899 where
  t0 := Elkies28.K28Z027.datum068.translatedRoot
  t1 := Elkies28.K28Z027.datum069.translatedRoot
  t2 := Elkies28.K28Z027.datum070.translatedRoot
  exponent := Elkies28.K28Z027.datum068.exponent
  root0 := Elkies28.K28Z027.datum068.root
  root1 := Elkies28.K28Z027.datum069.root
  root2 := Elkies28.K28Z027.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74485, by decide⟩ ⟨74486, by decide⟩ ⟨74487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146086) = [(74485, 2), (74486, 2), (74487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum068 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum069 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum070 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum068 (mem372 Elkies28.K28Z027.datum068 hm0) ⟨74485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum069 (mem372 Elkies28.K28Z027.datum069 hm1) ⟨74486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum070 (mem372 Elkies28.K28Z027.datum070 hm2) ⟨74487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146086

namespace Row146087
local instance : Fact (Nat.Prime 945151) := ⟨Elkies28.K28Z027.datum077.prime⟩
noncomputable def split : SplitData 945151 where
  t0 := Elkies28.K28Z027.datum077.translatedRoot
  t1 := Elkies28.K28Z027.datum078.translatedRoot
  t2 := Elkies28.K28Z027.datum079.translatedRoot
  exponent := Elkies28.K28Z027.datum077.exponent
  root0 := Elkies28.K28Z027.datum077.root
  root1 := Elkies28.K28Z027.datum078.root
  root2 := Elkies28.K28Z027.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74494, by decide⟩ ⟨74495, by decide⟩ ⟨74496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146087) = [(74494, 2), (74495, 2), (74496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum077 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum078 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum079 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum077 (mem372 Elkies28.K28Z027.datum077 hm0) ⟨74494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum078 (mem372 Elkies28.K28Z027.datum078 hm1) ⟨74495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum079 (mem372 Elkies28.K28Z027.datum079 hm2) ⟨74496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146087

namespace Row146088
local instance : Fact (Nat.Prime 945211) := ⟨Elkies28.K28Z027.datum080.prime⟩
noncomputable def split : SplitData 945211 where
  t0 := Elkies28.K28Z027.datum080.translatedRoot
  t1 := Elkies28.K28Z027.datum081.translatedRoot
  t2 := Elkies28.K28Z027.datum082.translatedRoot
  exponent := Elkies28.K28Z027.datum080.exponent
  root0 := Elkies28.K28Z027.datum080.root
  root1 := Elkies28.K28Z027.datum081.root
  root2 := Elkies28.K28Z027.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74497, by decide⟩ ⟨74498, by decide⟩ ⟨74499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146088) = [(74497, 2), (74498, 2), (74499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum080 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum081 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum082 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum080 (mem372 Elkies28.K28Z027.datum080 hm0) ⟨74497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum081 (mem372 Elkies28.K28Z027.datum081 hm1) ⟨74498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum082 (mem372 Elkies28.K28Z027.datum082 hm2) ⟨74499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146088

namespace Row146089
local instance : Fact (Nat.Prime 945473) := ⟨Elkies28.K28Z027.datum094.prime⟩
noncomputable def split : SplitData 945473 where
  t0 := Elkies28.K28Z027.datum094.translatedRoot
  t1 := Elkies28.K28Z027.datum095.translatedRoot
  t2 := Elkies28.K28Z027.datum096.translatedRoot
  exponent := Elkies28.K28Z027.datum094.exponent
  root0 := Elkies28.K28Z027.datum094.root
  root1 := Elkies28.K28Z027.datum095.root
  root2 := Elkies28.K28Z027.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74511, by decide⟩ ⟨74512, by decide⟩ ⟨74513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146089) = [(74511, 2), (74512, 2), (74513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum094 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum095 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum096 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum094 (mem372 Elkies28.K28Z027.datum094 hm0) ⟨74511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum095 (mem372 Elkies28.K28Z027.datum095 hm1) ⟨74512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum096 (mem372 Elkies28.K28Z027.datum096 hm2) ⟨74513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146089

namespace Row146090
local instance : Fact (Nat.Prime 945673) := ⟨Elkies28.K28Z027.datum105.prime⟩
noncomputable def split : SplitData 945673 where
  t0 := Elkies28.K28Z027.datum105.translatedRoot
  t1 := Elkies28.K28Z027.datum106.translatedRoot
  t2 := Elkies28.K28Z027.datum107.translatedRoot
  exponent := Elkies28.K28Z027.datum105.exponent
  root0 := Elkies28.K28Z027.datum105.root
  root1 := Elkies28.K28Z027.datum106.root
  root2 := Elkies28.K28Z027.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74522, by decide⟩ ⟨74523, by decide⟩ ⟨74524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146090) = [(74522, 2), (74523, 2), (74524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum105 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum106 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum107 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum105 (mem372 Elkies28.K28Z027.datum105 hm0) ⟨74522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum106 (mem372 Elkies28.K28Z027.datum106 hm1) ⟨74523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum107 (mem372 Elkies28.K28Z027.datum107 hm2) ⟨74524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146090

namespace Row146091
local instance : Fact (Nat.Prime 945677) := ⟨Elkies28.K28Z027.datum108.prime⟩
noncomputable def split : SplitData 945677 where
  t0 := Elkies28.K28Z027.datum108.translatedRoot
  t1 := Elkies28.K28Z027.datum109.translatedRoot
  t2 := Elkies28.K28Z027.datum110.translatedRoot
  exponent := Elkies28.K28Z027.datum108.exponent
  root0 := Elkies28.K28Z027.datum108.root
  root1 := Elkies28.K28Z027.datum109.root
  root2 := Elkies28.K28Z027.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74525, by decide⟩ ⟨74526, by decide⟩ ⟨74527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146091) = [(74525, 2), (74526, 2), (74527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum108 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum109 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum110 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum108 (mem372 Elkies28.K28Z027.datum108 hm0) ⟨74525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum109 (mem372 Elkies28.K28Z027.datum109 hm1) ⟨74526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum110 (mem372 Elkies28.K28Z027.datum110 hm2) ⟨74527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146091

namespace Row146092
local instance : Fact (Nat.Prime 945817) := ⟨Elkies28.K28Z027.datum118.prime⟩
noncomputable def split : SplitData 945817 where
  t0 := Elkies28.K28Z027.datum118.translatedRoot
  t1 := Elkies28.K28Z027.datum119.translatedRoot
  t2 := Elkies28.K28Z027.datum120.translatedRoot
  exponent := Elkies28.K28Z027.datum118.exponent
  root0 := Elkies28.K28Z027.datum118.root
  root1 := Elkies28.K28Z027.datum119.root
  root2 := Elkies28.K28Z027.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74535, by decide⟩ ⟨74536, by decide⟩ ⟨74537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146092) = [(74535, 2), (74536, 2), (74537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum118 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum119 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum120 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum118 (mem372 Elkies28.K28Z027.datum118 hm0) ⟨74535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum119 (mem372 Elkies28.K28Z027.datum119 hm1) ⟨74536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum120 (mem372 Elkies28.K28Z027.datum120 hm2) ⟨74537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146092

namespace Row146093
local instance : Fact (Nat.Prime 945881) := ⟨Elkies28.K28Z027.datum123.prime⟩
noncomputable def split : SplitData 945881 where
  t0 := Elkies28.K28Z027.datum123.translatedRoot
  t1 := Elkies28.K28Z027.datum124.translatedRoot
  t2 := Elkies28.K28Z027.datum125.translatedRoot
  exponent := Elkies28.K28Z027.datum123.exponent
  root0 := Elkies28.K28Z027.datum123.root
  root1 := Elkies28.K28Z027.datum124.root
  root2 := Elkies28.K28Z027.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74540, by decide⟩ ⟨74541, by decide⟩ ⟨74542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146093) = [(74540, 2), (74541, 2), (74542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum123 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum124 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum125 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum123 (mem372 Elkies28.K28Z027.datum123 hm0) ⟨74540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum124 (mem372 Elkies28.K28Z027.datum124 hm1) ⟨74541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum125 (mem372 Elkies28.K28Z027.datum125 hm2) ⟨74542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146093

namespace Row146094
local instance : Fact (Nat.Prime 946091) := ⟨Elkies28.K28Z027.datum139.prime⟩
noncomputable def split : SplitData 946091 where
  t0 := Elkies28.K28Z027.datum139.translatedRoot
  t1 := Elkies28.K28Z027.datum140.translatedRoot
  t2 := Elkies28.K28Z027.datum141.translatedRoot
  exponent := Elkies28.K28Z027.datum139.exponent
  root0 := Elkies28.K28Z027.datum139.root
  root1 := Elkies28.K28Z027.datum140.root
  root2 := Elkies28.K28Z027.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74556, by decide⟩ ⟨74557, by decide⟩ ⟨74558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146094) = [(74556, 2), (74557, 2), (74558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum139 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum140 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum141 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum139 (mem372 Elkies28.K28Z027.datum139 hm0) ⟨74556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum140 (mem372 Elkies28.K28Z027.datum140 hm1) ⟨74557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum141 (mem372 Elkies28.K28Z027.datum141 hm2) ⟨74558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146094

namespace Row146095
local instance : Fact (Nat.Prime 946111) := ⟨Elkies28.K28Z027.datum143.prime⟩
noncomputable def split : SplitData 946111 where
  t0 := Elkies28.K28Z027.datum143.translatedRoot
  t1 := Elkies28.K28Z027.datum144.translatedRoot
  t2 := Elkies28.K28Z027.datum145.translatedRoot
  exponent := Elkies28.K28Z027.datum143.exponent
  root0 := Elkies28.K28Z027.datum143.root
  root1 := Elkies28.K28Z027.datum144.root
  root2 := Elkies28.K28Z027.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74560, by decide⟩ ⟨74561, by decide⟩ ⟨74562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146095) = [(74560, 2), (74561, 2), (74562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum143 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum144 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum145 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum143 (mem372 Elkies28.K28Z027.datum143 hm0) ⟨74560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum144 (mem372 Elkies28.K28Z027.datum144 hm1) ⟨74561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum145 (mem372 Elkies28.K28Z027.datum145 hm2) ⟨74562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146095

namespace Row146096
local instance : Fact (Nat.Prime 946133) := ⟨Elkies28.K28Z027.datum147.prime⟩
noncomputable def split : SplitData 946133 where
  t0 := Elkies28.K28Z027.datum147.translatedRoot
  t1 := Elkies28.K28Z027.datum148.translatedRoot
  t2 := Elkies28.K28Z027.datum149.translatedRoot
  exponent := Elkies28.K28Z027.datum147.exponent
  root0 := Elkies28.K28Z027.datum147.root
  root1 := Elkies28.K28Z027.datum148.root
  root2 := Elkies28.K28Z027.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74564, by decide⟩ ⟨74565, by decide⟩ ⟨74566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146096) = [(74564, 2), (74565, 2), (74566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum147 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum148 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum149 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum147 (mem372 Elkies28.K28Z027.datum147 hm0) ⟨74564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum148 (mem372 Elkies28.K28Z027.datum148 hm1) ⟨74565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum149 (mem372 Elkies28.K28Z027.datum149 hm2) ⟨74566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146096

namespace Row146097
local instance : Fact (Nat.Prime 946273) := ⟨Elkies28.K28Z027.datum152.prime⟩
noncomputable def split : SplitData 946273 where
  t0 := Elkies28.K28Z027.datum152.translatedRoot
  t1 := Elkies28.K28Z027.datum153.translatedRoot
  t2 := Elkies28.K28Z027.datum154.translatedRoot
  exponent := Elkies28.K28Z027.datum152.exponent
  root0 := Elkies28.K28Z027.datum152.root
  root1 := Elkies28.K28Z027.datum153.root
  root2 := Elkies28.K28Z027.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74569, by decide⟩ ⟨74570, by decide⟩ ⟨74571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146097) = [(74569, 2), (74570, 2), (74571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum152 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum153 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum154 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum152 (mem372 Elkies28.K28Z027.datum152 hm0) ⟨74569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum153 (mem372 Elkies28.K28Z027.datum153 hm1) ⟨74570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum154 (mem372 Elkies28.K28Z027.datum154 hm2) ⟨74571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146097

namespace Row146098
local instance : Fact (Nat.Prime 946417) := ⟨Elkies28.K28Z027.datum161.prime⟩
noncomputable def split : SplitData 946417 where
  t0 := Elkies28.K28Z027.datum161.translatedRoot
  t1 := Elkies28.K28Z027.datum162.translatedRoot
  t2 := Elkies28.K28Z027.datum163.translatedRoot
  exponent := Elkies28.K28Z027.datum161.exponent
  root0 := Elkies28.K28Z027.datum161.root
  root1 := Elkies28.K28Z027.datum162.root
  root2 := Elkies28.K28Z027.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74578, by decide⟩ ⟨74579, by decide⟩ ⟨74580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146098) = [(74578, 2), (74579, 2), (74580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum161 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum162 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum163 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum161 (mem372 Elkies28.K28Z027.datum161 hm0) ⟨74578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum162 (mem372 Elkies28.K28Z027.datum162 hm1) ⟨74579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum163 (mem372 Elkies28.K28Z027.datum163 hm2) ⟨74580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146098

namespace Row146099
local instance : Fact (Nat.Prime 946453) := ⟨Elkies28.K28Z027.datum164.prime⟩
noncomputable def split : SplitData 946453 where
  t0 := Elkies28.K28Z027.datum164.translatedRoot
  t1 := Elkies28.K28Z027.datum165.translatedRoot
  t2 := Elkies28.K28Z027.datum166.translatedRoot
  exponent := Elkies28.K28Z027.datum164.exponent
  root0 := Elkies28.K28Z027.datum164.root
  root1 := Elkies28.K28Z027.datum165.root
  root2 := Elkies28.K28Z027.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74581, by decide⟩ ⟨74582, by decide⟩ ⟨74583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146099) = [(74581, 2), (74582, 2), (74583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum164 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum165 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum166 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum164 (mem372 Elkies28.K28Z027.datum164 hm0) ⟨74581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum165 (mem372 Elkies28.K28Z027.datum165 hm1) ⟨74582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum166 (mem372 Elkies28.K28Z027.datum166 hm2) ⟨74583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146099

namespace Row146100
local instance : Fact (Nat.Prime 946697) := ⟨Elkies28.K28Z027.datum173.prime⟩
noncomputable def split : SplitData 946697 where
  t0 := Elkies28.K28Z027.datum173.translatedRoot
  t1 := Elkies28.K28Z027.datum174.translatedRoot
  t2 := Elkies28.K28Z027.datum175.translatedRoot
  exponent := Elkies28.K28Z027.datum173.exponent
  root0 := Elkies28.K28Z027.datum173.root
  root1 := Elkies28.K28Z027.datum174.root
  root2 := Elkies28.K28Z027.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74590, by decide⟩ ⟨74591, by decide⟩ ⟨74592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146100) = [(74590, 2), (74591, 2), (74592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum173 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum174 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum175 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum173 (mem372 Elkies28.K28Z027.datum173 hm0) ⟨74590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum174 (mem372 Elkies28.K28Z027.datum174 hm1) ⟨74591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum175 (mem372 Elkies28.K28Z027.datum175 hm2) ⟨74592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146100

namespace Row146101
local instance : Fact (Nat.Prime 946753) := ⟨Elkies28.K28Z027.datum178.prime⟩
noncomputable def split : SplitData 946753 where
  t0 := Elkies28.K28Z027.datum178.translatedRoot
  t1 := Elkies28.K28Z027.datum179.translatedRoot
  t2 := Elkies28.K28Z027.datum180.translatedRoot
  exponent := Elkies28.K28Z027.datum178.exponent
  root0 := Elkies28.K28Z027.datum178.root
  root1 := Elkies28.K28Z027.datum179.root
  root2 := Elkies28.K28Z027.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74595, by decide⟩ ⟨74596, by decide⟩ ⟨74597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146101) = [(74595, 2), (74596, 2), (74597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum178 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum179 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum180 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum178 (mem372 Elkies28.K28Z027.datum178 hm0) ⟨74595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum179 (mem372 Elkies28.K28Z027.datum179 hm1) ⟨74596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum180 (mem372 Elkies28.K28Z027.datum180 hm2) ⟨74597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146101

namespace Row146102
local instance : Fact (Nat.Prime 946783) := ⟨Elkies28.K28Z027.datum182.prime⟩
noncomputable def split : SplitData 946783 where
  t0 := Elkies28.K28Z027.datum182.translatedRoot
  t1 := Elkies28.K28Z027.datum183.translatedRoot
  t2 := Elkies28.K28Z027.datum184.translatedRoot
  exponent := Elkies28.K28Z027.datum182.exponent
  root0 := Elkies28.K28Z027.datum182.root
  root1 := Elkies28.K28Z027.datum183.root
  root2 := Elkies28.K28Z027.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74599, by decide⟩ ⟨74600, by decide⟩ ⟨74601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146102) = [(74599, 2), (74600, 2), (74601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum182 ∈ Elkies28.K28C372.rawData := by simp [Elkies28.K28C372.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum183 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum184 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum182 (mem372 Elkies28.K28Z027.datum182 hm0) ⟨74599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum183 (mem373 Elkies28.K28Z027.datum183 hm1) ⟨74600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum184 (mem373 Elkies28.K28Z027.datum184 hm2) ⟨74601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146102

namespace Row146103
local instance : Fact (Nat.Prime 946819) := ⟨Elkies28.K28Z027.datum186.prime⟩
noncomputable def split : SplitData 946819 where
  t0 := Elkies28.K28Z027.datum186.translatedRoot
  t1 := Elkies28.K28Z027.datum187.translatedRoot
  t2 := Elkies28.K28Z027.datum188.translatedRoot
  exponent := Elkies28.K28Z027.datum186.exponent
  root0 := Elkies28.K28Z027.datum186.root
  root1 := Elkies28.K28Z027.datum187.root
  root2 := Elkies28.K28Z027.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74603, by decide⟩ ⟨74604, by decide⟩ ⟨74605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146103) = [(74603, 2), (74604, 2), (74605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum186 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum187 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum188 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum186 (mem373 Elkies28.K28Z027.datum186 hm0) ⟨74603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum187 (mem373 Elkies28.K28Z027.datum187 hm1) ⟨74604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum188 (mem373 Elkies28.K28Z027.datum188 hm2) ⟨74605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146103

namespace Row146104
local instance : Fact (Nat.Prime 946877) := ⟨Elkies28.K28Z027.datum192.prime⟩
noncomputable def split : SplitData 946877 where
  t0 := Elkies28.K28Z027.datum192.translatedRoot
  t1 := Elkies28.K28Z027.datum193.translatedRoot
  t2 := Elkies28.K28Z027.datum194.translatedRoot
  exponent := Elkies28.K28Z027.datum192.exponent
  root0 := Elkies28.K28Z027.datum192.root
  root1 := Elkies28.K28Z027.datum193.root
  root2 := Elkies28.K28Z027.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74609, by decide⟩ ⟨74610, by decide⟩ ⟨74611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146104) = [(74609, 2), (74610, 2), (74611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum192 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum193 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum194 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum192 (mem373 Elkies28.K28Z027.datum192 hm0) ⟨74609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum193 (mem373 Elkies28.K28Z027.datum193 hm1) ⟨74610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum194 (mem373 Elkies28.K28Z027.datum194 hm2) ⟨74611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146104

namespace Row146105
local instance : Fact (Nat.Prime 947183) := ⟨Elkies28.K28Z027.datum206.prime⟩
noncomputable def split : SplitData 947183 where
  t0 := Elkies28.K28Z027.datum206.translatedRoot
  t1 := Elkies28.K28Z027.datum207.translatedRoot
  t2 := Elkies28.K28Z027.datum208.translatedRoot
  exponent := Elkies28.K28Z027.datum206.exponent
  root0 := Elkies28.K28Z027.datum206.root
  root1 := Elkies28.K28Z027.datum207.root
  root2 := Elkies28.K28Z027.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74623, by decide⟩ ⟨74624, by decide⟩ ⟨74625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146105) = [(74623, 2), (74624, 2), (74625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum206 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum207 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum208 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum206 (mem373 Elkies28.K28Z027.datum206 hm0) ⟨74623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum207 (mem373 Elkies28.K28Z027.datum207 hm1) ⟨74624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum208 (mem373 Elkies28.K28Z027.datum208 hm2) ⟨74625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146105

namespace Row146106
local instance : Fact (Nat.Prime 947203) := ⟨Elkies28.K28Z027.datum210.prime⟩
noncomputable def split : SplitData 947203 where
  t0 := Elkies28.K28Z027.datum210.translatedRoot
  t1 := Elkies28.K28Z027.datum211.translatedRoot
  t2 := Elkies28.K28Z027.datum212.translatedRoot
  exponent := Elkies28.K28Z027.datum210.exponent
  root0 := Elkies28.K28Z027.datum210.root
  root1 := Elkies28.K28Z027.datum211.root
  root2 := Elkies28.K28Z027.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74627, by decide⟩ ⟨74628, by decide⟩ ⟨74629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146106) = [(74627, 2), (74628, 2), (74629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum210 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum211 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum212 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum210 (mem373 Elkies28.K28Z027.datum210 hm0) ⟨74627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum211 (mem373 Elkies28.K28Z027.datum211 hm1) ⟨74628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum212 (mem373 Elkies28.K28Z027.datum212 hm2) ⟨74629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146106

namespace Row146107
local instance : Fact (Nat.Prime 947483) := ⟨Elkies28.K28Z027.datum225.prime⟩
noncomputable def split : SplitData 947483 where
  t0 := Elkies28.K28Z027.datum225.translatedRoot
  t1 := Elkies28.K28Z027.datum226.translatedRoot
  t2 := Elkies28.K28Z027.datum227.translatedRoot
  exponent := Elkies28.K28Z027.datum225.exponent
  root0 := Elkies28.K28Z027.datum225.root
  root1 := Elkies28.K28Z027.datum226.root
  root2 := Elkies28.K28Z027.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74642, by decide⟩ ⟨74643, by decide⟩ ⟨74644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146107) = [(74642, 2), (74643, 2), (74644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum225 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum226 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum227 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum225 (mem373 Elkies28.K28Z027.datum225 hm0) ⟨74642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum226 (mem373 Elkies28.K28Z027.datum226 hm1) ⟨74643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum227 (mem373 Elkies28.K28Z027.datum227 hm2) ⟨74644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146107

namespace Row146108
local instance : Fact (Nat.Prime 947509) := ⟨Elkies28.K28Z027.datum229.prime⟩
noncomputable def split : SplitData 947509 where
  t0 := Elkies28.K28Z027.datum229.translatedRoot
  t1 := Elkies28.K28Z027.datum230.translatedRoot
  t2 := Elkies28.K28Z027.datum231.translatedRoot
  exponent := Elkies28.K28Z027.datum229.exponent
  root0 := Elkies28.K28Z027.datum229.root
  root1 := Elkies28.K28Z027.datum230.root
  root2 := Elkies28.K28Z027.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74646, by decide⟩ ⟨74647, by decide⟩ ⟨74648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146108) = [(74646, 2), (74647, 2), (74648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum229 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum230 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum231 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum229 (mem373 Elkies28.K28Z027.datum229 hm0) ⟨74646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum230 (mem373 Elkies28.K28Z027.datum230 hm1) ⟨74647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum231 (mem373 Elkies28.K28Z027.datum231 hm2) ⟨74648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146108

namespace Row146109
local instance : Fact (Nat.Prime 947603) := ⟨Elkies28.K28Z027.datum234.prime⟩
noncomputable def split : SplitData 947603 where
  t0 := Elkies28.K28Z027.datum234.translatedRoot
  t1 := Elkies28.K28Z027.datum235.translatedRoot
  t2 := Elkies28.K28Z027.datum236.translatedRoot
  exponent := Elkies28.K28Z027.datum234.exponent
  root0 := Elkies28.K28Z027.datum234.root
  root1 := Elkies28.K28Z027.datum235.root
  root2 := Elkies28.K28Z027.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74651, by decide⟩ ⟨74652, by decide⟩ ⟨74653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146109) = [(74651, 2), (74652, 2), (74653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum234 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum235 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum236 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum234 (mem373 Elkies28.K28Z027.datum234 hm0) ⟨74651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum235 (mem373 Elkies28.K28Z027.datum235 hm1) ⟨74652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum236 (mem373 Elkies28.K28Z027.datum236 hm2) ⟨74653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146109

namespace Row146110
local instance : Fact (Nat.Prime 947707) := ⟨Elkies28.K28Z027.datum241.prime⟩
noncomputable def split : SplitData 947707 where
  t0 := Elkies28.K28Z027.datum241.translatedRoot
  t1 := Elkies28.K28Z027.datum242.translatedRoot
  t2 := Elkies28.K28Z027.datum243.translatedRoot
  exponent := Elkies28.K28Z027.datum241.exponent
  root0 := Elkies28.K28Z027.datum241.root
  root1 := Elkies28.K28Z027.datum242.root
  root2 := Elkies28.K28Z027.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74658, by decide⟩ ⟨74659, by decide⟩ ⟨74660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146110) = [(74658, 2), (74659, 2), (74660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum241 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum242 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum243 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum241 (mem373 Elkies28.K28Z027.datum241 hm0) ⟨74658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum242 (mem373 Elkies28.K28Z027.datum242 hm1) ⟨74659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum243 (mem373 Elkies28.K28Z027.datum243 hm2) ⟨74660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146110

namespace Row146111
local instance : Fact (Nat.Prime 947729) := ⟨Elkies28.K28Z027.datum246.prime⟩
noncomputable def split : SplitData 947729 where
  t0 := Elkies28.K28Z027.datum246.translatedRoot
  t1 := Elkies28.K28Z027.datum247.translatedRoot
  t2 := Elkies28.K28Z027.datum248.translatedRoot
  exponent := Elkies28.K28Z027.datum246.exponent
  root0 := Elkies28.K28Z027.datum246.root
  root1 := Elkies28.K28Z027.datum247.root
  root2 := Elkies28.K28Z027.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74663, by decide⟩ ⟨74664, by decide⟩ ⟨74665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146111) = [(74663, 2), (74664, 2), (74665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum246 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum247 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum248 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum246 (mem373 Elkies28.K28Z027.datum246 hm0) ⟨74663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum247 (mem373 Elkies28.K28Z027.datum247 hm1) ⟨74664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum248 (mem373 Elkies28.K28Z027.datum248 hm2) ⟨74665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146111

namespace Row146112
local instance : Fact (Nat.Prime 947741) := ⟨Elkies28.K28Z027.datum249.prime⟩
noncomputable def split : SplitData 947741 where
  t0 := Elkies28.K28Z027.datum249.translatedRoot
  t1 := Elkies28.K28Z027.datum250.translatedRoot
  t2 := Elkies28.K28Z027.datum251.translatedRoot
  exponent := Elkies28.K28Z027.datum249.exponent
  root0 := Elkies28.K28Z027.datum249.root
  root1 := Elkies28.K28Z027.datum250.root
  root2 := Elkies28.K28Z027.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74666, by decide⟩ ⟨74667, by decide⟩ ⟨74668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146112) = [(74666, 2), (74667, 2), (74668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum249 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum250 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum251 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum249 (mem373 Elkies28.K28Z027.datum249 hm0) ⟨74666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum250 (mem373 Elkies28.K28Z027.datum250 hm1) ⟨74667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum251 (mem373 Elkies28.K28Z027.datum251 hm2) ⟨74668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146112

namespace Row146113
local instance : Fact (Nat.Prime 947987) := ⟨Elkies28.K28Z027.datum261.prime⟩
noncomputable def split : SplitData 947987 where
  t0 := Elkies28.K28Z027.datum261.translatedRoot
  t1 := Elkies28.K28Z027.datum262.translatedRoot
  t2 := Elkies28.K28Z027.datum263.translatedRoot
  exponent := Elkies28.K28Z027.datum261.exponent
  root0 := Elkies28.K28Z027.datum261.root
  root1 := Elkies28.K28Z027.datum262.root
  root2 := Elkies28.K28Z027.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74678, by decide⟩ ⟨74679, by decide⟩ ⟨74680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146113) = [(74678, 2), (74679, 2), (74680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum261 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum262 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum263 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum261 (mem373 Elkies28.K28Z027.datum261 hm0) ⟨74678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum262 (mem373 Elkies28.K28Z027.datum262 hm1) ⟨74679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum263 (mem373 Elkies28.K28Z027.datum263 hm2) ⟨74680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146113

namespace Row146114
local instance : Fact (Nat.Prime 948049) := ⟨Elkies28.K28Z027.datum266.prime⟩
noncomputable def split : SplitData 948049 where
  t0 := Elkies28.K28Z027.datum266.translatedRoot
  t1 := Elkies28.K28Z027.datum267.translatedRoot
  t2 := Elkies28.K28Z027.datum268.translatedRoot
  exponent := Elkies28.K28Z027.datum266.exponent
  root0 := Elkies28.K28Z027.datum266.root
  root1 := Elkies28.K28Z027.datum267.root
  root2 := Elkies28.K28Z027.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74683, by decide⟩ ⟨74684, by decide⟩ ⟨74685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146114) = [(74683, 2), (74684, 2), (74685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum266 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum267 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum268 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum266 (mem373 Elkies28.K28Z027.datum266 hm0) ⟨74683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum267 (mem373 Elkies28.K28Z027.datum267 hm1) ⟨74684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum268 (mem373 Elkies28.K28Z027.datum268 hm2) ⟨74685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146114

namespace Row146115
local instance : Fact (Nat.Prime 948253) := ⟨Elkies28.K28Z027.datum275.prime⟩
noncomputable def split : SplitData 948253 where
  t0 := Elkies28.K28Z027.datum275.translatedRoot
  t1 := Elkies28.K28Z027.datum276.translatedRoot
  t2 := Elkies28.K28Z027.datum277.translatedRoot
  exponent := Elkies28.K28Z027.datum275.exponent
  root0 := Elkies28.K28Z027.datum275.root
  root1 := Elkies28.K28Z027.datum276.root
  root2 := Elkies28.K28Z027.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74692, by decide⟩ ⟨74693, by decide⟩ ⟨74694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146115) = [(74692, 2), (74693, 2), (74694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum275 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum276 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum277 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum275 (mem373 Elkies28.K28Z027.datum275 hm0) ⟨74692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum276 (mem373 Elkies28.K28Z027.datum276 hm1) ⟨74693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum277 (mem373 Elkies28.K28Z027.datum277 hm2) ⟨74694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146115

namespace Row146116
local instance : Fact (Nat.Prime 948317) := ⟨Elkies28.K28Z027.datum280.prime⟩
noncomputable def split : SplitData 948317 where
  t0 := Elkies28.K28Z027.datum280.translatedRoot
  t1 := Elkies28.K28Z027.datum281.translatedRoot
  t2 := Elkies28.K28Z027.datum282.translatedRoot
  exponent := Elkies28.K28Z027.datum280.exponent
  root0 := Elkies28.K28Z027.datum280.root
  root1 := Elkies28.K28Z027.datum281.root
  root2 := Elkies28.K28Z027.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74697, by decide⟩ ⟨74698, by decide⟩ ⟨74699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146116) = [(74697, 2), (74698, 2), (74699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum280 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum281 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum282 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum280 (mem373 Elkies28.K28Z027.datum280 hm0) ⟨74697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum281 (mem373 Elkies28.K28Z027.datum281 hm1) ⟨74698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum282 (mem373 Elkies28.K28Z027.datum282 hm2) ⟨74699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146116

namespace Row146117
local instance : Fact (Nat.Prime 948331) := ⟨Elkies28.K28Z027.datum283.prime⟩
noncomputable def split : SplitData 948331 where
  t0 := Elkies28.K28Z027.datum283.translatedRoot
  t1 := Elkies28.K28Z027.datum284.translatedRoot
  t2 := Elkies28.K28Z027.datum285.translatedRoot
  exponent := Elkies28.K28Z027.datum283.exponent
  root0 := Elkies28.K28Z027.datum283.root
  root1 := Elkies28.K28Z027.datum284.root
  root2 := Elkies28.K28Z027.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74700, by decide⟩ ⟨74701, by decide⟩ ⟨74702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146117) = [(74700, 2), (74701, 2), (74702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum283 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum284 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum285 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum283 (mem373 Elkies28.K28Z027.datum283 hm0) ⟨74700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum284 (mem373 Elkies28.K28Z027.datum284 hm1) ⟨74701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum285 (mem373 Elkies28.K28Z027.datum285 hm2) ⟨74702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146117

namespace Row146118
local instance : Fact (Nat.Prime 948377) := ⟨Elkies28.K28Z027.datum287.prime⟩
noncomputable def split : SplitData 948377 where
  t0 := Elkies28.K28Z027.datum287.translatedRoot
  t1 := Elkies28.K28Z027.datum288.translatedRoot
  t2 := Elkies28.K28Z027.datum289.translatedRoot
  exponent := Elkies28.K28Z027.datum287.exponent
  root0 := Elkies28.K28Z027.datum287.root
  root1 := Elkies28.K28Z027.datum288.root
  root2 := Elkies28.K28Z027.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74704, by decide⟩ ⟨74705, by decide⟩ ⟨74706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146118) = [(74704, 2), (74705, 2), (74706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum287 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum288 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum289 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum287 (mem373 Elkies28.K28Z027.datum287 hm0) ⟨74704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum288 (mem373 Elkies28.K28Z027.datum288 hm1) ⟨74705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum289 (mem373 Elkies28.K28Z027.datum289 hm2) ⟨74706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146118

namespace Row146119
local instance : Fact (Nat.Prime 948547) := ⟨Elkies28.K28Z027.datum294.prime⟩
noncomputable def split : SplitData 948547 where
  t0 := Elkies28.K28Z027.datum294.translatedRoot
  t1 := Elkies28.K28Z027.datum295.translatedRoot
  t2 := Elkies28.K28Z027.datum296.translatedRoot
  exponent := Elkies28.K28Z027.datum294.exponent
  root0 := Elkies28.K28Z027.datum294.root
  root1 := Elkies28.K28Z027.datum295.root
  root2 := Elkies28.K28Z027.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74711, by decide⟩ ⟨74712, by decide⟩ ⟨74713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146119) = [(74711, 2), (74712, 2), (74713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum294 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum295 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum296 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum294 (mem373 Elkies28.K28Z027.datum294 hm0) ⟨74711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum295 (mem373 Elkies28.K28Z027.datum295 hm1) ⟨74712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum296 (mem373 Elkies28.K28Z027.datum296 hm2) ⟨74713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146119

namespace Row146120
local instance : Fact (Nat.Prime 948551) := ⟨Elkies28.K28Z027.datum297.prime⟩
noncomputable def split : SplitData 948551 where
  t0 := Elkies28.K28Z027.datum297.translatedRoot
  t1 := Elkies28.K28Z027.datum298.translatedRoot
  t2 := Elkies28.K28Z027.datum299.translatedRoot
  exponent := Elkies28.K28Z027.datum297.exponent
  root0 := Elkies28.K28Z027.datum297.root
  root1 := Elkies28.K28Z027.datum298.root
  root2 := Elkies28.K28Z027.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74714, by decide⟩ ⟨74715, by decide⟩ ⟨74716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146120) = [(74714, 2), (74715, 2), (74716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum297 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum298 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum299 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum297 (mem373 Elkies28.K28Z027.datum297 hm0) ⟨74714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum298 (mem373 Elkies28.K28Z027.datum298 hm1) ⟨74715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum299 (mem373 Elkies28.K28Z027.datum299 hm2) ⟨74716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146120

namespace Row146121
local instance : Fact (Nat.Prime 948581) := ⟨Elkies28.K28Z027.datum301.prime⟩
noncomputable def split : SplitData 948581 where
  t0 := Elkies28.K28Z027.datum301.translatedRoot
  t1 := Elkies28.K28Z027.datum302.translatedRoot
  t2 := Elkies28.K28Z027.datum303.translatedRoot
  exponent := Elkies28.K28Z027.datum301.exponent
  root0 := Elkies28.K28Z027.datum301.root
  root1 := Elkies28.K28Z027.datum302.root
  root2 := Elkies28.K28Z027.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74718, by decide⟩ ⟨74719, by decide⟩ ⟨74720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146121) = [(74718, 2), (74719, 2), (74720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum301 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum302 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum303 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum301 (mem373 Elkies28.K28Z027.datum301 hm0) ⟨74718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum302 (mem373 Elkies28.K28Z027.datum302 hm1) ⟨74719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum303 (mem373 Elkies28.K28Z027.datum303 hm2) ⟨74720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146121

namespace Row146122
local instance : Fact (Nat.Prime 948797) := ⟨Elkies28.K28Z027.datum309.prime⟩
noncomputable def split : SplitData 948797 where
  t0 := Elkies28.K28Z027.datum309.translatedRoot
  t1 := Elkies28.K28Z027.datum310.translatedRoot
  t2 := Elkies28.K28Z027.datum311.translatedRoot
  exponent := Elkies28.K28Z027.datum309.exponent
  root0 := Elkies28.K28Z027.datum309.root
  root1 := Elkies28.K28Z027.datum310.root
  root2 := Elkies28.K28Z027.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74726, by decide⟩ ⟨74727, by decide⟩ ⟨74728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146122) = [(74726, 2), (74727, 2), (74728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum309 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum310 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum311 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum309 (mem373 Elkies28.K28Z027.datum309 hm0) ⟨74726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum310 (mem373 Elkies28.K28Z027.datum310 hm1) ⟨74727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum311 (mem373 Elkies28.K28Z027.datum311 hm2) ⟨74728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146122

namespace Row146123
local instance : Fact (Nat.Prime 949121) := ⟨Elkies28.K28Z027.datum327.prime⟩
noncomputable def split : SplitData 949121 where
  t0 := Elkies28.K28Z027.datum327.translatedRoot
  t1 := Elkies28.K28Z027.datum328.translatedRoot
  t2 := Elkies28.K28Z027.datum329.translatedRoot
  exponent := Elkies28.K28Z027.datum327.exponent
  root0 := Elkies28.K28Z027.datum327.root
  root1 := Elkies28.K28Z027.datum328.root
  root2 := Elkies28.K28Z027.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74744, by decide⟩ ⟨74745, by decide⟩ ⟨74746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146123) = [(74744, 2), (74745, 2), (74746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum327 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum328 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum329 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum327 (mem373 Elkies28.K28Z027.datum327 hm0) ⟨74744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum328 (mem373 Elkies28.K28Z027.datum328 hm1) ⟨74745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum329 (mem373 Elkies28.K28Z027.datum329 hm2) ⟨74746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146123

namespace Row146124
local instance : Fact (Nat.Prime 949147) := ⟨Elkies28.K28Z027.datum330.prime⟩
noncomputable def split : SplitData 949147 where
  t0 := Elkies28.K28Z027.datum330.translatedRoot
  t1 := Elkies28.K28Z027.datum331.translatedRoot
  t2 := Elkies28.K28Z027.datum332.translatedRoot
  exponent := Elkies28.K28Z027.datum330.exponent
  root0 := Elkies28.K28Z027.datum330.root
  root1 := Elkies28.K28Z027.datum331.root
  root2 := Elkies28.K28Z027.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74747, by decide⟩ ⟨74748, by decide⟩ ⟨74749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146124) = [(74747, 2), (74748, 2), (74749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum330 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum331 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum332 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum330 (mem373 Elkies28.K28Z027.datum330 hm0) ⟨74747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum331 (mem373 Elkies28.K28Z027.datum331 hm1) ⟨74748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum332 (mem373 Elkies28.K28Z027.datum332 hm2) ⟨74749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146124

namespace Row146125
local instance : Fact (Nat.Prime 949171) := ⟨Elkies28.K28Z027.datum334.prime⟩
noncomputable def split : SplitData 949171 where
  t0 := Elkies28.K28Z027.datum334.translatedRoot
  t1 := Elkies28.K28Z027.datum335.translatedRoot
  t2 := Elkies28.K28Z027.datum336.translatedRoot
  exponent := Elkies28.K28Z027.datum334.exponent
  root0 := Elkies28.K28Z027.datum334.root
  root1 := Elkies28.K28Z027.datum335.root
  root2 := Elkies28.K28Z027.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74751, by decide⟩ ⟨74752, by decide⟩ ⟨74753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146125) = [(74751, 2), (74752, 2), (74753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum334 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum335 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum336 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum334 (mem373 Elkies28.K28Z027.datum334 hm0) ⟨74751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum335 (mem373 Elkies28.K28Z027.datum335 hm1) ⟨74752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum336 (mem373 Elkies28.K28Z027.datum336 hm2) ⟨74753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146125

namespace Row146126
local instance : Fact (Nat.Prime 949261) := ⟨Elkies28.K28Z027.datum340.prime⟩
noncomputable def split : SplitData 949261 where
  t0 := Elkies28.K28Z027.datum340.translatedRoot
  t1 := Elkies28.K28Z027.datum341.translatedRoot
  t2 := Elkies28.K28Z027.datum342.translatedRoot
  exponent := Elkies28.K28Z027.datum340.exponent
  root0 := Elkies28.K28Z027.datum340.root
  root1 := Elkies28.K28Z027.datum341.root
  root2 := Elkies28.K28Z027.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74757, by decide⟩ ⟨74758, by decide⟩ ⟨74759, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146126) = [(74757, 2), (74758, 2), (74759, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum340 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum341 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum342 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum340 (mem373 Elkies28.K28Z027.datum340 hm0) ⟨74757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum341 (mem373 Elkies28.K28Z027.datum341 hm1) ⟨74758, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum342 (mem373 Elkies28.K28Z027.datum342 hm2) ⟨74759, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146126

namespace Row146127
local instance : Fact (Nat.Prime 949387) := ⟨Elkies28.K28Z027.datum344.prime⟩
noncomputable def split : SplitData 949387 where
  t0 := Elkies28.K28Z027.datum344.translatedRoot
  t1 := Elkies28.K28Z027.datum345.translatedRoot
  t2 := Elkies28.K28Z027.datum346.translatedRoot
  exponent := Elkies28.K28Z027.datum344.exponent
  root0 := Elkies28.K28Z027.datum344.root
  root1 := Elkies28.K28Z027.datum345.root
  root2 := Elkies28.K28Z027.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74761, by decide⟩ ⟨74762, by decide⟩ ⟨74763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146127) = [(74761, 2), (74762, 2), (74763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum344 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum345 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum346 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum344 (mem373 Elkies28.K28Z027.datum344 hm0) ⟨74761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum345 (mem373 Elkies28.K28Z027.datum345 hm1) ⟨74762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum346 (mem373 Elkies28.K28Z027.datum346 hm2) ⟨74763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146127

namespace Row146128
local instance : Fact (Nat.Prime 949423) := ⟨Elkies28.K28Z027.datum349.prime⟩
noncomputable def split : SplitData 949423 where
  t0 := Elkies28.K28Z027.datum349.translatedRoot
  t1 := Elkies28.K28Z027.datum350.translatedRoot
  t2 := Elkies28.K28Z027.datum351.translatedRoot
  exponent := Elkies28.K28Z027.datum349.exponent
  root0 := Elkies28.K28Z027.datum349.root
  root1 := Elkies28.K28Z027.datum350.root
  root2 := Elkies28.K28Z027.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74766, by decide⟩ ⟨74767, by decide⟩ ⟨74768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146128) = [(74766, 2), (74767, 2), (74768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum349 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum350 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum351 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum349 (mem373 Elkies28.K28Z027.datum349 hm0) ⟨74766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum350 (mem373 Elkies28.K28Z027.datum350 hm1) ⟨74767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum351 (mem373 Elkies28.K28Z027.datum351 hm2) ⟨74768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146128

namespace Row146129
local instance : Fact (Nat.Prime 949477) := ⟨Elkies28.K28Z027.datum354.prime⟩
noncomputable def split : SplitData 949477 where
  t0 := Elkies28.K28Z027.datum354.translatedRoot
  t1 := Elkies28.K28Z027.datum355.translatedRoot
  t2 := Elkies28.K28Z027.datum356.translatedRoot
  exponent := Elkies28.K28Z027.datum354.exponent
  root0 := Elkies28.K28Z027.datum354.root
  root1 := Elkies28.K28Z027.datum355.root
  root2 := Elkies28.K28Z027.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74771, by decide⟩ ⟨74772, by decide⟩ ⟨74773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146129) = [(74771, 2), (74772, 2), (74773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum354 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum355 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum356 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum354 (mem373 Elkies28.K28Z027.datum354 hm0) ⟨74771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum355 (mem373 Elkies28.K28Z027.datum355 hm1) ⟨74772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum356 (mem373 Elkies28.K28Z027.datum356 hm2) ⟨74773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146129

namespace Row146130
local instance : Fact (Nat.Prime 949633) := ⟨Elkies28.K28Z027.datum362.prime⟩
noncomputable def split : SplitData 949633 where
  t0 := Elkies28.K28Z027.datum362.translatedRoot
  t1 := Elkies28.K28Z027.datum363.translatedRoot
  t2 := Elkies28.K28Z027.datum364.translatedRoot
  exponent := Elkies28.K28Z027.datum362.exponent
  root0 := Elkies28.K28Z027.datum362.root
  root1 := Elkies28.K28Z027.datum363.root
  root2 := Elkies28.K28Z027.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74779, by decide⟩ ⟨74780, by decide⟩ ⟨74781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146130) = [(74779, 2), (74780, 2), (74781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum362 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum363 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum364 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum362 (mem373 Elkies28.K28Z027.datum362 hm0) ⟨74779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum363 (mem373 Elkies28.K28Z027.datum363 hm1) ⟨74780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum364 (mem373 Elkies28.K28Z027.datum364 hm2) ⟨74781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146130

namespace Row146131
local instance : Fact (Nat.Prime 949651) := ⟨Elkies28.K28Z027.datum366.prime⟩
noncomputable def split : SplitData 949651 where
  t0 := Elkies28.K28Z027.datum366.translatedRoot
  t1 := Elkies28.K28Z027.datum367.translatedRoot
  t2 := Elkies28.K28Z027.datum368.translatedRoot
  exponent := Elkies28.K28Z027.datum366.exponent
  root0 := Elkies28.K28Z027.datum366.root
  root1 := Elkies28.K28Z027.datum367.root
  root2 := Elkies28.K28Z027.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74783, by decide⟩ ⟨74784, by decide⟩ ⟨74785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146131) = [(74783, 2), (74784, 2), (74785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum366 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum367 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum368 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum366 (mem373 Elkies28.K28Z027.datum366 hm0) ⟨74783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum367 (mem373 Elkies28.K28Z027.datum367 hm1) ⟨74784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum368 (mem373 Elkies28.K28Z027.datum368 hm2) ⟨74785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146131

namespace Row146132
local instance : Fact (Nat.Prime 949699) := ⟨Elkies28.K28Z027.datum372.prime⟩
noncomputable def split : SplitData 949699 where
  t0 := Elkies28.K28Z027.datum372.translatedRoot
  t1 := Elkies28.K28Z027.datum373.translatedRoot
  t2 := Elkies28.K28Z027.datum374.translatedRoot
  exponent := Elkies28.K28Z027.datum372.exponent
  root0 := Elkies28.K28Z027.datum372.root
  root1 := Elkies28.K28Z027.datum373.root
  root2 := Elkies28.K28Z027.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74789, by decide⟩ ⟨74790, by decide⟩ ⟨74791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146132) = [(74789, 2), (74790, 2), (74791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum372 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum373 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum374 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum372 (mem373 Elkies28.K28Z027.datum372 hm0) ⟨74789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum373 (mem373 Elkies28.K28Z027.datum373 hm1) ⟨74790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum374 (mem373 Elkies28.K28Z027.datum374 hm2) ⟨74791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146132

namespace Row146133
local instance : Fact (Nat.Prime 949733) := ⟨Elkies28.K28Z027.datum375.prime⟩
noncomputable def split : SplitData 949733 where
  t0 := Elkies28.K28Z027.datum375.translatedRoot
  t1 := Elkies28.K28Z027.datum376.translatedRoot
  t2 := Elkies28.K28Z027.datum377.translatedRoot
  exponent := Elkies28.K28Z027.datum375.exponent
  root0 := Elkies28.K28Z027.datum375.root
  root1 := Elkies28.K28Z027.datum376.root
  root2 := Elkies28.K28Z027.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74792, by decide⟩ ⟨74793, by decide⟩ ⟨74794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146133) = [(74792, 2), (74793, 2), (74794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum375 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum376 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum377 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum375 (mem373 Elkies28.K28Z027.datum375 hm0) ⟨74792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum376 (mem373 Elkies28.K28Z027.datum376 hm1) ⟨74793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum377 (mem373 Elkies28.K28Z027.datum377 hm2) ⟨74794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146133

namespace Row146134
local instance : Fact (Nat.Prime 949771) := ⟨Elkies28.K28Z027.datum378.prime⟩
noncomputable def split : SplitData 949771 where
  t0 := Elkies28.K28Z027.datum378.translatedRoot
  t1 := Elkies28.K28Z027.datum379.translatedRoot
  t2 := Elkies28.K28Z027.datum380.translatedRoot
  exponent := Elkies28.K28Z027.datum378.exponent
  root0 := Elkies28.K28Z027.datum378.root
  root1 := Elkies28.K28Z027.datum379.root
  root2 := Elkies28.K28Z027.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74795, by decide⟩ ⟨74796, by decide⟩ ⟨74797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146134) = [(74795, 2), (74796, 2), (74797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum378 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum379 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum380 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum378 (mem373 Elkies28.K28Z027.datum378 hm0) ⟨74795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum379 (mem373 Elkies28.K28Z027.datum379 hm1) ⟨74796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum380 (mem373 Elkies28.K28Z027.datum380 hm2) ⟨74797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146134

namespace Row146135
local instance : Fact (Nat.Prime 949777) := ⟨Elkies28.K28Z027.datum381.prime⟩
noncomputable def split : SplitData 949777 where
  t0 := Elkies28.K28Z027.datum381.translatedRoot
  t1 := Elkies28.K28Z027.datum382.translatedRoot
  t2 := Elkies28.K28Z027.datum383.translatedRoot
  exponent := Elkies28.K28Z027.datum381.exponent
  root0 := Elkies28.K28Z027.datum381.root
  root1 := Elkies28.K28Z027.datum382.root
  root2 := Elkies28.K28Z027.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74798, by decide⟩ ⟨74799, by decide⟩ ⟨74800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146135) = [(74798, 2), (74799, 2), (74800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum381 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum382 ∈ Elkies28.K28C373.rawData := by simp [Elkies28.K28C373.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum383 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum381 (mem373 Elkies28.K28Z027.datum381 hm0) ⟨74798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum382 (mem373 Elkies28.K28Z027.datum382 hm1) ⟨74799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum383 (mem374 Elkies28.K28Z027.datum383 hm2) ⟨74800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146135

namespace Row146136
local instance : Fact (Nat.Prime 949957) := ⟨Elkies28.K28Z027.datum387.prime⟩
noncomputable def split : SplitData 949957 where
  t0 := Elkies28.K28Z027.datum387.translatedRoot
  t1 := Elkies28.K28Z027.datum388.translatedRoot
  t2 := Elkies28.K28Z027.datum389.translatedRoot
  exponent := Elkies28.K28Z027.datum387.exponent
  root0 := Elkies28.K28Z027.datum387.root
  root1 := Elkies28.K28Z027.datum388.root
  root2 := Elkies28.K28Z027.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74804, by decide⟩ ⟨74805, by decide⟩ ⟨74806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146136) = [(74804, 2), (74805, 2), (74806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum387 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum388 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum389 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum387 (mem374 Elkies28.K28Z027.datum387 hm0) ⟨74804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum388 (mem374 Elkies28.K28Z027.datum388 hm1) ⟨74805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum389 (mem374 Elkies28.K28Z027.datum389 hm2) ⟨74806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146136

namespace Row146137
local instance : Fact (Nat.Prime 949961) := ⟨Elkies28.K28Z027.datum390.prime⟩
noncomputable def split : SplitData 949961 where
  t0 := Elkies28.K28Z027.datum390.translatedRoot
  t1 := Elkies28.K28Z027.datum391.translatedRoot
  t2 := Elkies28.K28Z027.datum392.translatedRoot
  exponent := Elkies28.K28Z027.datum390.exponent
  root0 := Elkies28.K28Z027.datum390.root
  root1 := Elkies28.K28Z027.datum391.root
  root2 := Elkies28.K28Z027.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74807, by decide⟩ ⟨74808, by decide⟩ ⟨74809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146137) = [(74807, 2), (74808, 2), (74809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum390 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum391 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum392 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum390 (mem374 Elkies28.K28Z027.datum390 hm0) ⟨74807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum391 (mem374 Elkies28.K28Z027.datum391 hm1) ⟨74808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum392 (mem374 Elkies28.K28Z027.datum392 hm2) ⟨74809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146137

namespace Row146138
local instance : Fact (Nat.Prime 950029) := ⟨Elkies28.K28Z027.datum396.prime⟩
noncomputable def split : SplitData 950029 where
  t0 := Elkies28.K28Z027.datum396.translatedRoot
  t1 := Elkies28.K28Z027.datum397.translatedRoot
  t2 := Elkies28.K28Z027.datum398.translatedRoot
  exponent := Elkies28.K28Z027.datum396.exponent
  root0 := Elkies28.K28Z027.datum396.root
  root1 := Elkies28.K28Z027.datum397.root
  root2 := Elkies28.K28Z027.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74813, by decide⟩ ⟨74814, by decide⟩ ⟨74815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146138) = [(74813, 2), (74814, 2), (74815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum396 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum397 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum398 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum396 (mem374 Elkies28.K28Z027.datum396 hm0) ⟨74813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum397 (mem374 Elkies28.K28Z027.datum397 hm1) ⟨74814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum398 (mem374 Elkies28.K28Z027.datum398 hm2) ⟨74815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146138

namespace Row146139
local instance : Fact (Nat.Prime 950149) := ⟨Elkies28.K28Z027.datum403.prime⟩
noncomputable def split : SplitData 950149 where
  t0 := Elkies28.K28Z027.datum403.translatedRoot
  t1 := Elkies28.K28Z027.datum404.translatedRoot
  t2 := Elkies28.K28Z027.datum405.translatedRoot
  exponent := Elkies28.K28Z027.datum403.exponent
  root0 := Elkies28.K28Z027.datum403.root
  root1 := Elkies28.K28Z027.datum404.root
  root2 := Elkies28.K28Z027.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74820, by decide⟩ ⟨74821, by decide⟩ ⟨74822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146139) = [(74820, 2), (74821, 2), (74822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum403 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum404 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum405 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum403 (mem374 Elkies28.K28Z027.datum403 hm0) ⟨74820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum404 (mem374 Elkies28.K28Z027.datum404 hm1) ⟨74821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum405 (mem374 Elkies28.K28Z027.datum405 hm2) ⟨74822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146139

namespace Row146140
local instance : Fact (Nat.Prime 950179) := ⟨Elkies28.K28Z027.datum407.prime⟩
noncomputable def split : SplitData 950179 where
  t0 := Elkies28.K28Z027.datum407.translatedRoot
  t1 := Elkies28.K28Z027.datum408.translatedRoot
  t2 := Elkies28.K28Z027.datum409.translatedRoot
  exponent := Elkies28.K28Z027.datum407.exponent
  root0 := Elkies28.K28Z027.datum407.root
  root1 := Elkies28.K28Z027.datum408.root
  root2 := Elkies28.K28Z027.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74824, by decide⟩ ⟨74825, by decide⟩ ⟨74826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146140) = [(74824, 2), (74825, 2), (74826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum407 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum408 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum409 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum407 (mem374 Elkies28.K28Z027.datum407 hm0) ⟨74824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum408 (mem374 Elkies28.K28Z027.datum408 hm1) ⟨74825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum409 (mem374 Elkies28.K28Z027.datum409 hm2) ⟨74826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146140

namespace Row146141
local instance : Fact (Nat.Prime 950269) := ⟨Elkies28.K28Z027.datum416.prime⟩
noncomputable def split : SplitData 950269 where
  t0 := Elkies28.K28Z027.datum416.translatedRoot
  t1 := Elkies28.K28Z027.datum417.translatedRoot
  t2 := Elkies28.K28Z027.datum418.translatedRoot
  exponent := Elkies28.K28Z027.datum416.exponent
  root0 := Elkies28.K28Z027.datum416.root
  root1 := Elkies28.K28Z027.datum417.root
  root2 := Elkies28.K28Z027.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74833, by decide⟩ ⟨74834, by decide⟩ ⟨74835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146141) = [(74833, 2), (74834, 2), (74835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum416 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum417 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum418 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum416 (mem374 Elkies28.K28Z027.datum416 hm0) ⟨74833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum417 (mem374 Elkies28.K28Z027.datum417 hm1) ⟨74834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum418 (mem374 Elkies28.K28Z027.datum418 hm2) ⟨74835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146141

namespace Row146142
local instance : Fact (Nat.Prime 950363) := ⟨Elkies28.K28Z027.datum422.prime⟩
noncomputable def split : SplitData 950363 where
  t0 := Elkies28.K28Z027.datum422.translatedRoot
  t1 := Elkies28.K28Z027.datum423.translatedRoot
  t2 := Elkies28.K28Z027.datum424.translatedRoot
  exponent := Elkies28.K28Z027.datum422.exponent
  root0 := Elkies28.K28Z027.datum422.root
  root1 := Elkies28.K28Z027.datum423.root
  root2 := Elkies28.K28Z027.datum424.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74839, by decide⟩ ⟨74840, by decide⟩ ⟨74841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146142) = [(74839, 2), (74840, 2), (74841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum422 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum423 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum424 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum422 (mem374 Elkies28.K28Z027.datum422 hm0) ⟨74839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum423 (mem374 Elkies28.K28Z027.datum423 hm1) ⟨74840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum424 (mem374 Elkies28.K28Z027.datum424 hm2) ⟨74841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146142

namespace Row146143
local instance : Fact (Nat.Prime 950423) := ⟨Elkies28.K28Z027.datum427.prime⟩
noncomputable def split : SplitData 950423 where
  t0 := Elkies28.K28Z027.datum427.translatedRoot
  t1 := Elkies28.K28Z027.datum428.translatedRoot
  t2 := Elkies28.K28Z027.datum429.translatedRoot
  exponent := Elkies28.K28Z027.datum427.exponent
  root0 := Elkies28.K28Z027.datum427.root
  root1 := Elkies28.K28Z027.datum428.root
  root2 := Elkies28.K28Z027.datum429.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74844, by decide⟩ ⟨74845, by decide⟩ ⟨74846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146143) = [(74844, 2), (74845, 2), (74846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum427 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum428 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum429 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum427 (mem374 Elkies28.K28Z027.datum427 hm0) ⟨74844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum428 (mem374 Elkies28.K28Z027.datum428 hm1) ⟨74845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum429 (mem374 Elkies28.K28Z027.datum429 hm2) ⟨74846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146143

namespace Row146144
local instance : Fact (Nat.Prime 950479) := ⟨Elkies28.K28Z027.datum432.prime⟩
noncomputable def split : SplitData 950479 where
  t0 := Elkies28.K28Z027.datum432.translatedRoot
  t1 := Elkies28.K28Z027.datum433.translatedRoot
  t2 := Elkies28.K28Z027.datum434.translatedRoot
  exponent := Elkies28.K28Z027.datum432.exponent
  root0 := Elkies28.K28Z027.datum432.root
  root1 := Elkies28.K28Z027.datum433.root
  root2 := Elkies28.K28Z027.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74849, by decide⟩ ⟨74850, by decide⟩ ⟨74851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146144) = [(74849, 2), (74850, 2), (74851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum432 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum433 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum434 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum432 (mem374 Elkies28.K28Z027.datum432 hm0) ⟨74849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum433 (mem374 Elkies28.K28Z027.datum433 hm1) ⟨74850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum434 (mem374 Elkies28.K28Z027.datum434 hm2) ⟨74851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146144

namespace Row146145
local instance : Fact (Nat.Prime 950507) := ⟨Elkies28.K28Z027.datum436.prime⟩
noncomputable def split : SplitData 950507 where
  t0 := Elkies28.K28Z027.datum436.translatedRoot
  t1 := Elkies28.K28Z027.datum437.translatedRoot
  t2 := Elkies28.K28Z027.datum438.translatedRoot
  exponent := Elkies28.K28Z027.datum436.exponent
  root0 := Elkies28.K28Z027.datum436.root
  root1 := Elkies28.K28Z027.datum437.root
  root2 := Elkies28.K28Z027.datum438.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74853, by decide⟩ ⟨74854, by decide⟩ ⟨74855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146145) = [(74853, 2), (74854, 2), (74855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum436 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum437 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum438 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum436 (mem374 Elkies28.K28Z027.datum436 hm0) ⟨74853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum437 (mem374 Elkies28.K28Z027.datum437 hm1) ⟨74854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum438 (mem374 Elkies28.K28Z027.datum438 hm2) ⟨74855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146145

namespace Row146146
local instance : Fact (Nat.Prime 950617) := ⟨Elkies28.K28Z027.datum444.prime⟩
noncomputable def split : SplitData 950617 where
  t0 := Elkies28.K28Z027.datum444.translatedRoot
  t1 := Elkies28.K28Z027.datum445.translatedRoot
  t2 := Elkies28.K28Z027.datum446.translatedRoot
  exponent := Elkies28.K28Z027.datum444.exponent
  root0 := Elkies28.K28Z027.datum444.root
  root1 := Elkies28.K28Z027.datum445.root
  root2 := Elkies28.K28Z027.datum446.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74861, by decide⟩ ⟨74862, by decide⟩ ⟨74863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146146) = [(74861, 2), (74862, 2), (74863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum444 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum445 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum446 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum444 (mem374 Elkies28.K28Z027.datum444 hm0) ⟨74861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum445 (mem374 Elkies28.K28Z027.datum445 hm1) ⟨74862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum446 (mem374 Elkies28.K28Z027.datum446 hm2) ⟨74863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146146

namespace Row146147
local instance : Fact (Nat.Prime 950633) := ⟨Elkies28.K28Z027.datum447.prime⟩
noncomputable def split : SplitData 950633 where
  t0 := Elkies28.K28Z027.datum447.translatedRoot
  t1 := Elkies28.K28Z027.datum448.translatedRoot
  t2 := Elkies28.K28Z027.datum449.translatedRoot
  exponent := Elkies28.K28Z027.datum447.exponent
  root0 := Elkies28.K28Z027.datum447.root
  root1 := Elkies28.K28Z027.datum448.root
  root2 := Elkies28.K28Z027.datum449.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨74864, by decide⟩ ⟨74865, by decide⟩ ⟨74866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146147) = [(74864, 2), (74865, 2), (74866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum447 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum448 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z027.datum449 ∈ Elkies28.K28C374.rawData := by simp [Elkies28.K28C374.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z027.datum447 (mem374 Elkies28.K28Z027.datum447 hm0) ⟨74864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum448 (mem374 Elkies28.K28Z027.datum448 hm1) ⟨74865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z027.datum449 (mem374 Elkies28.K28Z027.datum449 hm2) ⟨74866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146147

def part000 : List (Fin 149155) := [rowFin 146048, rowFin 146049, rowFin 146050, rowFin 146051, rowFin 146052, rowFin 146053, rowFin 146054, rowFin 146055, rowFin 146056, rowFin 146057]

def part001 : List (Fin 149155) := [rowFin 146058, rowFin 146059, rowFin 146060, rowFin 146061, rowFin 146062, rowFin 146063, rowFin 146064, rowFin 146065, rowFin 146066, rowFin 146067]

def part002 : List (Fin 149155) := [rowFin 146068, rowFin 146069, rowFin 146070, rowFin 146071, rowFin 146072, rowFin 146073, rowFin 146074, rowFin 146075, rowFin 146076, rowFin 146077]

def part003 : List (Fin 149155) := [rowFin 146078, rowFin 146079, rowFin 146080, rowFin 146081, rowFin 146082, rowFin 146083, rowFin 146084, rowFin 146085, rowFin 146086, rowFin 146087]

def part004 : List (Fin 149155) := [rowFin 146088, rowFin 146089, rowFin 146090, rowFin 146091, rowFin 146092, rowFin 146093, rowFin 146094, rowFin 146095, rowFin 146096, rowFin 146097]

def part005 : List (Fin 149155) := [rowFin 146098, rowFin 146099, rowFin 146100, rowFin 146101, rowFin 146102, rowFin 146103, rowFin 146104, rowFin 146105, rowFin 146106, rowFin 146107]

def part006 : List (Fin 149155) := [rowFin 146108, rowFin 146109, rowFin 146110, rowFin 146111, rowFin 146112, rowFin 146113, rowFin 146114, rowFin 146115, rowFin 146116, rowFin 146117]

def part007 : List (Fin 149155) := [rowFin 146118, rowFin 146119, rowFin 146120, rowFin 146121, rowFin 146122, rowFin 146123, rowFin 146124, rowFin 146125, rowFin 146126, rowFin 146127]

def part008 : List (Fin 149155) := [rowFin 146128, rowFin 146129, rowFin 146130, rowFin 146131, rowFin 146132, rowFin 146133, rowFin 146134, rowFin 146135, rowFin 146136, rowFin 146137]

def part009 : List (Fin 149155) := [rowFin 146138, rowFin 146139, rowFin 146140, rowFin 146141, rowFin 146142, rowFin 146143, rowFin 146144, rowFin 146145, rowFin 146146, rowFin 146147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146048.done (And.intro Row146049.done (And.intro Row146050.done (And.intro Row146051.done (And.intro Row146052.done (And.intro Row146053.done (And.intro Row146054.done (And.intro Row146055.done (And.intro Row146056.done (Row146057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146058.done (And.intro Row146059.done (And.intro Row146060.done (And.intro Row146061.done (And.intro Row146062.done (And.intro Row146063.done (And.intro Row146064.done (And.intro Row146065.done (And.intro Row146066.done (Row146067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146068.done (And.intro Row146069.done (And.intro Row146070.done (And.intro Row146071.done (And.intro Row146072.done (And.intro Row146073.done (And.intro Row146074.done (And.intro Row146075.done (And.intro Row146076.done (Row146077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146078.done (And.intro Row146079.done (And.intro Row146080.done (And.intro Row146081.done (And.intro Row146082.done (And.intro Row146083.done (And.intro Row146084.done (And.intro Row146085.done (And.intro Row146086.done (Row146087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146088.done (And.intro Row146089.done (And.intro Row146090.done (And.intro Row146091.done (And.intro Row146092.done (And.intro Row146093.done (And.intro Row146094.done (And.intro Row146095.done (And.intro Row146096.done (Row146097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146098.done (And.intro Row146099.done (And.intro Row146100.done (And.intro Row146101.done (And.intro Row146102.done (And.intro Row146103.done (And.intro Row146104.done (And.intro Row146105.done (And.intro Row146106.done (Row146107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146108.done (And.intro Row146109.done (And.intro Row146110.done (And.intro Row146111.done (And.intro Row146112.done (And.intro Row146113.done (And.intro Row146114.done (And.intro Row146115.done (And.intro Row146116.done (Row146117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146118.done (And.intro Row146119.done (And.intro Row146120.done (And.intro Row146121.done (And.intro Row146122.done (And.intro Row146123.done (And.intro Row146124.done (And.intro Row146125.done (And.intro Row146126.done (Row146127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146128.done (And.intro Row146129.done (And.intro Row146130.done (And.intro Row146131.done (And.intro Row146132.done (And.intro Row146133.done (And.intro Row146134.done (And.intro Row146135.done (And.intro Row146136.done (Row146137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146138.done (And.intro Row146139.done (And.intro Row146140.done (And.intro Row146141.done (And.intro Row146142.done (And.intro Row146143.done (And.intro Row146144.done (And.intro Row146145.done (And.intro Row146146.done (Row146147.done)))))))))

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
end Elkies28.ScalarShards.G125
