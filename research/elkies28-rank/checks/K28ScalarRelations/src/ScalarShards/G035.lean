import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q007
import roots.K28Q008

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G035
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem101 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C101.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem102 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C102.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem103 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C103.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N012.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))

private lemma mem104 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C104.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N013.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

namespace Row137048
local instance : Fact (Nat.Prime 228619) := ⟨Elkies28.K28Q007.datum109.prime⟩
noncomputable def split : SplitData 228619 where
  t0 := Elkies28.K28Q007.datum109.translatedRoot
  t1 := Elkies28.K28Q007.datum110.translatedRoot
  t2 := Elkies28.K28Q007.datum111.translatedRoot
  exponent := Elkies28.K28Q007.datum109.exponent
  root0 := Elkies28.K28Q007.datum109.root
  root1 := Elkies28.K28Q007.datum110.root
  root2 := Elkies28.K28Q007.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20326, by decide⟩ ⟨20327, by decide⟩ ⟨20328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137048) = [(20326, 2), (20327, 2), (20328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum109 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum110 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum111 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum109 (mem101 Elkies28.K28Q007.datum109 hm0) ⟨20326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum110 (mem101 Elkies28.K28Q007.datum110 hm1) ⟨20327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum111 (mem101 Elkies28.K28Q007.datum111 hm2) ⟨20328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137048

namespace Row137049
local instance : Fact (Nat.Prime 228677) := ⟨Elkies28.K28Q007.datum112.prime⟩
noncomputable def split : SplitData 228677 where
  t0 := Elkies28.K28Q007.datum112.translatedRoot
  t1 := Elkies28.K28Q007.datum113.translatedRoot
  t2 := Elkies28.K28Q007.datum114.translatedRoot
  exponent := Elkies28.K28Q007.datum112.exponent
  root0 := Elkies28.K28Q007.datum112.root
  root1 := Elkies28.K28Q007.datum113.root
  root2 := Elkies28.K28Q007.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20329, by decide⟩ ⟨20330, by decide⟩ ⟨20331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137049) = [(20329, 2), (20330, 2), (20331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum112 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum113 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum114 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum112 (mem101 Elkies28.K28Q007.datum112 hm0) ⟨20329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum113 (mem101 Elkies28.K28Q007.datum113 hm1) ⟨20330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum114 (mem101 Elkies28.K28Q007.datum114 hm2) ⟨20331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137049

namespace Row137050
local instance : Fact (Nat.Prime 228799) := ⟨Elkies28.K28Q007.datum121.prime⟩
noncomputable def split : SplitData 228799 where
  t0 := Elkies28.K28Q007.datum121.translatedRoot
  t1 := Elkies28.K28Q007.datum122.translatedRoot
  t2 := Elkies28.K28Q007.datum123.translatedRoot
  exponent := Elkies28.K28Q007.datum121.exponent
  root0 := Elkies28.K28Q007.datum121.root
  root1 := Elkies28.K28Q007.datum122.root
  root2 := Elkies28.K28Q007.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20338, by decide⟩ ⟨20339, by decide⟩ ⟨20340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137050) = [(20338, 2), (20339, 2), (20340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum121 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum122 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum123 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum121 (mem101 Elkies28.K28Q007.datum121 hm0) ⟨20338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum122 (mem101 Elkies28.K28Q007.datum122 hm1) ⟨20339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum123 (mem101 Elkies28.K28Q007.datum123 hm2) ⟨20340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137050

namespace Row137051
local instance : Fact (Nat.Prime 228989) := ⟨Elkies28.K28Q007.datum132.prime⟩
noncomputable def split : SplitData 228989 where
  t0 := Elkies28.K28Q007.datum132.translatedRoot
  t1 := Elkies28.K28Q007.datum133.translatedRoot
  t2 := Elkies28.K28Q007.datum134.translatedRoot
  exponent := Elkies28.K28Q007.datum132.exponent
  root0 := Elkies28.K28Q007.datum132.root
  root1 := Elkies28.K28Q007.datum133.root
  root2 := Elkies28.K28Q007.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20349, by decide⟩ ⟨20350, by decide⟩ ⟨20351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137051) = [(20349, 2), (20350, 2), (20351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum132 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum133 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum134 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum132 (mem101 Elkies28.K28Q007.datum132 hm0) ⟨20349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum133 (mem101 Elkies28.K28Q007.datum133 hm1) ⟨20350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum134 (mem101 Elkies28.K28Q007.datum134 hm2) ⟨20351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137051

namespace Row137052
local instance : Fact (Nat.Prime 229003) := ⟨Elkies28.K28Q007.datum135.prime⟩
noncomputable def split : SplitData 229003 where
  t0 := Elkies28.K28Q007.datum135.translatedRoot
  t1 := Elkies28.K28Q007.datum136.translatedRoot
  t2 := Elkies28.K28Q007.datum137.translatedRoot
  exponent := Elkies28.K28Q007.datum135.exponent
  root0 := Elkies28.K28Q007.datum135.root
  root1 := Elkies28.K28Q007.datum136.root
  root2 := Elkies28.K28Q007.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20352, by decide⟩ ⟨20353, by decide⟩ ⟨20354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137052) = [(20352, 2), (20353, 2), (20354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum135 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum136 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum137 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum135 (mem101 Elkies28.K28Q007.datum135 hm0) ⟨20352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum136 (mem101 Elkies28.K28Q007.datum136 hm1) ⟨20353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum137 (mem101 Elkies28.K28Q007.datum137 hm2) ⟨20354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137052

namespace Row137053
local instance : Fact (Nat.Prime 229027) := ⟨Elkies28.K28Q007.datum138.prime⟩
noncomputable def split : SplitData 229027 where
  t0 := Elkies28.K28Q007.datum138.translatedRoot
  t1 := Elkies28.K28Q007.datum139.translatedRoot
  t2 := Elkies28.K28Q007.datum140.translatedRoot
  exponent := Elkies28.K28Q007.datum138.exponent
  root0 := Elkies28.K28Q007.datum138.root
  root1 := Elkies28.K28Q007.datum139.root
  root2 := Elkies28.K28Q007.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20355, by decide⟩ ⟨20356, by decide⟩ ⟨20357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137053) = [(20355, 2), (20356, 2), (20357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum138 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum139 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum140 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum138 (mem101 Elkies28.K28Q007.datum138 hm0) ⟨20355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum139 (mem101 Elkies28.K28Q007.datum139 hm1) ⟨20356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum140 (mem101 Elkies28.K28Q007.datum140 hm2) ⟨20357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137053

namespace Row137054
local instance : Fact (Nat.Prime 229081) := ⟨Elkies28.K28Q007.datum142.prime⟩
noncomputable def split : SplitData 229081 where
  t0 := Elkies28.K28Q007.datum142.translatedRoot
  t1 := Elkies28.K28Q007.datum143.translatedRoot
  t2 := Elkies28.K28Q007.datum144.translatedRoot
  exponent := Elkies28.K28Q007.datum142.exponent
  root0 := Elkies28.K28Q007.datum142.root
  root1 := Elkies28.K28Q007.datum143.root
  root2 := Elkies28.K28Q007.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20359, by decide⟩ ⟨20360, by decide⟩ ⟨20361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137054) = [(20359, 2), (20360, 2), (20361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum142 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum143 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum144 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum142 (mem101 Elkies28.K28Q007.datum142 hm0) ⟨20359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum143 (mem101 Elkies28.K28Q007.datum143 hm1) ⟨20360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum144 (mem101 Elkies28.K28Q007.datum144 hm2) ⟨20361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137054

namespace Row137055
local instance : Fact (Nat.Prime 229399) := ⟨Elkies28.K28Q007.datum160.prime⟩
noncomputable def split : SplitData 229399 where
  t0 := Elkies28.K28Q007.datum160.translatedRoot
  t1 := Elkies28.K28Q007.datum161.translatedRoot
  t2 := Elkies28.K28Q007.datum162.translatedRoot
  exponent := Elkies28.K28Q007.datum160.exponent
  root0 := Elkies28.K28Q007.datum160.root
  root1 := Elkies28.K28Q007.datum161.root
  root2 := Elkies28.K28Q007.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20377, by decide⟩ ⟨20378, by decide⟩ ⟨20379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137055) = [(20377, 2), (20378, 2), (20379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum160 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum161 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum162 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum160 (mem101 Elkies28.K28Q007.datum160 hm0) ⟨20377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum161 (mem101 Elkies28.K28Q007.datum161 hm1) ⟨20378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum162 (mem101 Elkies28.K28Q007.datum162 hm2) ⟨20379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137055

namespace Row137056
local instance : Fact (Nat.Prime 229403) := ⟨Elkies28.K28Q007.datum163.prime⟩
noncomputable def split : SplitData 229403 where
  t0 := Elkies28.K28Q007.datum163.translatedRoot
  t1 := Elkies28.K28Q007.datum164.translatedRoot
  t2 := Elkies28.K28Q007.datum165.translatedRoot
  exponent := Elkies28.K28Q007.datum163.exponent
  root0 := Elkies28.K28Q007.datum163.root
  root1 := Elkies28.K28Q007.datum164.root
  root2 := Elkies28.K28Q007.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20380, by decide⟩ ⟨20381, by decide⟩ ⟨20382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137056) = [(20380, 2), (20381, 2), (20382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum163 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum164 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum165 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum163 (mem101 Elkies28.K28Q007.datum163 hm0) ⟨20380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum164 (mem101 Elkies28.K28Q007.datum164 hm1) ⟨20381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum165 (mem101 Elkies28.K28Q007.datum165 hm2) ⟨20382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137056

namespace Row137057
local instance : Fact (Nat.Prime 229433) := ⟨Elkies28.K28Q007.datum168.prime⟩
noncomputable def split : SplitData 229433 where
  t0 := Elkies28.K28Q007.datum168.translatedRoot
  t1 := Elkies28.K28Q007.datum169.translatedRoot
  t2 := Elkies28.K28Q007.datum170.translatedRoot
  exponent := Elkies28.K28Q007.datum168.exponent
  root0 := Elkies28.K28Q007.datum168.root
  root1 := Elkies28.K28Q007.datum169.root
  root2 := Elkies28.K28Q007.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20385, by decide⟩ ⟨20386, by decide⟩ ⟨20387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137057) = [(20385, 2), (20386, 2), (20387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum168 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum169 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum170 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum168 (mem101 Elkies28.K28Q007.datum168 hm0) ⟨20385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum169 (mem101 Elkies28.K28Q007.datum169 hm1) ⟨20386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum170 (mem101 Elkies28.K28Q007.datum170 hm2) ⟨20387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137057

namespace Row137058
local instance : Fact (Nat.Prime 229613) := ⟨Elkies28.K28Q007.datum180.prime⟩
noncomputable def split : SplitData 229613 where
  t0 := Elkies28.K28Q007.datum180.translatedRoot
  t1 := Elkies28.K28Q007.datum181.translatedRoot
  t2 := Elkies28.K28Q007.datum182.translatedRoot
  exponent := Elkies28.K28Q007.datum180.exponent
  root0 := Elkies28.K28Q007.datum180.root
  root1 := Elkies28.K28Q007.datum181.root
  root2 := Elkies28.K28Q007.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20397, by decide⟩ ⟨20398, by decide⟩ ⟨20399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137058) = [(20397, 2), (20398, 2), (20399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum180 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum181 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum182 ∈ Elkies28.K28C101.rawData := by simp [Elkies28.K28C101.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum180 (mem101 Elkies28.K28Q007.datum180 hm0) ⟨20397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum181 (mem101 Elkies28.K28Q007.datum181 hm1) ⟨20398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum182 (mem101 Elkies28.K28Q007.datum182 hm2) ⟨20399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137058

namespace Row137059
local instance : Fact (Nat.Prime 229639) := ⟨Elkies28.K28Q007.datum185.prime⟩
noncomputable def split : SplitData 229639 where
  t0 := Elkies28.K28Q007.datum185.translatedRoot
  t1 := Elkies28.K28Q007.datum186.translatedRoot
  t2 := Elkies28.K28Q007.datum187.translatedRoot
  exponent := Elkies28.K28Q007.datum185.exponent
  root0 := Elkies28.K28Q007.datum185.root
  root1 := Elkies28.K28Q007.datum186.root
  root2 := Elkies28.K28Q007.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20402, by decide⟩ ⟨20403, by decide⟩ ⟨20404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137059) = [(20402, 2), (20403, 2), (20404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum185 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum186 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum187 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum185 (mem102 Elkies28.K28Q007.datum185 hm0) ⟨20402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum186 (mem102 Elkies28.K28Q007.datum186 hm1) ⟨20403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum187 (mem102 Elkies28.K28Q007.datum187 hm2) ⟨20404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137059

namespace Row137060
local instance : Fact (Nat.Prime 229703) := ⟨Elkies28.K28Q007.datum188.prime⟩
noncomputable def split : SplitData 229703 where
  t0 := Elkies28.K28Q007.datum188.translatedRoot
  t1 := Elkies28.K28Q007.datum189.translatedRoot
  t2 := Elkies28.K28Q007.datum190.translatedRoot
  exponent := Elkies28.K28Q007.datum188.exponent
  root0 := Elkies28.K28Q007.datum188.root
  root1 := Elkies28.K28Q007.datum189.root
  root2 := Elkies28.K28Q007.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20405, by decide⟩ ⟨20406, by decide⟩ ⟨20407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137060) = [(20405, 2), (20406, 2), (20407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum188 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum189 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum190 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum188 (mem102 Elkies28.K28Q007.datum188 hm0) ⟨20405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum189 (mem102 Elkies28.K28Q007.datum189 hm1) ⟨20406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum190 (mem102 Elkies28.K28Q007.datum190 hm2) ⟨20407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137060

namespace Row137061
local instance : Fact (Nat.Prime 229771) := ⟨Elkies28.K28Q007.datum198.prime⟩
noncomputable def split : SplitData 229771 where
  t0 := Elkies28.K28Q007.datum198.translatedRoot
  t1 := Elkies28.K28Q007.datum199.translatedRoot
  t2 := Elkies28.K28Q007.datum200.translatedRoot
  exponent := Elkies28.K28Q007.datum198.exponent
  root0 := Elkies28.K28Q007.datum198.root
  root1 := Elkies28.K28Q007.datum199.root
  root2 := Elkies28.K28Q007.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20415, by decide⟩ ⟨20416, by decide⟩ ⟨20417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137061) = [(20415, 2), (20416, 2), (20417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum198 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum199 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum200 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum198 (mem102 Elkies28.K28Q007.datum198 hm0) ⟨20415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum199 (mem102 Elkies28.K28Q007.datum199 hm1) ⟨20416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum200 (mem102 Elkies28.K28Q007.datum200 hm2) ⟨20417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137061

namespace Row137062
local instance : Fact (Nat.Prime 229781) := ⟨Elkies28.K28Q007.datum202.prime⟩
noncomputable def split : SplitData 229781 where
  t0 := Elkies28.K28Q007.datum202.translatedRoot
  t1 := Elkies28.K28Q007.datum203.translatedRoot
  t2 := Elkies28.K28Q007.datum204.translatedRoot
  exponent := Elkies28.K28Q007.datum202.exponent
  root0 := Elkies28.K28Q007.datum202.root
  root1 := Elkies28.K28Q007.datum203.root
  root2 := Elkies28.K28Q007.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20419, by decide⟩ ⟨20420, by decide⟩ ⟨20421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137062) = [(20419, 2), (20420, 2), (20421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum202 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum203 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum204 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum202 (mem102 Elkies28.K28Q007.datum202 hm0) ⟨20419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum203 (mem102 Elkies28.K28Q007.datum203 hm1) ⟨20420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum204 (mem102 Elkies28.K28Q007.datum204 hm2) ⟨20421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137062

namespace Row137063
local instance : Fact (Nat.Prime 229813) := ⟨Elkies28.K28Q007.datum205.prime⟩
noncomputable def split : SplitData 229813 where
  t0 := Elkies28.K28Q007.datum205.translatedRoot
  t1 := Elkies28.K28Q007.datum206.translatedRoot
  t2 := Elkies28.K28Q007.datum207.translatedRoot
  exponent := Elkies28.K28Q007.datum205.exponent
  root0 := Elkies28.K28Q007.datum205.root
  root1 := Elkies28.K28Q007.datum206.root
  root2 := Elkies28.K28Q007.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20422, by decide⟩ ⟨20423, by decide⟩ ⟨20424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137063) = [(20422, 2), (20423, 2), (20424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum205 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum206 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum207 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum205 (mem102 Elkies28.K28Q007.datum205 hm0) ⟨20422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum206 (mem102 Elkies28.K28Q007.datum206 hm1) ⟨20423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum207 (mem102 Elkies28.K28Q007.datum207 hm2) ⟨20424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137063

namespace Row137064
local instance : Fact (Nat.Prime 229937) := ⟨Elkies28.K28Q007.datum214.prime⟩
noncomputable def split : SplitData 229937 where
  t0 := Elkies28.K28Q007.datum214.translatedRoot
  t1 := Elkies28.K28Q007.datum215.translatedRoot
  t2 := Elkies28.K28Q007.datum216.translatedRoot
  exponent := Elkies28.K28Q007.datum214.exponent
  root0 := Elkies28.K28Q007.datum214.root
  root1 := Elkies28.K28Q007.datum215.root
  root2 := Elkies28.K28Q007.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20431, by decide⟩ ⟨20432, by decide⟩ ⟨20433, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137064) = [(20431, 2), (20432, 2), (20433, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum214 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum215 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum216 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum214 (mem102 Elkies28.K28Q007.datum214 hm0) ⟨20431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum215 (mem102 Elkies28.K28Q007.datum215 hm1) ⟨20432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum216 (mem102 Elkies28.K28Q007.datum216 hm2) ⟨20433, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137064

namespace Row137065
local instance : Fact (Nat.Prime 229939) := ⟨Elkies28.K28Q007.datum217.prime⟩
noncomputable def split : SplitData 229939 where
  t0 := Elkies28.K28Q007.datum217.translatedRoot
  t1 := Elkies28.K28Q007.datum218.translatedRoot
  t2 := Elkies28.K28Q007.datum219.translatedRoot
  exponent := Elkies28.K28Q007.datum217.exponent
  root0 := Elkies28.K28Q007.datum217.root
  root1 := Elkies28.K28Q007.datum218.root
  root2 := Elkies28.K28Q007.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20434, by decide⟩ ⟨20435, by decide⟩ ⟨20436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137065) = [(20434, 2), (20435, 2), (20436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum217 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum218 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum219 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum217 (mem102 Elkies28.K28Q007.datum217 hm0) ⟨20434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum218 (mem102 Elkies28.K28Q007.datum218 hm1) ⟨20435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum219 (mem102 Elkies28.K28Q007.datum219 hm2) ⟨20436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137065

namespace Row137066
local instance : Fact (Nat.Prime 230003) := ⟨Elkies28.K28Q007.datum223.prime⟩
noncomputable def split : SplitData 230003 where
  t0 := Elkies28.K28Q007.datum223.translatedRoot
  t1 := Elkies28.K28Q007.datum224.translatedRoot
  t2 := Elkies28.K28Q007.datum225.translatedRoot
  exponent := Elkies28.K28Q007.datum223.exponent
  root0 := Elkies28.K28Q007.datum223.root
  root1 := Elkies28.K28Q007.datum224.root
  root2 := Elkies28.K28Q007.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20440, by decide⟩ ⟨20441, by decide⟩ ⟨20442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137066) = [(20440, 2), (20441, 2), (20442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum223 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum224 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum225 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum223 (mem102 Elkies28.K28Q007.datum223 hm0) ⟨20440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum224 (mem102 Elkies28.K28Q007.datum224 hm1) ⟨20441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum225 (mem102 Elkies28.K28Q007.datum225 hm2) ⟨20442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137066

namespace Row137067
local instance : Fact (Nat.Prime 230059) := ⟨Elkies28.K28Q007.datum228.prime⟩
noncomputable def split : SplitData 230059 where
  t0 := Elkies28.K28Q007.datum228.translatedRoot
  t1 := Elkies28.K28Q007.datum229.translatedRoot
  t2 := Elkies28.K28Q007.datum230.translatedRoot
  exponent := Elkies28.K28Q007.datum228.exponent
  root0 := Elkies28.K28Q007.datum228.root
  root1 := Elkies28.K28Q007.datum229.root
  root2 := Elkies28.K28Q007.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20445, by decide⟩ ⟨20446, by decide⟩ ⟨20447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137067) = [(20445, 2), (20446, 2), (20447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum228 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum229 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum230 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum228 (mem102 Elkies28.K28Q007.datum228 hm0) ⟨20445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum229 (mem102 Elkies28.K28Q007.datum229 hm1) ⟨20446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum230 (mem102 Elkies28.K28Q007.datum230 hm2) ⟨20447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137067

namespace Row137068
local instance : Fact (Nat.Prime 230077) := ⟨Elkies28.K28Q007.datum232.prime⟩
noncomputable def split : SplitData 230077 where
  t0 := Elkies28.K28Q007.datum232.translatedRoot
  t1 := Elkies28.K28Q007.datum233.translatedRoot
  t2 := Elkies28.K28Q007.datum234.translatedRoot
  exponent := Elkies28.K28Q007.datum232.exponent
  root0 := Elkies28.K28Q007.datum232.root
  root1 := Elkies28.K28Q007.datum233.root
  root2 := Elkies28.K28Q007.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20449, by decide⟩ ⟨20450, by decide⟩ ⟨20451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137068) = [(20449, 2), (20450, 2), (20451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum232 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum233 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum234 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum232 (mem102 Elkies28.K28Q007.datum232 hm0) ⟨20449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum233 (mem102 Elkies28.K28Q007.datum233 hm1) ⟨20450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum234 (mem102 Elkies28.K28Q007.datum234 hm2) ⟨20451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137068

namespace Row137069
local instance : Fact (Nat.Prime 230081) := ⟨Elkies28.K28Q007.datum235.prime⟩
noncomputable def split : SplitData 230081 where
  t0 := Elkies28.K28Q007.datum235.translatedRoot
  t1 := Elkies28.K28Q007.datum236.translatedRoot
  t2 := Elkies28.K28Q007.datum237.translatedRoot
  exponent := Elkies28.K28Q007.datum235.exponent
  root0 := Elkies28.K28Q007.datum235.root
  root1 := Elkies28.K28Q007.datum236.root
  root2 := Elkies28.K28Q007.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20452, by decide⟩ ⟨20453, by decide⟩ ⟨20454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137069) = [(20452, 2), (20453, 2), (20454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum235 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum236 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum237 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum235 (mem102 Elkies28.K28Q007.datum235 hm0) ⟨20452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum236 (mem102 Elkies28.K28Q007.datum236 hm1) ⟨20453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum237 (mem102 Elkies28.K28Q007.datum237 hm2) ⟨20454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137069

namespace Row137070
local instance : Fact (Nat.Prime 230309) := ⟨Elkies28.K28Q007.datum254.prime⟩
noncomputable def split : SplitData 230309 where
  t0 := Elkies28.K28Q007.datum254.translatedRoot
  t1 := Elkies28.K28Q007.datum255.translatedRoot
  t2 := Elkies28.K28Q007.datum256.translatedRoot
  exponent := Elkies28.K28Q007.datum254.exponent
  root0 := Elkies28.K28Q007.datum254.root
  root1 := Elkies28.K28Q007.datum255.root
  root2 := Elkies28.K28Q007.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20471, by decide⟩ ⟨20472, by decide⟩ ⟨20473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137070) = [(20471, 2), (20472, 2), (20473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum254 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum255 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum256 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum254 (mem102 Elkies28.K28Q007.datum254 hm0) ⟨20471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum255 (mem102 Elkies28.K28Q007.datum255 hm1) ⟨20472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum256 (mem102 Elkies28.K28Q007.datum256 hm2) ⟨20473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137070

namespace Row137071
local instance : Fact (Nat.Prime 230471) := ⟨Elkies28.K28Q007.datum263.prime⟩
noncomputable def split : SplitData 230471 where
  t0 := Elkies28.K28Q007.datum263.translatedRoot
  t1 := Elkies28.K28Q007.datum264.translatedRoot
  t2 := Elkies28.K28Q007.datum265.translatedRoot
  exponent := Elkies28.K28Q007.datum263.exponent
  root0 := Elkies28.K28Q007.datum263.root
  root1 := Elkies28.K28Q007.datum264.root
  root2 := Elkies28.K28Q007.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20480, by decide⟩ ⟨20481, by decide⟩ ⟨20482, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137071) = [(20480, 2), (20481, 2), (20482, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum263 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum264 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum265 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum263 (mem102 Elkies28.K28Q007.datum263 hm0) ⟨20480, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum264 (mem102 Elkies28.K28Q007.datum264 hm1) ⟨20481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum265 (mem102 Elkies28.K28Q007.datum265 hm2) ⟨20482, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137071

namespace Row137072
local instance : Fact (Nat.Prime 230663) := ⟨Elkies28.K28Q007.datum273.prime⟩
noncomputable def split : SplitData 230663 where
  t0 := Elkies28.K28Q007.datum273.translatedRoot
  t1 := Elkies28.K28Q007.datum274.translatedRoot
  t2 := Elkies28.K28Q007.datum275.translatedRoot
  exponent := Elkies28.K28Q007.datum273.exponent
  root0 := Elkies28.K28Q007.datum273.root
  root1 := Elkies28.K28Q007.datum274.root
  root2 := Elkies28.K28Q007.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20490, by decide⟩ ⟨20491, by decide⟩ ⟨20492, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137072) = [(20490, 2), (20491, 2), (20492, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum273 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum274 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum275 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum273 (mem102 Elkies28.K28Q007.datum273 hm0) ⟨20490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum274 (mem102 Elkies28.K28Q007.datum274 hm1) ⟨20491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum275 (mem102 Elkies28.K28Q007.datum275 hm2) ⟨20492, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137072

namespace Row137073
local instance : Fact (Nat.Prime 230719) := ⟨Elkies28.K28Q007.datum278.prime⟩
noncomputable def split : SplitData 230719 where
  t0 := Elkies28.K28Q007.datum278.translatedRoot
  t1 := Elkies28.K28Q007.datum279.translatedRoot
  t2 := Elkies28.K28Q007.datum280.translatedRoot
  exponent := Elkies28.K28Q007.datum278.exponent
  root0 := Elkies28.K28Q007.datum278.root
  root1 := Elkies28.K28Q007.datum279.root
  root2 := Elkies28.K28Q007.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20495, by decide⟩ ⟨20496, by decide⟩ ⟨20497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137073) = [(20495, 2), (20496, 2), (20497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum278 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum279 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum280 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum278 (mem102 Elkies28.K28Q007.datum278 hm0) ⟨20495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum279 (mem102 Elkies28.K28Q007.datum279 hm1) ⟨20496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum280 (mem102 Elkies28.K28Q007.datum280 hm2) ⟨20497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137073

namespace Row137074
local instance : Fact (Nat.Prime 230773) := ⟨Elkies28.K28Q007.datum283.prime⟩
noncomputable def split : SplitData 230773 where
  t0 := Elkies28.K28Q007.datum283.translatedRoot
  t1 := Elkies28.K28Q007.datum284.translatedRoot
  t2 := Elkies28.K28Q007.datum285.translatedRoot
  exponent := Elkies28.K28Q007.datum283.exponent
  root0 := Elkies28.K28Q007.datum283.root
  root1 := Elkies28.K28Q007.datum284.root
  root2 := Elkies28.K28Q007.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20500, by decide⟩ ⟨20501, by decide⟩ ⟨20502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137074) = [(20500, 2), (20501, 2), (20502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum283 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum284 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum285 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum283 (mem102 Elkies28.K28Q007.datum283 hm0) ⟨20500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum284 (mem102 Elkies28.K28Q007.datum284 hm1) ⟨20501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum285 (mem102 Elkies28.K28Q007.datum285 hm2) ⟨20502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137074

namespace Row137075
local instance : Fact (Nat.Prime 230959) := ⟨Elkies28.K28Q007.datum294.prime⟩
noncomputable def split : SplitData 230959 where
  t0 := Elkies28.K28Q007.datum294.translatedRoot
  t1 := Elkies28.K28Q007.datum295.translatedRoot
  t2 := Elkies28.K28Q007.datum296.translatedRoot
  exponent := Elkies28.K28Q007.datum294.exponent
  root0 := Elkies28.K28Q007.datum294.root
  root1 := Elkies28.K28Q007.datum295.root
  root2 := Elkies28.K28Q007.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20511, by decide⟩ ⟨20512, by decide⟩ ⟨20513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137075) = [(20511, 2), (20512, 2), (20513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum294 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum295 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum296 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum294 (mem102 Elkies28.K28Q007.datum294 hm0) ⟨20511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum295 (mem102 Elkies28.K28Q007.datum295 hm1) ⟨20512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum296 (mem102 Elkies28.K28Q007.datum296 hm2) ⟨20513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137075

namespace Row137076
local instance : Fact (Nat.Prime 230999) := ⟨Elkies28.K28Q007.datum297.prime⟩
noncomputable def split : SplitData 230999 where
  t0 := Elkies28.K28Q007.datum297.translatedRoot
  t1 := Elkies28.K28Q007.datum298.translatedRoot
  t2 := Elkies28.K28Q007.datum299.translatedRoot
  exponent := Elkies28.K28Q007.datum297.exponent
  root0 := Elkies28.K28Q007.datum297.root
  root1 := Elkies28.K28Q007.datum298.root
  root2 := Elkies28.K28Q007.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20514, by decide⟩ ⟨20515, by decide⟩ ⟨20516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137076) = [(20514, 2), (20515, 2), (20516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum297 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum298 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum299 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum297 (mem102 Elkies28.K28Q007.datum297 hm0) ⟨20514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum298 (mem102 Elkies28.K28Q007.datum298 hm1) ⟨20515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum299 (mem102 Elkies28.K28Q007.datum299 hm2) ⟨20516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137076

namespace Row137077
local instance : Fact (Nat.Prime 231019) := ⟨Elkies28.K28Q007.datum300.prime⟩
noncomputable def split : SplitData 231019 where
  t0 := Elkies28.K28Q007.datum300.translatedRoot
  t1 := Elkies28.K28Q007.datum301.translatedRoot
  t2 := Elkies28.K28Q007.datum302.translatedRoot
  exponent := Elkies28.K28Q007.datum300.exponent
  root0 := Elkies28.K28Q007.datum300.root
  root1 := Elkies28.K28Q007.datum301.root
  root2 := Elkies28.K28Q007.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20517, by decide⟩ ⟨20518, by decide⟩ ⟨20519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137077) = [(20517, 2), (20518, 2), (20519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum300 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum301 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum302 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum300 (mem102 Elkies28.K28Q007.datum300 hm0) ⟨20517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum301 (mem102 Elkies28.K28Q007.datum301 hm1) ⟨20518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum302 (mem102 Elkies28.K28Q007.datum302 hm2) ⟨20519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137077

namespace Row137078
local instance : Fact (Nat.Prime 231053) := ⟨Elkies28.K28Q007.datum305.prime⟩
noncomputable def split : SplitData 231053 where
  t0 := Elkies28.K28Q007.datum305.translatedRoot
  t1 := Elkies28.K28Q007.datum306.translatedRoot
  t2 := Elkies28.K28Q007.datum307.translatedRoot
  exponent := Elkies28.K28Q007.datum305.exponent
  root0 := Elkies28.K28Q007.datum305.root
  root1 := Elkies28.K28Q007.datum306.root
  root2 := Elkies28.K28Q007.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20522, by decide⟩ ⟨20523, by decide⟩ ⟨20524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137078) = [(20522, 2), (20523, 2), (20524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum305 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum306 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum307 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum305 (mem102 Elkies28.K28Q007.datum305 hm0) ⟨20522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum306 (mem102 Elkies28.K28Q007.datum306 hm1) ⟨20523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum307 (mem102 Elkies28.K28Q007.datum307 hm2) ⟨20524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137078

namespace Row137079
local instance : Fact (Nat.Prime 231299) := ⟨Elkies28.K28Q007.datum315.prime⟩
noncomputable def split : SplitData 231299 where
  t0 := Elkies28.K28Q007.datum315.translatedRoot
  t1 := Elkies28.K28Q007.datum316.translatedRoot
  t2 := Elkies28.K28Q007.datum317.translatedRoot
  exponent := Elkies28.K28Q007.datum315.exponent
  root0 := Elkies28.K28Q007.datum315.root
  root1 := Elkies28.K28Q007.datum316.root
  root2 := Elkies28.K28Q007.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20532, by decide⟩ ⟨20533, by decide⟩ ⟨20534, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137079) = [(20532, 2), (20533, 2), (20534, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum315 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum316 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum317 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum315 (mem102 Elkies28.K28Q007.datum315 hm0) ⟨20532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum316 (mem102 Elkies28.K28Q007.datum316 hm1) ⟨20533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum317 (mem102 Elkies28.K28Q007.datum317 hm2) ⟨20534, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137079

namespace Row137080
local instance : Fact (Nat.Prime 231367) := ⟨Elkies28.K28Q007.datum322.prime⟩
noncomputable def split : SplitData 231367 where
  t0 := Elkies28.K28Q007.datum322.translatedRoot
  t1 := Elkies28.K28Q007.datum323.translatedRoot
  t2 := Elkies28.K28Q007.datum324.translatedRoot
  exponent := Elkies28.K28Q007.datum322.exponent
  root0 := Elkies28.K28Q007.datum322.root
  root1 := Elkies28.K28Q007.datum323.root
  root2 := Elkies28.K28Q007.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20539, by decide⟩ ⟨20540, by decide⟩ ⟨20541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137080) = [(20539, 2), (20540, 2), (20541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum322 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum323 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum324 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum322 (mem102 Elkies28.K28Q007.datum322 hm0) ⟨20539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum323 (mem102 Elkies28.K28Q007.datum323 hm1) ⟨20540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum324 (mem102 Elkies28.K28Q007.datum324 hm2) ⟨20541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137080

namespace Row137081
local instance : Fact (Nat.Prime 231461) := ⟨Elkies28.K28Q007.datum330.prime⟩
noncomputable def split : SplitData 231461 where
  t0 := Elkies28.K28Q007.datum330.translatedRoot
  t1 := Elkies28.K28Q007.datum331.translatedRoot
  t2 := Elkies28.K28Q007.datum332.translatedRoot
  exponent := Elkies28.K28Q007.datum330.exponent
  root0 := Elkies28.K28Q007.datum330.root
  root1 := Elkies28.K28Q007.datum331.root
  root2 := Elkies28.K28Q007.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20547, by decide⟩ ⟨20548, by decide⟩ ⟨20549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137081) = [(20547, 2), (20548, 2), (20549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum330 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum331 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum332 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum330 (mem102 Elkies28.K28Q007.datum330 hm0) ⟨20547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum331 (mem102 Elkies28.K28Q007.datum331 hm1) ⟨20548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum332 (mem102 Elkies28.K28Q007.datum332 hm2) ⟨20549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137081

namespace Row137082
local instance : Fact (Nat.Prime 231479) := ⟨Elkies28.K28Q007.datum334.prime⟩
noncomputable def split : SplitData 231479 where
  t0 := Elkies28.K28Q007.datum334.translatedRoot
  t1 := Elkies28.K28Q007.datum335.translatedRoot
  t2 := Elkies28.K28Q007.datum336.translatedRoot
  exponent := Elkies28.K28Q007.datum334.exponent
  root0 := Elkies28.K28Q007.datum334.root
  root1 := Elkies28.K28Q007.datum335.root
  root2 := Elkies28.K28Q007.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20551, by decide⟩ ⟨20552, by decide⟩ ⟨20553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137082) = [(20551, 2), (20552, 2), (20553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum334 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum335 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum336 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum334 (mem102 Elkies28.K28Q007.datum334 hm0) ⟨20551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum335 (mem102 Elkies28.K28Q007.datum335 hm1) ⟨20552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum336 (mem102 Elkies28.K28Q007.datum336 hm2) ⟨20553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137082

namespace Row137083
local instance : Fact (Nat.Prime 231529) := ⟨Elkies28.K28Q007.datum339.prime⟩
noncomputable def split : SplitData 231529 where
  t0 := Elkies28.K28Q007.datum339.translatedRoot
  t1 := Elkies28.K28Q007.datum340.translatedRoot
  t2 := Elkies28.K28Q007.datum341.translatedRoot
  exponent := Elkies28.K28Q007.datum339.exponent
  root0 := Elkies28.K28Q007.datum339.root
  root1 := Elkies28.K28Q007.datum340.root
  root2 := Elkies28.K28Q007.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20556, by decide⟩ ⟨20557, by decide⟩ ⟨20558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137083) = [(20556, 2), (20557, 2), (20558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum339 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum340 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum341 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum339 (mem102 Elkies28.K28Q007.datum339 hm0) ⟨20556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum340 (mem102 Elkies28.K28Q007.datum340 hm1) ⟨20557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum341 (mem102 Elkies28.K28Q007.datum341 hm2) ⟨20558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137083

namespace Row137084
local instance : Fact (Nat.Prime 231547) := ⟨Elkies28.K28Q007.datum343.prime⟩
noncomputable def split : SplitData 231547 where
  t0 := Elkies28.K28Q007.datum343.translatedRoot
  t1 := Elkies28.K28Q007.datum344.translatedRoot
  t2 := Elkies28.K28Q007.datum345.translatedRoot
  exponent := Elkies28.K28Q007.datum343.exponent
  root0 := Elkies28.K28Q007.datum343.root
  root1 := Elkies28.K28Q007.datum344.root
  root2 := Elkies28.K28Q007.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20560, by decide⟩ ⟨20561, by decide⟩ ⟨20562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137084) = [(20560, 2), (20561, 2), (20562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum343 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum344 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum345 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum343 (mem102 Elkies28.K28Q007.datum343 hm0) ⟨20560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum344 (mem102 Elkies28.K28Q007.datum344 hm1) ⟨20561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum345 (mem102 Elkies28.K28Q007.datum345 hm2) ⟨20562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137084

namespace Row137085
local instance : Fact (Nat.Prime 231779) := ⟨Elkies28.K28Q007.datum355.prime⟩
noncomputable def split : SplitData 231779 where
  t0 := Elkies28.K28Q007.datum355.translatedRoot
  t1 := Elkies28.K28Q007.datum356.translatedRoot
  t2 := Elkies28.K28Q007.datum357.translatedRoot
  exponent := Elkies28.K28Q007.datum355.exponent
  root0 := Elkies28.K28Q007.datum355.root
  root1 := Elkies28.K28Q007.datum356.root
  root2 := Elkies28.K28Q007.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20572, by decide⟩ ⟨20573, by decide⟩ ⟨20574, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137085) = [(20572, 2), (20573, 2), (20574, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum355 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum356 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum357 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum355 (mem102 Elkies28.K28Q007.datum355 hm0) ⟨20572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum356 (mem102 Elkies28.K28Q007.datum356 hm1) ⟨20573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum357 (mem102 Elkies28.K28Q007.datum357 hm2) ⟨20574, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137085

namespace Row137086
local instance : Fact (Nat.Prime 231823) := ⟨Elkies28.K28Q007.datum361.prime⟩
noncomputable def split : SplitData 231823 where
  t0 := Elkies28.K28Q007.datum361.translatedRoot
  t1 := Elkies28.K28Q007.datum362.translatedRoot
  t2 := Elkies28.K28Q007.datum363.translatedRoot
  exponent := Elkies28.K28Q007.datum361.exponent
  root0 := Elkies28.K28Q007.datum361.root
  root1 := Elkies28.K28Q007.datum362.root
  root2 := Elkies28.K28Q007.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20578, by decide⟩ ⟨20579, by decide⟩ ⟨20580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137086) = [(20578, 2), (20579, 2), (20580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum361 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum362 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum363 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum361 (mem102 Elkies28.K28Q007.datum361 hm0) ⟨20578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum362 (mem102 Elkies28.K28Q007.datum362 hm1) ⟨20579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum363 (mem102 Elkies28.K28Q007.datum363 hm2) ⟨20580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137086

namespace Row137087
local instance : Fact (Nat.Prime 232117) := ⟨Elkies28.K28Q007.datum378.prime⟩
noncomputable def split : SplitData 232117 where
  t0 := Elkies28.K28Q007.datum378.translatedRoot
  t1 := Elkies28.K28Q007.datum379.translatedRoot
  t2 := Elkies28.K28Q007.datum380.translatedRoot
  exponent := Elkies28.K28Q007.datum378.exponent
  root0 := Elkies28.K28Q007.datum378.root
  root1 := Elkies28.K28Q007.datum379.root
  root2 := Elkies28.K28Q007.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20595, by decide⟩ ⟨20596, by decide⟩ ⟨20597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137087) = [(20595, 2), (20596, 2), (20597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum378 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum379 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum380 ∈ Elkies28.K28C102.rawData := by simp [Elkies28.K28C102.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum378 (mem102 Elkies28.K28Q007.datum378 hm0) ⟨20595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum379 (mem102 Elkies28.K28Q007.datum379 hm1) ⟨20596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum380 (mem102 Elkies28.K28Q007.datum380 hm2) ⟨20597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137087

namespace Row137088
local instance : Fact (Nat.Prime 232187) := ⟨Elkies28.K28Q007.datum384.prime⟩
noncomputable def split : SplitData 232187 where
  t0 := Elkies28.K28Q007.datum384.translatedRoot
  t1 := Elkies28.K28Q007.datum385.translatedRoot
  t2 := Elkies28.K28Q007.datum386.translatedRoot
  exponent := Elkies28.K28Q007.datum384.exponent
  root0 := Elkies28.K28Q007.datum384.root
  root1 := Elkies28.K28Q007.datum385.root
  root2 := Elkies28.K28Q007.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20601, by decide⟩ ⟨20602, by decide⟩ ⟨20603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137088) = [(20601, 2), (20602, 2), (20603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum384 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum385 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum386 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum384 (mem103 Elkies28.K28Q007.datum384 hm0) ⟨20601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum385 (mem103 Elkies28.K28Q007.datum385 hm1) ⟨20602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum386 (mem103 Elkies28.K28Q007.datum386 hm2) ⟨20603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137088

namespace Row137089
local instance : Fact (Nat.Prime 232259) := ⟨Elkies28.K28Q007.datum390.prime⟩
noncomputable def split : SplitData 232259 where
  t0 := Elkies28.K28Q007.datum390.translatedRoot
  t1 := Elkies28.K28Q007.datum391.translatedRoot
  t2 := Elkies28.K28Q007.datum392.translatedRoot
  exponent := Elkies28.K28Q007.datum390.exponent
  root0 := Elkies28.K28Q007.datum390.root
  root1 := Elkies28.K28Q007.datum391.root
  root2 := Elkies28.K28Q007.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20607, by decide⟩ ⟨20608, by decide⟩ ⟨20609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137089) = [(20607, 2), (20608, 2), (20609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum390 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum391 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q007.datum392 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q007.datum390 (mem103 Elkies28.K28Q007.datum390 hm0) ⟨20607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum391 (mem103 Elkies28.K28Q007.datum391 hm1) ⟨20608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q007.datum392 (mem103 Elkies28.K28Q007.datum392 hm2) ⟨20609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137089

namespace Row137090
local instance : Fact (Nat.Prime 232439) := ⟨Elkies28.K28Q008.datum002.prime⟩
noncomputable def split : SplitData 232439 where
  t0 := Elkies28.K28Q008.datum002.translatedRoot
  t1 := Elkies28.K28Q008.datum003.translatedRoot
  t2 := Elkies28.K28Q008.datum004.translatedRoot
  exponent := Elkies28.K28Q008.datum002.exponent
  root0 := Elkies28.K28Q008.datum002.root
  root1 := Elkies28.K28Q008.datum003.root
  root2 := Elkies28.K28Q008.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20619, by decide⟩ ⟨20620, by decide⟩ ⟨20621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137090) = [(20619, 2), (20620, 2), (20621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum002 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum003 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum004 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum002 (mem103 Elkies28.K28Q008.datum002 hm0) ⟨20619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum003 (mem103 Elkies28.K28Q008.datum003 hm1) ⟨20620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum004 (mem103 Elkies28.K28Q008.datum004 hm2) ⟨20621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137090

namespace Row137091
local instance : Fact (Nat.Prime 232457) := ⟨Elkies28.K28Q008.datum005.prime⟩
noncomputable def split : SplitData 232457 where
  t0 := Elkies28.K28Q008.datum005.translatedRoot
  t1 := Elkies28.K28Q008.datum006.translatedRoot
  t2 := Elkies28.K28Q008.datum007.translatedRoot
  exponent := Elkies28.K28Q008.datum005.exponent
  root0 := Elkies28.K28Q008.datum005.root
  root1 := Elkies28.K28Q008.datum006.root
  root2 := Elkies28.K28Q008.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20622, by decide⟩ ⟨20623, by decide⟩ ⟨20624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137091) = [(20622, 2), (20623, 2), (20624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum005 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum006 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum007 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum005 (mem103 Elkies28.K28Q008.datum005 hm0) ⟨20622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum006 (mem103 Elkies28.K28Q008.datum006 hm1) ⟨20623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum007 (mem103 Elkies28.K28Q008.datum007 hm2) ⟨20624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137091

namespace Row137092
local instance : Fact (Nat.Prime 232487) := ⟨Elkies28.K28Q008.datum009.prime⟩
noncomputable def split : SplitData 232487 where
  t0 := Elkies28.K28Q008.datum009.translatedRoot
  t1 := Elkies28.K28Q008.datum010.translatedRoot
  t2 := Elkies28.K28Q008.datum011.translatedRoot
  exponent := Elkies28.K28Q008.datum009.exponent
  root0 := Elkies28.K28Q008.datum009.root
  root1 := Elkies28.K28Q008.datum010.root
  root2 := Elkies28.K28Q008.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20626, by decide⟩ ⟨20627, by decide⟩ ⟨20628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137092) = [(20626, 2), (20627, 2), (20628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum009 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum010 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum011 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum009 (mem103 Elkies28.K28Q008.datum009 hm0) ⟨20626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum010 (mem103 Elkies28.K28Q008.datum010 hm1) ⟨20627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum011 (mem103 Elkies28.K28Q008.datum011 hm2) ⟨20628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137092

namespace Row137093
local instance : Fact (Nat.Prime 232513) := ⟨Elkies28.K28Q008.datum013.prime⟩
noncomputable def split : SplitData 232513 where
  t0 := Elkies28.K28Q008.datum013.translatedRoot
  t1 := Elkies28.K28Q008.datum014.translatedRoot
  t2 := Elkies28.K28Q008.datum015.translatedRoot
  exponent := Elkies28.K28Q008.datum013.exponent
  root0 := Elkies28.K28Q008.datum013.root
  root1 := Elkies28.K28Q008.datum014.root
  root2 := Elkies28.K28Q008.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20630, by decide⟩ ⟨20631, by decide⟩ ⟨20632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137093) = [(20630, 2), (20631, 2), (20632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum013 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum014 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum015 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum013 (mem103 Elkies28.K28Q008.datum013 hm0) ⟨20630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum014 (mem103 Elkies28.K28Q008.datum014 hm1) ⟨20631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum015 (mem103 Elkies28.K28Q008.datum015 hm2) ⟨20632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137093

namespace Row137094
local instance : Fact (Nat.Prime 232523) := ⟨Elkies28.K28Q008.datum016.prime⟩
noncomputable def split : SplitData 232523 where
  t0 := Elkies28.K28Q008.datum016.translatedRoot
  t1 := Elkies28.K28Q008.datum017.translatedRoot
  t2 := Elkies28.K28Q008.datum018.translatedRoot
  exponent := Elkies28.K28Q008.datum016.exponent
  root0 := Elkies28.K28Q008.datum016.root
  root1 := Elkies28.K28Q008.datum017.root
  root2 := Elkies28.K28Q008.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20633, by decide⟩ ⟨20634, by decide⟩ ⟨20635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137094) = [(20633, 2), (20634, 2), (20635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum016 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum017 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum018 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum016 (mem103 Elkies28.K28Q008.datum016 hm0) ⟨20633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum017 (mem103 Elkies28.K28Q008.datum017 hm1) ⟨20634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum018 (mem103 Elkies28.K28Q008.datum018 hm2) ⟨20635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137094

namespace Row137095
local instance : Fact (Nat.Prime 232709) := ⟨Elkies28.K28Q008.datum025.prime⟩
noncomputable def split : SplitData 232709 where
  t0 := Elkies28.K28Q008.datum025.translatedRoot
  t1 := Elkies28.K28Q008.datum026.translatedRoot
  t2 := Elkies28.K28Q008.datum027.translatedRoot
  exponent := Elkies28.K28Q008.datum025.exponent
  root0 := Elkies28.K28Q008.datum025.root
  root1 := Elkies28.K28Q008.datum026.root
  root2 := Elkies28.K28Q008.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20642, by decide⟩ ⟨20643, by decide⟩ ⟨20644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137095) = [(20642, 2), (20643, 2), (20644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum025 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum026 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum027 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum025 (mem103 Elkies28.K28Q008.datum025 hm0) ⟨20642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum026 (mem103 Elkies28.K28Q008.datum026 hm1) ⟨20643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum027 (mem103 Elkies28.K28Q008.datum027 hm2) ⟨20644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137095

namespace Row137096
local instance : Fact (Nat.Prime 232801) := ⟨Elkies28.K28Q008.datum032.prime⟩
noncomputable def split : SplitData 232801 where
  t0 := Elkies28.K28Q008.datum032.translatedRoot
  t1 := Elkies28.K28Q008.datum033.translatedRoot
  t2 := Elkies28.K28Q008.datum034.translatedRoot
  exponent := Elkies28.K28Q008.datum032.exponent
  root0 := Elkies28.K28Q008.datum032.root
  root1 := Elkies28.K28Q008.datum033.root
  root2 := Elkies28.K28Q008.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20649, by decide⟩ ⟨20650, by decide⟩ ⟨20651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137096) = [(20649, 2), (20650, 2), (20651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum032 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum033 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum034 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum032 (mem103 Elkies28.K28Q008.datum032 hm0) ⟨20649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum033 (mem103 Elkies28.K28Q008.datum033 hm1) ⟨20650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum034 (mem103 Elkies28.K28Q008.datum034 hm2) ⟨20651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137096

namespace Row137097
local instance : Fact (Nat.Prime 232919) := ⟨Elkies28.K28Q008.datum043.prime⟩
noncomputable def split : SplitData 232919 where
  t0 := Elkies28.K28Q008.datum043.translatedRoot
  t1 := Elkies28.K28Q008.datum044.translatedRoot
  t2 := Elkies28.K28Q008.datum045.translatedRoot
  exponent := Elkies28.K28Q008.datum043.exponent
  root0 := Elkies28.K28Q008.datum043.root
  root1 := Elkies28.K28Q008.datum044.root
  root2 := Elkies28.K28Q008.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20660, by decide⟩ ⟨20661, by decide⟩ ⟨20662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137097) = [(20660, 2), (20661, 2), (20662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum043 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum044 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum045 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum043 (mem103 Elkies28.K28Q008.datum043 hm0) ⟨20660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum044 (mem103 Elkies28.K28Q008.datum044 hm1) ⟨20661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum045 (mem103 Elkies28.K28Q008.datum045 hm2) ⟨20662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137097

namespace Row137098
local instance : Fact (Nat.Prime 232937) := ⟨Elkies28.K28Q008.datum046.prime⟩
noncomputable def split : SplitData 232937 where
  t0 := Elkies28.K28Q008.datum046.translatedRoot
  t1 := Elkies28.K28Q008.datum047.translatedRoot
  t2 := Elkies28.K28Q008.datum048.translatedRoot
  exponent := Elkies28.K28Q008.datum046.exponent
  root0 := Elkies28.K28Q008.datum046.root
  root1 := Elkies28.K28Q008.datum047.root
  root2 := Elkies28.K28Q008.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20663, by decide⟩ ⟨20664, by decide⟩ ⟨20665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137098) = [(20663, 2), (20664, 2), (20665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum046 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum047 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum048 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum046 (mem103 Elkies28.K28Q008.datum046 hm0) ⟨20663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum047 (mem103 Elkies28.K28Q008.datum047 hm1) ⟨20664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum048 (mem103 Elkies28.K28Q008.datum048 hm2) ⟨20665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137098

namespace Row137099
local instance : Fact (Nat.Prime 232987) := ⟨Elkies28.K28Q008.datum049.prime⟩
noncomputable def split : SplitData 232987 where
  t0 := Elkies28.K28Q008.datum049.translatedRoot
  t1 := Elkies28.K28Q008.datum050.translatedRoot
  t2 := Elkies28.K28Q008.datum051.translatedRoot
  exponent := Elkies28.K28Q008.datum049.exponent
  root0 := Elkies28.K28Q008.datum049.root
  root1 := Elkies28.K28Q008.datum050.root
  root2 := Elkies28.K28Q008.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20666, by decide⟩ ⟨20667, by decide⟩ ⟨20668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137099) = [(20666, 2), (20667, 2), (20668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum049 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum050 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum051 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum049 (mem103 Elkies28.K28Q008.datum049 hm0) ⟨20666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum050 (mem103 Elkies28.K28Q008.datum050 hm1) ⟨20667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum051 (mem103 Elkies28.K28Q008.datum051 hm2) ⟨20668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137099

namespace Row137100
local instance : Fact (Nat.Prime 233069) := ⟨Elkies28.K28Q008.datum053.prime⟩
noncomputable def split : SplitData 233069 where
  t0 := Elkies28.K28Q008.datum053.translatedRoot
  t1 := Elkies28.K28Q008.datum054.translatedRoot
  t2 := Elkies28.K28Q008.datum055.translatedRoot
  exponent := Elkies28.K28Q008.datum053.exponent
  root0 := Elkies28.K28Q008.datum053.root
  root1 := Elkies28.K28Q008.datum054.root
  root2 := Elkies28.K28Q008.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20670, by decide⟩ ⟨20671, by decide⟩ ⟨20672, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137100) = [(20670, 2), (20671, 2), (20672, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum053 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum054 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum055 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum053 (mem103 Elkies28.K28Q008.datum053 hm0) ⟨20670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum054 (mem103 Elkies28.K28Q008.datum054 hm1) ⟨20671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum055 (mem103 Elkies28.K28Q008.datum055 hm2) ⟨20672, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137100

namespace Row137101
local instance : Fact (Nat.Prime 233083) := ⟨Elkies28.K28Q008.datum056.prime⟩
noncomputable def split : SplitData 233083 where
  t0 := Elkies28.K28Q008.datum056.translatedRoot
  t1 := Elkies28.K28Q008.datum057.translatedRoot
  t2 := Elkies28.K28Q008.datum058.translatedRoot
  exponent := Elkies28.K28Q008.datum056.exponent
  root0 := Elkies28.K28Q008.datum056.root
  root1 := Elkies28.K28Q008.datum057.root
  root2 := Elkies28.K28Q008.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20673, by decide⟩ ⟨20674, by decide⟩ ⟨20675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137101) = [(20673, 2), (20674, 2), (20675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum056 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum057 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum058 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum056 (mem103 Elkies28.K28Q008.datum056 hm0) ⟨20673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum057 (mem103 Elkies28.K28Q008.datum057 hm1) ⟨20674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum058 (mem103 Elkies28.K28Q008.datum058 hm2) ⟨20675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137101

namespace Row137102
local instance : Fact (Nat.Prime 233141) := ⟨Elkies28.K28Q008.datum060.prime⟩
noncomputable def split : SplitData 233141 where
  t0 := Elkies28.K28Q008.datum060.translatedRoot
  t1 := Elkies28.K28Q008.datum061.translatedRoot
  t2 := Elkies28.K28Q008.datum062.translatedRoot
  exponent := Elkies28.K28Q008.datum060.exponent
  root0 := Elkies28.K28Q008.datum060.root
  root1 := Elkies28.K28Q008.datum061.root
  root2 := Elkies28.K28Q008.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20677, by decide⟩ ⟨20678, by decide⟩ ⟨20679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137102) = [(20677, 2), (20678, 2), (20679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum060 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum061 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum062 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum060 (mem103 Elkies28.K28Q008.datum060 hm0) ⟨20677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum061 (mem103 Elkies28.K28Q008.datum061 hm1) ⟨20678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum062 (mem103 Elkies28.K28Q008.datum062 hm2) ⟨20679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137102

namespace Row137103
local instance : Fact (Nat.Prime 233161) := ⟨Elkies28.K28Q008.datum065.prime⟩
noncomputable def split : SplitData 233161 where
  t0 := Elkies28.K28Q008.datum065.translatedRoot
  t1 := Elkies28.K28Q008.datum066.translatedRoot
  t2 := Elkies28.K28Q008.datum067.translatedRoot
  exponent := Elkies28.K28Q008.datum065.exponent
  root0 := Elkies28.K28Q008.datum065.root
  root1 := Elkies28.K28Q008.datum066.root
  root2 := Elkies28.K28Q008.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20682, by decide⟩ ⟨20683, by decide⟩ ⟨20684, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137103) = [(20682, 2), (20683, 2), (20684, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum065 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum066 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum067 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum065 (mem103 Elkies28.K28Q008.datum065 hm0) ⟨20682, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum066 (mem103 Elkies28.K28Q008.datum066 hm1) ⟨20683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum067 (mem103 Elkies28.K28Q008.datum067 hm2) ⟨20684, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137103

namespace Row137104
local instance : Fact (Nat.Prime 233293) := ⟨Elkies28.K28Q008.datum073.prime⟩
noncomputable def split : SplitData 233293 where
  t0 := Elkies28.K28Q008.datum073.translatedRoot
  t1 := Elkies28.K28Q008.datum074.translatedRoot
  t2 := Elkies28.K28Q008.datum075.translatedRoot
  exponent := Elkies28.K28Q008.datum073.exponent
  root0 := Elkies28.K28Q008.datum073.root
  root1 := Elkies28.K28Q008.datum074.root
  root2 := Elkies28.K28Q008.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20690, by decide⟩ ⟨20691, by decide⟩ ⟨20692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137104) = [(20690, 2), (20691, 2), (20692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum073 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum074 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum075 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum073 (mem103 Elkies28.K28Q008.datum073 hm0) ⟨20690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum074 (mem103 Elkies28.K28Q008.datum074 hm1) ⟨20691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum075 (mem103 Elkies28.K28Q008.datum075 hm2) ⟨20692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137104

namespace Row137105
local instance : Fact (Nat.Prime 233549) := ⟨Elkies28.K28Q008.datum089.prime⟩
noncomputable def split : SplitData 233549 where
  t0 := Elkies28.K28Q008.datum089.translatedRoot
  t1 := Elkies28.K28Q008.datum090.translatedRoot
  t2 := Elkies28.K28Q008.datum091.translatedRoot
  exponent := Elkies28.K28Q008.datum089.exponent
  root0 := Elkies28.K28Q008.datum089.root
  root1 := Elkies28.K28Q008.datum090.root
  root2 := Elkies28.K28Q008.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20706, by decide⟩ ⟨20707, by decide⟩ ⟨20708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137105) = [(20706, 2), (20707, 2), (20708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum089 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum090 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum091 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum089 (mem103 Elkies28.K28Q008.datum089 hm0) ⟨20706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum090 (mem103 Elkies28.K28Q008.datum090 hm1) ⟨20707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum091 (mem103 Elkies28.K28Q008.datum091 hm2) ⟨20708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137105

namespace Row137106
local instance : Fact (Nat.Prime 233591) := ⟨Elkies28.K28Q008.datum094.prime⟩
noncomputable def split : SplitData 233591 where
  t0 := Elkies28.K28Q008.datum094.translatedRoot
  t1 := Elkies28.K28Q008.datum095.translatedRoot
  t2 := Elkies28.K28Q008.datum096.translatedRoot
  exponent := Elkies28.K28Q008.datum094.exponent
  root0 := Elkies28.K28Q008.datum094.root
  root1 := Elkies28.K28Q008.datum095.root
  root2 := Elkies28.K28Q008.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20711, by decide⟩ ⟨20712, by decide⟩ ⟨20713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137106) = [(20711, 2), (20712, 2), (20713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum094 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum095 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum096 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum094 (mem103 Elkies28.K28Q008.datum094 hm0) ⟨20711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum095 (mem103 Elkies28.K28Q008.datum095 hm1) ⟨20712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum096 (mem103 Elkies28.K28Q008.datum096 hm2) ⟨20713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137106

namespace Row137107
local instance : Fact (Nat.Prime 233609) := ⟨Elkies28.K28Q008.datum098.prime⟩
noncomputable def split : SplitData 233609 where
  t0 := Elkies28.K28Q008.datum098.translatedRoot
  t1 := Elkies28.K28Q008.datum099.translatedRoot
  t2 := Elkies28.K28Q008.datum100.translatedRoot
  exponent := Elkies28.K28Q008.datum098.exponent
  root0 := Elkies28.K28Q008.datum098.root
  root1 := Elkies28.K28Q008.datum099.root
  root2 := Elkies28.K28Q008.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20715, by decide⟩ ⟨20716, by decide⟩ ⟨20717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137107) = [(20715, 2), (20716, 2), (20717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum098 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum099 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum100 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum098 (mem103 Elkies28.K28Q008.datum098 hm0) ⟨20715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum099 (mem103 Elkies28.K28Q008.datum099 hm1) ⟨20716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum100 (mem103 Elkies28.K28Q008.datum100 hm2) ⟨20717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137107

namespace Row137108
local instance : Fact (Nat.Prime 233683) := ⟨Elkies28.K28Q008.datum104.prime⟩
noncomputable def split : SplitData 233683 where
  t0 := Elkies28.K28Q008.datum104.translatedRoot
  t1 := Elkies28.K28Q008.datum105.translatedRoot
  t2 := Elkies28.K28Q008.datum106.translatedRoot
  exponent := Elkies28.K28Q008.datum104.exponent
  root0 := Elkies28.K28Q008.datum104.root
  root1 := Elkies28.K28Q008.datum105.root
  root2 := Elkies28.K28Q008.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20721, by decide⟩ ⟨20722, by decide⟩ ⟨20723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137108) = [(20721, 2), (20722, 2), (20723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum104 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum105 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum106 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum104 (mem103 Elkies28.K28Q008.datum104 hm0) ⟨20721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum105 (mem103 Elkies28.K28Q008.datum105 hm1) ⟨20722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum106 (mem103 Elkies28.K28Q008.datum106 hm2) ⟨20723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137108

namespace Row137109
local instance : Fact (Nat.Prime 233687) := ⟨Elkies28.K28Q008.datum107.prime⟩
noncomputable def split : SplitData 233687 where
  t0 := Elkies28.K28Q008.datum107.translatedRoot
  t1 := Elkies28.K28Q008.datum108.translatedRoot
  t2 := Elkies28.K28Q008.datum109.translatedRoot
  exponent := Elkies28.K28Q008.datum107.exponent
  root0 := Elkies28.K28Q008.datum107.root
  root1 := Elkies28.K28Q008.datum108.root
  root2 := Elkies28.K28Q008.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20724, by decide⟩ ⟨20725, by decide⟩ ⟨20726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137109) = [(20724, 2), (20725, 2), (20726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum107 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum108 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum109 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum107 (mem103 Elkies28.K28Q008.datum107 hm0) ⟨20724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum108 (mem103 Elkies28.K28Q008.datum108 hm1) ⟨20725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum109 (mem103 Elkies28.K28Q008.datum109 hm2) ⟨20726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137109

namespace Row137110
local instance : Fact (Nat.Prime 233993) := ⟨Elkies28.K28Q008.datum122.prime⟩
noncomputable def split : SplitData 233993 where
  t0 := Elkies28.K28Q008.datum122.translatedRoot
  t1 := Elkies28.K28Q008.datum123.translatedRoot
  t2 := Elkies28.K28Q008.datum124.translatedRoot
  exponent := Elkies28.K28Q008.datum122.exponent
  root0 := Elkies28.K28Q008.datum122.root
  root1 := Elkies28.K28Q008.datum123.root
  root2 := Elkies28.K28Q008.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20739, by decide⟩ ⟨20740, by decide⟩ ⟨20741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137110) = [(20739, 2), (20740, 2), (20741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum122 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum123 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum124 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum122 (mem103 Elkies28.K28Q008.datum122 hm0) ⟨20739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum123 (mem103 Elkies28.K28Q008.datum123 hm1) ⟨20740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum124 (mem103 Elkies28.K28Q008.datum124 hm2) ⟨20741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137110

namespace Row137111
local instance : Fact (Nat.Prime 234103) := ⟨Elkies28.K28Q008.datum131.prime⟩
noncomputable def split : SplitData 234103 where
  t0 := Elkies28.K28Q008.datum131.translatedRoot
  t1 := Elkies28.K28Q008.datum132.translatedRoot
  t2 := Elkies28.K28Q008.datum133.translatedRoot
  exponent := Elkies28.K28Q008.datum131.exponent
  root0 := Elkies28.K28Q008.datum131.root
  root1 := Elkies28.K28Q008.datum132.root
  root2 := Elkies28.K28Q008.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20748, by decide⟩ ⟨20749, by decide⟩ ⟨20750, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137111) = [(20748, 2), (20749, 2), (20750, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum131 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum132 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum133 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum131 (mem103 Elkies28.K28Q008.datum131 hm0) ⟨20748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum132 (mem103 Elkies28.K28Q008.datum132 hm1) ⟨20749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum133 (mem103 Elkies28.K28Q008.datum133 hm2) ⟨20750, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137111

namespace Row137112
local instance : Fact (Nat.Prime 234131) := ⟨Elkies28.K28Q008.datum135.prime⟩
noncomputable def split : SplitData 234131 where
  t0 := Elkies28.K28Q008.datum135.translatedRoot
  t1 := Elkies28.K28Q008.datum136.translatedRoot
  t2 := Elkies28.K28Q008.datum137.translatedRoot
  exponent := Elkies28.K28Q008.datum135.exponent
  root0 := Elkies28.K28Q008.datum135.root
  root1 := Elkies28.K28Q008.datum136.root
  root2 := Elkies28.K28Q008.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20752, by decide⟩ ⟨20753, by decide⟩ ⟨20754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137112) = [(20752, 2), (20753, 2), (20754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum135 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum136 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum137 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum135 (mem103 Elkies28.K28Q008.datum135 hm0) ⟨20752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum136 (mem103 Elkies28.K28Q008.datum136 hm1) ⟨20753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum137 (mem103 Elkies28.K28Q008.datum137 hm2) ⟨20754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137112

namespace Row137113
local instance : Fact (Nat.Prime 234149) := ⟨Elkies28.K28Q008.datum138.prime⟩
noncomputable def split : SplitData 234149 where
  t0 := Elkies28.K28Q008.datum138.translatedRoot
  t1 := Elkies28.K28Q008.datum139.translatedRoot
  t2 := Elkies28.K28Q008.datum140.translatedRoot
  exponent := Elkies28.K28Q008.datum138.exponent
  root0 := Elkies28.K28Q008.datum138.root
  root1 := Elkies28.K28Q008.datum139.root
  root2 := Elkies28.K28Q008.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20755, by decide⟩ ⟨20756, by decide⟩ ⟨20757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137113) = [(20755, 2), (20756, 2), (20757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum138 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum139 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum140 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum138 (mem103 Elkies28.K28Q008.datum138 hm0) ⟨20755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum139 (mem103 Elkies28.K28Q008.datum139 hm1) ⟨20756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum140 (mem103 Elkies28.K28Q008.datum140 hm2) ⟨20757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137113

namespace Row137114
local instance : Fact (Nat.Prime 234203) := ⟨Elkies28.K28Q008.datum144.prime⟩
noncomputable def split : SplitData 234203 where
  t0 := Elkies28.K28Q008.datum144.translatedRoot
  t1 := Elkies28.K28Q008.datum145.translatedRoot
  t2 := Elkies28.K28Q008.datum146.translatedRoot
  exponent := Elkies28.K28Q008.datum144.exponent
  root0 := Elkies28.K28Q008.datum144.root
  root1 := Elkies28.K28Q008.datum145.root
  root2 := Elkies28.K28Q008.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20761, by decide⟩ ⟨20762, by decide⟩ ⟨20763, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137114) = [(20761, 2), (20762, 2), (20763, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum144 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum145 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum146 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum144 (mem103 Elkies28.K28Q008.datum144 hm0) ⟨20761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum145 (mem103 Elkies28.K28Q008.datum145 hm1) ⟨20762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum146 (mem103 Elkies28.K28Q008.datum146 hm2) ⟨20763, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137114

namespace Row137115
local instance : Fact (Nat.Prime 234271) := ⟨Elkies28.K28Q008.datum149.prime⟩
noncomputable def split : SplitData 234271 where
  t0 := Elkies28.K28Q008.datum149.translatedRoot
  t1 := Elkies28.K28Q008.datum150.translatedRoot
  t2 := Elkies28.K28Q008.datum151.translatedRoot
  exponent := Elkies28.K28Q008.datum149.exponent
  root0 := Elkies28.K28Q008.datum149.root
  root1 := Elkies28.K28Q008.datum150.root
  root2 := Elkies28.K28Q008.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20766, by decide⟩ ⟨20767, by decide⟩ ⟨20768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137115) = [(20766, 2), (20767, 2), (20768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum149 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum150 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum151 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum149 (mem103 Elkies28.K28Q008.datum149 hm0) ⟨20766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum150 (mem103 Elkies28.K28Q008.datum150 hm1) ⟨20767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum151 (mem103 Elkies28.K28Q008.datum151 hm2) ⟨20768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137115

namespace Row137116
local instance : Fact (Nat.Prime 234317) := ⟨Elkies28.K28Q008.datum153.prime⟩
noncomputable def split : SplitData 234317 where
  t0 := Elkies28.K28Q008.datum153.translatedRoot
  t1 := Elkies28.K28Q008.datum154.translatedRoot
  t2 := Elkies28.K28Q008.datum155.translatedRoot
  exponent := Elkies28.K28Q008.datum153.exponent
  root0 := Elkies28.K28Q008.datum153.root
  root1 := Elkies28.K28Q008.datum154.root
  root2 := Elkies28.K28Q008.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20770, by decide⟩ ⟨20771, by decide⟩ ⟨20772, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137116) = [(20770, 2), (20771, 2), (20772, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum153 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum154 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum155 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum153 (mem103 Elkies28.K28Q008.datum153 hm0) ⟨20770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum154 (mem103 Elkies28.K28Q008.datum154 hm1) ⟨20771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum155 (mem103 Elkies28.K28Q008.datum155 hm2) ⟨20772, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137116

namespace Row137117
local instance : Fact (Nat.Prime 234343) := ⟨Elkies28.K28Q008.datum159.prime⟩
noncomputable def split : SplitData 234343 where
  t0 := Elkies28.K28Q008.datum159.translatedRoot
  t1 := Elkies28.K28Q008.datum160.translatedRoot
  t2 := Elkies28.K28Q008.datum161.translatedRoot
  exponent := Elkies28.K28Q008.datum159.exponent
  root0 := Elkies28.K28Q008.datum159.root
  root1 := Elkies28.K28Q008.datum160.root
  root2 := Elkies28.K28Q008.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20776, by decide⟩ ⟨20777, by decide⟩ ⟨20778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137117) = [(20776, 2), (20777, 2), (20778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum159 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum160 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum161 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum159 (mem103 Elkies28.K28Q008.datum159 hm0) ⟨20776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum160 (mem103 Elkies28.K28Q008.datum160 hm1) ⟨20777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum161 (mem103 Elkies28.K28Q008.datum161 hm2) ⟨20778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137117

namespace Row137118
local instance : Fact (Nat.Prime 234431) := ⟨Elkies28.K28Q008.datum163.prime⟩
noncomputable def split : SplitData 234431 where
  t0 := Elkies28.K28Q008.datum163.translatedRoot
  t1 := Elkies28.K28Q008.datum164.translatedRoot
  t2 := Elkies28.K28Q008.datum165.translatedRoot
  exponent := Elkies28.K28Q008.datum163.exponent
  root0 := Elkies28.K28Q008.datum163.root
  root1 := Elkies28.K28Q008.datum164.root
  root2 := Elkies28.K28Q008.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20780, by decide⟩ ⟨20781, by decide⟩ ⟨20782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137118) = [(20780, 2), (20781, 2), (20782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum163 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum164 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum165 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum163 (mem103 Elkies28.K28Q008.datum163 hm0) ⟨20780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum164 (mem103 Elkies28.K28Q008.datum164 hm1) ⟨20781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum165 (mem103 Elkies28.K28Q008.datum165 hm2) ⟨20782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137118

namespace Row137119
local instance : Fact (Nat.Prime 234461) := ⟨Elkies28.K28Q008.datum167.prime⟩
noncomputable def split : SplitData 234461 where
  t0 := Elkies28.K28Q008.datum167.translatedRoot
  t1 := Elkies28.K28Q008.datum168.translatedRoot
  t2 := Elkies28.K28Q008.datum169.translatedRoot
  exponent := Elkies28.K28Q008.datum167.exponent
  root0 := Elkies28.K28Q008.datum167.root
  root1 := Elkies28.K28Q008.datum168.root
  root2 := Elkies28.K28Q008.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20784, by decide⟩ ⟨20785, by decide⟩ ⟨20786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137119) = [(20784, 2), (20785, 2), (20786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum167 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum168 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum169 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum167 (mem103 Elkies28.K28Q008.datum167 hm0) ⟨20784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum168 (mem103 Elkies28.K28Q008.datum168 hm1) ⟨20785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum169 (mem103 Elkies28.K28Q008.datum169 hm2) ⟨20786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137119

namespace Row137120
local instance : Fact (Nat.Prime 234529) := ⟨Elkies28.K28Q008.datum175.prime⟩
noncomputable def split : SplitData 234529 where
  t0 := Elkies28.K28Q008.datum175.translatedRoot
  t1 := Elkies28.K28Q008.datum176.translatedRoot
  t2 := Elkies28.K28Q008.datum177.translatedRoot
  exponent := Elkies28.K28Q008.datum175.exponent
  root0 := Elkies28.K28Q008.datum175.root
  root1 := Elkies28.K28Q008.datum176.root
  root2 := Elkies28.K28Q008.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20792, by decide⟩ ⟨20793, by decide⟩ ⟨20794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137120) = [(20792, 2), (20793, 2), (20794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum175 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum176 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum177 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum175 (mem103 Elkies28.K28Q008.datum175 hm0) ⟨20792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum176 (mem103 Elkies28.K28Q008.datum176 hm1) ⟨20793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum177 (mem103 Elkies28.K28Q008.datum177 hm2) ⟨20794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137120

namespace Row137121
local instance : Fact (Nat.Prime 234613) := ⟨Elkies28.K28Q008.datum182.prime⟩
noncomputable def split : SplitData 234613 where
  t0 := Elkies28.K28Q008.datum182.translatedRoot
  t1 := Elkies28.K28Q008.datum183.translatedRoot
  t2 := Elkies28.K28Q008.datum184.translatedRoot
  exponent := Elkies28.K28Q008.datum182.exponent
  root0 := Elkies28.K28Q008.datum182.root
  root1 := Elkies28.K28Q008.datum183.root
  root2 := Elkies28.K28Q008.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20799, by decide⟩ ⟨20800, by decide⟩ ⟨20801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137121) = [(20799, 2), (20800, 2), (20801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum182 ∈ Elkies28.K28C103.rawData := by simp [Elkies28.K28C103.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum183 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum184 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum182 (mem103 Elkies28.K28Q008.datum182 hm0) ⟨20799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum183 (mem104 Elkies28.K28Q008.datum183 hm1) ⟨20800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum184 (mem104 Elkies28.K28Q008.datum184 hm2) ⟨20801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137121

namespace Row137122
local instance : Fact (Nat.Prime 234629) := ⟨Elkies28.K28Q008.datum185.prime⟩
noncomputable def split : SplitData 234629 where
  t0 := Elkies28.K28Q008.datum185.translatedRoot
  t1 := Elkies28.K28Q008.datum186.translatedRoot
  t2 := Elkies28.K28Q008.datum187.translatedRoot
  exponent := Elkies28.K28Q008.datum185.exponent
  root0 := Elkies28.K28Q008.datum185.root
  root1 := Elkies28.K28Q008.datum186.root
  root2 := Elkies28.K28Q008.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20802, by decide⟩ ⟨20803, by decide⟩ ⟨20804, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137122) = [(20802, 2), (20803, 2), (20804, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum185 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum186 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum187 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum185 (mem104 Elkies28.K28Q008.datum185 hm0) ⟨20802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum186 (mem104 Elkies28.K28Q008.datum186 hm1) ⟨20803, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum187 (mem104 Elkies28.K28Q008.datum187 hm2) ⟨20804, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137122

namespace Row137123
local instance : Fact (Nat.Prime 234673) := ⟨Elkies28.K28Q008.datum189.prime⟩
noncomputable def split : SplitData 234673 where
  t0 := Elkies28.K28Q008.datum189.translatedRoot
  t1 := Elkies28.K28Q008.datum190.translatedRoot
  t2 := Elkies28.K28Q008.datum191.translatedRoot
  exponent := Elkies28.K28Q008.datum189.exponent
  root0 := Elkies28.K28Q008.datum189.root
  root1 := Elkies28.K28Q008.datum190.root
  root2 := Elkies28.K28Q008.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20806, by decide⟩ ⟨20807, by decide⟩ ⟨20808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137123) = [(20806, 2), (20807, 2), (20808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum189 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum190 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum191 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum189 (mem104 Elkies28.K28Q008.datum189 hm0) ⟨20806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum190 (mem104 Elkies28.K28Q008.datum190 hm1) ⟨20807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum191 (mem104 Elkies28.K28Q008.datum191 hm2) ⟨20808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137123

namespace Row137124
local instance : Fact (Nat.Prime 234713) := ⟨Elkies28.K28Q008.datum193.prime⟩
noncomputable def split : SplitData 234713 where
  t0 := Elkies28.K28Q008.datum193.translatedRoot
  t1 := Elkies28.K28Q008.datum194.translatedRoot
  t2 := Elkies28.K28Q008.datum195.translatedRoot
  exponent := Elkies28.K28Q008.datum193.exponent
  root0 := Elkies28.K28Q008.datum193.root
  root1 := Elkies28.K28Q008.datum194.root
  root2 := Elkies28.K28Q008.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20810, by decide⟩ ⟨20811, by decide⟩ ⟨20812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137124) = [(20810, 2), (20811, 2), (20812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum193 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum194 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum195 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum193 (mem104 Elkies28.K28Q008.datum193 hm0) ⟨20810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum194 (mem104 Elkies28.K28Q008.datum194 hm1) ⟨20811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum195 (mem104 Elkies28.K28Q008.datum195 hm2) ⟨20812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137124

namespace Row137125
local instance : Fact (Nat.Prime 234743) := ⟨Elkies28.K28Q008.datum197.prime⟩
noncomputable def split : SplitData 234743 where
  t0 := Elkies28.K28Q008.datum197.translatedRoot
  t1 := Elkies28.K28Q008.datum198.translatedRoot
  t2 := Elkies28.K28Q008.datum199.translatedRoot
  exponent := Elkies28.K28Q008.datum197.exponent
  root0 := Elkies28.K28Q008.datum197.root
  root1 := Elkies28.K28Q008.datum198.root
  root2 := Elkies28.K28Q008.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20814, by decide⟩ ⟨20815, by decide⟩ ⟨20816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137125) = [(20814, 2), (20815, 2), (20816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum197 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum198 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum199 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum197 (mem104 Elkies28.K28Q008.datum197 hm0) ⟨20814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum198 (mem104 Elkies28.K28Q008.datum198 hm1) ⟨20815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum199 (mem104 Elkies28.K28Q008.datum199 hm2) ⟨20816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137125

namespace Row137126
local instance : Fact (Nat.Prime 234769) := ⟨Elkies28.K28Q008.datum201.prime⟩
noncomputable def split : SplitData 234769 where
  t0 := Elkies28.K28Q008.datum201.translatedRoot
  t1 := Elkies28.K28Q008.datum202.translatedRoot
  t2 := Elkies28.K28Q008.datum203.translatedRoot
  exponent := Elkies28.K28Q008.datum201.exponent
  root0 := Elkies28.K28Q008.datum201.root
  root1 := Elkies28.K28Q008.datum202.root
  root2 := Elkies28.K28Q008.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20818, by decide⟩ ⟨20819, by decide⟩ ⟨20820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137126) = [(20818, 2), (20819, 2), (20820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum201 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum202 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum203 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum201 (mem104 Elkies28.K28Q008.datum201 hm0) ⟨20818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum202 (mem104 Elkies28.K28Q008.datum202 hm1) ⟨20819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum203 (mem104 Elkies28.K28Q008.datum203 hm2) ⟨20820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137126

namespace Row137127
local instance : Fact (Nat.Prime 234781) := ⟨Elkies28.K28Q008.datum204.prime⟩
noncomputable def split : SplitData 234781 where
  t0 := Elkies28.K28Q008.datum204.translatedRoot
  t1 := Elkies28.K28Q008.datum205.translatedRoot
  t2 := Elkies28.K28Q008.datum206.translatedRoot
  exponent := Elkies28.K28Q008.datum204.exponent
  root0 := Elkies28.K28Q008.datum204.root
  root1 := Elkies28.K28Q008.datum205.root
  root2 := Elkies28.K28Q008.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20821, by decide⟩ ⟨20822, by decide⟩ ⟨20823, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137127) = [(20821, 2), (20822, 2), (20823, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum204 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum205 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum206 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum204 (mem104 Elkies28.K28Q008.datum204 hm0) ⟨20821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum205 (mem104 Elkies28.K28Q008.datum205 hm1) ⟨20822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum206 (mem104 Elkies28.K28Q008.datum206 hm2) ⟨20823, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137127

namespace Row137128
local instance : Fact (Nat.Prime 234799) := ⟨Elkies28.K28Q008.datum207.prime⟩
noncomputable def split : SplitData 234799 where
  t0 := Elkies28.K28Q008.datum207.translatedRoot
  t1 := Elkies28.K28Q008.datum208.translatedRoot
  t2 := Elkies28.K28Q008.datum209.translatedRoot
  exponent := Elkies28.K28Q008.datum207.exponent
  root0 := Elkies28.K28Q008.datum207.root
  root1 := Elkies28.K28Q008.datum208.root
  root2 := Elkies28.K28Q008.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20824, by decide⟩ ⟨20825, by decide⟩ ⟨20826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137128) = [(20824, 2), (20825, 2), (20826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum207 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum208 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum209 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum207 (mem104 Elkies28.K28Q008.datum207 hm0) ⟨20824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum208 (mem104 Elkies28.K28Q008.datum208 hm1) ⟨20825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum209 (mem104 Elkies28.K28Q008.datum209 hm2) ⟨20826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137128

namespace Row137129
local instance : Fact (Nat.Prime 234833) := ⟨Elkies28.K28Q008.datum211.prime⟩
noncomputable def split : SplitData 234833 where
  t0 := Elkies28.K28Q008.datum211.translatedRoot
  t1 := Elkies28.K28Q008.datum212.translatedRoot
  t2 := Elkies28.K28Q008.datum213.translatedRoot
  exponent := Elkies28.K28Q008.datum211.exponent
  root0 := Elkies28.K28Q008.datum211.root
  root1 := Elkies28.K28Q008.datum212.root
  root2 := Elkies28.K28Q008.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20828, by decide⟩ ⟨20829, by decide⟩ ⟨20830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137129) = [(20828, 2), (20829, 2), (20830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum211 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum212 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum213 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum211 (mem104 Elkies28.K28Q008.datum211 hm0) ⟨20828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum212 (mem104 Elkies28.K28Q008.datum212 hm1) ⟨20829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum213 (mem104 Elkies28.K28Q008.datum213 hm2) ⟨20830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137129

namespace Row137130
local instance : Fact (Nat.Prime 234847) := ⟨Elkies28.K28Q008.datum214.prime⟩
noncomputable def split : SplitData 234847 where
  t0 := Elkies28.K28Q008.datum214.translatedRoot
  t1 := Elkies28.K28Q008.datum215.translatedRoot
  t2 := Elkies28.K28Q008.datum216.translatedRoot
  exponent := Elkies28.K28Q008.datum214.exponent
  root0 := Elkies28.K28Q008.datum214.root
  root1 := Elkies28.K28Q008.datum215.root
  root2 := Elkies28.K28Q008.datum216.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20831, by decide⟩ ⟨20832, by decide⟩ ⟨20833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137130) = [(20831, 2), (20832, 2), (20833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum214 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum215 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum216 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum214 (mem104 Elkies28.K28Q008.datum214 hm0) ⟨20831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum215 (mem104 Elkies28.K28Q008.datum215 hm1) ⟨20832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum216 (mem104 Elkies28.K28Q008.datum216 hm2) ⟨20833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137130

namespace Row137131
local instance : Fact (Nat.Prime 234893) := ⟨Elkies28.K28Q008.datum218.prime⟩
noncomputable def split : SplitData 234893 where
  t0 := Elkies28.K28Q008.datum218.translatedRoot
  t1 := Elkies28.K28Q008.datum219.translatedRoot
  t2 := Elkies28.K28Q008.datum220.translatedRoot
  exponent := Elkies28.K28Q008.datum218.exponent
  root0 := Elkies28.K28Q008.datum218.root
  root1 := Elkies28.K28Q008.datum219.root
  root2 := Elkies28.K28Q008.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20835, by decide⟩ ⟨20836, by decide⟩ ⟨20837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137131) = [(20835, 2), (20836, 2), (20837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum218 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum219 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum220 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum218 (mem104 Elkies28.K28Q008.datum218 hm0) ⟨20835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum219 (mem104 Elkies28.K28Q008.datum219 hm1) ⟨20836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum220 (mem104 Elkies28.K28Q008.datum220 hm2) ⟨20837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137131

namespace Row137132
local instance : Fact (Nat.Prime 234917) := ⟨Elkies28.K28Q008.datum221.prime⟩
noncomputable def split : SplitData 234917 where
  t0 := Elkies28.K28Q008.datum221.translatedRoot
  t1 := Elkies28.K28Q008.datum222.translatedRoot
  t2 := Elkies28.K28Q008.datum223.translatedRoot
  exponent := Elkies28.K28Q008.datum221.exponent
  root0 := Elkies28.K28Q008.datum221.root
  root1 := Elkies28.K28Q008.datum222.root
  root2 := Elkies28.K28Q008.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20838, by decide⟩ ⟨20839, by decide⟩ ⟨20840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137132) = [(20838, 2), (20839, 2), (20840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum221 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum222 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum223 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum221 (mem104 Elkies28.K28Q008.datum221 hm0) ⟨20838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum222 (mem104 Elkies28.K28Q008.datum222 hm1) ⟨20839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum223 (mem104 Elkies28.K28Q008.datum223 hm2) ⟨20840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137132

namespace Row137133
local instance : Fact (Nat.Prime 235003) := ⟨Elkies28.K28Q008.datum229.prime⟩
noncomputable def split : SplitData 235003 where
  t0 := Elkies28.K28Q008.datum229.translatedRoot
  t1 := Elkies28.K28Q008.datum230.translatedRoot
  t2 := Elkies28.K28Q008.datum231.translatedRoot
  exponent := Elkies28.K28Q008.datum229.exponent
  root0 := Elkies28.K28Q008.datum229.root
  root1 := Elkies28.K28Q008.datum230.root
  root2 := Elkies28.K28Q008.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20846, by decide⟩ ⟨20847, by decide⟩ ⟨20848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137133) = [(20846, 2), (20847, 2), (20848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum229 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum230 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum231 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum229 (mem104 Elkies28.K28Q008.datum229 hm0) ⟨20846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum230 (mem104 Elkies28.K28Q008.datum230 hm1) ⟨20847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum231 (mem104 Elkies28.K28Q008.datum231 hm2) ⟨20848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137133

namespace Row137134
local instance : Fact (Nat.Prime 235007) := ⟨Elkies28.K28Q008.datum232.prime⟩
noncomputable def split : SplitData 235007 where
  t0 := Elkies28.K28Q008.datum232.translatedRoot
  t1 := Elkies28.K28Q008.datum233.translatedRoot
  t2 := Elkies28.K28Q008.datum234.translatedRoot
  exponent := Elkies28.K28Q008.datum232.exponent
  root0 := Elkies28.K28Q008.datum232.root
  root1 := Elkies28.K28Q008.datum233.root
  root2 := Elkies28.K28Q008.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20849, by decide⟩ ⟨20850, by decide⟩ ⟨20851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137134) = [(20849, 2), (20850, 2), (20851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum232 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum233 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum234 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum232 (mem104 Elkies28.K28Q008.datum232 hm0) ⟨20849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum233 (mem104 Elkies28.K28Q008.datum233 hm1) ⟨20850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum234 (mem104 Elkies28.K28Q008.datum234 hm2) ⟨20851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137134

namespace Row137135
local instance : Fact (Nat.Prime 235057) := ⟨Elkies28.K28Q008.datum236.prime⟩
noncomputable def split : SplitData 235057 where
  t0 := Elkies28.K28Q008.datum236.translatedRoot
  t1 := Elkies28.K28Q008.datum237.translatedRoot
  t2 := Elkies28.K28Q008.datum238.translatedRoot
  exponent := Elkies28.K28Q008.datum236.exponent
  root0 := Elkies28.K28Q008.datum236.root
  root1 := Elkies28.K28Q008.datum237.root
  root2 := Elkies28.K28Q008.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20853, by decide⟩ ⟨20854, by decide⟩ ⟨20855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137135) = [(20853, 2), (20854, 2), (20855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum236 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum237 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum238 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum236 (mem104 Elkies28.K28Q008.datum236 hm0) ⟨20853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum237 (mem104 Elkies28.K28Q008.datum237 hm1) ⟨20854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum238 (mem104 Elkies28.K28Q008.datum238 hm2) ⟨20855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137135

namespace Row137136
local instance : Fact (Nat.Prime 235199) := ⟨Elkies28.K28Q008.datum244.prime⟩
noncomputable def split : SplitData 235199 where
  t0 := Elkies28.K28Q008.datum244.translatedRoot
  t1 := Elkies28.K28Q008.datum245.translatedRoot
  t2 := Elkies28.K28Q008.datum246.translatedRoot
  exponent := Elkies28.K28Q008.datum244.exponent
  root0 := Elkies28.K28Q008.datum244.root
  root1 := Elkies28.K28Q008.datum245.root
  root2 := Elkies28.K28Q008.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20861, by decide⟩ ⟨20862, by decide⟩ ⟨20863, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137136) = [(20861, 2), (20862, 2), (20863, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum244 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum245 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum246 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum244 (mem104 Elkies28.K28Q008.datum244 hm0) ⟨20861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum245 (mem104 Elkies28.K28Q008.datum245 hm1) ⟨20862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum246 (mem104 Elkies28.K28Q008.datum246 hm2) ⟨20863, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137136

namespace Row137137
local instance : Fact (Nat.Prime 235273) := ⟨Elkies28.K28Q008.datum250.prime⟩
noncomputable def split : SplitData 235273 where
  t0 := Elkies28.K28Q008.datum250.translatedRoot
  t1 := Elkies28.K28Q008.datum251.translatedRoot
  t2 := Elkies28.K28Q008.datum252.translatedRoot
  exponent := Elkies28.K28Q008.datum250.exponent
  root0 := Elkies28.K28Q008.datum250.root
  root1 := Elkies28.K28Q008.datum251.root
  root2 := Elkies28.K28Q008.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20867, by decide⟩ ⟨20868, by decide⟩ ⟨20869, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137137) = [(20867, 2), (20868, 2), (20869, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum250 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum251 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum252 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum250 (mem104 Elkies28.K28Q008.datum250 hm0) ⟨20867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum251 (mem104 Elkies28.K28Q008.datum251 hm1) ⟨20868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum252 (mem104 Elkies28.K28Q008.datum252 hm2) ⟨20869, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137137

namespace Row137138
local instance : Fact (Nat.Prime 235489) := ⟨Elkies28.K28Q008.datum260.prime⟩
noncomputable def split : SplitData 235489 where
  t0 := Elkies28.K28Q008.datum260.translatedRoot
  t1 := Elkies28.K28Q008.datum261.translatedRoot
  t2 := Elkies28.K28Q008.datum262.translatedRoot
  exponent := Elkies28.K28Q008.datum260.exponent
  root0 := Elkies28.K28Q008.datum260.root
  root1 := Elkies28.K28Q008.datum261.root
  root2 := Elkies28.K28Q008.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20877, by decide⟩ ⟨20878, by decide⟩ ⟨20879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137138) = [(20877, 2), (20878, 2), (20879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum260 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum261 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum262 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum260 (mem104 Elkies28.K28Q008.datum260 hm0) ⟨20877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum261 (mem104 Elkies28.K28Q008.datum261 hm1) ⟨20878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum262 (mem104 Elkies28.K28Q008.datum262 hm2) ⟨20879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137138

namespace Row137139
local instance : Fact (Nat.Prime 235607) := ⟨Elkies28.K28Q008.datum266.prime⟩
noncomputable def split : SplitData 235607 where
  t0 := Elkies28.K28Q008.datum266.translatedRoot
  t1 := Elkies28.K28Q008.datum267.translatedRoot
  t2 := Elkies28.K28Q008.datum268.translatedRoot
  exponent := Elkies28.K28Q008.datum266.exponent
  root0 := Elkies28.K28Q008.datum266.root
  root1 := Elkies28.K28Q008.datum267.root
  root2 := Elkies28.K28Q008.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20883, by decide⟩ ⟨20884, by decide⟩ ⟨20885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137139) = [(20883, 2), (20884, 2), (20885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum266 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum267 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum268 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum266 (mem104 Elkies28.K28Q008.datum266 hm0) ⟨20883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum267 (mem104 Elkies28.K28Q008.datum267 hm1) ⟨20884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum268 (mem104 Elkies28.K28Q008.datum268 hm2) ⟨20885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137139

namespace Row137140
local instance : Fact (Nat.Prime 235663) := ⟨Elkies28.K28Q008.datum270.prime⟩
noncomputable def split : SplitData 235663 where
  t0 := Elkies28.K28Q008.datum270.translatedRoot
  t1 := Elkies28.K28Q008.datum271.translatedRoot
  t2 := Elkies28.K28Q008.datum272.translatedRoot
  exponent := Elkies28.K28Q008.datum270.exponent
  root0 := Elkies28.K28Q008.datum270.root
  root1 := Elkies28.K28Q008.datum271.root
  root2 := Elkies28.K28Q008.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20887, by decide⟩ ⟨20888, by decide⟩ ⟨20889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137140) = [(20887, 2), (20888, 2), (20889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum270 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum271 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum272 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum270 (mem104 Elkies28.K28Q008.datum270 hm0) ⟨20887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum271 (mem104 Elkies28.K28Q008.datum271 hm1) ⟨20888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum272 (mem104 Elkies28.K28Q008.datum272 hm2) ⟨20889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137140

namespace Row137141
local instance : Fact (Nat.Prime 235673) := ⟨Elkies28.K28Q008.datum273.prime⟩
noncomputable def split : SplitData 235673 where
  t0 := Elkies28.K28Q008.datum273.translatedRoot
  t1 := Elkies28.K28Q008.datum274.translatedRoot
  t2 := Elkies28.K28Q008.datum275.translatedRoot
  exponent := Elkies28.K28Q008.datum273.exponent
  root0 := Elkies28.K28Q008.datum273.root
  root1 := Elkies28.K28Q008.datum274.root
  root2 := Elkies28.K28Q008.datum275.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20890, by decide⟩ ⟨20891, by decide⟩ ⟨20892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137141) = [(20890, 2), (20891, 2), (20892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum273 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum274 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum275 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum273 (mem104 Elkies28.K28Q008.datum273 hm0) ⟨20890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum274 (mem104 Elkies28.K28Q008.datum274 hm1) ⟨20891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum275 (mem104 Elkies28.K28Q008.datum275 hm2) ⟨20892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137141

namespace Row137142
local instance : Fact (Nat.Prime 235747) := ⟨Elkies28.K28Q008.datum279.prime⟩
noncomputable def split : SplitData 235747 where
  t0 := Elkies28.K28Q008.datum279.translatedRoot
  t1 := Elkies28.K28Q008.datum280.translatedRoot
  t2 := Elkies28.K28Q008.datum281.translatedRoot
  exponent := Elkies28.K28Q008.datum279.exponent
  root0 := Elkies28.K28Q008.datum279.root
  root1 := Elkies28.K28Q008.datum280.root
  root2 := Elkies28.K28Q008.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20896, by decide⟩ ⟨20897, by decide⟩ ⟨20898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137142) = [(20896, 2), (20897, 2), (20898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum279 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum280 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum281 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum279 (mem104 Elkies28.K28Q008.datum279 hm0) ⟨20896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum280 (mem104 Elkies28.K28Q008.datum280 hm1) ⟨20897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum281 (mem104 Elkies28.K28Q008.datum281 hm2) ⟨20898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137142

namespace Row137143
local instance : Fact (Nat.Prime 235789) := ⟨Elkies28.K28Q008.datum285.prime⟩
noncomputable def split : SplitData 235789 where
  t0 := Elkies28.K28Q008.datum285.translatedRoot
  t1 := Elkies28.K28Q008.datum286.translatedRoot
  t2 := Elkies28.K28Q008.datum287.translatedRoot
  exponent := Elkies28.K28Q008.datum285.exponent
  root0 := Elkies28.K28Q008.datum285.root
  root1 := Elkies28.K28Q008.datum286.root
  root2 := Elkies28.K28Q008.datum287.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20902, by decide⟩ ⟨20903, by decide⟩ ⟨20904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137143) = [(20902, 2), (20903, 2), (20904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum285 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum286 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum287 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum285 (mem104 Elkies28.K28Q008.datum285 hm0) ⟨20902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum286 (mem104 Elkies28.K28Q008.datum286 hm1) ⟨20903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum287 (mem104 Elkies28.K28Q008.datum287 hm2) ⟨20904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137143

namespace Row137144
local instance : Fact (Nat.Prime 235811) := ⟨Elkies28.K28Q008.datum288.prime⟩
noncomputable def split : SplitData 235811 where
  t0 := Elkies28.K28Q008.datum288.translatedRoot
  t1 := Elkies28.K28Q008.datum289.translatedRoot
  t2 := Elkies28.K28Q008.datum290.translatedRoot
  exponent := Elkies28.K28Q008.datum288.exponent
  root0 := Elkies28.K28Q008.datum288.root
  root1 := Elkies28.K28Q008.datum289.root
  root2 := Elkies28.K28Q008.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20905, by decide⟩ ⟨20906, by decide⟩ ⟨20907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137144) = [(20905, 2), (20906, 2), (20907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum288 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum289 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum290 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum288 (mem104 Elkies28.K28Q008.datum288 hm0) ⟨20905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum289 (mem104 Elkies28.K28Q008.datum289 hm1) ⟨20906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum290 (mem104 Elkies28.K28Q008.datum290 hm2) ⟨20907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137144

namespace Row137145
local instance : Fact (Nat.Prime 235877) := ⟨Elkies28.K28Q008.datum294.prime⟩
noncomputable def split : SplitData 235877 where
  t0 := Elkies28.K28Q008.datum294.translatedRoot
  t1 := Elkies28.K28Q008.datum295.translatedRoot
  t2 := Elkies28.K28Q008.datum296.translatedRoot
  exponent := Elkies28.K28Q008.datum294.exponent
  root0 := Elkies28.K28Q008.datum294.root
  root1 := Elkies28.K28Q008.datum295.root
  root2 := Elkies28.K28Q008.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20911, by decide⟩ ⟨20912, by decide⟩ ⟨20913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137145) = [(20911, 2), (20912, 2), (20913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum294 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum295 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum296 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum294 (mem104 Elkies28.K28Q008.datum294 hm0) ⟨20911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum295 (mem104 Elkies28.K28Q008.datum295 hm1) ⟨20912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum296 (mem104 Elkies28.K28Q008.datum296 hm2) ⟨20913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137145

namespace Row137146
local instance : Fact (Nat.Prime 235891) := ⟨Elkies28.K28Q008.datum297.prime⟩
noncomputable def split : SplitData 235891 where
  t0 := Elkies28.K28Q008.datum297.translatedRoot
  t1 := Elkies28.K28Q008.datum298.translatedRoot
  t2 := Elkies28.K28Q008.datum299.translatedRoot
  exponent := Elkies28.K28Q008.datum297.exponent
  root0 := Elkies28.K28Q008.datum297.root
  root1 := Elkies28.K28Q008.datum298.root
  root2 := Elkies28.K28Q008.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20914, by decide⟩ ⟨20915, by decide⟩ ⟨20916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137146) = [(20914, 2), (20915, 2), (20916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum297 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum298 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum299 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum297 (mem104 Elkies28.K28Q008.datum297 hm0) ⟨20914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum298 (mem104 Elkies28.K28Q008.datum298 hm1) ⟨20915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum299 (mem104 Elkies28.K28Q008.datum299 hm2) ⟨20916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137146

namespace Row137147
local instance : Fact (Nat.Prime 235967) := ⟨Elkies28.K28Q008.datum301.prime⟩
noncomputable def split : SplitData 235967 where
  t0 := Elkies28.K28Q008.datum301.translatedRoot
  t1 := Elkies28.K28Q008.datum302.translatedRoot
  t2 := Elkies28.K28Q008.datum303.translatedRoot
  exponent := Elkies28.K28Q008.datum301.exponent
  root0 := Elkies28.K28Q008.datum301.root
  root1 := Elkies28.K28Q008.datum302.root
  root2 := Elkies28.K28Q008.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨20918, by decide⟩ ⟨20919, by decide⟩ ⟨20920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137147) = [(20918, 2), (20919, 2), (20920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum301 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum302 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q008.datum303 ∈ Elkies28.K28C104.rawData := by simp [Elkies28.K28C104.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q008.datum301 (mem104 Elkies28.K28Q008.datum301 hm0) ⟨20918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum302 (mem104 Elkies28.K28Q008.datum302 hm1) ⟨20919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q008.datum303 (mem104 Elkies28.K28Q008.datum303 hm2) ⟨20920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137147

def part000 : List (Fin 149155) := [rowFin 137048, rowFin 137049, rowFin 137050, rowFin 137051, rowFin 137052, rowFin 137053, rowFin 137054, rowFin 137055, rowFin 137056, rowFin 137057]

def part001 : List (Fin 149155) := [rowFin 137058, rowFin 137059, rowFin 137060, rowFin 137061, rowFin 137062, rowFin 137063, rowFin 137064, rowFin 137065, rowFin 137066, rowFin 137067]

def part002 : List (Fin 149155) := [rowFin 137068, rowFin 137069, rowFin 137070, rowFin 137071, rowFin 137072, rowFin 137073, rowFin 137074, rowFin 137075, rowFin 137076, rowFin 137077]

def part003 : List (Fin 149155) := [rowFin 137078, rowFin 137079, rowFin 137080, rowFin 137081, rowFin 137082, rowFin 137083, rowFin 137084, rowFin 137085, rowFin 137086, rowFin 137087]

def part004 : List (Fin 149155) := [rowFin 137088, rowFin 137089, rowFin 137090, rowFin 137091, rowFin 137092, rowFin 137093, rowFin 137094, rowFin 137095, rowFin 137096, rowFin 137097]

def part005 : List (Fin 149155) := [rowFin 137098, rowFin 137099, rowFin 137100, rowFin 137101, rowFin 137102, rowFin 137103, rowFin 137104, rowFin 137105, rowFin 137106, rowFin 137107]

def part006 : List (Fin 149155) := [rowFin 137108, rowFin 137109, rowFin 137110, rowFin 137111, rowFin 137112, rowFin 137113, rowFin 137114, rowFin 137115, rowFin 137116, rowFin 137117]

def part007 : List (Fin 149155) := [rowFin 137118, rowFin 137119, rowFin 137120, rowFin 137121, rowFin 137122, rowFin 137123, rowFin 137124, rowFin 137125, rowFin 137126, rowFin 137127]

def part008 : List (Fin 149155) := [rowFin 137128, rowFin 137129, rowFin 137130, rowFin 137131, rowFin 137132, rowFin 137133, rowFin 137134, rowFin 137135, rowFin 137136, rowFin 137137]

def part009 : List (Fin 149155) := [rowFin 137138, rowFin 137139, rowFin 137140, rowFin 137141, rowFin 137142, rowFin 137143, rowFin 137144, rowFin 137145, rowFin 137146, rowFin 137147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137048.done (And.intro Row137049.done (And.intro Row137050.done (And.intro Row137051.done (And.intro Row137052.done (And.intro Row137053.done (And.intro Row137054.done (And.intro Row137055.done (And.intro Row137056.done (Row137057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137058.done (And.intro Row137059.done (And.intro Row137060.done (And.intro Row137061.done (And.intro Row137062.done (And.intro Row137063.done (And.intro Row137064.done (And.intro Row137065.done (And.intro Row137066.done (Row137067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137068.done (And.intro Row137069.done (And.intro Row137070.done (And.intro Row137071.done (And.intro Row137072.done (And.intro Row137073.done (And.intro Row137074.done (And.intro Row137075.done (And.intro Row137076.done (Row137077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137078.done (And.intro Row137079.done (And.intro Row137080.done (And.intro Row137081.done (And.intro Row137082.done (And.intro Row137083.done (And.intro Row137084.done (And.intro Row137085.done (And.intro Row137086.done (Row137087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137088.done (And.intro Row137089.done (And.intro Row137090.done (And.intro Row137091.done (And.intro Row137092.done (And.intro Row137093.done (And.intro Row137094.done (And.intro Row137095.done (And.intro Row137096.done (Row137097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137098.done (And.intro Row137099.done (And.intro Row137100.done (And.intro Row137101.done (And.intro Row137102.done (And.intro Row137103.done (And.intro Row137104.done (And.intro Row137105.done (And.intro Row137106.done (Row137107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137108.done (And.intro Row137109.done (And.intro Row137110.done (And.intro Row137111.done (And.intro Row137112.done (And.intro Row137113.done (And.intro Row137114.done (And.intro Row137115.done (And.intro Row137116.done (Row137117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137118.done (And.intro Row137119.done (And.intro Row137120.done (And.intro Row137121.done (And.intro Row137122.done (And.intro Row137123.done (And.intro Row137124.done (And.intro Row137125.done (And.intro Row137126.done (Row137127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137128.done (And.intro Row137129.done (And.intro Row137130.done (And.intro Row137131.done (And.intro Row137132.done (And.intro Row137133.done (And.intro Row137134.done (And.intro Row137135.done (And.intro Row137136.done (Row137137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137138.done (And.intro Row137139.done (And.intro Row137140.done (And.intro Row137141.done (And.intro Row137142.done (And.intro Row137143.done (And.intro Row137144.done (And.intro Row137145.done (And.intro Row137146.done (Row137147.done)))))))))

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
end Elkies28.ScalarShards.G035
