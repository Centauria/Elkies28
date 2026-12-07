import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q052
import roots.K28Q053

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G065
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem191 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C191.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N023.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))

private lemma mem192 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C192.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

private lemma mem193 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C193.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem194 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C194.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N024.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row140048
local instance : Fact (Nat.Prime 459427) := ⟨Elkies28.K28Q052.datum115.prime⟩
noncomputable def split : SplitData 459427 where
  t0 := Elkies28.K28Q052.datum115.translatedRoot
  t1 := Elkies28.K28Q052.datum116.translatedRoot
  t2 := Elkies28.K28Q052.datum117.translatedRoot
  exponent := Elkies28.K28Q052.datum115.exponent
  root0 := Elkies28.K28Q052.datum115.root
  root1 := Elkies28.K28Q052.datum116.root
  root2 := Elkies28.K28Q052.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38332, by decide⟩ ⟨38333, by decide⟩ ⟨38334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140048) = [(38332, 2), (38333, 2), (38334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum115 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum116 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum117 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum115 (mem191 Elkies28.K28Q052.datum115 hm0) ⟨38332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum116 (mem191 Elkies28.K28Q052.datum116 hm1) ⟨38333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum117 (mem191 Elkies28.K28Q052.datum117 hm2) ⟨38334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140048

namespace Row140049
local instance : Fact (Nat.Prime 459463) := ⟨Elkies28.K28Q052.datum119.prime⟩
noncomputable def split : SplitData 459463 where
  t0 := Elkies28.K28Q052.datum119.translatedRoot
  t1 := Elkies28.K28Q052.datum120.translatedRoot
  t2 := Elkies28.K28Q052.datum121.translatedRoot
  exponent := Elkies28.K28Q052.datum119.exponent
  root0 := Elkies28.K28Q052.datum119.root
  root1 := Elkies28.K28Q052.datum120.root
  root2 := Elkies28.K28Q052.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38336, by decide⟩ ⟨38337, by decide⟩ ⟨38338, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140049) = [(38336, 2), (38337, 2), (38338, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum119 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum120 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum121 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum119 (mem191 Elkies28.K28Q052.datum119 hm0) ⟨38336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum120 (mem191 Elkies28.K28Q052.datum120 hm1) ⟨38337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum121 (mem191 Elkies28.K28Q052.datum121 hm2) ⟨38338, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140049

namespace Row140050
local instance : Fact (Nat.Prime 459469) := ⟨Elkies28.K28Q052.datum123.prime⟩
noncomputable def split : SplitData 459469 where
  t0 := Elkies28.K28Q052.datum123.translatedRoot
  t1 := Elkies28.K28Q052.datum124.translatedRoot
  t2 := Elkies28.K28Q052.datum125.translatedRoot
  exponent := Elkies28.K28Q052.datum123.exponent
  root0 := Elkies28.K28Q052.datum123.root
  root1 := Elkies28.K28Q052.datum124.root
  root2 := Elkies28.K28Q052.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38340, by decide⟩ ⟨38341, by decide⟩ ⟨38342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140050) = [(38340, 2), (38341, 2), (38342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum123 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum124 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum125 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum123 (mem191 Elkies28.K28Q052.datum123 hm0) ⟨38340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum124 (mem191 Elkies28.K28Q052.datum124 hm1) ⟨38341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum125 (mem191 Elkies28.K28Q052.datum125 hm2) ⟨38342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140050

namespace Row140051
local instance : Fact (Nat.Prime 459479) := ⟨Elkies28.K28Q052.datum126.prime⟩
noncomputable def split : SplitData 459479 where
  t0 := Elkies28.K28Q052.datum126.translatedRoot
  t1 := Elkies28.K28Q052.datum127.translatedRoot
  t2 := Elkies28.K28Q052.datum128.translatedRoot
  exponent := Elkies28.K28Q052.datum126.exponent
  root0 := Elkies28.K28Q052.datum126.root
  root1 := Elkies28.K28Q052.datum127.root
  root2 := Elkies28.K28Q052.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38343, by decide⟩ ⟨38344, by decide⟩ ⟨38345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140051) = [(38343, 2), (38344, 2), (38345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum126 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum127 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum128 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum126 (mem191 Elkies28.K28Q052.datum126 hm0) ⟨38343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum127 (mem191 Elkies28.K28Q052.datum127 hm1) ⟨38344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum128 (mem191 Elkies28.K28Q052.datum128 hm2) ⟨38345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140051

namespace Row140052
local instance : Fact (Nat.Prime 459611) := ⟨Elkies28.K28Q052.datum134.prime⟩
noncomputable def split : SplitData 459611 where
  t0 := Elkies28.K28Q052.datum134.translatedRoot
  t1 := Elkies28.K28Q052.datum135.translatedRoot
  t2 := Elkies28.K28Q052.datum136.translatedRoot
  exponent := Elkies28.K28Q052.datum134.exponent
  root0 := Elkies28.K28Q052.datum134.root
  root1 := Elkies28.K28Q052.datum135.root
  root2 := Elkies28.K28Q052.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38351, by decide⟩ ⟨38352, by decide⟩ ⟨38353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140052) = [(38351, 2), (38352, 2), (38353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum134 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum135 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum136 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum134 (mem191 Elkies28.K28Q052.datum134 hm0) ⟨38351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum135 (mem191 Elkies28.K28Q052.datum135 hm1) ⟨38352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum136 (mem191 Elkies28.K28Q052.datum136 hm2) ⟨38353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140052

namespace Row140053
local instance : Fact (Nat.Prime 459649) := ⟨Elkies28.K28Q052.datum140.prime⟩
noncomputable def split : SplitData 459649 where
  t0 := Elkies28.K28Q052.datum140.translatedRoot
  t1 := Elkies28.K28Q052.datum141.translatedRoot
  t2 := Elkies28.K28Q052.datum142.translatedRoot
  exponent := Elkies28.K28Q052.datum140.exponent
  root0 := Elkies28.K28Q052.datum140.root
  root1 := Elkies28.K28Q052.datum141.root
  root2 := Elkies28.K28Q052.datum142.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38357, by decide⟩ ⟨38358, by decide⟩ ⟨38359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140053) = [(38357, 2), (38358, 2), (38359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum140 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum141 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum142 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum140 (mem191 Elkies28.K28Q052.datum140 hm0) ⟨38357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum141 (mem191 Elkies28.K28Q052.datum141 hm1) ⟨38358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum142 (mem191 Elkies28.K28Q052.datum142 hm2) ⟨38359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140053

namespace Row140054
local instance : Fact (Nat.Prime 459817) := ⟨Elkies28.K28Q052.datum148.prime⟩
noncomputable def split : SplitData 459817 where
  t0 := Elkies28.K28Q052.datum148.translatedRoot
  t1 := Elkies28.K28Q052.datum149.translatedRoot
  t2 := Elkies28.K28Q052.datum150.translatedRoot
  exponent := Elkies28.K28Q052.datum148.exponent
  root0 := Elkies28.K28Q052.datum148.root
  root1 := Elkies28.K28Q052.datum149.root
  root2 := Elkies28.K28Q052.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38365, by decide⟩ ⟨38366, by decide⟩ ⟨38367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140054) = [(38365, 2), (38366, 2), (38367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum148 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum149 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum150 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum148 (mem191 Elkies28.K28Q052.datum148 hm0) ⟨38365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum149 (mem191 Elkies28.K28Q052.datum149 hm1) ⟨38366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum150 (mem191 Elkies28.K28Q052.datum150 hm2) ⟨38367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140054

namespace Row140055
local instance : Fact (Nat.Prime 460051) := ⟨Elkies28.K28Q052.datum157.prime⟩
noncomputable def split : SplitData 460051 where
  t0 := Elkies28.K28Q052.datum157.translatedRoot
  t1 := Elkies28.K28Q052.datum158.translatedRoot
  t2 := Elkies28.K28Q052.datum159.translatedRoot
  exponent := Elkies28.K28Q052.datum157.exponent
  root0 := Elkies28.K28Q052.datum157.root
  root1 := Elkies28.K28Q052.datum158.root
  root2 := Elkies28.K28Q052.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38374, by decide⟩ ⟨38375, by decide⟩ ⟨38376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140055) = [(38374, 2), (38375, 2), (38376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum157 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum158 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum159 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum157 (mem191 Elkies28.K28Q052.datum157 hm0) ⟨38374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum158 (mem191 Elkies28.K28Q052.datum158 hm1) ⟨38375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum159 (mem191 Elkies28.K28Q052.datum159 hm2) ⟨38376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140055

namespace Row140056
local instance : Fact (Nat.Prime 460063) := ⟨Elkies28.K28Q052.datum160.prime⟩
noncomputable def split : SplitData 460063 where
  t0 := Elkies28.K28Q052.datum160.translatedRoot
  t1 := Elkies28.K28Q052.datum161.translatedRoot
  t2 := Elkies28.K28Q052.datum162.translatedRoot
  exponent := Elkies28.K28Q052.datum160.exponent
  root0 := Elkies28.K28Q052.datum160.root
  root1 := Elkies28.K28Q052.datum161.root
  root2 := Elkies28.K28Q052.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38377, by decide⟩ ⟨38378, by decide⟩ ⟨38379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140056) = [(38377, 2), (38378, 2), (38379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum160 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum161 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum162 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum160 (mem191 Elkies28.K28Q052.datum160 hm0) ⟨38377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum161 (mem191 Elkies28.K28Q052.datum161 hm1) ⟨38378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum162 (mem191 Elkies28.K28Q052.datum162 hm2) ⟨38379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140056

namespace Row140057
local instance : Fact (Nat.Prime 460079) := ⟨Elkies28.K28Q052.datum163.prime⟩
noncomputable def split : SplitData 460079 where
  t0 := Elkies28.K28Q052.datum163.translatedRoot
  t1 := Elkies28.K28Q052.datum164.translatedRoot
  t2 := Elkies28.K28Q052.datum165.translatedRoot
  exponent := Elkies28.K28Q052.datum163.exponent
  root0 := Elkies28.K28Q052.datum163.root
  root1 := Elkies28.K28Q052.datum164.root
  root2 := Elkies28.K28Q052.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38380, by decide⟩ ⟨38381, by decide⟩ ⟨38382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140057) = [(38380, 2), (38381, 2), (38382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum163 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum164 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum165 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum163 (mem191 Elkies28.K28Q052.datum163 hm0) ⟨38380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum164 (mem191 Elkies28.K28Q052.datum164 hm1) ⟨38381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum165 (mem191 Elkies28.K28Q052.datum165 hm2) ⟨38382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140057

namespace Row140058
local instance : Fact (Nat.Prime 460087) := ⟨Elkies28.K28Q052.datum166.prime⟩
noncomputable def split : SplitData 460087 where
  t0 := Elkies28.K28Q052.datum166.translatedRoot
  t1 := Elkies28.K28Q052.datum167.translatedRoot
  t2 := Elkies28.K28Q052.datum168.translatedRoot
  exponent := Elkies28.K28Q052.datum166.exponent
  root0 := Elkies28.K28Q052.datum166.root
  root1 := Elkies28.K28Q052.datum167.root
  root2 := Elkies28.K28Q052.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38383, by decide⟩ ⟨38384, by decide⟩ ⟨38385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140058) = [(38383, 2), (38384, 2), (38385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum166 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum167 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum168 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum166 (mem191 Elkies28.K28Q052.datum166 hm0) ⟨38383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum167 (mem191 Elkies28.K28Q052.datum167 hm1) ⟨38384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum168 (mem191 Elkies28.K28Q052.datum168 hm2) ⟨38385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140058

namespace Row140059
local instance : Fact (Nat.Prime 460289) := ⟨Elkies28.K28Q052.datum178.prime⟩
noncomputable def split : SplitData 460289 where
  t0 := Elkies28.K28Q052.datum178.translatedRoot
  t1 := Elkies28.K28Q052.datum179.translatedRoot
  t2 := Elkies28.K28Q052.datum180.translatedRoot
  exponent := Elkies28.K28Q052.datum178.exponent
  root0 := Elkies28.K28Q052.datum178.root
  root1 := Elkies28.K28Q052.datum179.root
  root2 := Elkies28.K28Q052.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38395, by decide⟩ ⟨38396, by decide⟩ ⟨38397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140059) = [(38395, 2), (38396, 2), (38397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum178 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum179 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum180 ∈ Elkies28.K28C191.rawData := by simp [Elkies28.K28C191.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum178 (mem191 Elkies28.K28Q052.datum178 hm0) ⟨38395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum179 (mem191 Elkies28.K28Q052.datum179 hm1) ⟨38396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum180 (mem191 Elkies28.K28Q052.datum180 hm2) ⟨38397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140059

namespace Row140060
local instance : Fact (Nat.Prime 460403) := ⟨Elkies28.K28Q052.datum184.prime⟩
noncomputable def split : SplitData 460403 where
  t0 := Elkies28.K28Q052.datum184.translatedRoot
  t1 := Elkies28.K28Q052.datum185.translatedRoot
  t2 := Elkies28.K28Q052.datum186.translatedRoot
  exponent := Elkies28.K28Q052.datum184.exponent
  root0 := Elkies28.K28Q052.datum184.root
  root1 := Elkies28.K28Q052.datum185.root
  root2 := Elkies28.K28Q052.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38401, by decide⟩ ⟨38402, by decide⟩ ⟨38403, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140060) = [(38401, 2), (38402, 2), (38403, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum184 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum185 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum186 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum184 (mem192 Elkies28.K28Q052.datum184 hm0) ⟨38401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum185 (mem192 Elkies28.K28Q052.datum185 hm1) ⟨38402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum186 (mem192 Elkies28.K28Q052.datum186 hm2) ⟨38403, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140060

namespace Row140061
local instance : Fact (Nat.Prime 460409) := ⟨Elkies28.K28Q052.datum187.prime⟩
noncomputable def split : SplitData 460409 where
  t0 := Elkies28.K28Q052.datum187.translatedRoot
  t1 := Elkies28.K28Q052.datum188.translatedRoot
  t2 := Elkies28.K28Q052.datum189.translatedRoot
  exponent := Elkies28.K28Q052.datum187.exponent
  root0 := Elkies28.K28Q052.datum187.root
  root1 := Elkies28.K28Q052.datum188.root
  root2 := Elkies28.K28Q052.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38404, by decide⟩ ⟨38405, by decide⟩ ⟨38406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140061) = [(38404, 2), (38405, 2), (38406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum187 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum188 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum189 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum187 (mem192 Elkies28.K28Q052.datum187 hm0) ⟨38404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum188 (mem192 Elkies28.K28Q052.datum188 hm1) ⟨38405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum189 (mem192 Elkies28.K28Q052.datum189 hm2) ⟨38406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140061

namespace Row140062
local instance : Fact (Nat.Prime 460477) := ⟨Elkies28.K28Q052.datum191.prime⟩
noncomputable def split : SplitData 460477 where
  t0 := Elkies28.K28Q052.datum191.translatedRoot
  t1 := Elkies28.K28Q052.datum192.translatedRoot
  t2 := Elkies28.K28Q052.datum193.translatedRoot
  exponent := Elkies28.K28Q052.datum191.exponent
  root0 := Elkies28.K28Q052.datum191.root
  root1 := Elkies28.K28Q052.datum192.root
  root2 := Elkies28.K28Q052.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38408, by decide⟩ ⟨38409, by decide⟩ ⟨38410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140062) = [(38408, 2), (38409, 2), (38410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum191 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum192 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum193 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum191 (mem192 Elkies28.K28Q052.datum191 hm0) ⟨38408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum192 (mem192 Elkies28.K28Q052.datum192 hm1) ⟨38409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum193 (mem192 Elkies28.K28Q052.datum193 hm2) ⟨38410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140062

namespace Row140063
local instance : Fact (Nat.Prime 460543) := ⟨Elkies28.K28Q052.datum194.prime⟩
noncomputable def split : SplitData 460543 where
  t0 := Elkies28.K28Q052.datum194.translatedRoot
  t1 := Elkies28.K28Q052.datum195.translatedRoot
  t2 := Elkies28.K28Q052.datum196.translatedRoot
  exponent := Elkies28.K28Q052.datum194.exponent
  root0 := Elkies28.K28Q052.datum194.root
  root1 := Elkies28.K28Q052.datum195.root
  root2 := Elkies28.K28Q052.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38411, by decide⟩ ⟨38412, by decide⟩ ⟨38413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140063) = [(38411, 2), (38412, 2), (38413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum194 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum195 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum196 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum194 (mem192 Elkies28.K28Q052.datum194 hm0) ⟨38411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum195 (mem192 Elkies28.K28Q052.datum195 hm1) ⟨38412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum196 (mem192 Elkies28.K28Q052.datum196 hm2) ⟨38413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140063

namespace Row140064
local instance : Fact (Nat.Prime 460619) := ⟨Elkies28.K28Q052.datum198.prime⟩
noncomputable def split : SplitData 460619 where
  t0 := Elkies28.K28Q052.datum198.translatedRoot
  t1 := Elkies28.K28Q052.datum199.translatedRoot
  t2 := Elkies28.K28Q052.datum200.translatedRoot
  exponent := Elkies28.K28Q052.datum198.exponent
  root0 := Elkies28.K28Q052.datum198.root
  root1 := Elkies28.K28Q052.datum199.root
  root2 := Elkies28.K28Q052.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38415, by decide⟩ ⟨38416, by decide⟩ ⟨38417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140064) = [(38415, 2), (38416, 2), (38417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum198 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum199 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum200 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum198 (mem192 Elkies28.K28Q052.datum198 hm0) ⟨38415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum199 (mem192 Elkies28.K28Q052.datum199 hm1) ⟨38416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum200 (mem192 Elkies28.K28Q052.datum200 hm2) ⟨38417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140064

namespace Row140065
local instance : Fact (Nat.Prime 460633) := ⟨Elkies28.K28Q052.datum202.prime⟩
noncomputable def split : SplitData 460633 where
  t0 := Elkies28.K28Q052.datum202.translatedRoot
  t1 := Elkies28.K28Q052.datum203.translatedRoot
  t2 := Elkies28.K28Q052.datum204.translatedRoot
  exponent := Elkies28.K28Q052.datum202.exponent
  root0 := Elkies28.K28Q052.datum202.root
  root1 := Elkies28.K28Q052.datum203.root
  root2 := Elkies28.K28Q052.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38419, by decide⟩ ⟨38420, by decide⟩ ⟨38421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140065) = [(38419, 2), (38420, 2), (38421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum202 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum203 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum204 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum202 (mem192 Elkies28.K28Q052.datum202 hm0) ⟨38419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum203 (mem192 Elkies28.K28Q052.datum203 hm1) ⟨38420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum204 (mem192 Elkies28.K28Q052.datum204 hm2) ⟨38421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140065

namespace Row140066
local instance : Fact (Nat.Prime 460637) := ⟨Elkies28.K28Q052.datum205.prime⟩
noncomputable def split : SplitData 460637 where
  t0 := Elkies28.K28Q052.datum205.translatedRoot
  t1 := Elkies28.K28Q052.datum206.translatedRoot
  t2 := Elkies28.K28Q052.datum207.translatedRoot
  exponent := Elkies28.K28Q052.datum205.exponent
  root0 := Elkies28.K28Q052.datum205.root
  root1 := Elkies28.K28Q052.datum206.root
  root2 := Elkies28.K28Q052.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38422, by decide⟩ ⟨38423, by decide⟩ ⟨38424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140066) = [(38422, 2), (38423, 2), (38424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum205 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum206 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum207 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum205 (mem192 Elkies28.K28Q052.datum205 hm0) ⟨38422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum206 (mem192 Elkies28.K28Q052.datum206 hm1) ⟨38423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum207 (mem192 Elkies28.K28Q052.datum207 hm2) ⟨38424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140066

namespace Row140067
local instance : Fact (Nat.Prime 460657) := ⟨Elkies28.K28Q052.datum208.prime⟩
noncomputable def split : SplitData 460657 where
  t0 := Elkies28.K28Q052.datum208.translatedRoot
  t1 := Elkies28.K28Q052.datum209.translatedRoot
  t2 := Elkies28.K28Q052.datum210.translatedRoot
  exponent := Elkies28.K28Q052.datum208.exponent
  root0 := Elkies28.K28Q052.datum208.root
  root1 := Elkies28.K28Q052.datum209.root
  root2 := Elkies28.K28Q052.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38425, by decide⟩ ⟨38426, by decide⟩ ⟨38427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140067) = [(38425, 2), (38426, 2), (38427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum208 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum209 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum210 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum208 (mem192 Elkies28.K28Q052.datum208 hm0) ⟨38425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum209 (mem192 Elkies28.K28Q052.datum209 hm1) ⟨38426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum210 (mem192 Elkies28.K28Q052.datum210 hm2) ⟨38427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140067

namespace Row140068
local instance : Fact (Nat.Prime 460709) := ⟨Elkies28.K28Q052.datum212.prime⟩
noncomputable def split : SplitData 460709 where
  t0 := Elkies28.K28Q052.datum212.translatedRoot
  t1 := Elkies28.K28Q052.datum213.translatedRoot
  t2 := Elkies28.K28Q052.datum214.translatedRoot
  exponent := Elkies28.K28Q052.datum212.exponent
  root0 := Elkies28.K28Q052.datum212.root
  root1 := Elkies28.K28Q052.datum213.root
  root2 := Elkies28.K28Q052.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38429, by decide⟩ ⟨38430, by decide⟩ ⟨38431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140068) = [(38429, 2), (38430, 2), (38431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum212 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum213 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum214 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum212 (mem192 Elkies28.K28Q052.datum212 hm0) ⟨38429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum213 (mem192 Elkies28.K28Q052.datum213 hm1) ⟨38430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum214 (mem192 Elkies28.K28Q052.datum214 hm2) ⟨38431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140068

namespace Row140069
local instance : Fact (Nat.Prime 460787) := ⟨Elkies28.K28Q052.datum219.prime⟩
noncomputable def split : SplitData 460787 where
  t0 := Elkies28.K28Q052.datum219.translatedRoot
  t1 := Elkies28.K28Q052.datum220.translatedRoot
  t2 := Elkies28.K28Q052.datum221.translatedRoot
  exponent := Elkies28.K28Q052.datum219.exponent
  root0 := Elkies28.K28Q052.datum219.root
  root1 := Elkies28.K28Q052.datum220.root
  root2 := Elkies28.K28Q052.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38436, by decide⟩ ⟨38437, by decide⟩ ⟨38438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140069) = [(38436, 2), (38437, 2), (38438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum219 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum220 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum221 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum219 (mem192 Elkies28.K28Q052.datum219 hm0) ⟨38436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum220 (mem192 Elkies28.K28Q052.datum220 hm1) ⟨38437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum221 (mem192 Elkies28.K28Q052.datum221 hm2) ⟨38438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140069

namespace Row140070
local instance : Fact (Nat.Prime 460987) := ⟨Elkies28.K28Q052.datum232.prime⟩
noncomputable def split : SplitData 460987 where
  t0 := Elkies28.K28Q052.datum232.translatedRoot
  t1 := Elkies28.K28Q052.datum233.translatedRoot
  t2 := Elkies28.K28Q052.datum234.translatedRoot
  exponent := Elkies28.K28Q052.datum232.exponent
  root0 := Elkies28.K28Q052.datum232.root
  root1 := Elkies28.K28Q052.datum233.root
  root2 := Elkies28.K28Q052.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38449, by decide⟩ ⟨38450, by decide⟩ ⟨38451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140070) = [(38449, 2), (38450, 2), (38451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum232 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum233 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum234 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum232 (mem192 Elkies28.K28Q052.datum232 hm0) ⟨38449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum233 (mem192 Elkies28.K28Q052.datum233 hm1) ⟨38450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum234 (mem192 Elkies28.K28Q052.datum234 hm2) ⟨38451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140070

namespace Row140071
local instance : Fact (Nat.Prime 461009) := ⟨Elkies28.K28Q052.datum236.prime⟩
noncomputable def split : SplitData 461009 where
  t0 := Elkies28.K28Q052.datum236.translatedRoot
  t1 := Elkies28.K28Q052.datum237.translatedRoot
  t2 := Elkies28.K28Q052.datum238.translatedRoot
  exponent := Elkies28.K28Q052.datum236.exponent
  root0 := Elkies28.K28Q052.datum236.root
  root1 := Elkies28.K28Q052.datum237.root
  root2 := Elkies28.K28Q052.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38453, by decide⟩ ⟨38454, by decide⟩ ⟨38455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140071) = [(38453, 2), (38454, 2), (38455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum236 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum237 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum238 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum236 (mem192 Elkies28.K28Q052.datum236 hm0) ⟨38453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum237 (mem192 Elkies28.K28Q052.datum237 hm1) ⟨38454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum238 (mem192 Elkies28.K28Q052.datum238 hm2) ⟨38455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140071

namespace Row140072
local instance : Fact (Nat.Prime 461053) := ⟨Elkies28.K28Q052.datum242.prime⟩
noncomputable def split : SplitData 461053 where
  t0 := Elkies28.K28Q052.datum242.translatedRoot
  t1 := Elkies28.K28Q052.datum243.translatedRoot
  t2 := Elkies28.K28Q052.datum244.translatedRoot
  exponent := Elkies28.K28Q052.datum242.exponent
  root0 := Elkies28.K28Q052.datum242.root
  root1 := Elkies28.K28Q052.datum243.root
  root2 := Elkies28.K28Q052.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38459, by decide⟩ ⟨38460, by decide⟩ ⟨38461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140072) = [(38459, 2), (38460, 2), (38461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum242 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum243 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum244 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum242 (mem192 Elkies28.K28Q052.datum242 hm0) ⟨38459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum243 (mem192 Elkies28.K28Q052.datum243 hm1) ⟨38460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum244 (mem192 Elkies28.K28Q052.datum244 hm2) ⟨38461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140072

namespace Row140073
local instance : Fact (Nat.Prime 461233) := ⟨Elkies28.K28Q052.datum249.prime⟩
noncomputable def split : SplitData 461233 where
  t0 := Elkies28.K28Q052.datum249.translatedRoot
  t1 := Elkies28.K28Q052.datum250.translatedRoot
  t2 := Elkies28.K28Q052.datum251.translatedRoot
  exponent := Elkies28.K28Q052.datum249.exponent
  root0 := Elkies28.K28Q052.datum249.root
  root1 := Elkies28.K28Q052.datum250.root
  root2 := Elkies28.K28Q052.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38466, by decide⟩ ⟨38467, by decide⟩ ⟨38468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140073) = [(38466, 2), (38467, 2), (38468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum249 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum250 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum251 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum249 (mem192 Elkies28.K28Q052.datum249 hm0) ⟨38466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum250 (mem192 Elkies28.K28Q052.datum250 hm1) ⟨38467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum251 (mem192 Elkies28.K28Q052.datum251 hm2) ⟨38468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140073

namespace Row140074
local instance : Fact (Nat.Prime 461269) := ⟨Elkies28.K28Q052.datum253.prime⟩
noncomputable def split : SplitData 461269 where
  t0 := Elkies28.K28Q052.datum253.translatedRoot
  t1 := Elkies28.K28Q052.datum254.translatedRoot
  t2 := Elkies28.K28Q052.datum255.translatedRoot
  exponent := Elkies28.K28Q052.datum253.exponent
  root0 := Elkies28.K28Q052.datum253.root
  root1 := Elkies28.K28Q052.datum254.root
  root2 := Elkies28.K28Q052.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38470, by decide⟩ ⟨38471, by decide⟩ ⟨38472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140074) = [(38470, 2), (38471, 2), (38472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum253 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum254 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum255 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum253 (mem192 Elkies28.K28Q052.datum253 hm0) ⟨38470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum254 (mem192 Elkies28.K28Q052.datum254 hm1) ⟨38471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum255 (mem192 Elkies28.K28Q052.datum255 hm2) ⟨38472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140074

namespace Row140075
local instance : Fact (Nat.Prime 461273) := ⟨Elkies28.K28Q052.datum256.prime⟩
noncomputable def split : SplitData 461273 where
  t0 := Elkies28.K28Q052.datum256.translatedRoot
  t1 := Elkies28.K28Q052.datum257.translatedRoot
  t2 := Elkies28.K28Q052.datum258.translatedRoot
  exponent := Elkies28.K28Q052.datum256.exponent
  root0 := Elkies28.K28Q052.datum256.root
  root1 := Elkies28.K28Q052.datum257.root
  root2 := Elkies28.K28Q052.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38473, by decide⟩ ⟨38474, by decide⟩ ⟨38475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140075) = [(38473, 2), (38474, 2), (38475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum256 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum257 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum258 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum256 (mem192 Elkies28.K28Q052.datum256 hm0) ⟨38473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum257 (mem192 Elkies28.K28Q052.datum257 hm1) ⟨38474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum258 (mem192 Elkies28.K28Q052.datum258 hm2) ⟨38475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140075

namespace Row140076
local instance : Fact (Nat.Prime 461413) := ⟨Elkies28.K28Q052.datum268.prime⟩
noncomputable def split : SplitData 461413 where
  t0 := Elkies28.K28Q052.datum268.translatedRoot
  t1 := Elkies28.K28Q052.datum269.translatedRoot
  t2 := Elkies28.K28Q052.datum270.translatedRoot
  exponent := Elkies28.K28Q052.datum268.exponent
  root0 := Elkies28.K28Q052.datum268.root
  root1 := Elkies28.K28Q052.datum269.root
  root2 := Elkies28.K28Q052.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38485, by decide⟩ ⟨38486, by decide⟩ ⟨38487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140076) = [(38485, 2), (38486, 2), (38487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum268 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum269 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum270 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum268 (mem192 Elkies28.K28Q052.datum268 hm0) ⟨38485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum269 (mem192 Elkies28.K28Q052.datum269 hm1) ⟨38486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum270 (mem192 Elkies28.K28Q052.datum270 hm2) ⟨38487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140076

namespace Row140077
local instance : Fact (Nat.Prime 461441) := ⟨Elkies28.K28Q052.datum272.prime⟩
noncomputable def split : SplitData 461441 where
  t0 := Elkies28.K28Q052.datum272.translatedRoot
  t1 := Elkies28.K28Q052.datum273.translatedRoot
  t2 := Elkies28.K28Q052.datum274.translatedRoot
  exponent := Elkies28.K28Q052.datum272.exponent
  root0 := Elkies28.K28Q052.datum272.root
  root1 := Elkies28.K28Q052.datum273.root
  root2 := Elkies28.K28Q052.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38489, by decide⟩ ⟨38490, by decide⟩ ⟨38491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140077) = [(38489, 2), (38490, 2), (38491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum272 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum273 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum274 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum272 (mem192 Elkies28.K28Q052.datum272 hm0) ⟨38489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum273 (mem192 Elkies28.K28Q052.datum273 hm1) ⟨38490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum274 (mem192 Elkies28.K28Q052.datum274 hm2) ⟨38491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140077

namespace Row140078
local instance : Fact (Nat.Prime 461443) := ⟨Elkies28.K28Q052.datum275.prime⟩
noncomputable def split : SplitData 461443 where
  t0 := Elkies28.K28Q052.datum275.translatedRoot
  t1 := Elkies28.K28Q052.datum276.translatedRoot
  t2 := Elkies28.K28Q052.datum277.translatedRoot
  exponent := Elkies28.K28Q052.datum275.exponent
  root0 := Elkies28.K28Q052.datum275.root
  root1 := Elkies28.K28Q052.datum276.root
  root2 := Elkies28.K28Q052.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38492, by decide⟩ ⟨38493, by decide⟩ ⟨38494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140078) = [(38492, 2), (38493, 2), (38494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum275 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum276 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum277 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum275 (mem192 Elkies28.K28Q052.datum275 hm0) ⟨38492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum276 (mem192 Elkies28.K28Q052.datum276 hm1) ⟨38493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum277 (mem192 Elkies28.K28Q052.datum277 hm2) ⟨38494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140078

namespace Row140079
local instance : Fact (Nat.Prime 461521) := ⟨Elkies28.K28Q052.datum279.prime⟩
noncomputable def split : SplitData 461521 where
  t0 := Elkies28.K28Q052.datum279.translatedRoot
  t1 := Elkies28.K28Q052.datum280.translatedRoot
  t2 := Elkies28.K28Q052.datum281.translatedRoot
  exponent := Elkies28.K28Q052.datum279.exponent
  root0 := Elkies28.K28Q052.datum279.root
  root1 := Elkies28.K28Q052.datum280.root
  root2 := Elkies28.K28Q052.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38496, by decide⟩ ⟨38497, by decide⟩ ⟨38498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140079) = [(38496, 2), (38497, 2), (38498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum279 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum280 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum281 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum279 (mem192 Elkies28.K28Q052.datum279 hm0) ⟨38496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum280 (mem192 Elkies28.K28Q052.datum280 hm1) ⟨38497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum281 (mem192 Elkies28.K28Q052.datum281 hm2) ⟨38498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140079

namespace Row140080
local instance : Fact (Nat.Prime 461609) := ⟨Elkies28.K28Q052.datum284.prime⟩
noncomputable def split : SplitData 461609 where
  t0 := Elkies28.K28Q052.datum284.translatedRoot
  t1 := Elkies28.K28Q052.datum285.translatedRoot
  t2 := Elkies28.K28Q052.datum286.translatedRoot
  exponent := Elkies28.K28Q052.datum284.exponent
  root0 := Elkies28.K28Q052.datum284.root
  root1 := Elkies28.K28Q052.datum285.root
  root2 := Elkies28.K28Q052.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38501, by decide⟩ ⟨38502, by decide⟩ ⟨38503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140080) = [(38501, 2), (38502, 2), (38503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum284 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum285 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum286 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum284 (mem192 Elkies28.K28Q052.datum284 hm0) ⟨38501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum285 (mem192 Elkies28.K28Q052.datum285 hm1) ⟨38502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum286 (mem192 Elkies28.K28Q052.datum286 hm2) ⟨38503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140080

namespace Row140081
local instance : Fact (Nat.Prime 461653) := ⟨Elkies28.K28Q052.datum288.prime⟩
noncomputable def split : SplitData 461653 where
  t0 := Elkies28.K28Q052.datum288.translatedRoot
  t1 := Elkies28.K28Q052.datum289.translatedRoot
  t2 := Elkies28.K28Q052.datum290.translatedRoot
  exponent := Elkies28.K28Q052.datum288.exponent
  root0 := Elkies28.K28Q052.datum288.root
  root1 := Elkies28.K28Q052.datum289.root
  root2 := Elkies28.K28Q052.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38505, by decide⟩ ⟨38506, by decide⟩ ⟨38507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140081) = [(38505, 2), (38506, 2), (38507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum288 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum289 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum290 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum288 (mem192 Elkies28.K28Q052.datum288 hm0) ⟨38505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum289 (mem192 Elkies28.K28Q052.datum289 hm1) ⟨38506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum290 (mem192 Elkies28.K28Q052.datum290 hm2) ⟨38507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140081

namespace Row140082
local instance : Fact (Nat.Prime 461687) := ⟨Elkies28.K28Q052.datum291.prime⟩
noncomputable def split : SplitData 461687 where
  t0 := Elkies28.K28Q052.datum291.translatedRoot
  t1 := Elkies28.K28Q052.datum292.translatedRoot
  t2 := Elkies28.K28Q052.datum293.translatedRoot
  exponent := Elkies28.K28Q052.datum291.exponent
  root0 := Elkies28.K28Q052.datum291.root
  root1 := Elkies28.K28Q052.datum292.root
  root2 := Elkies28.K28Q052.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38508, by decide⟩ ⟨38509, by decide⟩ ⟨38510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140082) = [(38508, 2), (38509, 2), (38510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum291 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum292 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum293 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum291 (mem192 Elkies28.K28Q052.datum291 hm0) ⟨38508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum292 (mem192 Elkies28.K28Q052.datum292 hm1) ⟨38509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum293 (mem192 Elkies28.K28Q052.datum293 hm2) ⟨38510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140082

namespace Row140083
local instance : Fact (Nat.Prime 461803) := ⟨Elkies28.K28Q052.datum298.prime⟩
noncomputable def split : SplitData 461803 where
  t0 := Elkies28.K28Q052.datum298.translatedRoot
  t1 := Elkies28.K28Q052.datum299.translatedRoot
  t2 := Elkies28.K28Q052.datum300.translatedRoot
  exponent := Elkies28.K28Q052.datum298.exponent
  root0 := Elkies28.K28Q052.datum298.root
  root1 := Elkies28.K28Q052.datum299.root
  root2 := Elkies28.K28Q052.datum300.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38515, by decide⟩ ⟨38516, by decide⟩ ⟨38517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140083) = [(38515, 2), (38516, 2), (38517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum298 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum299 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum300 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum298 (mem192 Elkies28.K28Q052.datum298 hm0) ⟨38515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum299 (mem192 Elkies28.K28Q052.datum299 hm1) ⟨38516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum300 (mem192 Elkies28.K28Q052.datum300 hm2) ⟨38517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140083

namespace Row140084
local instance : Fact (Nat.Prime 461957) := ⟨Elkies28.K28Q052.datum307.prime⟩
noncomputable def split : SplitData 461957 where
  t0 := Elkies28.K28Q052.datum307.translatedRoot
  t1 := Elkies28.K28Q052.datum308.translatedRoot
  t2 := Elkies28.K28Q052.datum309.translatedRoot
  exponent := Elkies28.K28Q052.datum307.exponent
  root0 := Elkies28.K28Q052.datum307.root
  root1 := Elkies28.K28Q052.datum308.root
  root2 := Elkies28.K28Q052.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38524, by decide⟩ ⟨38525, by decide⟩ ⟨38526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140084) = [(38524, 2), (38525, 2), (38526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum307 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum308 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum309 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum307 (mem192 Elkies28.K28Q052.datum307 hm0) ⟨38524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum308 (mem192 Elkies28.K28Q052.datum308 hm1) ⟨38525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum309 (mem192 Elkies28.K28Q052.datum309 hm2) ⟨38526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140084

namespace Row140085
local instance : Fact (Nat.Prime 461977) := ⟨Elkies28.K28Q052.datum310.prime⟩
noncomputable def split : SplitData 461977 where
  t0 := Elkies28.K28Q052.datum310.translatedRoot
  t1 := Elkies28.K28Q052.datum311.translatedRoot
  t2 := Elkies28.K28Q052.datum312.translatedRoot
  exponent := Elkies28.K28Q052.datum310.exponent
  root0 := Elkies28.K28Q052.datum310.root
  root1 := Elkies28.K28Q052.datum311.root
  root2 := Elkies28.K28Q052.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38527, by decide⟩ ⟨38528, by decide⟩ ⟨38529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140085) = [(38527, 2), (38528, 2), (38529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum310 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum311 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum312 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum310 (mem192 Elkies28.K28Q052.datum310 hm0) ⟨38527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum311 (mem192 Elkies28.K28Q052.datum311 hm1) ⟨38528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum312 (mem192 Elkies28.K28Q052.datum312 hm2) ⟨38529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140085

namespace Row140086
local instance : Fact (Nat.Prime 462079) := ⟨Elkies28.K28Q052.datum316.prime⟩
noncomputable def split : SplitData 462079 where
  t0 := Elkies28.K28Q052.datum316.translatedRoot
  t1 := Elkies28.K28Q052.datum317.translatedRoot
  t2 := Elkies28.K28Q052.datum318.translatedRoot
  exponent := Elkies28.K28Q052.datum316.exponent
  root0 := Elkies28.K28Q052.datum316.root
  root1 := Elkies28.K28Q052.datum317.root
  root2 := Elkies28.K28Q052.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38533, by decide⟩ ⟨38534, by decide⟩ ⟨38535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140086) = [(38533, 2), (38534, 2), (38535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum316 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum317 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum318 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum316 (mem192 Elkies28.K28Q052.datum316 hm0) ⟨38533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum317 (mem192 Elkies28.K28Q052.datum317 hm1) ⟨38534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum318 (mem192 Elkies28.K28Q052.datum318 hm2) ⟨38535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140086

namespace Row140087
local instance : Fact (Nat.Prime 462103) := ⟨Elkies28.K28Q052.datum319.prime⟩
noncomputable def split : SplitData 462103 where
  t0 := Elkies28.K28Q052.datum319.translatedRoot
  t1 := Elkies28.K28Q052.datum320.translatedRoot
  t2 := Elkies28.K28Q052.datum321.translatedRoot
  exponent := Elkies28.K28Q052.datum319.exponent
  root0 := Elkies28.K28Q052.datum319.root
  root1 := Elkies28.K28Q052.datum320.root
  root2 := Elkies28.K28Q052.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38536, by decide⟩ ⟨38537, by decide⟩ ⟨38538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140087) = [(38536, 2), (38537, 2), (38538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum319 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum320 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum321 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum319 (mem192 Elkies28.K28Q052.datum319 hm0) ⟨38536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum320 (mem192 Elkies28.K28Q052.datum320 hm1) ⟨38537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum321 (mem192 Elkies28.K28Q052.datum321 hm2) ⟨38538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140087

namespace Row140088
local instance : Fact (Nat.Prime 462109) := ⟨Elkies28.K28Q052.datum322.prime⟩
noncomputable def split : SplitData 462109 where
  t0 := Elkies28.K28Q052.datum322.translatedRoot
  t1 := Elkies28.K28Q052.datum323.translatedRoot
  t2 := Elkies28.K28Q052.datum324.translatedRoot
  exponent := Elkies28.K28Q052.datum322.exponent
  root0 := Elkies28.K28Q052.datum322.root
  root1 := Elkies28.K28Q052.datum323.root
  root2 := Elkies28.K28Q052.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38539, by decide⟩ ⟨38540, by decide⟩ ⟨38541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140088) = [(38539, 2), (38540, 2), (38541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum322 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum323 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum324 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum322 (mem192 Elkies28.K28Q052.datum322 hm0) ⟨38539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum323 (mem192 Elkies28.K28Q052.datum323 hm1) ⟨38540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum324 (mem192 Elkies28.K28Q052.datum324 hm2) ⟨38541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140088

namespace Row140089
local instance : Fact (Nat.Prime 462373) := ⟨Elkies28.K28Q052.datum331.prime⟩
noncomputable def split : SplitData 462373 where
  t0 := Elkies28.K28Q052.datum331.translatedRoot
  t1 := Elkies28.K28Q052.datum332.translatedRoot
  t2 := Elkies28.K28Q052.datum333.translatedRoot
  exponent := Elkies28.K28Q052.datum331.exponent
  root0 := Elkies28.K28Q052.datum331.root
  root1 := Elkies28.K28Q052.datum332.root
  root2 := Elkies28.K28Q052.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38548, by decide⟩ ⟨38549, by decide⟩ ⟨38550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140089) = [(38548, 2), (38549, 2), (38550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum331 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum332 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum333 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum331 (mem192 Elkies28.K28Q052.datum331 hm0) ⟨38548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum332 (mem192 Elkies28.K28Q052.datum332 hm1) ⟨38549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum333 (mem192 Elkies28.K28Q052.datum333 hm2) ⟨38550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140089

namespace Row140090
local instance : Fact (Nat.Prime 462409) := ⟨Elkies28.K28Q052.datum334.prime⟩
noncomputable def split : SplitData 462409 where
  t0 := Elkies28.K28Q052.datum334.translatedRoot
  t1 := Elkies28.K28Q052.datum335.translatedRoot
  t2 := Elkies28.K28Q052.datum336.translatedRoot
  exponent := Elkies28.K28Q052.datum334.exponent
  root0 := Elkies28.K28Q052.datum334.root
  root1 := Elkies28.K28Q052.datum335.root
  root2 := Elkies28.K28Q052.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38551, by decide⟩ ⟨38552, by decide⟩ ⟨38553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140090) = [(38551, 2), (38552, 2), (38553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum334 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum335 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum336 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum334 (mem192 Elkies28.K28Q052.datum334 hm0) ⟨38551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum335 (mem192 Elkies28.K28Q052.datum335 hm1) ⟨38552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum336 (mem192 Elkies28.K28Q052.datum336 hm2) ⟨38553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140090

namespace Row140091
local instance : Fact (Nat.Prime 462467) := ⟨Elkies28.K28Q052.datum340.prime⟩
noncomputable def split : SplitData 462467 where
  t0 := Elkies28.K28Q052.datum340.translatedRoot
  t1 := Elkies28.K28Q052.datum341.translatedRoot
  t2 := Elkies28.K28Q052.datum342.translatedRoot
  exponent := Elkies28.K28Q052.datum340.exponent
  root0 := Elkies28.K28Q052.datum340.root
  root1 := Elkies28.K28Q052.datum341.root
  root2 := Elkies28.K28Q052.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38557, by decide⟩ ⟨38558, by decide⟩ ⟨38559, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140091) = [(38557, 2), (38558, 2), (38559, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum340 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum341 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum342 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum340 (mem192 Elkies28.K28Q052.datum340 hm0) ⟨38557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum341 (mem192 Elkies28.K28Q052.datum341 hm1) ⟨38558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum342 (mem192 Elkies28.K28Q052.datum342 hm2) ⟨38559, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140091

namespace Row140092
local instance : Fact (Nat.Prime 462491) := ⟨Elkies28.K28Q052.datum344.prime⟩
noncomputable def split : SplitData 462491 where
  t0 := Elkies28.K28Q052.datum344.translatedRoot
  t1 := Elkies28.K28Q052.datum345.translatedRoot
  t2 := Elkies28.K28Q052.datum346.translatedRoot
  exponent := Elkies28.K28Q052.datum344.exponent
  root0 := Elkies28.K28Q052.datum344.root
  root1 := Elkies28.K28Q052.datum345.root
  root2 := Elkies28.K28Q052.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38561, by decide⟩ ⟨38562, by decide⟩ ⟨38563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140092) = [(38561, 2), (38562, 2), (38563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum344 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum345 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum346 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum344 (mem192 Elkies28.K28Q052.datum344 hm0) ⟨38561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum345 (mem192 Elkies28.K28Q052.datum345 hm1) ⟨38562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum346 (mem192 Elkies28.K28Q052.datum346 hm2) ⟨38563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140092

namespace Row140093
local instance : Fact (Nat.Prime 462643) := ⟨Elkies28.K28Q052.datum353.prime⟩
noncomputable def split : SplitData 462643 where
  t0 := Elkies28.K28Q052.datum353.translatedRoot
  t1 := Elkies28.K28Q052.datum354.translatedRoot
  t2 := Elkies28.K28Q052.datum355.translatedRoot
  exponent := Elkies28.K28Q052.datum353.exponent
  root0 := Elkies28.K28Q052.datum353.root
  root1 := Elkies28.K28Q052.datum354.root
  root2 := Elkies28.K28Q052.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38570, by decide⟩ ⟨38571, by decide⟩ ⟨38572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140093) = [(38570, 2), (38571, 2), (38572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum353 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum354 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum355 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum353 (mem192 Elkies28.K28Q052.datum353 hm0) ⟨38570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum354 (mem192 Elkies28.K28Q052.datum354 hm1) ⟨38571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum355 (mem192 Elkies28.K28Q052.datum355 hm2) ⟨38572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140093

namespace Row140094
local instance : Fact (Nat.Prime 462733) := ⟨Elkies28.K28Q052.datum361.prime⟩
noncomputable def split : SplitData 462733 where
  t0 := Elkies28.K28Q052.datum361.translatedRoot
  t1 := Elkies28.K28Q052.datum362.translatedRoot
  t2 := Elkies28.K28Q052.datum363.translatedRoot
  exponent := Elkies28.K28Q052.datum361.exponent
  root0 := Elkies28.K28Q052.datum361.root
  root1 := Elkies28.K28Q052.datum362.root
  root2 := Elkies28.K28Q052.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38578, by decide⟩ ⟨38579, by decide⟩ ⟨38580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140094) = [(38578, 2), (38579, 2), (38580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum361 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum362 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum363 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum361 (mem192 Elkies28.K28Q052.datum361 hm0) ⟨38578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum362 (mem192 Elkies28.K28Q052.datum362 hm1) ⟨38579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum363 (mem192 Elkies28.K28Q052.datum363 hm2) ⟨38580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140094

namespace Row140095
local instance : Fact (Nat.Prime 462773) := ⟨Elkies28.K28Q052.datum365.prime⟩
noncomputable def split : SplitData 462773 where
  t0 := Elkies28.K28Q052.datum365.translatedRoot
  t1 := Elkies28.K28Q052.datum366.translatedRoot
  t2 := Elkies28.K28Q052.datum367.translatedRoot
  exponent := Elkies28.K28Q052.datum365.exponent
  root0 := Elkies28.K28Q052.datum365.root
  root1 := Elkies28.K28Q052.datum366.root
  root2 := Elkies28.K28Q052.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38582, by decide⟩ ⟨38583, by decide⟩ ⟨38584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140095) = [(38582, 2), (38583, 2), (38584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum365 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum366 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum367 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum365 (mem192 Elkies28.K28Q052.datum365 hm0) ⟨38582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum366 (mem192 Elkies28.K28Q052.datum366 hm1) ⟨38583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum367 (mem192 Elkies28.K28Q052.datum367 hm2) ⟨38584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140095

namespace Row140096
local instance : Fact (Nat.Prime 463093) := ⟨Elkies28.K28Q052.datum378.prime⟩
noncomputable def split : SplitData 463093 where
  t0 := Elkies28.K28Q052.datum378.translatedRoot
  t1 := Elkies28.K28Q052.datum379.translatedRoot
  t2 := Elkies28.K28Q052.datum380.translatedRoot
  exponent := Elkies28.K28Q052.datum378.exponent
  root0 := Elkies28.K28Q052.datum378.root
  root1 := Elkies28.K28Q052.datum379.root
  root2 := Elkies28.K28Q052.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38595, by decide⟩ ⟨38596, by decide⟩ ⟨38597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140096) = [(38595, 2), (38596, 2), (38597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum378 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum379 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum380 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum378 (mem192 Elkies28.K28Q052.datum378 hm0) ⟨38595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum379 (mem192 Elkies28.K28Q052.datum379 hm1) ⟨38596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum380 (mem192 Elkies28.K28Q052.datum380 hm2) ⟨38597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140096

namespace Row140097
local instance : Fact (Nat.Prime 463103) := ⟨Elkies28.K28Q052.datum381.prime⟩
noncomputable def split : SplitData 463103 where
  t0 := Elkies28.K28Q052.datum381.translatedRoot
  t1 := Elkies28.K28Q052.datum382.translatedRoot
  t2 := Elkies28.K28Q052.datum383.translatedRoot
  exponent := Elkies28.K28Q052.datum381.exponent
  root0 := Elkies28.K28Q052.datum381.root
  root1 := Elkies28.K28Q052.datum382.root
  root2 := Elkies28.K28Q052.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38598, by decide⟩ ⟨38599, by decide⟩ ⟨38600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140097) = [(38598, 2), (38599, 2), (38600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum381 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum382 ∈ Elkies28.K28C192.rawData := by simp [Elkies28.K28C192.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum383 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum381 (mem192 Elkies28.K28Q052.datum381 hm0) ⟨38598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum382 (mem192 Elkies28.K28Q052.datum382 hm1) ⟨38599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum383 (mem193 Elkies28.K28Q052.datum383 hm2) ⟨38600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140097

namespace Row140098
local instance : Fact (Nat.Prime 463313) := ⟨Elkies28.K28Q052.datum395.prime⟩
noncomputable def split : SplitData 463313 where
  t0 := Elkies28.K28Q052.datum395.translatedRoot
  t1 := Elkies28.K28Q052.datum396.translatedRoot
  t2 := Elkies28.K28Q052.datum397.translatedRoot
  exponent := Elkies28.K28Q052.datum395.exponent
  root0 := Elkies28.K28Q052.datum395.root
  root1 := Elkies28.K28Q052.datum396.root
  root2 := Elkies28.K28Q052.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38612, by decide⟩ ⟨38613, by decide⟩ ⟨38614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140098) = [(38612, 2), (38613, 2), (38614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum395 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum396 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum397 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum395 (mem193 Elkies28.K28Q052.datum395 hm0) ⟨38612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum396 (mem193 Elkies28.K28Q052.datum396 hm1) ⟨38613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q052.datum397 (mem193 Elkies28.K28Q052.datum397 hm2) ⟨38614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140098

namespace Row140099
local instance : Fact (Nat.Prime 463343) := ⟨Elkies28.K28Q052.datum399.prime⟩
noncomputable def split : SplitData 463343 where
  t0 := Elkies28.K28Q052.datum399.translatedRoot
  t1 := Elkies28.K28Q053.datum000.translatedRoot
  t2 := Elkies28.K28Q053.datum001.translatedRoot
  exponent := Elkies28.K28Q052.datum399.exponent
  root0 := Elkies28.K28Q052.datum399.root
  root1 := Elkies28.K28Q053.datum000.root
  root2 := Elkies28.K28Q053.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38616, by decide⟩ ⟨38617, by decide⟩ ⟨38618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140099) = [(38616, 2), (38617, 2), (38618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q052.datum399 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum000 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum001 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q052.datum399 (mem193 Elkies28.K28Q052.datum399 hm0) ⟨38616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum000 (mem193 Elkies28.K28Q053.datum000 hm1) ⟨38617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum001 (mem193 Elkies28.K28Q053.datum001 hm2) ⟨38618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140099

namespace Row140100
local instance : Fact (Nat.Prime 463433) := ⟨Elkies28.K28Q053.datum003.prime⟩
noncomputable def split : SplitData 463433 where
  t0 := Elkies28.K28Q053.datum003.translatedRoot
  t1 := Elkies28.K28Q053.datum004.translatedRoot
  t2 := Elkies28.K28Q053.datum005.translatedRoot
  exponent := Elkies28.K28Q053.datum003.exponent
  root0 := Elkies28.K28Q053.datum003.root
  root1 := Elkies28.K28Q053.datum004.root
  root2 := Elkies28.K28Q053.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38620, by decide⟩ ⟨38621, by decide⟩ ⟨38622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140100) = [(38620, 2), (38621, 2), (38622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum003 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum004 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum005 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum003 (mem193 Elkies28.K28Q053.datum003 hm0) ⟨38620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum004 (mem193 Elkies28.K28Q053.datum004 hm1) ⟨38621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum005 (mem193 Elkies28.K28Q053.datum005 hm2) ⟨38622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140100

namespace Row140101
local instance : Fact (Nat.Prime 463459) := ⟨Elkies28.K28Q053.datum010.prime⟩
noncomputable def split : SplitData 463459 where
  t0 := Elkies28.K28Q053.datum010.translatedRoot
  t1 := Elkies28.K28Q053.datum011.translatedRoot
  t2 := Elkies28.K28Q053.datum012.translatedRoot
  exponent := Elkies28.K28Q053.datum010.exponent
  root0 := Elkies28.K28Q053.datum010.root
  root1 := Elkies28.K28Q053.datum011.root
  root2 := Elkies28.K28Q053.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38627, by decide⟩ ⟨38628, by decide⟩ ⟨38629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140101) = [(38627, 2), (38628, 2), (38629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum010 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum011 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum012 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum010 (mem193 Elkies28.K28Q053.datum010 hm0) ⟨38627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum011 (mem193 Elkies28.K28Q053.datum011 hm1) ⟨38628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum012 (mem193 Elkies28.K28Q053.datum012 hm2) ⟨38629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140101

namespace Row140102
local instance : Fact (Nat.Prime 463549) := ⟨Elkies28.K28Q053.datum018.prime⟩
noncomputable def split : SplitData 463549 where
  t0 := Elkies28.K28Q053.datum018.translatedRoot
  t1 := Elkies28.K28Q053.datum019.translatedRoot
  t2 := Elkies28.K28Q053.datum020.translatedRoot
  exponent := Elkies28.K28Q053.datum018.exponent
  root0 := Elkies28.K28Q053.datum018.root
  root1 := Elkies28.K28Q053.datum019.root
  root2 := Elkies28.K28Q053.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38635, by decide⟩ ⟨38636, by decide⟩ ⟨38637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140102) = [(38635, 2), (38636, 2), (38637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum018 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum019 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum020 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum018 (mem193 Elkies28.K28Q053.datum018 hm0) ⟨38635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum019 (mem193 Elkies28.K28Q053.datum019 hm1) ⟨38636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum020 (mem193 Elkies28.K28Q053.datum020 hm2) ⟨38637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140102

namespace Row140103
local instance : Fact (Nat.Prime 463613) := ⟨Elkies28.K28Q053.datum021.prime⟩
noncomputable def split : SplitData 463613 where
  t0 := Elkies28.K28Q053.datum021.translatedRoot
  t1 := Elkies28.K28Q053.datum022.translatedRoot
  t2 := Elkies28.K28Q053.datum023.translatedRoot
  exponent := Elkies28.K28Q053.datum021.exponent
  root0 := Elkies28.K28Q053.datum021.root
  root1 := Elkies28.K28Q053.datum022.root
  root2 := Elkies28.K28Q053.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38638, by decide⟩ ⟨38639, by decide⟩ ⟨38640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140103) = [(38638, 2), (38639, 2), (38640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum021 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum022 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum023 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum021 (mem193 Elkies28.K28Q053.datum021 hm0) ⟨38638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum022 (mem193 Elkies28.K28Q053.datum022 hm1) ⟨38639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum023 (mem193 Elkies28.K28Q053.datum023 hm2) ⟨38640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140103

namespace Row140104
local instance : Fact (Nat.Prime 463633) := ⟨Elkies28.K28Q053.datum025.prime⟩
noncomputable def split : SplitData 463633 where
  t0 := Elkies28.K28Q053.datum025.translatedRoot
  t1 := Elkies28.K28Q053.datum026.translatedRoot
  t2 := Elkies28.K28Q053.datum027.translatedRoot
  exponent := Elkies28.K28Q053.datum025.exponent
  root0 := Elkies28.K28Q053.datum025.root
  root1 := Elkies28.K28Q053.datum026.root
  root2 := Elkies28.K28Q053.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38642, by decide⟩ ⟨38643, by decide⟩ ⟨38644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140104) = [(38642, 2), (38643, 2), (38644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum025 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum026 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum027 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum025 (mem193 Elkies28.K28Q053.datum025 hm0) ⟨38642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum026 (mem193 Elkies28.K28Q053.datum026 hm1) ⟨38643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum027 (mem193 Elkies28.K28Q053.datum027 hm2) ⟨38644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140104

namespace Row140105
local instance : Fact (Nat.Prime 463753) := ⟨Elkies28.K28Q053.datum033.prime⟩
noncomputable def split : SplitData 463753 where
  t0 := Elkies28.K28Q053.datum033.translatedRoot
  t1 := Elkies28.K28Q053.datum034.translatedRoot
  t2 := Elkies28.K28Q053.datum035.translatedRoot
  exponent := Elkies28.K28Q053.datum033.exponent
  root0 := Elkies28.K28Q053.datum033.root
  root1 := Elkies28.K28Q053.datum034.root
  root2 := Elkies28.K28Q053.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38650, by decide⟩ ⟨38651, by decide⟩ ⟨38652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140105) = [(38650, 2), (38651, 2), (38652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum033 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum034 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum035 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum033 (mem193 Elkies28.K28Q053.datum033 hm0) ⟨38650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum034 (mem193 Elkies28.K28Q053.datum034 hm1) ⟨38651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum035 (mem193 Elkies28.K28Q053.datum035 hm2) ⟨38652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140105

namespace Row140106
local instance : Fact (Nat.Prime 463849) := ⟨Elkies28.K28Q053.datum041.prime⟩
noncomputable def split : SplitData 463849 where
  t0 := Elkies28.K28Q053.datum041.translatedRoot
  t1 := Elkies28.K28Q053.datum042.translatedRoot
  t2 := Elkies28.K28Q053.datum043.translatedRoot
  exponent := Elkies28.K28Q053.datum041.exponent
  root0 := Elkies28.K28Q053.datum041.root
  root1 := Elkies28.K28Q053.datum042.root
  root2 := Elkies28.K28Q053.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38658, by decide⟩ ⟨38659, by decide⟩ ⟨38660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140106) = [(38658, 2), (38659, 2), (38660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum041 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum042 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum043 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum041 (mem193 Elkies28.K28Q053.datum041 hm0) ⟨38658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum042 (mem193 Elkies28.K28Q053.datum042 hm1) ⟨38659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum043 (mem193 Elkies28.K28Q053.datum043 hm2) ⟨38660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140106

namespace Row140107
local instance : Fact (Nat.Prime 463963) := ⟨Elkies28.K28Q053.datum052.prime⟩
noncomputable def split : SplitData 463963 where
  t0 := Elkies28.K28Q053.datum052.translatedRoot
  t1 := Elkies28.K28Q053.datum053.translatedRoot
  t2 := Elkies28.K28Q053.datum054.translatedRoot
  exponent := Elkies28.K28Q053.datum052.exponent
  root0 := Elkies28.K28Q053.datum052.root
  root1 := Elkies28.K28Q053.datum053.root
  root2 := Elkies28.K28Q053.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38669, by decide⟩ ⟨38670, by decide⟩ ⟨38671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140107) = [(38669, 2), (38670, 2), (38671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum052 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum053 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum054 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum052 (mem193 Elkies28.K28Q053.datum052 hm0) ⟨38669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum053 (mem193 Elkies28.K28Q053.datum053 hm1) ⟨38670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum054 (mem193 Elkies28.K28Q053.datum054 hm2) ⟨38671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140107

namespace Row140108
local instance : Fact (Nat.Prime 464011) := ⟨Elkies28.K28Q053.datum057.prime⟩
noncomputable def split : SplitData 464011 where
  t0 := Elkies28.K28Q053.datum057.translatedRoot
  t1 := Elkies28.K28Q053.datum058.translatedRoot
  t2 := Elkies28.K28Q053.datum059.translatedRoot
  exponent := Elkies28.K28Q053.datum057.exponent
  root0 := Elkies28.K28Q053.datum057.root
  root1 := Elkies28.K28Q053.datum058.root
  root2 := Elkies28.K28Q053.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38674, by decide⟩ ⟨38675, by decide⟩ ⟨38676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140108) = [(38674, 2), (38675, 2), (38676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum057 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum058 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum059 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum057 (mem193 Elkies28.K28Q053.datum057 hm0) ⟨38674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum058 (mem193 Elkies28.K28Q053.datum058 hm1) ⟨38675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum059 (mem193 Elkies28.K28Q053.datum059 hm2) ⟨38676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140108

namespace Row140109
local instance : Fact (Nat.Prime 464131) := ⟨Elkies28.K28Q053.datum067.prime⟩
noncomputable def split : SplitData 464131 where
  t0 := Elkies28.K28Q053.datum067.translatedRoot
  t1 := Elkies28.K28Q053.datum068.translatedRoot
  t2 := Elkies28.K28Q053.datum069.translatedRoot
  exponent := Elkies28.K28Q053.datum067.exponent
  root0 := Elkies28.K28Q053.datum067.root
  root1 := Elkies28.K28Q053.datum068.root
  root2 := Elkies28.K28Q053.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38684, by decide⟩ ⟨38685, by decide⟩ ⟨38686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140109) = [(38684, 2), (38685, 2), (38686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum067 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum068 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum069 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum067 (mem193 Elkies28.K28Q053.datum067 hm0) ⟨38684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum068 (mem193 Elkies28.K28Q053.datum068 hm1) ⟨38685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum069 (mem193 Elkies28.K28Q053.datum069 hm2) ⟨38686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140109

namespace Row140110
local instance : Fact (Nat.Prime 464141) := ⟨Elkies28.K28Q053.datum071.prime⟩
noncomputable def split : SplitData 464141 where
  t0 := Elkies28.K28Q053.datum071.translatedRoot
  t1 := Elkies28.K28Q053.datum072.translatedRoot
  t2 := Elkies28.K28Q053.datum073.translatedRoot
  exponent := Elkies28.K28Q053.datum071.exponent
  root0 := Elkies28.K28Q053.datum071.root
  root1 := Elkies28.K28Q053.datum072.root
  root2 := Elkies28.K28Q053.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38688, by decide⟩ ⟨38689, by decide⟩ ⟨38690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140110) = [(38688, 2), (38689, 2), (38690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum071 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum072 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum073 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum071 (mem193 Elkies28.K28Q053.datum071 hm0) ⟨38688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum072 (mem193 Elkies28.K28Q053.datum072 hm1) ⟨38689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum073 (mem193 Elkies28.K28Q053.datum073 hm2) ⟨38690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140110

namespace Row140111
local instance : Fact (Nat.Prime 464257) := ⟨Elkies28.K28Q053.datum080.prime⟩
noncomputable def split : SplitData 464257 where
  t0 := Elkies28.K28Q053.datum080.translatedRoot
  t1 := Elkies28.K28Q053.datum081.translatedRoot
  t2 := Elkies28.K28Q053.datum082.translatedRoot
  exponent := Elkies28.K28Q053.datum080.exponent
  root0 := Elkies28.K28Q053.datum080.root
  root1 := Elkies28.K28Q053.datum081.root
  root2 := Elkies28.K28Q053.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38697, by decide⟩ ⟨38698, by decide⟩ ⟨38699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140111) = [(38697, 2), (38698, 2), (38699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum080 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum081 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum082 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum080 (mem193 Elkies28.K28Q053.datum080 hm0) ⟨38697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum081 (mem193 Elkies28.K28Q053.datum081 hm1) ⟨38698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum082 (mem193 Elkies28.K28Q053.datum082 hm2) ⟨38699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140111

namespace Row140112
local instance : Fact (Nat.Prime 464291) := ⟨Elkies28.K28Q053.datum086.prime⟩
noncomputable def split : SplitData 464291 where
  t0 := Elkies28.K28Q053.datum086.translatedRoot
  t1 := Elkies28.K28Q053.datum087.translatedRoot
  t2 := Elkies28.K28Q053.datum088.translatedRoot
  exponent := Elkies28.K28Q053.datum086.exponent
  root0 := Elkies28.K28Q053.datum086.root
  root1 := Elkies28.K28Q053.datum087.root
  root2 := Elkies28.K28Q053.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38703, by decide⟩ ⟨38704, by decide⟩ ⟨38705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140112) = [(38703, 2), (38704, 2), (38705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum086 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum087 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum088 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum086 (mem193 Elkies28.K28Q053.datum086 hm0) ⟨38703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum087 (mem193 Elkies28.K28Q053.datum087 hm1) ⟨38704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum088 (mem193 Elkies28.K28Q053.datum088 hm2) ⟨38705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140112

namespace Row140113
local instance : Fact (Nat.Prime 464327) := ⟨Elkies28.K28Q053.datum091.prime⟩
noncomputable def split : SplitData 464327 where
  t0 := Elkies28.K28Q053.datum091.translatedRoot
  t1 := Elkies28.K28Q053.datum092.translatedRoot
  t2 := Elkies28.K28Q053.datum093.translatedRoot
  exponent := Elkies28.K28Q053.datum091.exponent
  root0 := Elkies28.K28Q053.datum091.root
  root1 := Elkies28.K28Q053.datum092.root
  root2 := Elkies28.K28Q053.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38708, by decide⟩ ⟨38709, by decide⟩ ⟨38710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140113) = [(38708, 2), (38709, 2), (38710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum091 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum092 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum093 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum091 (mem193 Elkies28.K28Q053.datum091 hm0) ⟨38708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum092 (mem193 Elkies28.K28Q053.datum092 hm1) ⟨38709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum093 (mem193 Elkies28.K28Q053.datum093 hm2) ⟨38710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140113

namespace Row140114
local instance : Fact (Nat.Prime 464459) := ⟨Elkies28.K28Q053.datum098.prime⟩
noncomputable def split : SplitData 464459 where
  t0 := Elkies28.K28Q053.datum098.translatedRoot
  t1 := Elkies28.K28Q053.datum099.translatedRoot
  t2 := Elkies28.K28Q053.datum100.translatedRoot
  exponent := Elkies28.K28Q053.datum098.exponent
  root0 := Elkies28.K28Q053.datum098.root
  root1 := Elkies28.K28Q053.datum099.root
  root2 := Elkies28.K28Q053.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38715, by decide⟩ ⟨38716, by decide⟩ ⟨38717, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140114) = [(38715, 2), (38716, 2), (38717, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum098 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum099 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum100 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum098 (mem193 Elkies28.K28Q053.datum098 hm0) ⟨38715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum099 (mem193 Elkies28.K28Q053.datum099 hm1) ⟨38716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum100 (mem193 Elkies28.K28Q053.datum100 hm2) ⟨38717, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140114

namespace Row140115
local instance : Fact (Nat.Prime 464467) := ⟨Elkies28.K28Q053.datum101.prime⟩
noncomputable def split : SplitData 464467 where
  t0 := Elkies28.K28Q053.datum101.translatedRoot
  t1 := Elkies28.K28Q053.datum102.translatedRoot
  t2 := Elkies28.K28Q053.datum103.translatedRoot
  exponent := Elkies28.K28Q053.datum101.exponent
  root0 := Elkies28.K28Q053.datum101.root
  root1 := Elkies28.K28Q053.datum102.root
  root2 := Elkies28.K28Q053.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38718, by decide⟩ ⟨38719, by decide⟩ ⟨38720, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140115) = [(38718, 2), (38719, 2), (38720, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum101 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum102 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum103 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum101 (mem193 Elkies28.K28Q053.datum101 hm0) ⟨38718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum102 (mem193 Elkies28.K28Q053.datum102 hm1) ⟨38719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum103 (mem193 Elkies28.K28Q053.datum103 hm2) ⟨38720, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140115

namespace Row140116
local instance : Fact (Nat.Prime 464483) := ⟨Elkies28.K28Q053.datum105.prime⟩
noncomputable def split : SplitData 464483 where
  t0 := Elkies28.K28Q053.datum105.translatedRoot
  t1 := Elkies28.K28Q053.datum106.translatedRoot
  t2 := Elkies28.K28Q053.datum107.translatedRoot
  exponent := Elkies28.K28Q053.datum105.exponent
  root0 := Elkies28.K28Q053.datum105.root
  root1 := Elkies28.K28Q053.datum106.root
  root2 := Elkies28.K28Q053.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38722, by decide⟩ ⟨38723, by decide⟩ ⟨38724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140116) = [(38722, 2), (38723, 2), (38724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum105 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum106 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum107 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum105 (mem193 Elkies28.K28Q053.datum105 hm0) ⟨38722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum106 (mem193 Elkies28.K28Q053.datum106 hm1) ⟨38723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum107 (mem193 Elkies28.K28Q053.datum107 hm2) ⟨38724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140116

namespace Row140117
local instance : Fact (Nat.Prime 464663) := ⟨Elkies28.K28Q053.datum115.prime⟩
noncomputable def split : SplitData 464663 where
  t0 := Elkies28.K28Q053.datum115.translatedRoot
  t1 := Elkies28.K28Q053.datum116.translatedRoot
  t2 := Elkies28.K28Q053.datum117.translatedRoot
  exponent := Elkies28.K28Q053.datum115.exponent
  root0 := Elkies28.K28Q053.datum115.root
  root1 := Elkies28.K28Q053.datum116.root
  root2 := Elkies28.K28Q053.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38732, by decide⟩ ⟨38733, by decide⟩ ⟨38734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140117) = [(38732, 2), (38733, 2), (38734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum115 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum116 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum117 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum115 (mem193 Elkies28.K28Q053.datum115 hm0) ⟨38732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum116 (mem193 Elkies28.K28Q053.datum116 hm1) ⟨38733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum117 (mem193 Elkies28.K28Q053.datum117 hm2) ⟨38734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140117

namespace Row140118
local instance : Fact (Nat.Prime 464687) := ⟨Elkies28.K28Q053.datum118.prime⟩
noncomputable def split : SplitData 464687 where
  t0 := Elkies28.K28Q053.datum118.translatedRoot
  t1 := Elkies28.K28Q053.datum119.translatedRoot
  t2 := Elkies28.K28Q053.datum120.translatedRoot
  exponent := Elkies28.K28Q053.datum118.exponent
  root0 := Elkies28.K28Q053.datum118.root
  root1 := Elkies28.K28Q053.datum119.root
  root2 := Elkies28.K28Q053.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38735, by decide⟩ ⟨38736, by decide⟩ ⟨38737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140118) = [(38735, 2), (38736, 2), (38737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum118 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum119 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum120 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum118 (mem193 Elkies28.K28Q053.datum118 hm0) ⟨38735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum119 (mem193 Elkies28.K28Q053.datum119 hm1) ⟨38736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum120 (mem193 Elkies28.K28Q053.datum120 hm2) ⟨38737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140118

namespace Row140119
local instance : Fact (Nat.Prime 464749) := ⟨Elkies28.K28Q053.datum123.prime⟩
noncomputable def split : SplitData 464749 where
  t0 := Elkies28.K28Q053.datum123.translatedRoot
  t1 := Elkies28.K28Q053.datum124.translatedRoot
  t2 := Elkies28.K28Q053.datum125.translatedRoot
  exponent := Elkies28.K28Q053.datum123.exponent
  root0 := Elkies28.K28Q053.datum123.root
  root1 := Elkies28.K28Q053.datum124.root
  root2 := Elkies28.K28Q053.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38740, by decide⟩ ⟨38741, by decide⟩ ⟨38742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140119) = [(38740, 2), (38741, 2), (38742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum123 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum124 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum125 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum123 (mem193 Elkies28.K28Q053.datum123 hm0) ⟨38740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum124 (mem193 Elkies28.K28Q053.datum124 hm1) ⟨38741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum125 (mem193 Elkies28.K28Q053.datum125 hm2) ⟨38742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140119

namespace Row140120
local instance : Fact (Nat.Prime 464897) := ⟨Elkies28.K28Q053.datum132.prime⟩
noncomputable def split : SplitData 464897 where
  t0 := Elkies28.K28Q053.datum132.translatedRoot
  t1 := Elkies28.K28Q053.datum133.translatedRoot
  t2 := Elkies28.K28Q053.datum134.translatedRoot
  exponent := Elkies28.K28Q053.datum132.exponent
  root0 := Elkies28.K28Q053.datum132.root
  root1 := Elkies28.K28Q053.datum133.root
  root2 := Elkies28.K28Q053.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38749, by decide⟩ ⟨38750, by decide⟩ ⟨38751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140120) = [(38749, 2), (38750, 2), (38751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum132 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum133 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum134 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum132 (mem193 Elkies28.K28Q053.datum132 hm0) ⟨38749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum133 (mem193 Elkies28.K28Q053.datum133 hm1) ⟨38750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum134 (mem193 Elkies28.K28Q053.datum134 hm2) ⟨38751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140120

namespace Row140121
local instance : Fact (Nat.Prime 465011) := ⟨Elkies28.K28Q053.datum142.prime⟩
noncomputable def split : SplitData 465011 where
  t0 := Elkies28.K28Q053.datum142.translatedRoot
  t1 := Elkies28.K28Q053.datum143.translatedRoot
  t2 := Elkies28.K28Q053.datum144.translatedRoot
  exponent := Elkies28.K28Q053.datum142.exponent
  root0 := Elkies28.K28Q053.datum142.root
  root1 := Elkies28.K28Q053.datum143.root
  root2 := Elkies28.K28Q053.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38759, by decide⟩ ⟨38760, by decide⟩ ⟨38761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140121) = [(38759, 2), (38760, 2), (38761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum142 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum143 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum144 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum142 (mem193 Elkies28.K28Q053.datum142 hm0) ⟨38759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum143 (mem193 Elkies28.K28Q053.datum143 hm1) ⟨38760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum144 (mem193 Elkies28.K28Q053.datum144 hm2) ⟨38761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140121

namespace Row140122
local instance : Fact (Nat.Prime 465019) := ⟨Elkies28.K28Q053.datum145.prime⟩
noncomputable def split : SplitData 465019 where
  t0 := Elkies28.K28Q053.datum145.translatedRoot
  t1 := Elkies28.K28Q053.datum146.translatedRoot
  t2 := Elkies28.K28Q053.datum147.translatedRoot
  exponent := Elkies28.K28Q053.datum145.exponent
  root0 := Elkies28.K28Q053.datum145.root
  root1 := Elkies28.K28Q053.datum146.root
  root2 := Elkies28.K28Q053.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38762, by decide⟩ ⟨38763, by decide⟩ ⟨38764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140122) = [(38762, 2), (38763, 2), (38764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum145 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum146 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum147 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum145 (mem193 Elkies28.K28Q053.datum145 hm0) ⟨38762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum146 (mem193 Elkies28.K28Q053.datum146 hm1) ⟨38763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum147 (mem193 Elkies28.K28Q053.datum147 hm2) ⟨38764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140122

namespace Row140123
local instance : Fact (Nat.Prime 465041) := ⟨Elkies28.K28Q053.datum148.prime⟩
noncomputable def split : SplitData 465041 where
  t0 := Elkies28.K28Q053.datum148.translatedRoot
  t1 := Elkies28.K28Q053.datum149.translatedRoot
  t2 := Elkies28.K28Q053.datum150.translatedRoot
  exponent := Elkies28.K28Q053.datum148.exponent
  root0 := Elkies28.K28Q053.datum148.root
  root1 := Elkies28.K28Q053.datum149.root
  root2 := Elkies28.K28Q053.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38765, by decide⟩ ⟨38766, by decide⟩ ⟨38767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140123) = [(38765, 2), (38766, 2), (38767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum148 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum149 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum150 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum148 (mem193 Elkies28.K28Q053.datum148 hm0) ⟨38765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum149 (mem193 Elkies28.K28Q053.datum149 hm1) ⟨38766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum150 (mem193 Elkies28.K28Q053.datum150 hm2) ⟨38767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140123

namespace Row140124
local instance : Fact (Nat.Prime 465071) := ⟨Elkies28.K28Q053.datum151.prime⟩
noncomputable def split : SplitData 465071 where
  t0 := Elkies28.K28Q053.datum151.translatedRoot
  t1 := Elkies28.K28Q053.datum152.translatedRoot
  t2 := Elkies28.K28Q053.datum153.translatedRoot
  exponent := Elkies28.K28Q053.datum151.exponent
  root0 := Elkies28.K28Q053.datum151.root
  root1 := Elkies28.K28Q053.datum152.root
  root2 := Elkies28.K28Q053.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38768, by decide⟩ ⟨38769, by decide⟩ ⟨38770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140124) = [(38768, 2), (38769, 2), (38770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum151 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum152 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum153 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum151 (mem193 Elkies28.K28Q053.datum151 hm0) ⟨38768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum152 (mem193 Elkies28.K28Q053.datum152 hm1) ⟨38769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum153 (mem193 Elkies28.K28Q053.datum153 hm2) ⟨38770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140124

namespace Row140125
local instance : Fact (Nat.Prime 465169) := ⟨Elkies28.K28Q053.datum159.prime⟩
noncomputable def split : SplitData 465169 where
  t0 := Elkies28.K28Q053.datum159.translatedRoot
  t1 := Elkies28.K28Q053.datum160.translatedRoot
  t2 := Elkies28.K28Q053.datum161.translatedRoot
  exponent := Elkies28.K28Q053.datum159.exponent
  root0 := Elkies28.K28Q053.datum159.root
  root1 := Elkies28.K28Q053.datum160.root
  root2 := Elkies28.K28Q053.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38776, by decide⟩ ⟨38777, by decide⟩ ⟨38778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140125) = [(38776, 2), (38777, 2), (38778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum159 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum160 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum161 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum159 (mem193 Elkies28.K28Q053.datum159 hm0) ⟨38776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum160 (mem193 Elkies28.K28Q053.datum160 hm1) ⟨38777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum161 (mem193 Elkies28.K28Q053.datum161 hm2) ⟨38778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140125

namespace Row140126
local instance : Fact (Nat.Prime 465173) := ⟨Elkies28.K28Q053.datum162.prime⟩
noncomputable def split : SplitData 465173 where
  t0 := Elkies28.K28Q053.datum162.translatedRoot
  t1 := Elkies28.K28Q053.datum163.translatedRoot
  t2 := Elkies28.K28Q053.datum164.translatedRoot
  exponent := Elkies28.K28Q053.datum162.exponent
  root0 := Elkies28.K28Q053.datum162.root
  root1 := Elkies28.K28Q053.datum163.root
  root2 := Elkies28.K28Q053.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38779, by decide⟩ ⟨38780, by decide⟩ ⟨38781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140126) = [(38779, 2), (38780, 2), (38781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum162 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum163 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum164 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum162 (mem193 Elkies28.K28Q053.datum162 hm0) ⟨38779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum163 (mem193 Elkies28.K28Q053.datum163 hm1) ⟨38780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum164 (mem193 Elkies28.K28Q053.datum164 hm2) ⟨38781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140126

namespace Row140127
local instance : Fact (Nat.Prime 465211) := ⟨Elkies28.K28Q053.datum167.prime⟩
noncomputable def split : SplitData 465211 where
  t0 := Elkies28.K28Q053.datum167.translatedRoot
  t1 := Elkies28.K28Q053.datum168.translatedRoot
  t2 := Elkies28.K28Q053.datum169.translatedRoot
  exponent := Elkies28.K28Q053.datum167.exponent
  root0 := Elkies28.K28Q053.datum167.root
  root1 := Elkies28.K28Q053.datum168.root
  root2 := Elkies28.K28Q053.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38784, by decide⟩ ⟨38785, by decide⟩ ⟨38786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140127) = [(38784, 2), (38785, 2), (38786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum167 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum168 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum169 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum167 (mem193 Elkies28.K28Q053.datum167 hm0) ⟨38784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum168 (mem193 Elkies28.K28Q053.datum168 hm1) ⟨38785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum169 (mem193 Elkies28.K28Q053.datum169 hm2) ⟨38786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140127

namespace Row140128
local instance : Fact (Nat.Prime 465259) := ⟨Elkies28.K28Q053.datum170.prime⟩
noncomputable def split : SplitData 465259 where
  t0 := Elkies28.K28Q053.datum170.translatedRoot
  t1 := Elkies28.K28Q053.datum171.translatedRoot
  t2 := Elkies28.K28Q053.datum172.translatedRoot
  exponent := Elkies28.K28Q053.datum170.exponent
  root0 := Elkies28.K28Q053.datum170.root
  root1 := Elkies28.K28Q053.datum171.root
  root2 := Elkies28.K28Q053.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38787, by decide⟩ ⟨38788, by decide⟩ ⟨38789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140128) = [(38787, 2), (38788, 2), (38789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum170 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum171 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum172 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum170 (mem193 Elkies28.K28Q053.datum170 hm0) ⟨38787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum171 (mem193 Elkies28.K28Q053.datum171 hm1) ⟨38788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum172 (mem193 Elkies28.K28Q053.datum172 hm2) ⟨38789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140128

namespace Row140129
local instance : Fact (Nat.Prime 465271) := ⟨Elkies28.K28Q053.datum173.prime⟩
noncomputable def split : SplitData 465271 where
  t0 := Elkies28.K28Q053.datum173.translatedRoot
  t1 := Elkies28.K28Q053.datum174.translatedRoot
  t2 := Elkies28.K28Q053.datum175.translatedRoot
  exponent := Elkies28.K28Q053.datum173.exponent
  root0 := Elkies28.K28Q053.datum173.root
  root1 := Elkies28.K28Q053.datum174.root
  root2 := Elkies28.K28Q053.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38790, by decide⟩ ⟨38791, by decide⟩ ⟨38792, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140129) = [(38790, 2), (38791, 2), (38792, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum173 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum174 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum175 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum173 (mem193 Elkies28.K28Q053.datum173 hm0) ⟨38790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum174 (mem193 Elkies28.K28Q053.datum174 hm1) ⟨38791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum175 (mem193 Elkies28.K28Q053.datum175 hm2) ⟨38792, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140129

namespace Row140130
local instance : Fact (Nat.Prime 465281) := ⟨Elkies28.K28Q053.datum177.prime⟩
noncomputable def split : SplitData 465281 where
  t0 := Elkies28.K28Q053.datum177.translatedRoot
  t1 := Elkies28.K28Q053.datum178.translatedRoot
  t2 := Elkies28.K28Q053.datum179.translatedRoot
  exponent := Elkies28.K28Q053.datum177.exponent
  root0 := Elkies28.K28Q053.datum177.root
  root1 := Elkies28.K28Q053.datum178.root
  root2 := Elkies28.K28Q053.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38794, by decide⟩ ⟨38795, by decide⟩ ⟨38796, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140130) = [(38794, 2), (38795, 2), (38796, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum177 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum178 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum179 ∈ Elkies28.K28C193.rawData := by simp [Elkies28.K28C193.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum177 (mem193 Elkies28.K28Q053.datum177 hm0) ⟨38794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum178 (mem193 Elkies28.K28Q053.datum178 hm1) ⟨38795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum179 (mem193 Elkies28.K28Q053.datum179 hm2) ⟨38796, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140130

namespace Row140131
local instance : Fact (Nat.Prime 465541) := ⟨Elkies28.K28Q053.datum190.prime⟩
noncomputable def split : SplitData 465541 where
  t0 := Elkies28.K28Q053.datum190.translatedRoot
  t1 := Elkies28.K28Q053.datum191.translatedRoot
  t2 := Elkies28.K28Q053.datum192.translatedRoot
  exponent := Elkies28.K28Q053.datum190.exponent
  root0 := Elkies28.K28Q053.datum190.root
  root1 := Elkies28.K28Q053.datum191.root
  root2 := Elkies28.K28Q053.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38807, by decide⟩ ⟨38808, by decide⟩ ⟨38809, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140131) = [(38807, 2), (38808, 2), (38809, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum190 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum191 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum192 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum190 (mem194 Elkies28.K28Q053.datum190 hm0) ⟨38807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum191 (mem194 Elkies28.K28Q053.datum191 hm1) ⟨38808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum192 (mem194 Elkies28.K28Q053.datum192 hm2) ⟨38809, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140131

namespace Row140132
local instance : Fact (Nat.Prime 465587) := ⟨Elkies28.K28Q053.datum194.prime⟩
noncomputable def split : SplitData 465587 where
  t0 := Elkies28.K28Q053.datum194.translatedRoot
  t1 := Elkies28.K28Q053.datum195.translatedRoot
  t2 := Elkies28.K28Q053.datum196.translatedRoot
  exponent := Elkies28.K28Q053.datum194.exponent
  root0 := Elkies28.K28Q053.datum194.root
  root1 := Elkies28.K28Q053.datum195.root
  root2 := Elkies28.K28Q053.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38811, by decide⟩ ⟨38812, by decide⟩ ⟨38813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140132) = [(38811, 2), (38812, 2), (38813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum194 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum195 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum196 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum194 (mem194 Elkies28.K28Q053.datum194 hm0) ⟨38811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum195 (mem194 Elkies28.K28Q053.datum195 hm1) ⟨38812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum196 (mem194 Elkies28.K28Q053.datum196 hm2) ⟨38813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140132

namespace Row140133
local instance : Fact (Nat.Prime 465643) := ⟨Elkies28.K28Q053.datum198.prime⟩
noncomputable def split : SplitData 465643 where
  t0 := Elkies28.K28Q053.datum198.translatedRoot
  t1 := Elkies28.K28Q053.datum199.translatedRoot
  t2 := Elkies28.K28Q053.datum200.translatedRoot
  exponent := Elkies28.K28Q053.datum198.exponent
  root0 := Elkies28.K28Q053.datum198.root
  root1 := Elkies28.K28Q053.datum199.root
  root2 := Elkies28.K28Q053.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38815, by decide⟩ ⟨38816, by decide⟩ ⟨38817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140133) = [(38815, 2), (38816, 2), (38817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum198 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum199 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum200 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum198 (mem194 Elkies28.K28Q053.datum198 hm0) ⟨38815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum199 (mem194 Elkies28.K28Q053.datum199 hm1) ⟨38816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum200 (mem194 Elkies28.K28Q053.datum200 hm2) ⟨38817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140133

namespace Row140134
local instance : Fact (Nat.Prime 465679) := ⟨Elkies28.K28Q053.datum202.prime⟩
noncomputable def split : SplitData 465679 where
  t0 := Elkies28.K28Q053.datum202.translatedRoot
  t1 := Elkies28.K28Q053.datum203.translatedRoot
  t2 := Elkies28.K28Q053.datum204.translatedRoot
  exponent := Elkies28.K28Q053.datum202.exponent
  root0 := Elkies28.K28Q053.datum202.root
  root1 := Elkies28.K28Q053.datum203.root
  root2 := Elkies28.K28Q053.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38819, by decide⟩ ⟨38820, by decide⟩ ⟨38821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140134) = [(38819, 2), (38820, 2), (38821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum202 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum203 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum204 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum202 (mem194 Elkies28.K28Q053.datum202 hm0) ⟨38819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum203 (mem194 Elkies28.K28Q053.datum203 hm1) ⟨38820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum204 (mem194 Elkies28.K28Q053.datum204 hm2) ⟨38821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140134

namespace Row140135
local instance : Fact (Nat.Prime 465781) := ⟨Elkies28.K28Q053.datum208.prime⟩
noncomputable def split : SplitData 465781 where
  t0 := Elkies28.K28Q053.datum208.translatedRoot
  t1 := Elkies28.K28Q053.datum209.translatedRoot
  t2 := Elkies28.K28Q053.datum210.translatedRoot
  exponent := Elkies28.K28Q053.datum208.exponent
  root0 := Elkies28.K28Q053.datum208.root
  root1 := Elkies28.K28Q053.datum209.root
  root2 := Elkies28.K28Q053.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38825, by decide⟩ ⟨38826, by decide⟩ ⟨38827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140135) = [(38825, 2), (38826, 2), (38827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum208 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum209 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum210 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum208 (mem194 Elkies28.K28Q053.datum208 hm0) ⟨38825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum209 (mem194 Elkies28.K28Q053.datum209 hm1) ⟨38826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum210 (mem194 Elkies28.K28Q053.datum210 hm2) ⟨38827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140135

namespace Row140136
local instance : Fact (Nat.Prime 465893) := ⟨Elkies28.K28Q053.datum213.prime⟩
noncomputable def split : SplitData 465893 where
  t0 := Elkies28.K28Q053.datum213.translatedRoot
  t1 := Elkies28.K28Q053.datum214.translatedRoot
  t2 := Elkies28.K28Q053.datum215.translatedRoot
  exponent := Elkies28.K28Q053.datum213.exponent
  root0 := Elkies28.K28Q053.datum213.root
  root1 := Elkies28.K28Q053.datum214.root
  root2 := Elkies28.K28Q053.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38830, by decide⟩ ⟨38831, by decide⟩ ⟨38832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140136) = [(38830, 2), (38831, 2), (38832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum213 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum214 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum215 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum213 (mem194 Elkies28.K28Q053.datum213 hm0) ⟨38830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum214 (mem194 Elkies28.K28Q053.datum214 hm1) ⟨38831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum215 (mem194 Elkies28.K28Q053.datum215 hm2) ⟨38832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140136

namespace Row140137
local instance : Fact (Nat.Prime 465901) := ⟨Elkies28.K28Q053.datum216.prime⟩
noncomputable def split : SplitData 465901 where
  t0 := Elkies28.K28Q053.datum216.translatedRoot
  t1 := Elkies28.K28Q053.datum217.translatedRoot
  t2 := Elkies28.K28Q053.datum218.translatedRoot
  exponent := Elkies28.K28Q053.datum216.exponent
  root0 := Elkies28.K28Q053.datum216.root
  root1 := Elkies28.K28Q053.datum217.root
  root2 := Elkies28.K28Q053.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38833, by decide⟩ ⟨38834, by decide⟩ ⟨38835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140137) = [(38833, 2), (38834, 2), (38835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum216 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum217 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum218 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum216 (mem194 Elkies28.K28Q053.datum216 hm0) ⟨38833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum217 (mem194 Elkies28.K28Q053.datum217 hm1) ⟨38834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum218 (mem194 Elkies28.K28Q053.datum218 hm2) ⟨38835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140137

namespace Row140138
local instance : Fact (Nat.Prime 466019) := ⟨Elkies28.K28Q053.datum224.prime⟩
noncomputable def split : SplitData 466019 where
  t0 := Elkies28.K28Q053.datum224.translatedRoot
  t1 := Elkies28.K28Q053.datum225.translatedRoot
  t2 := Elkies28.K28Q053.datum226.translatedRoot
  exponent := Elkies28.K28Q053.datum224.exponent
  root0 := Elkies28.K28Q053.datum224.root
  root1 := Elkies28.K28Q053.datum225.root
  root2 := Elkies28.K28Q053.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38841, by decide⟩ ⟨38842, by decide⟩ ⟨38843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140138) = [(38841, 2), (38842, 2), (38843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum224 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum225 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum226 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum224 (mem194 Elkies28.K28Q053.datum224 hm0) ⟨38841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum225 (mem194 Elkies28.K28Q053.datum225 hm1) ⟨38842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum226 (mem194 Elkies28.K28Q053.datum226 hm2) ⟨38843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140138

namespace Row140139
local instance : Fact (Nat.Prime 466087) := ⟨Elkies28.K28Q053.datum231.prime⟩
noncomputable def split : SplitData 466087 where
  t0 := Elkies28.K28Q053.datum231.translatedRoot
  t1 := Elkies28.K28Q053.datum232.translatedRoot
  t2 := Elkies28.K28Q053.datum233.translatedRoot
  exponent := Elkies28.K28Q053.datum231.exponent
  root0 := Elkies28.K28Q053.datum231.root
  root1 := Elkies28.K28Q053.datum232.root
  root2 := Elkies28.K28Q053.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38848, by decide⟩ ⟨38849, by decide⟩ ⟨38850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140139) = [(38848, 2), (38849, 2), (38850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum231 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum232 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum233 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum231 (mem194 Elkies28.K28Q053.datum231 hm0) ⟨38848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum232 (mem194 Elkies28.K28Q053.datum232 hm1) ⟨38849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum233 (mem194 Elkies28.K28Q053.datum233 hm2) ⟨38850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140139

namespace Row140140
local instance : Fact (Nat.Prime 466121) := ⟨Elkies28.K28Q053.datum234.prime⟩
noncomputable def split : SplitData 466121 where
  t0 := Elkies28.K28Q053.datum234.translatedRoot
  t1 := Elkies28.K28Q053.datum235.translatedRoot
  t2 := Elkies28.K28Q053.datum236.translatedRoot
  exponent := Elkies28.K28Q053.datum234.exponent
  root0 := Elkies28.K28Q053.datum234.root
  root1 := Elkies28.K28Q053.datum235.root
  root2 := Elkies28.K28Q053.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38851, by decide⟩ ⟨38852, by decide⟩ ⟨38853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140140) = [(38851, 2), (38852, 2), (38853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum234 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum235 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum236 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum234 (mem194 Elkies28.K28Q053.datum234 hm0) ⟨38851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum235 (mem194 Elkies28.K28Q053.datum235 hm1) ⟨38852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum236 (mem194 Elkies28.K28Q053.datum236 hm2) ⟨38853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140140

namespace Row140141
local instance : Fact (Nat.Prime 466139) := ⟨Elkies28.K28Q053.datum237.prime⟩
noncomputable def split : SplitData 466139 where
  t0 := Elkies28.K28Q053.datum237.translatedRoot
  t1 := Elkies28.K28Q053.datum238.translatedRoot
  t2 := Elkies28.K28Q053.datum239.translatedRoot
  exponent := Elkies28.K28Q053.datum237.exponent
  root0 := Elkies28.K28Q053.datum237.root
  root1 := Elkies28.K28Q053.datum238.root
  root2 := Elkies28.K28Q053.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38854, by decide⟩ ⟨38855, by decide⟩ ⟨38856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140141) = [(38854, 2), (38855, 2), (38856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum237 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum238 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum239 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum237 (mem194 Elkies28.K28Q053.datum237 hm0) ⟨38854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum238 (mem194 Elkies28.K28Q053.datum238 hm1) ⟨38855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum239 (mem194 Elkies28.K28Q053.datum239 hm2) ⟨38856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140141

namespace Row140142
local instance : Fact (Nat.Prime 466331) := ⟨Elkies28.K28Q053.datum249.prime⟩
noncomputable def split : SplitData 466331 where
  t0 := Elkies28.K28Q053.datum249.translatedRoot
  t1 := Elkies28.K28Q053.datum250.translatedRoot
  t2 := Elkies28.K28Q053.datum251.translatedRoot
  exponent := Elkies28.K28Q053.datum249.exponent
  root0 := Elkies28.K28Q053.datum249.root
  root1 := Elkies28.K28Q053.datum250.root
  root2 := Elkies28.K28Q053.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38866, by decide⟩ ⟨38867, by decide⟩ ⟨38868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140142) = [(38866, 2), (38867, 2), (38868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum249 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum250 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum251 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum249 (mem194 Elkies28.K28Q053.datum249 hm0) ⟨38866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum250 (mem194 Elkies28.K28Q053.datum250 hm1) ⟨38867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum251 (mem194 Elkies28.K28Q053.datum251 hm2) ⟨38868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140142

namespace Row140143
local instance : Fact (Nat.Prime 466537) := ⟨Elkies28.K28Q053.datum260.prime⟩
noncomputable def split : SplitData 466537 where
  t0 := Elkies28.K28Q053.datum260.translatedRoot
  t1 := Elkies28.K28Q053.datum261.translatedRoot
  t2 := Elkies28.K28Q053.datum262.translatedRoot
  exponent := Elkies28.K28Q053.datum260.exponent
  root0 := Elkies28.K28Q053.datum260.root
  root1 := Elkies28.K28Q053.datum261.root
  root2 := Elkies28.K28Q053.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38877, by decide⟩ ⟨38878, by decide⟩ ⟨38879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140143) = [(38877, 2), (38878, 2), (38879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum260 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum261 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum262 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum260 (mem194 Elkies28.K28Q053.datum260 hm0) ⟨38877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum261 (mem194 Elkies28.K28Q053.datum261 hm1) ⟨38878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum262 (mem194 Elkies28.K28Q053.datum262 hm2) ⟨38879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140143

namespace Row140144
local instance : Fact (Nat.Prime 466717) := ⟨Elkies28.K28Q053.datum270.prime⟩
noncomputable def split : SplitData 466717 where
  t0 := Elkies28.K28Q053.datum270.translatedRoot
  t1 := Elkies28.K28Q053.datum271.translatedRoot
  t2 := Elkies28.K28Q053.datum272.translatedRoot
  exponent := Elkies28.K28Q053.datum270.exponent
  root0 := Elkies28.K28Q053.datum270.root
  root1 := Elkies28.K28Q053.datum271.root
  root2 := Elkies28.K28Q053.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38887, by decide⟩ ⟨38888, by decide⟩ ⟨38889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140144) = [(38887, 2), (38888, 2), (38889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum270 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum271 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum272 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum270 (mem194 Elkies28.K28Q053.datum270 hm0) ⟨38887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum271 (mem194 Elkies28.K28Q053.datum271 hm1) ⟨38888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum272 (mem194 Elkies28.K28Q053.datum272 hm2) ⟨38889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140144

namespace Row140145
local instance : Fact (Nat.Prime 466729) := ⟨Elkies28.K28Q053.datum274.prime⟩
noncomputable def split : SplitData 466729 where
  t0 := Elkies28.K28Q053.datum274.translatedRoot
  t1 := Elkies28.K28Q053.datum275.translatedRoot
  t2 := Elkies28.K28Q053.datum276.translatedRoot
  exponent := Elkies28.K28Q053.datum274.exponent
  root0 := Elkies28.K28Q053.datum274.root
  root1 := Elkies28.K28Q053.datum275.root
  root2 := Elkies28.K28Q053.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38891, by decide⟩ ⟨38892, by decide⟩ ⟨38893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140145) = [(38891, 2), (38892, 2), (38893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum274 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum275 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum276 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum274 (mem194 Elkies28.K28Q053.datum274 hm0) ⟨38891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum275 (mem194 Elkies28.K28Q053.datum275 hm1) ⟨38892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum276 (mem194 Elkies28.K28Q053.datum276 hm2) ⟨38893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140145

namespace Row140146
local instance : Fact (Nat.Prime 466909) := ⟨Elkies28.K28Q053.datum281.prime⟩
noncomputable def split : SplitData 466909 where
  t0 := Elkies28.K28Q053.datum281.translatedRoot
  t1 := Elkies28.K28Q053.datum282.translatedRoot
  t2 := Elkies28.K28Q053.datum283.translatedRoot
  exponent := Elkies28.K28Q053.datum281.exponent
  root0 := Elkies28.K28Q053.datum281.root
  root1 := Elkies28.K28Q053.datum282.root
  root2 := Elkies28.K28Q053.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38898, by decide⟩ ⟨38899, by decide⟩ ⟨38900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140146) = [(38898, 2), (38899, 2), (38900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum281 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum282 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum283 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum281 (mem194 Elkies28.K28Q053.datum281 hm0) ⟨38898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum282 (mem194 Elkies28.K28Q053.datum282 hm1) ⟨38899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum283 (mem194 Elkies28.K28Q053.datum283 hm2) ⟨38900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140146

namespace Row140147
local instance : Fact (Nat.Prime 466957) := ⟨Elkies28.K28Q053.datum286.prime⟩
noncomputable def split : SplitData 466957 where
  t0 := Elkies28.K28Q053.datum286.translatedRoot
  t1 := Elkies28.K28Q053.datum287.translatedRoot
  t2 := Elkies28.K28Q053.datum288.translatedRoot
  exponent := Elkies28.K28Q053.datum286.exponent
  root0 := Elkies28.K28Q053.datum286.root
  root1 := Elkies28.K28Q053.datum287.root
  root2 := Elkies28.K28Q053.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨38903, by decide⟩ ⟨38904, by decide⟩ ⟨38905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140147) = [(38903, 2), (38904, 2), (38905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum286 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum287 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q053.datum288 ∈ Elkies28.K28C194.rawData := by simp [Elkies28.K28C194.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q053.datum286 (mem194 Elkies28.K28Q053.datum286 hm0) ⟨38903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum287 (mem194 Elkies28.K28Q053.datum287 hm1) ⟨38904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q053.datum288 (mem194 Elkies28.K28Q053.datum288 hm2) ⟨38905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140147

def part000 : List (Fin 149155) := [rowFin 140048, rowFin 140049, rowFin 140050, rowFin 140051, rowFin 140052, rowFin 140053, rowFin 140054, rowFin 140055, rowFin 140056, rowFin 140057]

def part001 : List (Fin 149155) := [rowFin 140058, rowFin 140059, rowFin 140060, rowFin 140061, rowFin 140062, rowFin 140063, rowFin 140064, rowFin 140065, rowFin 140066, rowFin 140067]

def part002 : List (Fin 149155) := [rowFin 140068, rowFin 140069, rowFin 140070, rowFin 140071, rowFin 140072, rowFin 140073, rowFin 140074, rowFin 140075, rowFin 140076, rowFin 140077]

def part003 : List (Fin 149155) := [rowFin 140078, rowFin 140079, rowFin 140080, rowFin 140081, rowFin 140082, rowFin 140083, rowFin 140084, rowFin 140085, rowFin 140086, rowFin 140087]

def part004 : List (Fin 149155) := [rowFin 140088, rowFin 140089, rowFin 140090, rowFin 140091, rowFin 140092, rowFin 140093, rowFin 140094, rowFin 140095, rowFin 140096, rowFin 140097]

def part005 : List (Fin 149155) := [rowFin 140098, rowFin 140099, rowFin 140100, rowFin 140101, rowFin 140102, rowFin 140103, rowFin 140104, rowFin 140105, rowFin 140106, rowFin 140107]

def part006 : List (Fin 149155) := [rowFin 140108, rowFin 140109, rowFin 140110, rowFin 140111, rowFin 140112, rowFin 140113, rowFin 140114, rowFin 140115, rowFin 140116, rowFin 140117]

def part007 : List (Fin 149155) := [rowFin 140118, rowFin 140119, rowFin 140120, rowFin 140121, rowFin 140122, rowFin 140123, rowFin 140124, rowFin 140125, rowFin 140126, rowFin 140127]

def part008 : List (Fin 149155) := [rowFin 140128, rowFin 140129, rowFin 140130, rowFin 140131, rowFin 140132, rowFin 140133, rowFin 140134, rowFin 140135, rowFin 140136, rowFin 140137]

def part009 : List (Fin 149155) := [rowFin 140138, rowFin 140139, rowFin 140140, rowFin 140141, rowFin 140142, rowFin 140143, rowFin 140144, rowFin 140145, rowFin 140146, rowFin 140147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140048.done (And.intro Row140049.done (And.intro Row140050.done (And.intro Row140051.done (And.intro Row140052.done (And.intro Row140053.done (And.intro Row140054.done (And.intro Row140055.done (And.intro Row140056.done (Row140057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140058.done (And.intro Row140059.done (And.intro Row140060.done (And.intro Row140061.done (And.intro Row140062.done (And.intro Row140063.done (And.intro Row140064.done (And.intro Row140065.done (And.intro Row140066.done (Row140067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140068.done (And.intro Row140069.done (And.intro Row140070.done (And.intro Row140071.done (And.intro Row140072.done (And.intro Row140073.done (And.intro Row140074.done (And.intro Row140075.done (And.intro Row140076.done (Row140077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140078.done (And.intro Row140079.done (And.intro Row140080.done (And.intro Row140081.done (And.intro Row140082.done (And.intro Row140083.done (And.intro Row140084.done (And.intro Row140085.done (And.intro Row140086.done (Row140087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140088.done (And.intro Row140089.done (And.intro Row140090.done (And.intro Row140091.done (And.intro Row140092.done (And.intro Row140093.done (And.intro Row140094.done (And.intro Row140095.done (And.intro Row140096.done (Row140097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140098.done (And.intro Row140099.done (And.intro Row140100.done (And.intro Row140101.done (And.intro Row140102.done (And.intro Row140103.done (And.intro Row140104.done (And.intro Row140105.done (And.intro Row140106.done (Row140107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140108.done (And.intro Row140109.done (And.intro Row140110.done (And.intro Row140111.done (And.intro Row140112.done (And.intro Row140113.done (And.intro Row140114.done (And.intro Row140115.done (And.intro Row140116.done (Row140117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140118.done (And.intro Row140119.done (And.intro Row140120.done (And.intro Row140121.done (And.intro Row140122.done (And.intro Row140123.done (And.intro Row140124.done (And.intro Row140125.done (And.intro Row140126.done (Row140127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140128.done (And.intro Row140129.done (And.intro Row140130.done (And.intro Row140131.done (And.intro Row140132.done (And.intro Row140133.done (And.intro Row140134.done (And.intro Row140135.done (And.intro Row140136.done (Row140137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140138.done (And.intro Row140139.done (And.intro Row140140.done (And.intro Row140141.done (And.intro Row140142.done (And.intro Row140143.done (And.intro Row140144.done (And.intro Row140145.done (And.intro Row140146.done (Row140147.done)))))))))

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
end Elkies28.ScalarShards.G065
