import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q025
import roots.K28Q026

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G047
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem137 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C137.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))

private lemma mem138 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C138.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem139 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C139.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem140 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C140.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N017.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

namespace Row138248
local instance : Fact (Nat.Prime 318671) := ⟨Elkies28.K28Q025.datum099.prime⟩
noncomputable def split : SplitData 318671 where
  t0 := Elkies28.K28Q025.datum099.translatedRoot
  t1 := Elkies28.K28Q025.datum100.translatedRoot
  t2 := Elkies28.K28Q025.datum101.translatedRoot
  exponent := Elkies28.K28Q025.datum099.exponent
  root0 := Elkies28.K28Q025.datum099.root
  root1 := Elkies28.K28Q025.datum100.root
  root2 := Elkies28.K28Q025.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27516, by decide⟩ ⟨27517, by decide⟩ ⟨27518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138248) = [(27516, 2), (27517, 2), (27518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum099 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum100 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum101 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum099 (mem137 Elkies28.K28Q025.datum099 hm0) ⟨27516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum100 (mem137 Elkies28.K28Q025.datum100 hm1) ⟨27517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum101 (mem137 Elkies28.K28Q025.datum101 hm2) ⟨27518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138248

namespace Row138249
local instance : Fact (Nat.Prime 318677) := ⟨Elkies28.K28Q025.datum102.prime⟩
noncomputable def split : SplitData 318677 where
  t0 := Elkies28.K28Q025.datum102.translatedRoot
  t1 := Elkies28.K28Q025.datum103.translatedRoot
  t2 := Elkies28.K28Q025.datum104.translatedRoot
  exponent := Elkies28.K28Q025.datum102.exponent
  root0 := Elkies28.K28Q025.datum102.root
  root1 := Elkies28.K28Q025.datum103.root
  root2 := Elkies28.K28Q025.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27519, by decide⟩ ⟨27520, by decide⟩ ⟨27521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138249) = [(27519, 2), (27520, 2), (27521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum102 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum103 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum104 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum102 (mem137 Elkies28.K28Q025.datum102 hm0) ⟨27519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum103 (mem137 Elkies28.K28Q025.datum103 hm1) ⟨27520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum104 (mem137 Elkies28.K28Q025.datum104 hm2) ⟨27521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138249

namespace Row138250
local instance : Fact (Nat.Prime 318749) := ⟨Elkies28.K28Q025.datum109.prime⟩
noncomputable def split : SplitData 318749 where
  t0 := Elkies28.K28Q025.datum109.translatedRoot
  t1 := Elkies28.K28Q025.datum110.translatedRoot
  t2 := Elkies28.K28Q025.datum111.translatedRoot
  exponent := Elkies28.K28Q025.datum109.exponent
  root0 := Elkies28.K28Q025.datum109.root
  root1 := Elkies28.K28Q025.datum110.root
  root2 := Elkies28.K28Q025.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27526, by decide⟩ ⟨27527, by decide⟩ ⟨27528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138250) = [(27526, 2), (27527, 2), (27528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum109 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum110 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum111 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum109 (mem137 Elkies28.K28Q025.datum109 hm0) ⟨27526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum110 (mem137 Elkies28.K28Q025.datum110 hm1) ⟨27527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum111 (mem137 Elkies28.K28Q025.datum111 hm2) ⟨27528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138250

namespace Row138251
local instance : Fact (Nat.Prime 318809) := ⟨Elkies28.K28Q025.datum114.prime⟩
noncomputable def split : SplitData 318809 where
  t0 := Elkies28.K28Q025.datum114.translatedRoot
  t1 := Elkies28.K28Q025.datum115.translatedRoot
  t2 := Elkies28.K28Q025.datum116.translatedRoot
  exponent := Elkies28.K28Q025.datum114.exponent
  root0 := Elkies28.K28Q025.datum114.root
  root1 := Elkies28.K28Q025.datum115.root
  root2 := Elkies28.K28Q025.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27531, by decide⟩ ⟨27532, by decide⟩ ⟨27533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138251) = [(27531, 2), (27532, 2), (27533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum114 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum115 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum116 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum114 (mem137 Elkies28.K28Q025.datum114 hm0) ⟨27531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum115 (mem137 Elkies28.K28Q025.datum115 hm1) ⟨27532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum116 (mem137 Elkies28.K28Q025.datum116 hm2) ⟨27533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138251

namespace Row138252
local instance : Fact (Nat.Prime 318811) := ⟨Elkies28.K28Q025.datum117.prime⟩
noncomputable def split : SplitData 318811 where
  t0 := Elkies28.K28Q025.datum117.translatedRoot
  t1 := Elkies28.K28Q025.datum118.translatedRoot
  t2 := Elkies28.K28Q025.datum119.translatedRoot
  exponent := Elkies28.K28Q025.datum117.exponent
  root0 := Elkies28.K28Q025.datum117.root
  root1 := Elkies28.K28Q025.datum118.root
  root2 := Elkies28.K28Q025.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27534, by decide⟩ ⟨27535, by decide⟩ ⟨27536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138252) = [(27534, 2), (27535, 2), (27536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum117 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum118 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum119 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum117 (mem137 Elkies28.K28Q025.datum117 hm0) ⟨27534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum118 (mem137 Elkies28.K28Q025.datum118 hm1) ⟨27535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum119 (mem137 Elkies28.K28Q025.datum119 hm2) ⟨27536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138252

namespace Row138253
local instance : Fact (Nat.Prime 318823) := ⟨Elkies28.K28Q025.datum121.prime⟩
noncomputable def split : SplitData 318823 where
  t0 := Elkies28.K28Q025.datum121.translatedRoot
  t1 := Elkies28.K28Q025.datum122.translatedRoot
  t2 := Elkies28.K28Q025.datum123.translatedRoot
  exponent := Elkies28.K28Q025.datum121.exponent
  root0 := Elkies28.K28Q025.datum121.root
  root1 := Elkies28.K28Q025.datum122.root
  root2 := Elkies28.K28Q025.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27538, by decide⟩ ⟨27539, by decide⟩ ⟨27540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138253) = [(27538, 2), (27539, 2), (27540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum121 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum122 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum123 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum121 (mem137 Elkies28.K28Q025.datum121 hm0) ⟨27538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum122 (mem137 Elkies28.K28Q025.datum122 hm1) ⟨27539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum123 (mem137 Elkies28.K28Q025.datum123 hm2) ⟨27540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138253

namespace Row138254
local instance : Fact (Nat.Prime 319093) := ⟨Elkies28.K28Q025.datum133.prime⟩
noncomputable def split : SplitData 319093 where
  t0 := Elkies28.K28Q025.datum133.translatedRoot
  t1 := Elkies28.K28Q025.datum134.translatedRoot
  t2 := Elkies28.K28Q025.datum135.translatedRoot
  exponent := Elkies28.K28Q025.datum133.exponent
  root0 := Elkies28.K28Q025.datum133.root
  root1 := Elkies28.K28Q025.datum134.root
  root2 := Elkies28.K28Q025.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27550, by decide⟩ ⟨27551, by decide⟩ ⟨27552, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138254) = [(27550, 2), (27551, 2), (27552, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum133 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum134 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum135 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum133 (mem137 Elkies28.K28Q025.datum133 hm0) ⟨27550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum134 (mem137 Elkies28.K28Q025.datum134 hm1) ⟨27551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum135 (mem137 Elkies28.K28Q025.datum135 hm2) ⟨27552, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138254

namespace Row138255
local instance : Fact (Nat.Prime 319127) := ⟨Elkies28.K28Q025.datum136.prime⟩
noncomputable def split : SplitData 319127 where
  t0 := Elkies28.K28Q025.datum136.translatedRoot
  t1 := Elkies28.K28Q025.datum137.translatedRoot
  t2 := Elkies28.K28Q025.datum138.translatedRoot
  exponent := Elkies28.K28Q025.datum136.exponent
  root0 := Elkies28.K28Q025.datum136.root
  root1 := Elkies28.K28Q025.datum137.root
  root2 := Elkies28.K28Q025.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27553, by decide⟩ ⟨27554, by decide⟩ ⟨27555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138255) = [(27553, 2), (27554, 2), (27555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum136 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum137 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum138 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum136 (mem137 Elkies28.K28Q025.datum136 hm0) ⟨27553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum137 (mem137 Elkies28.K28Q025.datum137 hm1) ⟨27554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum138 (mem137 Elkies28.K28Q025.datum138 hm2) ⟨27555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138255

namespace Row138256
local instance : Fact (Nat.Prime 319129) := ⟨Elkies28.K28Q025.datum139.prime⟩
noncomputable def split : SplitData 319129 where
  t0 := Elkies28.K28Q025.datum139.translatedRoot
  t1 := Elkies28.K28Q025.datum140.translatedRoot
  t2 := Elkies28.K28Q025.datum141.translatedRoot
  exponent := Elkies28.K28Q025.datum139.exponent
  root0 := Elkies28.K28Q025.datum139.root
  root1 := Elkies28.K28Q025.datum140.root
  root2 := Elkies28.K28Q025.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27556, by decide⟩ ⟨27557, by decide⟩ ⟨27558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138256) = [(27556, 2), (27557, 2), (27558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum139 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum140 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum141 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum139 (mem137 Elkies28.K28Q025.datum139 hm0) ⟨27556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum140 (mem137 Elkies28.K28Q025.datum140 hm1) ⟨27557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum141 (mem137 Elkies28.K28Q025.datum141 hm2) ⟨27558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138256

namespace Row138257
local instance : Fact (Nat.Prime 319147) := ⟨Elkies28.K28Q025.datum142.prime⟩
noncomputable def split : SplitData 319147 where
  t0 := Elkies28.K28Q025.datum142.translatedRoot
  t1 := Elkies28.K28Q025.datum143.translatedRoot
  t2 := Elkies28.K28Q025.datum144.translatedRoot
  exponent := Elkies28.K28Q025.datum142.exponent
  root0 := Elkies28.K28Q025.datum142.root
  root1 := Elkies28.K28Q025.datum143.root
  root2 := Elkies28.K28Q025.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27559, by decide⟩ ⟨27560, by decide⟩ ⟨27561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138257) = [(27559, 2), (27560, 2), (27561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum142 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum143 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum144 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum142 (mem137 Elkies28.K28Q025.datum142 hm0) ⟨27559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum143 (mem137 Elkies28.K28Q025.datum143 hm1) ⟨27560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum144 (mem137 Elkies28.K28Q025.datum144 hm2) ⟨27561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138257

namespace Row138258
local instance : Fact (Nat.Prime 319201) := ⟨Elkies28.K28Q025.datum146.prime⟩
noncomputable def split : SplitData 319201 where
  t0 := Elkies28.K28Q025.datum146.translatedRoot
  t1 := Elkies28.K28Q025.datum147.translatedRoot
  t2 := Elkies28.K28Q025.datum148.translatedRoot
  exponent := Elkies28.K28Q025.datum146.exponent
  root0 := Elkies28.K28Q025.datum146.root
  root1 := Elkies28.K28Q025.datum147.root
  root2 := Elkies28.K28Q025.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27563, by decide⟩ ⟨27564, by decide⟩ ⟨27565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138258) = [(27563, 2), (27564, 2), (27565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum146 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum147 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum148 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum146 (mem137 Elkies28.K28Q025.datum146 hm0) ⟨27563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum147 (mem137 Elkies28.K28Q025.datum147 hm1) ⟨27564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum148 (mem137 Elkies28.K28Q025.datum148 hm2) ⟨27565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138258

namespace Row138259
local instance : Fact (Nat.Prime 319313) := ⟨Elkies28.K28Q025.datum152.prime⟩
noncomputable def split : SplitData 319313 where
  t0 := Elkies28.K28Q025.datum152.translatedRoot
  t1 := Elkies28.K28Q025.datum153.translatedRoot
  t2 := Elkies28.K28Q025.datum154.translatedRoot
  exponent := Elkies28.K28Q025.datum152.exponent
  root0 := Elkies28.K28Q025.datum152.root
  root1 := Elkies28.K28Q025.datum153.root
  root2 := Elkies28.K28Q025.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27569, by decide⟩ ⟨27570, by decide⟩ ⟨27571, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138259) = [(27569, 2), (27570, 2), (27571, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum152 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum153 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum154 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum152 (mem137 Elkies28.K28Q025.datum152 hm0) ⟨27569, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum153 (mem137 Elkies28.K28Q025.datum153 hm1) ⟨27570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum154 (mem137 Elkies28.K28Q025.datum154 hm2) ⟨27571, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138259

namespace Row138260
local instance : Fact (Nat.Prime 319343) := ⟨Elkies28.K28Q025.datum156.prime⟩
noncomputable def split : SplitData 319343 where
  t0 := Elkies28.K28Q025.datum156.translatedRoot
  t1 := Elkies28.K28Q025.datum157.translatedRoot
  t2 := Elkies28.K28Q025.datum158.translatedRoot
  exponent := Elkies28.K28Q025.datum156.exponent
  root0 := Elkies28.K28Q025.datum156.root
  root1 := Elkies28.K28Q025.datum157.root
  root2 := Elkies28.K28Q025.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27573, by decide⟩ ⟨27574, by decide⟩ ⟨27575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138260) = [(27573, 2), (27574, 2), (27575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum156 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum157 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum158 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum156 (mem137 Elkies28.K28Q025.datum156 hm0) ⟨27573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum157 (mem137 Elkies28.K28Q025.datum157 hm1) ⟨27574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum158 (mem137 Elkies28.K28Q025.datum158 hm2) ⟨27575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138260

namespace Row138261
local instance : Fact (Nat.Prime 319433) := ⟨Elkies28.K28Q025.datum163.prime⟩
noncomputable def split : SplitData 319433 where
  t0 := Elkies28.K28Q025.datum163.translatedRoot
  t1 := Elkies28.K28Q025.datum164.translatedRoot
  t2 := Elkies28.K28Q025.datum165.translatedRoot
  exponent := Elkies28.K28Q025.datum163.exponent
  root0 := Elkies28.K28Q025.datum163.root
  root1 := Elkies28.K28Q025.datum164.root
  root2 := Elkies28.K28Q025.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27580, by decide⟩ ⟨27581, by decide⟩ ⟨27582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138261) = [(27580, 2), (27581, 2), (27582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum163 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum164 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum165 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum163 (mem137 Elkies28.K28Q025.datum163 hm0) ⟨27580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum164 (mem137 Elkies28.K28Q025.datum164 hm1) ⟨27581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum165 (mem137 Elkies28.K28Q025.datum165 hm2) ⟨27582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138261

namespace Row138262
local instance : Fact (Nat.Prime 319439) := ⟨Elkies28.K28Q025.datum166.prime⟩
noncomputable def split : SplitData 319439 where
  t0 := Elkies28.K28Q025.datum166.translatedRoot
  t1 := Elkies28.K28Q025.datum167.translatedRoot
  t2 := Elkies28.K28Q025.datum168.translatedRoot
  exponent := Elkies28.K28Q025.datum166.exponent
  root0 := Elkies28.K28Q025.datum166.root
  root1 := Elkies28.K28Q025.datum167.root
  root2 := Elkies28.K28Q025.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27583, by decide⟩ ⟨27584, by decide⟩ ⟨27585, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138262) = [(27583, 2), (27584, 2), (27585, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum166 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum167 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum168 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum166 (mem137 Elkies28.K28Q025.datum166 hm0) ⟨27583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum167 (mem137 Elkies28.K28Q025.datum167 hm1) ⟨27584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum168 (mem137 Elkies28.K28Q025.datum168 hm2) ⟨27585, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138262

namespace Row138263
local instance : Fact (Nat.Prime 319681) := ⟨Elkies28.K28Q025.datum179.prime⟩
noncomputable def split : SplitData 319681 where
  t0 := Elkies28.K28Q025.datum179.translatedRoot
  t1 := Elkies28.K28Q025.datum180.translatedRoot
  t2 := Elkies28.K28Q025.datum181.translatedRoot
  exponent := Elkies28.K28Q025.datum179.exponent
  root0 := Elkies28.K28Q025.datum179.root
  root1 := Elkies28.K28Q025.datum180.root
  root2 := Elkies28.K28Q025.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27596, by decide⟩ ⟨27597, by decide⟩ ⟨27598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138263) = [(27596, 2), (27597, 2), (27598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum179 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum180 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum181 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum179 (mem137 Elkies28.K28Q025.datum179 hm0) ⟨27596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum180 (mem137 Elkies28.K28Q025.datum180 hm1) ⟨27597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum181 (mem137 Elkies28.K28Q025.datum181 hm2) ⟨27598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138263

namespace Row138264
local instance : Fact (Nat.Prime 319687) := ⟨Elkies28.K28Q025.datum182.prime⟩
noncomputable def split : SplitData 319687 where
  t0 := Elkies28.K28Q025.datum182.translatedRoot
  t1 := Elkies28.K28Q025.datum183.translatedRoot
  t2 := Elkies28.K28Q025.datum184.translatedRoot
  exponent := Elkies28.K28Q025.datum182.exponent
  root0 := Elkies28.K28Q025.datum182.root
  root1 := Elkies28.K28Q025.datum183.root
  root2 := Elkies28.K28Q025.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27599, by decide⟩ ⟨27600, by decide⟩ ⟨27601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138264) = [(27599, 2), (27600, 2), (27601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum182 ∈ Elkies28.K28C137.rawData := by simp [Elkies28.K28C137.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum183 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum184 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum182 (mem137 Elkies28.K28Q025.datum182 hm0) ⟨27599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum183 (mem138 Elkies28.K28Q025.datum183 hm1) ⟨27600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum184 (mem138 Elkies28.K28Q025.datum184 hm2) ⟨27601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138264

namespace Row138265
local instance : Fact (Nat.Prime 319729) := ⟨Elkies28.K28Q025.datum187.prime⟩
noncomputable def split : SplitData 319729 where
  t0 := Elkies28.K28Q025.datum187.translatedRoot
  t1 := Elkies28.K28Q025.datum188.translatedRoot
  t2 := Elkies28.K28Q025.datum189.translatedRoot
  exponent := Elkies28.K28Q025.datum187.exponent
  root0 := Elkies28.K28Q025.datum187.root
  root1 := Elkies28.K28Q025.datum188.root
  root2 := Elkies28.K28Q025.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27604, by decide⟩ ⟨27605, by decide⟩ ⟨27606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138265) = [(27604, 2), (27605, 2), (27606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum187 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum188 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum189 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum187 (mem138 Elkies28.K28Q025.datum187 hm0) ⟨27604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum188 (mem138 Elkies28.K28Q025.datum188 hm1) ⟨27605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum189 (mem138 Elkies28.K28Q025.datum189 hm2) ⟨27606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138265

namespace Row138266
local instance : Fact (Nat.Prime 319897) := ⟨Elkies28.K28Q025.datum196.prime⟩
noncomputable def split : SplitData 319897 where
  t0 := Elkies28.K28Q025.datum196.translatedRoot
  t1 := Elkies28.K28Q025.datum197.translatedRoot
  t2 := Elkies28.K28Q025.datum198.translatedRoot
  exponent := Elkies28.K28Q025.datum196.exponent
  root0 := Elkies28.K28Q025.datum196.root
  root1 := Elkies28.K28Q025.datum197.root
  root2 := Elkies28.K28Q025.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27613, by decide⟩ ⟨27614, by decide⟩ ⟨27615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138266) = [(27613, 2), (27614, 2), (27615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum196 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum197 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum198 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum196 (mem138 Elkies28.K28Q025.datum196 hm0) ⟨27613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum197 (mem138 Elkies28.K28Q025.datum197 hm1) ⟨27614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum198 (mem138 Elkies28.K28Q025.datum198 hm2) ⟨27615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138266

namespace Row138267
local instance : Fact (Nat.Prime 319919) := ⟨Elkies28.K28Q025.datum200.prime⟩
noncomputable def split : SplitData 319919 where
  t0 := Elkies28.K28Q025.datum200.translatedRoot
  t1 := Elkies28.K28Q025.datum201.translatedRoot
  t2 := Elkies28.K28Q025.datum202.translatedRoot
  exponent := Elkies28.K28Q025.datum200.exponent
  root0 := Elkies28.K28Q025.datum200.root
  root1 := Elkies28.K28Q025.datum201.root
  root2 := Elkies28.K28Q025.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27617, by decide⟩ ⟨27618, by decide⟩ ⟨27619, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138267) = [(27617, 2), (27618, 2), (27619, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum200 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum201 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum202 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum200 (mem138 Elkies28.K28Q025.datum200 hm0) ⟨27617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum201 (mem138 Elkies28.K28Q025.datum201 hm1) ⟨27618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum202 (mem138 Elkies28.K28Q025.datum202 hm2) ⟨27619, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138267

namespace Row138268
local instance : Fact (Nat.Prime 319937) := ⟨Elkies28.K28Q025.datum204.prime⟩
noncomputable def split : SplitData 319937 where
  t0 := Elkies28.K28Q025.datum204.translatedRoot
  t1 := Elkies28.K28Q025.datum205.translatedRoot
  t2 := Elkies28.K28Q025.datum206.translatedRoot
  exponent := Elkies28.K28Q025.datum204.exponent
  root0 := Elkies28.K28Q025.datum204.root
  root1 := Elkies28.K28Q025.datum205.root
  root2 := Elkies28.K28Q025.datum206.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27621, by decide⟩ ⟨27622, by decide⟩ ⟨27623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138268) = [(27621, 2), (27622, 2), (27623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum204 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum205 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum206 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum204 (mem138 Elkies28.K28Q025.datum204 hm0) ⟨27621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum205 (mem138 Elkies28.K28Q025.datum205 hm1) ⟨27622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum206 (mem138 Elkies28.K28Q025.datum206 hm2) ⟨27623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138268

namespace Row138269
local instance : Fact (Nat.Prime 319967) := ⟨Elkies28.K28Q025.datum207.prime⟩
noncomputable def split : SplitData 319967 where
  t0 := Elkies28.K28Q025.datum207.translatedRoot
  t1 := Elkies28.K28Q025.datum208.translatedRoot
  t2 := Elkies28.K28Q025.datum209.translatedRoot
  exponent := Elkies28.K28Q025.datum207.exponent
  root0 := Elkies28.K28Q025.datum207.root
  root1 := Elkies28.K28Q025.datum208.root
  root2 := Elkies28.K28Q025.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27624, by decide⟩ ⟨27625, by decide⟩ ⟨27626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138269) = [(27624, 2), (27625, 2), (27626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum207 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum208 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum209 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum207 (mem138 Elkies28.K28Q025.datum207 hm0) ⟨27624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum208 (mem138 Elkies28.K28Q025.datum208 hm1) ⟨27625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum209 (mem138 Elkies28.K28Q025.datum209 hm2) ⟨27626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138269

namespace Row138270
local instance : Fact (Nat.Prime 319993) := ⟨Elkies28.K28Q025.datum211.prime⟩
noncomputable def split : SplitData 319993 where
  t0 := Elkies28.K28Q025.datum211.translatedRoot
  t1 := Elkies28.K28Q025.datum212.translatedRoot
  t2 := Elkies28.K28Q025.datum213.translatedRoot
  exponent := Elkies28.K28Q025.datum211.exponent
  root0 := Elkies28.K28Q025.datum211.root
  root1 := Elkies28.K28Q025.datum212.root
  root2 := Elkies28.K28Q025.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27628, by decide⟩ ⟨27629, by decide⟩ ⟨27630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138270) = [(27628, 2), (27629, 2), (27630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum211 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum212 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum213 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum211 (mem138 Elkies28.K28Q025.datum211 hm0) ⟨27628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum212 (mem138 Elkies28.K28Q025.datum212 hm1) ⟨27629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum213 (mem138 Elkies28.K28Q025.datum213 hm2) ⟨27630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138270

namespace Row138271
local instance : Fact (Nat.Prime 320081) := ⟨Elkies28.K28Q025.datum218.prime⟩
noncomputable def split : SplitData 320081 where
  t0 := Elkies28.K28Q025.datum218.translatedRoot
  t1 := Elkies28.K28Q025.datum219.translatedRoot
  t2 := Elkies28.K28Q025.datum220.translatedRoot
  exponent := Elkies28.K28Q025.datum218.exponent
  root0 := Elkies28.K28Q025.datum218.root
  root1 := Elkies28.K28Q025.datum219.root
  root2 := Elkies28.K28Q025.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27635, by decide⟩ ⟨27636, by decide⟩ ⟨27637, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138271) = [(27635, 2), (27636, 2), (27637, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum218 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum219 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum220 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum218 (mem138 Elkies28.K28Q025.datum218 hm0) ⟨27635, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum219 (mem138 Elkies28.K28Q025.datum219 hm1) ⟨27636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum220 (mem138 Elkies28.K28Q025.datum220 hm2) ⟨27637, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138271

namespace Row138272
local instance : Fact (Nat.Prime 320083) := ⟨Elkies28.K28Q025.datum221.prime⟩
noncomputable def split : SplitData 320083 where
  t0 := Elkies28.K28Q025.datum221.translatedRoot
  t1 := Elkies28.K28Q025.datum222.translatedRoot
  t2 := Elkies28.K28Q025.datum223.translatedRoot
  exponent := Elkies28.K28Q025.datum221.exponent
  root0 := Elkies28.K28Q025.datum221.root
  root1 := Elkies28.K28Q025.datum222.root
  root2 := Elkies28.K28Q025.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27638, by decide⟩ ⟨27639, by decide⟩ ⟨27640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138272) = [(27638, 2), (27639, 2), (27640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum221 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum222 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum223 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum221 (mem138 Elkies28.K28Q025.datum221 hm0) ⟨27638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum222 (mem138 Elkies28.K28Q025.datum222 hm1) ⟨27639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum223 (mem138 Elkies28.K28Q025.datum223 hm2) ⟨27640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138272

namespace Row138273
local instance : Fact (Nat.Prime 320101) := ⟨Elkies28.K28Q025.datum224.prime⟩
noncomputable def split : SplitData 320101 where
  t0 := Elkies28.K28Q025.datum224.translatedRoot
  t1 := Elkies28.K28Q025.datum225.translatedRoot
  t2 := Elkies28.K28Q025.datum226.translatedRoot
  exponent := Elkies28.K28Q025.datum224.exponent
  root0 := Elkies28.K28Q025.datum224.root
  root1 := Elkies28.K28Q025.datum225.root
  root2 := Elkies28.K28Q025.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27641, by decide⟩ ⟨27642, by decide⟩ ⟨27643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138273) = [(27641, 2), (27642, 2), (27643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum224 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum225 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum226 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum224 (mem138 Elkies28.K28Q025.datum224 hm0) ⟨27641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum225 (mem138 Elkies28.K28Q025.datum225 hm1) ⟨27642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum226 (mem138 Elkies28.K28Q025.datum226 hm2) ⟨27643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138273

namespace Row138274
local instance : Fact (Nat.Prime 320149) := ⟨Elkies28.K28Q025.datum229.prime⟩
noncomputable def split : SplitData 320149 where
  t0 := Elkies28.K28Q025.datum229.translatedRoot
  t1 := Elkies28.K28Q025.datum230.translatedRoot
  t2 := Elkies28.K28Q025.datum231.translatedRoot
  exponent := Elkies28.K28Q025.datum229.exponent
  root0 := Elkies28.K28Q025.datum229.root
  root1 := Elkies28.K28Q025.datum230.root
  root2 := Elkies28.K28Q025.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27646, by decide⟩ ⟨27647, by decide⟩ ⟨27648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138274) = [(27646, 2), (27647, 2), (27648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum229 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum230 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum231 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum229 (mem138 Elkies28.K28Q025.datum229 hm0) ⟨27646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum230 (mem138 Elkies28.K28Q025.datum230 hm1) ⟨27647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum231 (mem138 Elkies28.K28Q025.datum231 hm2) ⟨27648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138274

namespace Row138275
local instance : Fact (Nat.Prime 320213) := ⟨Elkies28.K28Q025.datum235.prime⟩
noncomputable def split : SplitData 320213 where
  t0 := Elkies28.K28Q025.datum235.translatedRoot
  t1 := Elkies28.K28Q025.datum236.translatedRoot
  t2 := Elkies28.K28Q025.datum237.translatedRoot
  exponent := Elkies28.K28Q025.datum235.exponent
  root0 := Elkies28.K28Q025.datum235.root
  root1 := Elkies28.K28Q025.datum236.root
  root2 := Elkies28.K28Q025.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27652, by decide⟩ ⟨27653, by decide⟩ ⟨27654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138275) = [(27652, 2), (27653, 2), (27654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum235 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum236 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum237 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum235 (mem138 Elkies28.K28Q025.datum235 hm0) ⟨27652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum236 (mem138 Elkies28.K28Q025.datum236 hm1) ⟨27653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum237 (mem138 Elkies28.K28Q025.datum237 hm2) ⟨27654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138275

namespace Row138276
local instance : Fact (Nat.Prime 320237) := ⟨Elkies28.K28Q025.datum239.prime⟩
noncomputable def split : SplitData 320237 where
  t0 := Elkies28.K28Q025.datum239.translatedRoot
  t1 := Elkies28.K28Q025.datum240.translatedRoot
  t2 := Elkies28.K28Q025.datum241.translatedRoot
  exponent := Elkies28.K28Q025.datum239.exponent
  root0 := Elkies28.K28Q025.datum239.root
  root1 := Elkies28.K28Q025.datum240.root
  root2 := Elkies28.K28Q025.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27656, by decide⟩ ⟨27657, by decide⟩ ⟨27658, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138276) = [(27656, 2), (27657, 2), (27658, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum239 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum240 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum241 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum239 (mem138 Elkies28.K28Q025.datum239 hm0) ⟨27656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum240 (mem138 Elkies28.K28Q025.datum240 hm1) ⟨27657, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum241 (mem138 Elkies28.K28Q025.datum241 hm2) ⟨27658, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138276

namespace Row138277
local instance : Fact (Nat.Prime 320267) := ⟨Elkies28.K28Q025.datum243.prime⟩
noncomputable def split : SplitData 320267 where
  t0 := Elkies28.K28Q025.datum243.translatedRoot
  t1 := Elkies28.K28Q025.datum244.translatedRoot
  t2 := Elkies28.K28Q025.datum245.translatedRoot
  exponent := Elkies28.K28Q025.datum243.exponent
  root0 := Elkies28.K28Q025.datum243.root
  root1 := Elkies28.K28Q025.datum244.root
  root2 := Elkies28.K28Q025.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27660, by decide⟩ ⟨27661, by decide⟩ ⟨27662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138277) = [(27660, 2), (27661, 2), (27662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum243 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum244 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum245 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum243 (mem138 Elkies28.K28Q025.datum243 hm0) ⟨27660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum244 (mem138 Elkies28.K28Q025.datum244 hm1) ⟨27661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum245 (mem138 Elkies28.K28Q025.datum245 hm2) ⟨27662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138277

namespace Row138278
local instance : Fact (Nat.Prime 320533) := ⟨Elkies28.K28Q025.datum257.prime⟩
noncomputable def split : SplitData 320533 where
  t0 := Elkies28.K28Q025.datum257.translatedRoot
  t1 := Elkies28.K28Q025.datum258.translatedRoot
  t2 := Elkies28.K28Q025.datum259.translatedRoot
  exponent := Elkies28.K28Q025.datum257.exponent
  root0 := Elkies28.K28Q025.datum257.root
  root1 := Elkies28.K28Q025.datum258.root
  root2 := Elkies28.K28Q025.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27674, by decide⟩ ⟨27675, by decide⟩ ⟨27676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138278) = [(27674, 2), (27675, 2), (27676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum257 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum258 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum259 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum257 (mem138 Elkies28.K28Q025.datum257 hm0) ⟨27674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum258 (mem138 Elkies28.K28Q025.datum258 hm1) ⟨27675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum259 (mem138 Elkies28.K28Q025.datum259 hm2) ⟨27676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138278

namespace Row138279
local instance : Fact (Nat.Prime 320687) := ⟨Elkies28.K28Q025.datum269.prime⟩
noncomputable def split : SplitData 320687 where
  t0 := Elkies28.K28Q025.datum269.translatedRoot
  t1 := Elkies28.K28Q025.datum270.translatedRoot
  t2 := Elkies28.K28Q025.datum271.translatedRoot
  exponent := Elkies28.K28Q025.datum269.exponent
  root0 := Elkies28.K28Q025.datum269.root
  root1 := Elkies28.K28Q025.datum270.root
  root2 := Elkies28.K28Q025.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27686, by decide⟩ ⟨27687, by decide⟩ ⟨27688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138279) = [(27686, 2), (27687, 2), (27688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum269 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum270 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum271 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum269 (mem138 Elkies28.K28Q025.datum269 hm0) ⟨27686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum270 (mem138 Elkies28.K28Q025.datum270 hm1) ⟨27687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum271 (mem138 Elkies28.K28Q025.datum271 hm2) ⟨27688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138279

namespace Row138280
local instance : Fact (Nat.Prime 320939) := ⟨Elkies28.K28Q025.datum284.prime⟩
noncomputable def split : SplitData 320939 where
  t0 := Elkies28.K28Q025.datum284.translatedRoot
  t1 := Elkies28.K28Q025.datum285.translatedRoot
  t2 := Elkies28.K28Q025.datum286.translatedRoot
  exponent := Elkies28.K28Q025.datum284.exponent
  root0 := Elkies28.K28Q025.datum284.root
  root1 := Elkies28.K28Q025.datum285.root
  root2 := Elkies28.K28Q025.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27701, by decide⟩ ⟨27702, by decide⟩ ⟨27703, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138280) = [(27701, 2), (27702, 2), (27703, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum284 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum285 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum286 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum284 (mem138 Elkies28.K28Q025.datum284 hm0) ⟨27701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum285 (mem138 Elkies28.K28Q025.datum285 hm1) ⟨27702, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum286 (mem138 Elkies28.K28Q025.datum286 hm2) ⟨27703, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138280

namespace Row138281
local instance : Fact (Nat.Prime 321289) := ⟨Elkies28.K28Q025.datum302.prime⟩
noncomputable def split : SplitData 321289 where
  t0 := Elkies28.K28Q025.datum302.translatedRoot
  t1 := Elkies28.K28Q025.datum303.translatedRoot
  t2 := Elkies28.K28Q025.datum304.translatedRoot
  exponent := Elkies28.K28Q025.datum302.exponent
  root0 := Elkies28.K28Q025.datum302.root
  root1 := Elkies28.K28Q025.datum303.root
  root2 := Elkies28.K28Q025.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27719, by decide⟩ ⟨27720, by decide⟩ ⟨27721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138281) = [(27719, 2), (27720, 2), (27721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum302 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum303 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum304 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum302 (mem138 Elkies28.K28Q025.datum302 hm0) ⟨27719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum303 (mem138 Elkies28.K28Q025.datum303 hm1) ⟨27720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum304 (mem138 Elkies28.K28Q025.datum304 hm2) ⟨27721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138281

namespace Row138282
local instance : Fact (Nat.Prime 321331) := ⟨Elkies28.K28Q025.datum309.prime⟩
noncomputable def split : SplitData 321331 where
  t0 := Elkies28.K28Q025.datum309.translatedRoot
  t1 := Elkies28.K28Q025.datum310.translatedRoot
  t2 := Elkies28.K28Q025.datum311.translatedRoot
  exponent := Elkies28.K28Q025.datum309.exponent
  root0 := Elkies28.K28Q025.datum309.root
  root1 := Elkies28.K28Q025.datum310.root
  root2 := Elkies28.K28Q025.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27726, by decide⟩ ⟨27727, by decide⟩ ⟨27728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138282) = [(27726, 2), (27727, 2), (27728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum309 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum310 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum311 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum309 (mem138 Elkies28.K28Q025.datum309 hm0) ⟨27726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum310 (mem138 Elkies28.K28Q025.datum310 hm1) ⟨27727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum311 (mem138 Elkies28.K28Q025.datum311 hm2) ⟨27728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138282

namespace Row138283
local instance : Fact (Nat.Prime 321341) := ⟨Elkies28.K28Q025.datum312.prime⟩
noncomputable def split : SplitData 321341 where
  t0 := Elkies28.K28Q025.datum312.translatedRoot
  t1 := Elkies28.K28Q025.datum313.translatedRoot
  t2 := Elkies28.K28Q025.datum314.translatedRoot
  exponent := Elkies28.K28Q025.datum312.exponent
  root0 := Elkies28.K28Q025.datum312.root
  root1 := Elkies28.K28Q025.datum313.root
  root2 := Elkies28.K28Q025.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27729, by decide⟩ ⟨27730, by decide⟩ ⟨27731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138283) = [(27729, 2), (27730, 2), (27731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum312 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum313 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum314 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum312 (mem138 Elkies28.K28Q025.datum312 hm0) ⟨27729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum313 (mem138 Elkies28.K28Q025.datum313 hm1) ⟨27730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum314 (mem138 Elkies28.K28Q025.datum314 hm2) ⟨27731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138283

namespace Row138284
local instance : Fact (Nat.Prime 321371) := ⟨Elkies28.K28Q025.datum316.prime⟩
noncomputable def split : SplitData 321371 where
  t0 := Elkies28.K28Q025.datum316.translatedRoot
  t1 := Elkies28.K28Q025.datum317.translatedRoot
  t2 := Elkies28.K28Q025.datum318.translatedRoot
  exponent := Elkies28.K28Q025.datum316.exponent
  root0 := Elkies28.K28Q025.datum316.root
  root1 := Elkies28.K28Q025.datum317.root
  root2 := Elkies28.K28Q025.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27733, by decide⟩ ⟨27734, by decide⟩ ⟨27735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138284) = [(27733, 2), (27734, 2), (27735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum316 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum317 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum318 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum316 (mem138 Elkies28.K28Q025.datum316 hm0) ⟨27733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum317 (mem138 Elkies28.K28Q025.datum317 hm1) ⟨27734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum318 (mem138 Elkies28.K28Q025.datum318 hm2) ⟨27735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138284

namespace Row138285
local instance : Fact (Nat.Prime 321397) := ⟨Elkies28.K28Q025.datum319.prime⟩
noncomputable def split : SplitData 321397 where
  t0 := Elkies28.K28Q025.datum319.translatedRoot
  t1 := Elkies28.K28Q025.datum320.translatedRoot
  t2 := Elkies28.K28Q025.datum321.translatedRoot
  exponent := Elkies28.K28Q025.datum319.exponent
  root0 := Elkies28.K28Q025.datum319.root
  root1 := Elkies28.K28Q025.datum320.root
  root2 := Elkies28.K28Q025.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27736, by decide⟩ ⟨27737, by decide⟩ ⟨27738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138285) = [(27736, 2), (27737, 2), (27738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum319 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum320 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum321 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum319 (mem138 Elkies28.K28Q025.datum319 hm0) ⟨27736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum320 (mem138 Elkies28.K28Q025.datum320 hm1) ⟨27737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum321 (mem138 Elkies28.K28Q025.datum321 hm2) ⟨27738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138285

namespace Row138286
local instance : Fact (Nat.Prime 321443) := ⟨Elkies28.K28Q025.datum323.prime⟩
noncomputable def split : SplitData 321443 where
  t0 := Elkies28.K28Q025.datum323.translatedRoot
  t1 := Elkies28.K28Q025.datum324.translatedRoot
  t2 := Elkies28.K28Q025.datum325.translatedRoot
  exponent := Elkies28.K28Q025.datum323.exponent
  root0 := Elkies28.K28Q025.datum323.root
  root1 := Elkies28.K28Q025.datum324.root
  root2 := Elkies28.K28Q025.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27740, by decide⟩ ⟨27741, by decide⟩ ⟨27742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138286) = [(27740, 2), (27741, 2), (27742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum323 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum324 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum325 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum323 (mem138 Elkies28.K28Q025.datum323 hm0) ⟨27740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum324 (mem138 Elkies28.K28Q025.datum324 hm1) ⟨27741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum325 (mem138 Elkies28.K28Q025.datum325 hm2) ⟨27742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138286

namespace Row138287
local instance : Fact (Nat.Prime 321617) := ⟨Elkies28.K28Q025.datum334.prime⟩
noncomputable def split : SplitData 321617 where
  t0 := Elkies28.K28Q025.datum334.translatedRoot
  t1 := Elkies28.K28Q025.datum335.translatedRoot
  t2 := Elkies28.K28Q025.datum336.translatedRoot
  exponent := Elkies28.K28Q025.datum334.exponent
  root0 := Elkies28.K28Q025.datum334.root
  root1 := Elkies28.K28Q025.datum335.root
  root2 := Elkies28.K28Q025.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27751, by decide⟩ ⟨27752, by decide⟩ ⟨27753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138287) = [(27751, 2), (27752, 2), (27753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum334 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum335 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum336 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum334 (mem138 Elkies28.K28Q025.datum334 hm0) ⟨27751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum335 (mem138 Elkies28.K28Q025.datum335 hm1) ⟨27752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum336 (mem138 Elkies28.K28Q025.datum336 hm2) ⟨27753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138287

namespace Row138288
local instance : Fact (Nat.Prime 321631) := ⟨Elkies28.K28Q025.datum338.prime⟩
noncomputable def split : SplitData 321631 where
  t0 := Elkies28.K28Q025.datum338.translatedRoot
  t1 := Elkies28.K28Q025.datum339.translatedRoot
  t2 := Elkies28.K28Q025.datum340.translatedRoot
  exponent := Elkies28.K28Q025.datum338.exponent
  root0 := Elkies28.K28Q025.datum338.root
  root1 := Elkies28.K28Q025.datum339.root
  root2 := Elkies28.K28Q025.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27755, by decide⟩ ⟨27756, by decide⟩ ⟨27757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138288) = [(27755, 2), (27756, 2), (27757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum338 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum339 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum340 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum338 (mem138 Elkies28.K28Q025.datum338 hm0) ⟨27755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum339 (mem138 Elkies28.K28Q025.datum339 hm1) ⟨27756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum340 (mem138 Elkies28.K28Q025.datum340 hm2) ⟨27757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138288

namespace Row138289
local instance : Fact (Nat.Prime 321709) := ⟨Elkies28.K28Q025.datum342.prime⟩
noncomputable def split : SplitData 321709 where
  t0 := Elkies28.K28Q025.datum342.translatedRoot
  t1 := Elkies28.K28Q025.datum343.translatedRoot
  t2 := Elkies28.K28Q025.datum344.translatedRoot
  exponent := Elkies28.K28Q025.datum342.exponent
  root0 := Elkies28.K28Q025.datum342.root
  root1 := Elkies28.K28Q025.datum343.root
  root2 := Elkies28.K28Q025.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27759, by decide⟩ ⟨27760, by decide⟩ ⟨27761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138289) = [(27759, 2), (27760, 2), (27761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum342 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum343 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum344 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum342 (mem138 Elkies28.K28Q025.datum342 hm0) ⟨27759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum343 (mem138 Elkies28.K28Q025.datum343 hm1) ⟨27760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum344 (mem138 Elkies28.K28Q025.datum344 hm2) ⟨27761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138289

namespace Row138290
local instance : Fact (Nat.Prime 321823) := ⟨Elkies28.K28Q025.datum351.prime⟩
noncomputable def split : SplitData 321823 where
  t0 := Elkies28.K28Q025.datum351.translatedRoot
  t1 := Elkies28.K28Q025.datum352.translatedRoot
  t2 := Elkies28.K28Q025.datum353.translatedRoot
  exponent := Elkies28.K28Q025.datum351.exponent
  root0 := Elkies28.K28Q025.datum351.root
  root1 := Elkies28.K28Q025.datum352.root
  root2 := Elkies28.K28Q025.datum353.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27768, by decide⟩ ⟨27769, by decide⟩ ⟨27770, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138290) = [(27768, 2), (27769, 2), (27770, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum351 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum352 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum353 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum351 (mem138 Elkies28.K28Q025.datum351 hm0) ⟨27768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum352 (mem138 Elkies28.K28Q025.datum352 hm1) ⟨27769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum353 (mem138 Elkies28.K28Q025.datum353 hm2) ⟨27770, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138290

namespace Row138291
local instance : Fact (Nat.Prime 321829) := ⟨Elkies28.K28Q025.datum354.prime⟩
noncomputable def split : SplitData 321829 where
  t0 := Elkies28.K28Q025.datum354.translatedRoot
  t1 := Elkies28.K28Q025.datum355.translatedRoot
  t2 := Elkies28.K28Q025.datum356.translatedRoot
  exponent := Elkies28.K28Q025.datum354.exponent
  root0 := Elkies28.K28Q025.datum354.root
  root1 := Elkies28.K28Q025.datum355.root
  root2 := Elkies28.K28Q025.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27771, by decide⟩ ⟨27772, by decide⟩ ⟨27773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138291) = [(27771, 2), (27772, 2), (27773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum354 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum355 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum356 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum354 (mem138 Elkies28.K28Q025.datum354 hm0) ⟨27771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum355 (mem138 Elkies28.K28Q025.datum355 hm1) ⟨27772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum356 (mem138 Elkies28.K28Q025.datum356 hm2) ⟨27773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138291

namespace Row138292
local instance : Fact (Nat.Prime 322073) := ⟨Elkies28.K28Q025.datum367.prime⟩
noncomputable def split : SplitData 322073 where
  t0 := Elkies28.K28Q025.datum367.translatedRoot
  t1 := Elkies28.K28Q025.datum368.translatedRoot
  t2 := Elkies28.K28Q025.datum369.translatedRoot
  exponent := Elkies28.K28Q025.datum367.exponent
  root0 := Elkies28.K28Q025.datum367.root
  root1 := Elkies28.K28Q025.datum368.root
  root2 := Elkies28.K28Q025.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27784, by decide⟩ ⟨27785, by decide⟩ ⟨27786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138292) = [(27784, 2), (27785, 2), (27786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum367 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum368 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum369 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum367 (mem138 Elkies28.K28Q025.datum367 hm0) ⟨27784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum368 (mem138 Elkies28.K28Q025.datum368 hm1) ⟨27785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum369 (mem138 Elkies28.K28Q025.datum369 hm2) ⟨27786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138292

namespace Row138293
local instance : Fact (Nat.Prime 322111) := ⟨Elkies28.K28Q025.datum372.prime⟩
noncomputable def split : SplitData 322111 where
  t0 := Elkies28.K28Q025.datum372.translatedRoot
  t1 := Elkies28.K28Q025.datum373.translatedRoot
  t2 := Elkies28.K28Q025.datum374.translatedRoot
  exponent := Elkies28.K28Q025.datum372.exponent
  root0 := Elkies28.K28Q025.datum372.root
  root1 := Elkies28.K28Q025.datum373.root
  root2 := Elkies28.K28Q025.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27789, by decide⟩ ⟨27790, by decide⟩ ⟨27791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138293) = [(27789, 2), (27790, 2), (27791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum372 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum373 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum374 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum372 (mem138 Elkies28.K28Q025.datum372 hm0) ⟨27789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum373 (mem138 Elkies28.K28Q025.datum373 hm1) ⟨27790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum374 (mem138 Elkies28.K28Q025.datum374 hm2) ⟨27791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138293

namespace Row138294
local instance : Fact (Nat.Prime 322243) := ⟨Elkies28.K28Q025.datum381.prime⟩
noncomputable def split : SplitData 322243 where
  t0 := Elkies28.K28Q025.datum381.translatedRoot
  t1 := Elkies28.K28Q025.datum382.translatedRoot
  t2 := Elkies28.K28Q025.datum383.translatedRoot
  exponent := Elkies28.K28Q025.datum381.exponent
  root0 := Elkies28.K28Q025.datum381.root
  root1 := Elkies28.K28Q025.datum382.root
  root2 := Elkies28.K28Q025.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27798, by decide⟩ ⟨27799, by decide⟩ ⟨27800, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138294) = [(27798, 2), (27799, 2), (27800, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum381 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum382 ∈ Elkies28.K28C138.rawData := by simp [Elkies28.K28C138.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum383 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum381 (mem138 Elkies28.K28Q025.datum381 hm0) ⟨27798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum382 (mem138 Elkies28.K28Q025.datum382 hm1) ⟨27799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum383 (mem139 Elkies28.K28Q025.datum383 hm2) ⟨27800, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138294

namespace Row138295
local instance : Fact (Nat.Prime 322339) := ⟨Elkies28.K28Q025.datum389.prime⟩
noncomputable def split : SplitData 322339 where
  t0 := Elkies28.K28Q025.datum389.translatedRoot
  t1 := Elkies28.K28Q025.datum390.translatedRoot
  t2 := Elkies28.K28Q025.datum391.translatedRoot
  exponent := Elkies28.K28Q025.datum389.exponent
  root0 := Elkies28.K28Q025.datum389.root
  root1 := Elkies28.K28Q025.datum390.root
  root2 := Elkies28.K28Q025.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27806, by decide⟩ ⟨27807, by decide⟩ ⟨27808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138295) = [(27806, 2), (27807, 2), (27808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum389 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum390 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum391 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum389 (mem139 Elkies28.K28Q025.datum389 hm0) ⟨27806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum390 (mem139 Elkies28.K28Q025.datum390 hm1) ⟨27807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum391 (mem139 Elkies28.K28Q025.datum391 hm2) ⟨27808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138295

namespace Row138296
local instance : Fact (Nat.Prime 322409) := ⟨Elkies28.K28Q025.datum394.prime⟩
noncomputable def split : SplitData 322409 where
  t0 := Elkies28.K28Q025.datum394.translatedRoot
  t1 := Elkies28.K28Q025.datum395.translatedRoot
  t2 := Elkies28.K28Q025.datum396.translatedRoot
  exponent := Elkies28.K28Q025.datum394.exponent
  root0 := Elkies28.K28Q025.datum394.root
  root1 := Elkies28.K28Q025.datum395.root
  root2 := Elkies28.K28Q025.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27811, by decide⟩ ⟨27812, by decide⟩ ⟨27813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138296) = [(27811, 2), (27812, 2), (27813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum394 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum395 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum396 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum394 (mem139 Elkies28.K28Q025.datum394 hm0) ⟨27811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum395 (mem139 Elkies28.K28Q025.datum395 hm1) ⟨27812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum396 (mem139 Elkies28.K28Q025.datum396 hm2) ⟨27813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138296

namespace Row138297
local instance : Fact (Nat.Prime 322429) := ⟨Elkies28.K28Q025.datum397.prime⟩
noncomputable def split : SplitData 322429 where
  t0 := Elkies28.K28Q025.datum397.translatedRoot
  t1 := Elkies28.K28Q025.datum398.translatedRoot
  t2 := Elkies28.K28Q025.datum399.translatedRoot
  exponent := Elkies28.K28Q025.datum397.exponent
  root0 := Elkies28.K28Q025.datum397.root
  root1 := Elkies28.K28Q025.datum398.root
  root2 := Elkies28.K28Q025.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27814, by decide⟩ ⟨27815, by decide⟩ ⟨27816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138297) = [(27814, 2), (27815, 2), (27816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum397 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum398 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q025.datum399 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q025.datum397 (mem139 Elkies28.K28Q025.datum397 hm0) ⟨27814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum398 (mem139 Elkies28.K28Q025.datum398 hm1) ⟨27815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q025.datum399 (mem139 Elkies28.K28Q025.datum399 hm2) ⟨27816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138297

namespace Row138298
local instance : Fact (Nat.Prime 322433) := ⟨Elkies28.K28Q026.datum000.prime⟩
noncomputable def split : SplitData 322433 where
  t0 := Elkies28.K28Q026.datum000.translatedRoot
  t1 := Elkies28.K28Q026.datum001.translatedRoot
  t2 := Elkies28.K28Q026.datum002.translatedRoot
  exponent := Elkies28.K28Q026.datum000.exponent
  root0 := Elkies28.K28Q026.datum000.root
  root1 := Elkies28.K28Q026.datum001.root
  root2 := Elkies28.K28Q026.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27817, by decide⟩ ⟨27818, by decide⟩ ⟨27819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138298) = [(27817, 2), (27818, 2), (27819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum000 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum001 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum002 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum000 (mem139 Elkies28.K28Q026.datum000 hm0) ⟨27817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum001 (mem139 Elkies28.K28Q026.datum001 hm1) ⟨27818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum002 (mem139 Elkies28.K28Q026.datum002 hm2) ⟨27819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138298

namespace Row138299
local instance : Fact (Nat.Prime 322559) := ⟨Elkies28.K28Q026.datum009.prime⟩
noncomputable def split : SplitData 322559 where
  t0 := Elkies28.K28Q026.datum009.translatedRoot
  t1 := Elkies28.K28Q026.datum010.translatedRoot
  t2 := Elkies28.K28Q026.datum011.translatedRoot
  exponent := Elkies28.K28Q026.datum009.exponent
  root0 := Elkies28.K28Q026.datum009.root
  root1 := Elkies28.K28Q026.datum010.root
  root2 := Elkies28.K28Q026.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27826, by decide⟩ ⟨27827, by decide⟩ ⟨27828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138299) = [(27826, 2), (27827, 2), (27828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum009 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum010 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum011 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum009 (mem139 Elkies28.K28Q026.datum009 hm0) ⟨27826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum010 (mem139 Elkies28.K28Q026.datum010 hm1) ⟨27827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum011 (mem139 Elkies28.K28Q026.datum011 hm2) ⟨27828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138299

namespace Row138300
local instance : Fact (Nat.Prime 322571) := ⟨Elkies28.K28Q026.datum012.prime⟩
noncomputable def split : SplitData 322571 where
  t0 := Elkies28.K28Q026.datum012.translatedRoot
  t1 := Elkies28.K28Q026.datum013.translatedRoot
  t2 := Elkies28.K28Q026.datum014.translatedRoot
  exponent := Elkies28.K28Q026.datum012.exponent
  root0 := Elkies28.K28Q026.datum012.root
  root1 := Elkies28.K28Q026.datum013.root
  root2 := Elkies28.K28Q026.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27829, by decide⟩ ⟨27830, by decide⟩ ⟨27831, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138300) = [(27829, 2), (27830, 2), (27831, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum012 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum013 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum014 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum012 (mem139 Elkies28.K28Q026.datum012 hm0) ⟨27829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum013 (mem139 Elkies28.K28Q026.datum013 hm1) ⟨27830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum014 (mem139 Elkies28.K28Q026.datum014 hm2) ⟨27831, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138300

namespace Row138301
local instance : Fact (Nat.Prime 322709) := ⟨Elkies28.K28Q026.datum022.prime⟩
noncomputable def split : SplitData 322709 where
  t0 := Elkies28.K28Q026.datum022.translatedRoot
  t1 := Elkies28.K28Q026.datum023.translatedRoot
  t2 := Elkies28.K28Q026.datum024.translatedRoot
  exponent := Elkies28.K28Q026.datum022.exponent
  root0 := Elkies28.K28Q026.datum022.root
  root1 := Elkies28.K28Q026.datum023.root
  root2 := Elkies28.K28Q026.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27839, by decide⟩ ⟨27840, by decide⟩ ⟨27841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138301) = [(27839, 2), (27840, 2), (27841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum022 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum023 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum024 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum022 (mem139 Elkies28.K28Q026.datum022 hm0) ⟨27839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum023 (mem139 Elkies28.K28Q026.datum023 hm1) ⟨27840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum024 (mem139 Elkies28.K28Q026.datum024 hm2) ⟨27841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138301

namespace Row138302
local instance : Fact (Nat.Prime 322783) := ⟨Elkies28.K28Q026.datum030.prime⟩
noncomputable def split : SplitData 322783 where
  t0 := Elkies28.K28Q026.datum030.translatedRoot
  t1 := Elkies28.K28Q026.datum031.translatedRoot
  t2 := Elkies28.K28Q026.datum032.translatedRoot
  exponent := Elkies28.K28Q026.datum030.exponent
  root0 := Elkies28.K28Q026.datum030.root
  root1 := Elkies28.K28Q026.datum031.root
  root2 := Elkies28.K28Q026.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27847, by decide⟩ ⟨27848, by decide⟩ ⟨27849, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138302) = [(27847, 2), (27848, 2), (27849, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum030 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum031 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum032 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum030 (mem139 Elkies28.K28Q026.datum030 hm0) ⟨27847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum031 (mem139 Elkies28.K28Q026.datum031 hm1) ⟨27848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum032 (mem139 Elkies28.K28Q026.datum032 hm2) ⟨27849, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138302

namespace Row138303
local instance : Fact (Nat.Prime 322859) := ⟨Elkies28.K28Q026.datum035.prime⟩
noncomputable def split : SplitData 322859 where
  t0 := Elkies28.K28Q026.datum035.translatedRoot
  t1 := Elkies28.K28Q026.datum036.translatedRoot
  t2 := Elkies28.K28Q026.datum037.translatedRoot
  exponent := Elkies28.K28Q026.datum035.exponent
  root0 := Elkies28.K28Q026.datum035.root
  root1 := Elkies28.K28Q026.datum036.root
  root2 := Elkies28.K28Q026.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27852, by decide⟩ ⟨27853, by decide⟩ ⟨27854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138303) = [(27852, 2), (27853, 2), (27854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum035 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum036 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum037 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum035 (mem139 Elkies28.K28Q026.datum035 hm0) ⟨27852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum036 (mem139 Elkies28.K28Q026.datum036 hm1) ⟨27853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum037 (mem139 Elkies28.K28Q026.datum037 hm2) ⟨27854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138303

namespace Row138304
local instance : Fact (Nat.Prime 322997) := ⟨Elkies28.K28Q026.datum042.prime⟩
noncomputable def split : SplitData 322997 where
  t0 := Elkies28.K28Q026.datum042.translatedRoot
  t1 := Elkies28.K28Q026.datum043.translatedRoot
  t2 := Elkies28.K28Q026.datum044.translatedRoot
  exponent := Elkies28.K28Q026.datum042.exponent
  root0 := Elkies28.K28Q026.datum042.root
  root1 := Elkies28.K28Q026.datum043.root
  root2 := Elkies28.K28Q026.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27859, by decide⟩ ⟨27860, by decide⟩ ⟨27861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138304) = [(27859, 2), (27860, 2), (27861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum042 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum043 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum044 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum042 (mem139 Elkies28.K28Q026.datum042 hm0) ⟨27859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum043 (mem139 Elkies28.K28Q026.datum043 hm1) ⟨27860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum044 (mem139 Elkies28.K28Q026.datum044 hm2) ⟨27861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138304

namespace Row138305
local instance : Fact (Nat.Prime 323083) := ⟨Elkies28.K28Q026.datum049.prime⟩
noncomputable def split : SplitData 323083 where
  t0 := Elkies28.K28Q026.datum049.translatedRoot
  t1 := Elkies28.K28Q026.datum050.translatedRoot
  t2 := Elkies28.K28Q026.datum051.translatedRoot
  exponent := Elkies28.K28Q026.datum049.exponent
  root0 := Elkies28.K28Q026.datum049.root
  root1 := Elkies28.K28Q026.datum050.root
  root2 := Elkies28.K28Q026.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27866, by decide⟩ ⟨27867, by decide⟩ ⟨27868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138305) = [(27866, 2), (27867, 2), (27868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum049 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum050 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum051 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum049 (mem139 Elkies28.K28Q026.datum049 hm0) ⟨27866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum050 (mem139 Elkies28.K28Q026.datum050 hm1) ⟨27867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum051 (mem139 Elkies28.K28Q026.datum051 hm2) ⟨27868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138305

namespace Row138306
local instance : Fact (Nat.Prime 323149) := ⟨Elkies28.K28Q026.datum055.prime⟩
noncomputable def split : SplitData 323149 where
  t0 := Elkies28.K28Q026.datum055.translatedRoot
  t1 := Elkies28.K28Q026.datum056.translatedRoot
  t2 := Elkies28.K28Q026.datum057.translatedRoot
  exponent := Elkies28.K28Q026.datum055.exponent
  root0 := Elkies28.K28Q026.datum055.root
  root1 := Elkies28.K28Q026.datum056.root
  root2 := Elkies28.K28Q026.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27872, by decide⟩ ⟨27873, by decide⟩ ⟨27874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138306) = [(27872, 2), (27873, 2), (27874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum055 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum056 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum057 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum055 (mem139 Elkies28.K28Q026.datum055 hm0) ⟨27872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum056 (mem139 Elkies28.K28Q026.datum056 hm1) ⟨27873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum057 (mem139 Elkies28.K28Q026.datum057 hm2) ⟨27874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138306

namespace Row138307
local instance : Fact (Nat.Prime 323273) := ⟨Elkies28.K28Q026.datum061.prime⟩
noncomputable def split : SplitData 323273 where
  t0 := Elkies28.K28Q026.datum061.translatedRoot
  t1 := Elkies28.K28Q026.datum062.translatedRoot
  t2 := Elkies28.K28Q026.datum063.translatedRoot
  exponent := Elkies28.K28Q026.datum061.exponent
  root0 := Elkies28.K28Q026.datum061.root
  root1 := Elkies28.K28Q026.datum062.root
  root2 := Elkies28.K28Q026.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27878, by decide⟩ ⟨27879, by decide⟩ ⟨27880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138307) = [(27878, 2), (27879, 2), (27880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum061 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum062 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum063 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum061 (mem139 Elkies28.K28Q026.datum061 hm0) ⟨27878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum062 (mem139 Elkies28.K28Q026.datum062 hm1) ⟨27879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum063 (mem139 Elkies28.K28Q026.datum063 hm2) ⟨27880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138307

namespace Row138308
local instance : Fact (Nat.Prime 323371) := ⟨Elkies28.K28Q026.datum067.prime⟩
noncomputable def split : SplitData 323371 where
  t0 := Elkies28.K28Q026.datum067.translatedRoot
  t1 := Elkies28.K28Q026.datum068.translatedRoot
  t2 := Elkies28.K28Q026.datum069.translatedRoot
  exponent := Elkies28.K28Q026.datum067.exponent
  root0 := Elkies28.K28Q026.datum067.root
  root1 := Elkies28.K28Q026.datum068.root
  root2 := Elkies28.K28Q026.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27884, by decide⟩ ⟨27885, by decide⟩ ⟨27886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138308) = [(27884, 2), (27885, 2), (27886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum067 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum068 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum069 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum067 (mem139 Elkies28.K28Q026.datum067 hm0) ⟨27884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum068 (mem139 Elkies28.K28Q026.datum068 hm1) ⟨27885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum069 (mem139 Elkies28.K28Q026.datum069 hm2) ⟨27886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138308

namespace Row138309
local instance : Fact (Nat.Prime 323377) := ⟨Elkies28.K28Q026.datum070.prime⟩
noncomputable def split : SplitData 323377 where
  t0 := Elkies28.K28Q026.datum070.translatedRoot
  t1 := Elkies28.K28Q026.datum071.translatedRoot
  t2 := Elkies28.K28Q026.datum072.translatedRoot
  exponent := Elkies28.K28Q026.datum070.exponent
  root0 := Elkies28.K28Q026.datum070.root
  root1 := Elkies28.K28Q026.datum071.root
  root2 := Elkies28.K28Q026.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27887, by decide⟩ ⟨27888, by decide⟩ ⟨27889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138309) = [(27887, 2), (27888, 2), (27889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum070 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum071 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum072 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum070 (mem139 Elkies28.K28Q026.datum070 hm0) ⟨27887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum071 (mem139 Elkies28.K28Q026.datum071 hm1) ⟨27888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum072 (mem139 Elkies28.K28Q026.datum072 hm2) ⟨27889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138309

namespace Row138310
local instance : Fact (Nat.Prime 323473) := ⟨Elkies28.K28Q026.datum079.prime⟩
noncomputable def split : SplitData 323473 where
  t0 := Elkies28.K28Q026.datum079.translatedRoot
  t1 := Elkies28.K28Q026.datum080.translatedRoot
  t2 := Elkies28.K28Q026.datum081.translatedRoot
  exponent := Elkies28.K28Q026.datum079.exponent
  root0 := Elkies28.K28Q026.datum079.root
  root1 := Elkies28.K28Q026.datum080.root
  root2 := Elkies28.K28Q026.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27896, by decide⟩ ⟨27897, by decide⟩ ⟨27898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138310) = [(27896, 2), (27897, 2), (27898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum079 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum080 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum081 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum079 (mem139 Elkies28.K28Q026.datum079 hm0) ⟨27896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum080 (mem139 Elkies28.K28Q026.datum080 hm1) ⟨27897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum081 (mem139 Elkies28.K28Q026.datum081 hm2) ⟨27898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138310

namespace Row138311
local instance : Fact (Nat.Prime 323651) := ⟨Elkies28.K28Q026.datum088.prime⟩
noncomputable def split : SplitData 323651 where
  t0 := Elkies28.K28Q026.datum088.translatedRoot
  t1 := Elkies28.K28Q026.datum089.translatedRoot
  t2 := Elkies28.K28Q026.datum090.translatedRoot
  exponent := Elkies28.K28Q026.datum088.exponent
  root0 := Elkies28.K28Q026.datum088.root
  root1 := Elkies28.K28Q026.datum089.root
  root2 := Elkies28.K28Q026.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27905, by decide⟩ ⟨27906, by decide⟩ ⟨27907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138311) = [(27905, 2), (27906, 2), (27907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum088 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum089 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum090 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum088 (mem139 Elkies28.K28Q026.datum088 hm0) ⟨27905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum089 (mem139 Elkies28.K28Q026.datum089 hm1) ⟨27906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum090 (mem139 Elkies28.K28Q026.datum090 hm2) ⟨27907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138311

namespace Row138312
local instance : Fact (Nat.Prime 323717) := ⟨Elkies28.K28Q026.datum093.prime⟩
noncomputable def split : SplitData 323717 where
  t0 := Elkies28.K28Q026.datum093.translatedRoot
  t1 := Elkies28.K28Q026.datum094.translatedRoot
  t2 := Elkies28.K28Q026.datum095.translatedRoot
  exponent := Elkies28.K28Q026.datum093.exponent
  root0 := Elkies28.K28Q026.datum093.root
  root1 := Elkies28.K28Q026.datum094.root
  root2 := Elkies28.K28Q026.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27910, by decide⟩ ⟨27911, by decide⟩ ⟨27912, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138312) = [(27910, 2), (27911, 2), (27912, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum093 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum094 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum095 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum093 (mem139 Elkies28.K28Q026.datum093 hm0) ⟨27910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum094 (mem139 Elkies28.K28Q026.datum094 hm1) ⟨27911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum095 (mem139 Elkies28.K28Q026.datum095 hm2) ⟨27912, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138312

namespace Row138313
local instance : Fact (Nat.Prime 323789) := ⟨Elkies28.K28Q026.datum098.prime⟩
noncomputable def split : SplitData 323789 where
  t0 := Elkies28.K28Q026.datum098.translatedRoot
  t1 := Elkies28.K28Q026.datum099.translatedRoot
  t2 := Elkies28.K28Q026.datum100.translatedRoot
  exponent := Elkies28.K28Q026.datum098.exponent
  root0 := Elkies28.K28Q026.datum098.root
  root1 := Elkies28.K28Q026.datum099.root
  root2 := Elkies28.K28Q026.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27915, by decide⟩ ⟨27916, by decide⟩ ⟨27917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138313) = [(27915, 2), (27916, 2), (27917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum098 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum099 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum100 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum098 (mem139 Elkies28.K28Q026.datum098 hm0) ⟨27915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum099 (mem139 Elkies28.K28Q026.datum099 hm1) ⟨27916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum100 (mem139 Elkies28.K28Q026.datum100 hm2) ⟨27917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138313

namespace Row138314
local instance : Fact (Nat.Prime 323801) := ⟨Elkies28.K28Q026.datum102.prime⟩
noncomputable def split : SplitData 323801 where
  t0 := Elkies28.K28Q026.datum102.translatedRoot
  t1 := Elkies28.K28Q026.datum103.translatedRoot
  t2 := Elkies28.K28Q026.datum104.translatedRoot
  exponent := Elkies28.K28Q026.datum102.exponent
  root0 := Elkies28.K28Q026.datum102.root
  root1 := Elkies28.K28Q026.datum103.root
  root2 := Elkies28.K28Q026.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27919, by decide⟩ ⟨27920, by decide⟩ ⟨27921, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138314) = [(27919, 2), (27920, 2), (27921, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum102 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum103 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum104 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum102 (mem139 Elkies28.K28Q026.datum102 hm0) ⟨27919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum103 (mem139 Elkies28.K28Q026.datum103 hm1) ⟨27920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum104 (mem139 Elkies28.K28Q026.datum104 hm2) ⟨27921, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138314

namespace Row138315
local instance : Fact (Nat.Prime 323933) := ⟨Elkies28.K28Q026.datum111.prime⟩
noncomputable def split : SplitData 323933 where
  t0 := Elkies28.K28Q026.datum111.translatedRoot
  t1 := Elkies28.K28Q026.datum112.translatedRoot
  t2 := Elkies28.K28Q026.datum113.translatedRoot
  exponent := Elkies28.K28Q026.datum111.exponent
  root0 := Elkies28.K28Q026.datum111.root
  root1 := Elkies28.K28Q026.datum112.root
  root2 := Elkies28.K28Q026.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27928, by decide⟩ ⟨27929, by decide⟩ ⟨27930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138315) = [(27928, 2), (27929, 2), (27930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum111 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum112 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum113 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum111 (mem139 Elkies28.K28Q026.datum111 hm0) ⟨27928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum112 (mem139 Elkies28.K28Q026.datum112 hm1) ⟨27929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum113 (mem139 Elkies28.K28Q026.datum113 hm2) ⟨27930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138315

namespace Row138316
local instance : Fact (Nat.Prime 324209) := ⟨Elkies28.K28Q026.datum129.prime⟩
noncomputable def split : SplitData 324209 where
  t0 := Elkies28.K28Q026.datum129.translatedRoot
  t1 := Elkies28.K28Q026.datum130.translatedRoot
  t2 := Elkies28.K28Q026.datum131.translatedRoot
  exponent := Elkies28.K28Q026.datum129.exponent
  root0 := Elkies28.K28Q026.datum129.root
  root1 := Elkies28.K28Q026.datum130.root
  root2 := Elkies28.K28Q026.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27946, by decide⟩ ⟨27947, by decide⟩ ⟨27948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138316) = [(27946, 2), (27947, 2), (27948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum129 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum130 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum131 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum129 (mem139 Elkies28.K28Q026.datum129 hm0) ⟨27946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum130 (mem139 Elkies28.K28Q026.datum130 hm1) ⟨27947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum131 (mem139 Elkies28.K28Q026.datum131 hm2) ⟨27948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138316

namespace Row138317
local instance : Fact (Nat.Prime 324319) := ⟨Elkies28.K28Q026.datum136.prime⟩
noncomputable def split : SplitData 324319 where
  t0 := Elkies28.K28Q026.datum136.translatedRoot
  t1 := Elkies28.K28Q026.datum137.translatedRoot
  t2 := Elkies28.K28Q026.datum138.translatedRoot
  exponent := Elkies28.K28Q026.datum136.exponent
  root0 := Elkies28.K28Q026.datum136.root
  root1 := Elkies28.K28Q026.datum137.root
  root2 := Elkies28.K28Q026.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27953, by decide⟩ ⟨27954, by decide⟩ ⟨27955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138317) = [(27953, 2), (27954, 2), (27955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum136 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum137 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum138 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum136 (mem139 Elkies28.K28Q026.datum136 hm0) ⟨27953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum137 (mem139 Elkies28.K28Q026.datum137 hm1) ⟨27954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum138 (mem139 Elkies28.K28Q026.datum138 hm2) ⟨27955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138317

namespace Row138318
local instance : Fact (Nat.Prime 324473) := ⟨Elkies28.K28Q026.datum149.prime⟩
noncomputable def split : SplitData 324473 where
  t0 := Elkies28.K28Q026.datum149.translatedRoot
  t1 := Elkies28.K28Q026.datum150.translatedRoot
  t2 := Elkies28.K28Q026.datum151.translatedRoot
  exponent := Elkies28.K28Q026.datum149.exponent
  root0 := Elkies28.K28Q026.datum149.root
  root1 := Elkies28.K28Q026.datum150.root
  root2 := Elkies28.K28Q026.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27966, by decide⟩ ⟨27967, by decide⟩ ⟨27968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138318) = [(27966, 2), (27967, 2), (27968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum149 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum150 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum151 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum149 (mem139 Elkies28.K28Q026.datum149 hm0) ⟨27966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum150 (mem139 Elkies28.K28Q026.datum150 hm1) ⟨27967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum151 (mem139 Elkies28.K28Q026.datum151 hm2) ⟨27968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138318

namespace Row138319
local instance : Fact (Nat.Prime 324491) := ⟨Elkies28.K28Q026.datum152.prime⟩
noncomputable def split : SplitData 324491 where
  t0 := Elkies28.K28Q026.datum152.translatedRoot
  t1 := Elkies28.K28Q026.datum153.translatedRoot
  t2 := Elkies28.K28Q026.datum154.translatedRoot
  exponent := Elkies28.K28Q026.datum152.exponent
  root0 := Elkies28.K28Q026.datum152.root
  root1 := Elkies28.K28Q026.datum153.root
  root2 := Elkies28.K28Q026.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27969, by decide⟩ ⟨27970, by decide⟩ ⟨27971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138319) = [(27969, 2), (27970, 2), (27971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum152 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum153 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum154 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum152 (mem139 Elkies28.K28Q026.datum152 hm0) ⟨27969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum153 (mem139 Elkies28.K28Q026.datum153 hm1) ⟨27970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum154 (mem139 Elkies28.K28Q026.datum154 hm2) ⟨27971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138319

namespace Row138320
local instance : Fact (Nat.Prime 324587) := ⟨Elkies28.K28Q026.datum160.prime⟩
noncomputable def split : SplitData 324587 where
  t0 := Elkies28.K28Q026.datum160.translatedRoot
  t1 := Elkies28.K28Q026.datum161.translatedRoot
  t2 := Elkies28.K28Q026.datum162.translatedRoot
  exponent := Elkies28.K28Q026.datum160.exponent
  root0 := Elkies28.K28Q026.datum160.root
  root1 := Elkies28.K28Q026.datum161.root
  root2 := Elkies28.K28Q026.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27977, by decide⟩ ⟨27978, by decide⟩ ⟨27979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138320) = [(27977, 2), (27978, 2), (27979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum160 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum161 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum162 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum160 (mem139 Elkies28.K28Q026.datum160 hm0) ⟨27977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum161 (mem139 Elkies28.K28Q026.datum161 hm1) ⟨27978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum162 (mem139 Elkies28.K28Q026.datum162 hm2) ⟨27979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138320

namespace Row138321
local instance : Fact (Nat.Prime 324697) := ⟨Elkies28.K28Q026.datum167.prime⟩
noncomputable def split : SplitData 324697 where
  t0 := Elkies28.K28Q026.datum167.translatedRoot
  t1 := Elkies28.K28Q026.datum168.translatedRoot
  t2 := Elkies28.K28Q026.datum169.translatedRoot
  exponent := Elkies28.K28Q026.datum167.exponent
  root0 := Elkies28.K28Q026.datum167.root
  root1 := Elkies28.K28Q026.datum168.root
  root2 := Elkies28.K28Q026.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27984, by decide⟩ ⟨27985, by decide⟩ ⟨27986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138321) = [(27984, 2), (27985, 2), (27986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum167 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum168 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum169 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum167 (mem139 Elkies28.K28Q026.datum167 hm0) ⟨27984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum168 (mem139 Elkies28.K28Q026.datum168 hm1) ⟨27985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum169 (mem139 Elkies28.K28Q026.datum169 hm2) ⟨27986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138321

namespace Row138322
local instance : Fact (Nat.Prime 324733) := ⟨Elkies28.K28Q026.datum171.prime⟩
noncomputable def split : SplitData 324733 where
  t0 := Elkies28.K28Q026.datum171.translatedRoot
  t1 := Elkies28.K28Q026.datum172.translatedRoot
  t2 := Elkies28.K28Q026.datum173.translatedRoot
  exponent := Elkies28.K28Q026.datum171.exponent
  root0 := Elkies28.K28Q026.datum171.root
  root1 := Elkies28.K28Q026.datum172.root
  root2 := Elkies28.K28Q026.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27988, by decide⟩ ⟨27989, by decide⟩ ⟨27990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138322) = [(27988, 2), (27989, 2), (27990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum171 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum172 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum173 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum171 (mem139 Elkies28.K28Q026.datum171 hm0) ⟨27988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum172 (mem139 Elkies28.K28Q026.datum172 hm1) ⟨27989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum173 (mem139 Elkies28.K28Q026.datum173 hm2) ⟨27990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138322

namespace Row138323
local instance : Fact (Nat.Prime 324773) := ⟨Elkies28.K28Q026.datum175.prime⟩
noncomputable def split : SplitData 324773 where
  t0 := Elkies28.K28Q026.datum175.translatedRoot
  t1 := Elkies28.K28Q026.datum176.translatedRoot
  t2 := Elkies28.K28Q026.datum177.translatedRoot
  exponent := Elkies28.K28Q026.datum175.exponent
  root0 := Elkies28.K28Q026.datum175.root
  root1 := Elkies28.K28Q026.datum176.root
  root2 := Elkies28.K28Q026.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27992, by decide⟩ ⟨27993, by decide⟩ ⟨27994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138323) = [(27992, 2), (27993, 2), (27994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum175 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum176 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum177 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum175 (mem139 Elkies28.K28Q026.datum175 hm0) ⟨27992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum176 (mem139 Elkies28.K28Q026.datum176 hm1) ⟨27993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum177 (mem139 Elkies28.K28Q026.datum177 hm2) ⟨27994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138323

namespace Row138324
local instance : Fact (Nat.Prime 324799) := ⟨Elkies28.K28Q026.datum179.prime⟩
noncomputable def split : SplitData 324799 where
  t0 := Elkies28.K28Q026.datum179.translatedRoot
  t1 := Elkies28.K28Q026.datum180.translatedRoot
  t2 := Elkies28.K28Q026.datum181.translatedRoot
  exponent := Elkies28.K28Q026.datum179.exponent
  root0 := Elkies28.K28Q026.datum179.root
  root1 := Elkies28.K28Q026.datum180.root
  root2 := Elkies28.K28Q026.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨27996, by decide⟩ ⟨27997, by decide⟩ ⟨27998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138324) = [(27996, 2), (27997, 2), (27998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum179 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum180 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum181 ∈ Elkies28.K28C139.rawData := by simp [Elkies28.K28C139.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum179 (mem139 Elkies28.K28Q026.datum179 hm0) ⟨27996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum180 (mem139 Elkies28.K28Q026.datum180 hm1) ⟨27997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum181 (mem139 Elkies28.K28Q026.datum181 hm2) ⟨27998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138324

namespace Row138325
local instance : Fact (Nat.Prime 324869) := ⟨Elkies28.K28Q026.datum183.prime⟩
noncomputable def split : SplitData 324869 where
  t0 := Elkies28.K28Q026.datum183.translatedRoot
  t1 := Elkies28.K28Q026.datum184.translatedRoot
  t2 := Elkies28.K28Q026.datum185.translatedRoot
  exponent := Elkies28.K28Q026.datum183.exponent
  root0 := Elkies28.K28Q026.datum183.root
  root1 := Elkies28.K28Q026.datum184.root
  root2 := Elkies28.K28Q026.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28000, by decide⟩ ⟨28001, by decide⟩ ⟨28002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138325) = [(28000, 2), (28001, 2), (28002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum183 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum184 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum185 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum183 (mem140 Elkies28.K28Q026.datum183 hm0) ⟨28000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum184 (mem140 Elkies28.K28Q026.datum184 hm1) ⟨28001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum185 (mem140 Elkies28.K28Q026.datum185 hm2) ⟨28002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138325

namespace Row138326
local instance : Fact (Nat.Prime 325027) := ⟨Elkies28.K28Q026.datum198.prime⟩
noncomputable def split : SplitData 325027 where
  t0 := Elkies28.K28Q026.datum198.translatedRoot
  t1 := Elkies28.K28Q026.datum199.translatedRoot
  t2 := Elkies28.K28Q026.datum200.translatedRoot
  exponent := Elkies28.K28Q026.datum198.exponent
  root0 := Elkies28.K28Q026.datum198.root
  root1 := Elkies28.K28Q026.datum199.root
  root2 := Elkies28.K28Q026.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28015, by decide⟩ ⟨28016, by decide⟩ ⟨28017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138326) = [(28015, 2), (28016, 2), (28017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum198 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum199 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum200 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum198 (mem140 Elkies28.K28Q026.datum198 hm0) ⟨28015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum199 (mem140 Elkies28.K28Q026.datum199 hm1) ⟨28016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum200 (mem140 Elkies28.K28Q026.datum200 hm2) ⟨28017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138326

namespace Row138327
local instance : Fact (Nat.Prime 325163) := ⟨Elkies28.K28Q026.datum208.prime⟩
noncomputable def split : SplitData 325163 where
  t0 := Elkies28.K28Q026.datum208.translatedRoot
  t1 := Elkies28.K28Q026.datum209.translatedRoot
  t2 := Elkies28.K28Q026.datum210.translatedRoot
  exponent := Elkies28.K28Q026.datum208.exponent
  root0 := Elkies28.K28Q026.datum208.root
  root1 := Elkies28.K28Q026.datum209.root
  root2 := Elkies28.K28Q026.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28025, by decide⟩ ⟨28026, by decide⟩ ⟨28027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138327) = [(28025, 2), (28026, 2), (28027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum208 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum209 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum210 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum208 (mem140 Elkies28.K28Q026.datum208 hm0) ⟨28025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum209 (mem140 Elkies28.K28Q026.datum209 hm1) ⟨28026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum210 (mem140 Elkies28.K28Q026.datum210 hm2) ⟨28027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138327

namespace Row138328
local instance : Fact (Nat.Prime 325181) := ⟨Elkies28.K28Q026.datum211.prime⟩
noncomputable def split : SplitData 325181 where
  t0 := Elkies28.K28Q026.datum211.translatedRoot
  t1 := Elkies28.K28Q026.datum212.translatedRoot
  t2 := Elkies28.K28Q026.datum213.translatedRoot
  exponent := Elkies28.K28Q026.datum211.exponent
  root0 := Elkies28.K28Q026.datum211.root
  root1 := Elkies28.K28Q026.datum212.root
  root2 := Elkies28.K28Q026.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28028, by decide⟩ ⟨28029, by decide⟩ ⟨28030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138328) = [(28028, 2), (28029, 2), (28030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum211 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum212 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum213 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum211 (mem140 Elkies28.K28Q026.datum211 hm0) ⟨28028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum212 (mem140 Elkies28.K28Q026.datum212 hm1) ⟨28029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum213 (mem140 Elkies28.K28Q026.datum213 hm2) ⟨28030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138328

namespace Row138329
local instance : Fact (Nat.Prime 325309) := ⟨Elkies28.K28Q026.datum221.prime⟩
noncomputable def split : SplitData 325309 where
  t0 := Elkies28.K28Q026.datum221.translatedRoot
  t1 := Elkies28.K28Q026.datum222.translatedRoot
  t2 := Elkies28.K28Q026.datum223.translatedRoot
  exponent := Elkies28.K28Q026.datum221.exponent
  root0 := Elkies28.K28Q026.datum221.root
  root1 := Elkies28.K28Q026.datum222.root
  root2 := Elkies28.K28Q026.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28038, by decide⟩ ⟨28039, by decide⟩ ⟨28040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138329) = [(28038, 2), (28039, 2), (28040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum221 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum222 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum223 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum221 (mem140 Elkies28.K28Q026.datum221 hm0) ⟨28038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum222 (mem140 Elkies28.K28Q026.datum222 hm1) ⟨28039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum223 (mem140 Elkies28.K28Q026.datum223 hm2) ⟨28040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138329

namespace Row138330
local instance : Fact (Nat.Prime 325379) := ⟨Elkies28.K28Q026.datum226.prime⟩
noncomputable def split : SplitData 325379 where
  t0 := Elkies28.K28Q026.datum226.translatedRoot
  t1 := Elkies28.K28Q026.datum227.translatedRoot
  t2 := Elkies28.K28Q026.datum228.translatedRoot
  exponent := Elkies28.K28Q026.datum226.exponent
  root0 := Elkies28.K28Q026.datum226.root
  root1 := Elkies28.K28Q026.datum227.root
  root2 := Elkies28.K28Q026.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28043, by decide⟩ ⟨28044, by decide⟩ ⟨28045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138330) = [(28043, 2), (28044, 2), (28045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum226 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum227 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum228 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum226 (mem140 Elkies28.K28Q026.datum226 hm0) ⟨28043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum227 (mem140 Elkies28.K28Q026.datum227 hm1) ⟨28044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum228 (mem140 Elkies28.K28Q026.datum228 hm2) ⟨28045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138330

namespace Row138331
local instance : Fact (Nat.Prime 325517) := ⟨Elkies28.K28Q026.datum238.prime⟩
noncomputable def split : SplitData 325517 where
  t0 := Elkies28.K28Q026.datum238.translatedRoot
  t1 := Elkies28.K28Q026.datum239.translatedRoot
  t2 := Elkies28.K28Q026.datum240.translatedRoot
  exponent := Elkies28.K28Q026.datum238.exponent
  root0 := Elkies28.K28Q026.datum238.root
  root1 := Elkies28.K28Q026.datum239.root
  root2 := Elkies28.K28Q026.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28055, by decide⟩ ⟨28056, by decide⟩ ⟨28057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138331) = [(28055, 2), (28056, 2), (28057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum238 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum239 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum240 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum238 (mem140 Elkies28.K28Q026.datum238 hm0) ⟨28055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum239 (mem140 Elkies28.K28Q026.datum239 hm1) ⟨28056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum240 (mem140 Elkies28.K28Q026.datum240 hm2) ⟨28057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138331

namespace Row138332
local instance : Fact (Nat.Prime 325643) := ⟨Elkies28.K28Q026.datum246.prime⟩
noncomputable def split : SplitData 325643 where
  t0 := Elkies28.K28Q026.datum246.translatedRoot
  t1 := Elkies28.K28Q026.datum247.translatedRoot
  t2 := Elkies28.K28Q026.datum248.translatedRoot
  exponent := Elkies28.K28Q026.datum246.exponent
  root0 := Elkies28.K28Q026.datum246.root
  root1 := Elkies28.K28Q026.datum247.root
  root2 := Elkies28.K28Q026.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28063, by decide⟩ ⟨28064, by decide⟩ ⟨28065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138332) = [(28063, 2), (28064, 2), (28065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum246 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum247 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum248 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum246 (mem140 Elkies28.K28Q026.datum246 hm0) ⟨28063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum247 (mem140 Elkies28.K28Q026.datum247 hm1) ⟨28064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum248 (mem140 Elkies28.K28Q026.datum248 hm2) ⟨28065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138332

namespace Row138333
local instance : Fact (Nat.Prime 325691) := ⟨Elkies28.K28Q026.datum251.prime⟩
noncomputable def split : SplitData 325691 where
  t0 := Elkies28.K28Q026.datum251.translatedRoot
  t1 := Elkies28.K28Q026.datum252.translatedRoot
  t2 := Elkies28.K28Q026.datum253.translatedRoot
  exponent := Elkies28.K28Q026.datum251.exponent
  root0 := Elkies28.K28Q026.datum251.root
  root1 := Elkies28.K28Q026.datum252.root
  root2 := Elkies28.K28Q026.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28068, by decide⟩ ⟨28069, by decide⟩ ⟨28070, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138333) = [(28068, 2), (28069, 2), (28070, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum251 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum252 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum253 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum251 (mem140 Elkies28.K28Q026.datum251 hm0) ⟨28068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum252 (mem140 Elkies28.K28Q026.datum252 hm1) ⟨28069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum253 (mem140 Elkies28.K28Q026.datum253 hm2) ⟨28070, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138333

namespace Row138334
local instance : Fact (Nat.Prime 325709) := ⟨Elkies28.K28Q026.datum256.prime⟩
noncomputable def split : SplitData 325709 where
  t0 := Elkies28.K28Q026.datum256.translatedRoot
  t1 := Elkies28.K28Q026.datum257.translatedRoot
  t2 := Elkies28.K28Q026.datum258.translatedRoot
  exponent := Elkies28.K28Q026.datum256.exponent
  root0 := Elkies28.K28Q026.datum256.root
  root1 := Elkies28.K28Q026.datum257.root
  root2 := Elkies28.K28Q026.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28073, by decide⟩ ⟨28074, by decide⟩ ⟨28075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138334) = [(28073, 2), (28074, 2), (28075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum256 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum257 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum258 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum256 (mem140 Elkies28.K28Q026.datum256 hm0) ⟨28073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum257 (mem140 Elkies28.K28Q026.datum257 hm1) ⟨28074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum258 (mem140 Elkies28.K28Q026.datum258 hm2) ⟨28075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138334

namespace Row138335
local instance : Fact (Nat.Prime 325747) := ⟨Elkies28.K28Q026.datum261.prime⟩
noncomputable def split : SplitData 325747 where
  t0 := Elkies28.K28Q026.datum261.translatedRoot
  t1 := Elkies28.K28Q026.datum262.translatedRoot
  t2 := Elkies28.K28Q026.datum263.translatedRoot
  exponent := Elkies28.K28Q026.datum261.exponent
  root0 := Elkies28.K28Q026.datum261.root
  root1 := Elkies28.K28Q026.datum262.root
  root2 := Elkies28.K28Q026.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28078, by decide⟩ ⟨28079, by decide⟩ ⟨28080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138335) = [(28078, 2), (28079, 2), (28080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum261 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum262 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum263 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum261 (mem140 Elkies28.K28Q026.datum261 hm0) ⟨28078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum262 (mem140 Elkies28.K28Q026.datum262 hm1) ⟨28079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum263 (mem140 Elkies28.K28Q026.datum263 hm2) ⟨28080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138335

namespace Row138336
local instance : Fact (Nat.Prime 325777) := ⟨Elkies28.K28Q026.datum265.prime⟩
noncomputable def split : SplitData 325777 where
  t0 := Elkies28.K28Q026.datum265.translatedRoot
  t1 := Elkies28.K28Q026.datum266.translatedRoot
  t2 := Elkies28.K28Q026.datum267.translatedRoot
  exponent := Elkies28.K28Q026.datum265.exponent
  root0 := Elkies28.K28Q026.datum265.root
  root1 := Elkies28.K28Q026.datum266.root
  root2 := Elkies28.K28Q026.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28082, by decide⟩ ⟨28083, by decide⟩ ⟨28084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138336) = [(28082, 2), (28083, 2), (28084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum265 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum266 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum267 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum265 (mem140 Elkies28.K28Q026.datum265 hm0) ⟨28082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum266 (mem140 Elkies28.K28Q026.datum266 hm1) ⟨28083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum267 (mem140 Elkies28.K28Q026.datum267 hm2) ⟨28084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138336

namespace Row138337
local instance : Fact (Nat.Prime 325781) := ⟨Elkies28.K28Q026.datum268.prime⟩
noncomputable def split : SplitData 325781 where
  t0 := Elkies28.K28Q026.datum268.translatedRoot
  t1 := Elkies28.K28Q026.datum269.translatedRoot
  t2 := Elkies28.K28Q026.datum270.translatedRoot
  exponent := Elkies28.K28Q026.datum268.exponent
  root0 := Elkies28.K28Q026.datum268.root
  root1 := Elkies28.K28Q026.datum269.root
  root2 := Elkies28.K28Q026.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28085, by decide⟩ ⟨28086, by decide⟩ ⟨28087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138337) = [(28085, 2), (28086, 2), (28087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum268 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum269 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum270 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum268 (mem140 Elkies28.K28Q026.datum268 hm0) ⟨28085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum269 (mem140 Elkies28.K28Q026.datum269 hm1) ⟨28086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum270 (mem140 Elkies28.K28Q026.datum270 hm2) ⟨28087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138337

namespace Row138338
local instance : Fact (Nat.Prime 325783) := ⟨Elkies28.K28Q026.datum271.prime⟩
noncomputable def split : SplitData 325783 where
  t0 := Elkies28.K28Q026.datum271.translatedRoot
  t1 := Elkies28.K28Q026.datum272.translatedRoot
  t2 := Elkies28.K28Q026.datum273.translatedRoot
  exponent := Elkies28.K28Q026.datum271.exponent
  root0 := Elkies28.K28Q026.datum271.root
  root1 := Elkies28.K28Q026.datum272.root
  root2 := Elkies28.K28Q026.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28088, by decide⟩ ⟨28089, by decide⟩ ⟨28090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138338) = [(28088, 2), (28089, 2), (28090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum271 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum272 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum273 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum271 (mem140 Elkies28.K28Q026.datum271 hm0) ⟨28088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum272 (mem140 Elkies28.K28Q026.datum272 hm1) ⟨28089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum273 (mem140 Elkies28.K28Q026.datum273 hm2) ⟨28090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138338

namespace Row138339
local instance : Fact (Nat.Prime 325807) := ⟨Elkies28.K28Q026.datum274.prime⟩
noncomputable def split : SplitData 325807 where
  t0 := Elkies28.K28Q026.datum274.translatedRoot
  t1 := Elkies28.K28Q026.datum275.translatedRoot
  t2 := Elkies28.K28Q026.datum276.translatedRoot
  exponent := Elkies28.K28Q026.datum274.exponent
  root0 := Elkies28.K28Q026.datum274.root
  root1 := Elkies28.K28Q026.datum275.root
  root2 := Elkies28.K28Q026.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28091, by decide⟩ ⟨28092, by decide⟩ ⟨28093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138339) = [(28091, 2), (28092, 2), (28093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum274 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum275 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum276 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum274 (mem140 Elkies28.K28Q026.datum274 hm0) ⟨28091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum275 (mem140 Elkies28.K28Q026.datum275 hm1) ⟨28092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum276 (mem140 Elkies28.K28Q026.datum276 hm2) ⟨28093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138339

namespace Row138340
local instance : Fact (Nat.Prime 325891) := ⟨Elkies28.K28Q026.datum281.prime⟩
noncomputable def split : SplitData 325891 where
  t0 := Elkies28.K28Q026.datum281.translatedRoot
  t1 := Elkies28.K28Q026.datum282.translatedRoot
  t2 := Elkies28.K28Q026.datum283.translatedRoot
  exponent := Elkies28.K28Q026.datum281.exponent
  root0 := Elkies28.K28Q026.datum281.root
  root1 := Elkies28.K28Q026.datum282.root
  root2 := Elkies28.K28Q026.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28098, by decide⟩ ⟨28099, by decide⟩ ⟨28100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138340) = [(28098, 2), (28099, 2), (28100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum281 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum282 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum283 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum281 (mem140 Elkies28.K28Q026.datum281 hm0) ⟨28098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum282 (mem140 Elkies28.K28Q026.datum282 hm1) ⟨28099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum283 (mem140 Elkies28.K28Q026.datum283 hm2) ⟨28100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138340

namespace Row138341
local instance : Fact (Nat.Prime 326087) := ⟨Elkies28.K28Q026.datum294.prime⟩
noncomputable def split : SplitData 326087 where
  t0 := Elkies28.K28Q026.datum294.translatedRoot
  t1 := Elkies28.K28Q026.datum295.translatedRoot
  t2 := Elkies28.K28Q026.datum296.translatedRoot
  exponent := Elkies28.K28Q026.datum294.exponent
  root0 := Elkies28.K28Q026.datum294.root
  root1 := Elkies28.K28Q026.datum295.root
  root2 := Elkies28.K28Q026.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28111, by decide⟩ ⟨28112, by decide⟩ ⟨28113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138341) = [(28111, 2), (28112, 2), (28113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum294 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum295 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum296 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum294 (mem140 Elkies28.K28Q026.datum294 hm0) ⟨28111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum295 (mem140 Elkies28.K28Q026.datum295 hm1) ⟨28112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum296 (mem140 Elkies28.K28Q026.datum296 hm2) ⟨28113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138341

namespace Row138342
local instance : Fact (Nat.Prime 326099) := ⟨Elkies28.K28Q026.datum297.prime⟩
noncomputable def split : SplitData 326099 where
  t0 := Elkies28.K28Q026.datum297.translatedRoot
  t1 := Elkies28.K28Q026.datum298.translatedRoot
  t2 := Elkies28.K28Q026.datum299.translatedRoot
  exponent := Elkies28.K28Q026.datum297.exponent
  root0 := Elkies28.K28Q026.datum297.root
  root1 := Elkies28.K28Q026.datum298.root
  root2 := Elkies28.K28Q026.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28114, by decide⟩ ⟨28115, by decide⟩ ⟨28116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138342) = [(28114, 2), (28115, 2), (28116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum297 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum298 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum299 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum297 (mem140 Elkies28.K28Q026.datum297 hm0) ⟨28114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum298 (mem140 Elkies28.K28Q026.datum298 hm1) ⟨28115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum299 (mem140 Elkies28.K28Q026.datum299 hm2) ⟨28116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138342

namespace Row138343
local instance : Fact (Nat.Prime 326101) := ⟨Elkies28.K28Q026.datum300.prime⟩
noncomputable def split : SplitData 326101 where
  t0 := Elkies28.K28Q026.datum300.translatedRoot
  t1 := Elkies28.K28Q026.datum301.translatedRoot
  t2 := Elkies28.K28Q026.datum302.translatedRoot
  exponent := Elkies28.K28Q026.datum300.exponent
  root0 := Elkies28.K28Q026.datum300.root
  root1 := Elkies28.K28Q026.datum301.root
  root2 := Elkies28.K28Q026.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28117, by decide⟩ ⟨28118, by decide⟩ ⟨28119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138343) = [(28117, 2), (28118, 2), (28119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum300 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum301 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum302 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum300 (mem140 Elkies28.K28Q026.datum300 hm0) ⟨28117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum301 (mem140 Elkies28.K28Q026.datum301 hm1) ⟨28118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum302 (mem140 Elkies28.K28Q026.datum302 hm2) ⟨28119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138343

namespace Row138344
local instance : Fact (Nat.Prime 326143) := ⟨Elkies28.K28Q026.datum305.prime⟩
noncomputable def split : SplitData 326143 where
  t0 := Elkies28.K28Q026.datum305.translatedRoot
  t1 := Elkies28.K28Q026.datum306.translatedRoot
  t2 := Elkies28.K28Q026.datum307.translatedRoot
  exponent := Elkies28.K28Q026.datum305.exponent
  root0 := Elkies28.K28Q026.datum305.root
  root1 := Elkies28.K28Q026.datum306.root
  root2 := Elkies28.K28Q026.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28122, by decide⟩ ⟨28123, by decide⟩ ⟨28124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138344) = [(28122, 2), (28123, 2), (28124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum305 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum306 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum307 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum305 (mem140 Elkies28.K28Q026.datum305 hm0) ⟨28122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum306 (mem140 Elkies28.K28Q026.datum306 hm1) ⟨28123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum307 (mem140 Elkies28.K28Q026.datum307 hm2) ⟨28124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138344

namespace Row138345
local instance : Fact (Nat.Prime 326537) := ⟨Elkies28.K28Q026.datum319.prime⟩
noncomputable def split : SplitData 326537 where
  t0 := Elkies28.K28Q026.datum319.translatedRoot
  t1 := Elkies28.K28Q026.datum320.translatedRoot
  t2 := Elkies28.K28Q026.datum321.translatedRoot
  exponent := Elkies28.K28Q026.datum319.exponent
  root0 := Elkies28.K28Q026.datum319.root
  root1 := Elkies28.K28Q026.datum320.root
  root2 := Elkies28.K28Q026.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28136, by decide⟩ ⟨28137, by decide⟩ ⟨28138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138345) = [(28136, 2), (28137, 2), (28138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum319 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum320 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum321 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum319 (mem140 Elkies28.K28Q026.datum319 hm0) ⟨28136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum320 (mem140 Elkies28.K28Q026.datum320 hm1) ⟨28137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum321 (mem140 Elkies28.K28Q026.datum321 hm2) ⟨28138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138345

namespace Row138346
local instance : Fact (Nat.Prime 326593) := ⟨Elkies28.K28Q026.datum325.prime⟩
noncomputable def split : SplitData 326593 where
  t0 := Elkies28.K28Q026.datum325.translatedRoot
  t1 := Elkies28.K28Q026.datum326.translatedRoot
  t2 := Elkies28.K28Q026.datum327.translatedRoot
  exponent := Elkies28.K28Q026.datum325.exponent
  root0 := Elkies28.K28Q026.datum325.root
  root1 := Elkies28.K28Q026.datum326.root
  root2 := Elkies28.K28Q026.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28142, by decide⟩ ⟨28143, by decide⟩ ⟨28144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138346) = [(28142, 2), (28143, 2), (28144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum325 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum326 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum327 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum325 (mem140 Elkies28.K28Q026.datum325 hm0) ⟨28142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum326 (mem140 Elkies28.K28Q026.datum326 hm1) ⟨28143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum327 (mem140 Elkies28.K28Q026.datum327 hm2) ⟨28144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138346

namespace Row138347
local instance : Fact (Nat.Prime 326609) := ⟨Elkies28.K28Q026.datum328.prime⟩
noncomputable def split : SplitData 326609 where
  t0 := Elkies28.K28Q026.datum328.translatedRoot
  t1 := Elkies28.K28Q026.datum329.translatedRoot
  t2 := Elkies28.K28Q026.datum330.translatedRoot
  exponent := Elkies28.K28Q026.datum328.exponent
  root0 := Elkies28.K28Q026.datum328.root
  root1 := Elkies28.K28Q026.datum329.root
  root2 := Elkies28.K28Q026.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28145, by decide⟩ ⟨28146, by decide⟩ ⟨28147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138347) = [(28145, 2), (28146, 2), (28147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum328 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum329 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q026.datum330 ∈ Elkies28.K28C140.rawData := by simp [Elkies28.K28C140.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q026.datum328 (mem140 Elkies28.K28Q026.datum328 hm0) ⟨28145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum329 (mem140 Elkies28.K28Q026.datum329 hm1) ⟨28146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q026.datum330 (mem140 Elkies28.K28Q026.datum330 hm2) ⟨28147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138347

def part000 : List (Fin 149155) := [rowFin 138248, rowFin 138249, rowFin 138250, rowFin 138251, rowFin 138252, rowFin 138253, rowFin 138254, rowFin 138255, rowFin 138256, rowFin 138257]

def part001 : List (Fin 149155) := [rowFin 138258, rowFin 138259, rowFin 138260, rowFin 138261, rowFin 138262, rowFin 138263, rowFin 138264, rowFin 138265, rowFin 138266, rowFin 138267]

def part002 : List (Fin 149155) := [rowFin 138268, rowFin 138269, rowFin 138270, rowFin 138271, rowFin 138272, rowFin 138273, rowFin 138274, rowFin 138275, rowFin 138276, rowFin 138277]

def part003 : List (Fin 149155) := [rowFin 138278, rowFin 138279, rowFin 138280, rowFin 138281, rowFin 138282, rowFin 138283, rowFin 138284, rowFin 138285, rowFin 138286, rowFin 138287]

def part004 : List (Fin 149155) := [rowFin 138288, rowFin 138289, rowFin 138290, rowFin 138291, rowFin 138292, rowFin 138293, rowFin 138294, rowFin 138295, rowFin 138296, rowFin 138297]

def part005 : List (Fin 149155) := [rowFin 138298, rowFin 138299, rowFin 138300, rowFin 138301, rowFin 138302, rowFin 138303, rowFin 138304, rowFin 138305, rowFin 138306, rowFin 138307]

def part006 : List (Fin 149155) := [rowFin 138308, rowFin 138309, rowFin 138310, rowFin 138311, rowFin 138312, rowFin 138313, rowFin 138314, rowFin 138315, rowFin 138316, rowFin 138317]

def part007 : List (Fin 149155) := [rowFin 138318, rowFin 138319, rowFin 138320, rowFin 138321, rowFin 138322, rowFin 138323, rowFin 138324, rowFin 138325, rowFin 138326, rowFin 138327]

def part008 : List (Fin 149155) := [rowFin 138328, rowFin 138329, rowFin 138330, rowFin 138331, rowFin 138332, rowFin 138333, rowFin 138334, rowFin 138335, rowFin 138336, rowFin 138337]

def part009 : List (Fin 149155) := [rowFin 138338, rowFin 138339, rowFin 138340, rowFin 138341, rowFin 138342, rowFin 138343, rowFin 138344, rowFin 138345, rowFin 138346, rowFin 138347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138248.done (And.intro Row138249.done (And.intro Row138250.done (And.intro Row138251.done (And.intro Row138252.done (And.intro Row138253.done (And.intro Row138254.done (And.intro Row138255.done (And.intro Row138256.done (Row138257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138258.done (And.intro Row138259.done (And.intro Row138260.done (And.intro Row138261.done (And.intro Row138262.done (And.intro Row138263.done (And.intro Row138264.done (And.intro Row138265.done (And.intro Row138266.done (Row138267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138268.done (And.intro Row138269.done (And.intro Row138270.done (And.intro Row138271.done (And.intro Row138272.done (And.intro Row138273.done (And.intro Row138274.done (And.intro Row138275.done (And.intro Row138276.done (Row138277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138278.done (And.intro Row138279.done (And.intro Row138280.done (And.intro Row138281.done (And.intro Row138282.done (And.intro Row138283.done (And.intro Row138284.done (And.intro Row138285.done (And.intro Row138286.done (Row138287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138288.done (And.intro Row138289.done (And.intro Row138290.done (And.intro Row138291.done (And.intro Row138292.done (And.intro Row138293.done (And.intro Row138294.done (And.intro Row138295.done (And.intro Row138296.done (Row138297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138298.done (And.intro Row138299.done (And.intro Row138300.done (And.intro Row138301.done (And.intro Row138302.done (And.intro Row138303.done (And.intro Row138304.done (And.intro Row138305.done (And.intro Row138306.done (Row138307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138308.done (And.intro Row138309.done (And.intro Row138310.done (And.intro Row138311.done (And.intro Row138312.done (And.intro Row138313.done (And.intro Row138314.done (And.intro Row138315.done (And.intro Row138316.done (Row138317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138318.done (And.intro Row138319.done (And.intro Row138320.done (And.intro Row138321.done (And.intro Row138322.done (And.intro Row138323.done (And.intro Row138324.done (And.intro Row138325.done (And.intro Row138326.done (Row138327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138328.done (And.intro Row138329.done (And.intro Row138330.done (And.intro Row138331.done (And.intro Row138332.done (And.intro Row138333.done (And.intro Row138334.done (And.intro Row138335.done (And.intro Row138336.done (Row138337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138338.done (And.intro Row138339.done (And.intro Row138340.done (And.intro Row138341.done (And.intro Row138342.done (And.intro Row138343.done (And.intro Row138344.done (And.intro Row138345.done (And.intro Row138346.done (Row138347.done)))))))))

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
end Elkies28.ScalarShards.G047
