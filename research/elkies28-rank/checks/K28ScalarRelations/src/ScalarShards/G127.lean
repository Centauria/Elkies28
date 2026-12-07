import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z028

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G127
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem377 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C377.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem378 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C378.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem379 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C379.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem380 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C380.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N047.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

namespace Row146248
local instance : Fact (Nat.Prime 959867) := ⟨Elkies28.K28Z028.datum101.prime⟩
noncomputable def split : SplitData 959867 where
  t0 := Elkies28.K28Z028.datum101.translatedRoot
  t1 := Elkies28.K28Z028.datum102.translatedRoot
  t2 := Elkies28.K28Z028.datum103.translatedRoot
  exponent := Elkies28.K28Z028.datum101.exponent
  root0 := Elkies28.K28Z028.datum101.root
  root1 := Elkies28.K28Z028.datum102.root
  root2 := Elkies28.K28Z028.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75518, by decide⟩ ⟨75519, by decide⟩ ⟨75520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146248) = [(75518, 2), (75519, 2), (75520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum101 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum102 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum103 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum101 (mem377 Elkies28.K28Z028.datum101 hm0) ⟨75518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum102 (mem377 Elkies28.K28Z028.datum102 hm1) ⟨75519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum103 (mem377 Elkies28.K28Z028.datum103 hm2) ⟨75520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146248

namespace Row146249
local instance : Fact (Nat.Prime 959941) := ⟨Elkies28.K28Z028.datum107.prime⟩
noncomputable def split : SplitData 959941 where
  t0 := Elkies28.K28Z028.datum107.translatedRoot
  t1 := Elkies28.K28Z028.datum108.translatedRoot
  t2 := Elkies28.K28Z028.datum109.translatedRoot
  exponent := Elkies28.K28Z028.datum107.exponent
  root0 := Elkies28.K28Z028.datum107.root
  root1 := Elkies28.K28Z028.datum108.root
  root2 := Elkies28.K28Z028.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75524, by decide⟩ ⟨75525, by decide⟩ ⟨75526, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146249) = [(75524, 2), (75525, 2), (75526, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum107 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum108 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum109 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum107 (mem377 Elkies28.K28Z028.datum107 hm0) ⟨75524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum108 (mem377 Elkies28.K28Z028.datum108 hm1) ⟨75525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum109 (mem377 Elkies28.K28Z028.datum109 hm2) ⟨75526, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146249

namespace Row146250
local instance : Fact (Nat.Prime 959947) := ⟨Elkies28.K28Z028.datum110.prime⟩
noncomputable def split : SplitData 959947 where
  t0 := Elkies28.K28Z028.datum110.translatedRoot
  t1 := Elkies28.K28Z028.datum111.translatedRoot
  t2 := Elkies28.K28Z028.datum112.translatedRoot
  exponent := Elkies28.K28Z028.datum110.exponent
  root0 := Elkies28.K28Z028.datum110.root
  root1 := Elkies28.K28Z028.datum111.root
  root2 := Elkies28.K28Z028.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75527, by decide⟩ ⟨75528, by decide⟩ ⟨75529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146250) = [(75527, 2), (75528, 2), (75529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum110 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum111 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum112 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum110 (mem377 Elkies28.K28Z028.datum110 hm0) ⟨75527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum111 (mem377 Elkies28.K28Z028.datum111 hm1) ⟨75528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum112 (mem377 Elkies28.K28Z028.datum112 hm2) ⟨75529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146250

namespace Row146251
local instance : Fact (Nat.Prime 959969) := ⟨Elkies28.K28Z028.datum113.prime⟩
noncomputable def split : SplitData 959969 where
  t0 := Elkies28.K28Z028.datum113.translatedRoot
  t1 := Elkies28.K28Z028.datum114.translatedRoot
  t2 := Elkies28.K28Z028.datum115.translatedRoot
  exponent := Elkies28.K28Z028.datum113.exponent
  root0 := Elkies28.K28Z028.datum113.root
  root1 := Elkies28.K28Z028.datum114.root
  root2 := Elkies28.K28Z028.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75530, by decide⟩ ⟨75531, by decide⟩ ⟨75532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146251) = [(75530, 2), (75531, 2), (75532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum113 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum114 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum115 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum113 (mem377 Elkies28.K28Z028.datum113 hm0) ⟨75530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum114 (mem377 Elkies28.K28Z028.datum114 hm1) ⟨75531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum115 (mem377 Elkies28.K28Z028.datum115 hm2) ⟨75532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146251

namespace Row146252
local instance : Fact (Nat.Prime 960077) := ⟨Elkies28.K28Z028.datum118.prime⟩
noncomputable def split : SplitData 960077 where
  t0 := Elkies28.K28Z028.datum118.translatedRoot
  t1 := Elkies28.K28Z028.datum119.translatedRoot
  t2 := Elkies28.K28Z028.datum120.translatedRoot
  exponent := Elkies28.K28Z028.datum118.exponent
  root0 := Elkies28.K28Z028.datum118.root
  root1 := Elkies28.K28Z028.datum119.root
  root2 := Elkies28.K28Z028.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75535, by decide⟩ ⟨75536, by decide⟩ ⟨75537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146252) = [(75535, 2), (75536, 2), (75537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum118 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum119 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum120 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum118 (mem377 Elkies28.K28Z028.datum118 hm0) ⟨75535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum119 (mem377 Elkies28.K28Z028.datum119 hm1) ⟨75536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum120 (mem377 Elkies28.K28Z028.datum120 hm2) ⟨75537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146252

namespace Row146253
local instance : Fact (Nat.Prime 960173) := ⟨Elkies28.K28Z028.datum126.prime⟩
noncomputable def split : SplitData 960173 where
  t0 := Elkies28.K28Z028.datum126.translatedRoot
  t1 := Elkies28.K28Z028.datum127.translatedRoot
  t2 := Elkies28.K28Z028.datum128.translatedRoot
  exponent := Elkies28.K28Z028.datum126.exponent
  root0 := Elkies28.K28Z028.datum126.root
  root1 := Elkies28.K28Z028.datum127.root
  root2 := Elkies28.K28Z028.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75543, by decide⟩ ⟨75544, by decide⟩ ⟨75545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146253) = [(75543, 2), (75544, 2), (75545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum126 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum127 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum128 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum126 (mem377 Elkies28.K28Z028.datum126 hm0) ⟨75543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum127 (mem377 Elkies28.K28Z028.datum127 hm1) ⟨75544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum128 (mem377 Elkies28.K28Z028.datum128 hm2) ⟨75545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146253

namespace Row146254
local instance : Fact (Nat.Prime 960217) := ⟨Elkies28.K28Z028.datum129.prime⟩
noncomputable def split : SplitData 960217 where
  t0 := Elkies28.K28Z028.datum129.translatedRoot
  t1 := Elkies28.K28Z028.datum130.translatedRoot
  t2 := Elkies28.K28Z028.datum131.translatedRoot
  exponent := Elkies28.K28Z028.datum129.exponent
  root0 := Elkies28.K28Z028.datum129.root
  root1 := Elkies28.K28Z028.datum130.root
  root2 := Elkies28.K28Z028.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75546, by decide⟩ ⟨75547, by decide⟩ ⟨75548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146254) = [(75546, 2), (75547, 2), (75548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum129 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum130 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum131 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum129 (mem377 Elkies28.K28Z028.datum129 hm0) ⟨75546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum130 (mem377 Elkies28.K28Z028.datum130 hm1) ⟨75547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum131 (mem377 Elkies28.K28Z028.datum131 hm2) ⟨75548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146254

namespace Row146255
local instance : Fact (Nat.Prime 960229) := ⟨Elkies28.K28Z028.datum132.prime⟩
noncomputable def split : SplitData 960229 where
  t0 := Elkies28.K28Z028.datum132.translatedRoot
  t1 := Elkies28.K28Z028.datum133.translatedRoot
  t2 := Elkies28.K28Z028.datum134.translatedRoot
  exponent := Elkies28.K28Z028.datum132.exponent
  root0 := Elkies28.K28Z028.datum132.root
  root1 := Elkies28.K28Z028.datum133.root
  root2 := Elkies28.K28Z028.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75549, by decide⟩ ⟨75550, by decide⟩ ⟨75551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146255) = [(75549, 2), (75550, 2), (75551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum132 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum133 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum134 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum132 (mem377 Elkies28.K28Z028.datum132 hm0) ⟨75549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum133 (mem377 Elkies28.K28Z028.datum133 hm1) ⟨75550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum134 (mem377 Elkies28.K28Z028.datum134 hm2) ⟨75551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146255

namespace Row146256
local instance : Fact (Nat.Prime 960259) := ⟨Elkies28.K28Z028.datum136.prime⟩
noncomputable def split : SplitData 960259 where
  t0 := Elkies28.K28Z028.datum136.translatedRoot
  t1 := Elkies28.K28Z028.datum137.translatedRoot
  t2 := Elkies28.K28Z028.datum138.translatedRoot
  exponent := Elkies28.K28Z028.datum136.exponent
  root0 := Elkies28.K28Z028.datum136.root
  root1 := Elkies28.K28Z028.datum137.root
  root2 := Elkies28.K28Z028.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75553, by decide⟩ ⟨75554, by decide⟩ ⟨75555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146256) = [(75553, 2), (75554, 2), (75555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum136 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum137 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum138 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum136 (mem377 Elkies28.K28Z028.datum136 hm0) ⟨75553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum137 (mem377 Elkies28.K28Z028.datum137 hm1) ⟨75554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum138 (mem377 Elkies28.K28Z028.datum138 hm2) ⟨75555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146256

namespace Row146257
local instance : Fact (Nat.Prime 960353) := ⟨Elkies28.K28Z028.datum142.prime⟩
noncomputable def split : SplitData 960353 where
  t0 := Elkies28.K28Z028.datum142.translatedRoot
  t1 := Elkies28.K28Z028.datum143.translatedRoot
  t2 := Elkies28.K28Z028.datum144.translatedRoot
  exponent := Elkies28.K28Z028.datum142.exponent
  root0 := Elkies28.K28Z028.datum142.root
  root1 := Elkies28.K28Z028.datum143.root
  root2 := Elkies28.K28Z028.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75559, by decide⟩ ⟨75560, by decide⟩ ⟨75561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146257) = [(75559, 2), (75560, 2), (75561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum142 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum143 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum144 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum142 (mem377 Elkies28.K28Z028.datum142 hm0) ⟨75559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum143 (mem377 Elkies28.K28Z028.datum143 hm1) ⟨75560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum144 (mem377 Elkies28.K28Z028.datum144 hm2) ⟨75561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146257

namespace Row146258
local instance : Fact (Nat.Prime 960467) := ⟨Elkies28.K28Z028.datum149.prime⟩
noncomputable def split : SplitData 960467 where
  t0 := Elkies28.K28Z028.datum149.translatedRoot
  t1 := Elkies28.K28Z028.datum150.translatedRoot
  t2 := Elkies28.K28Z028.datum151.translatedRoot
  exponent := Elkies28.K28Z028.datum149.exponent
  root0 := Elkies28.K28Z028.datum149.root
  root1 := Elkies28.K28Z028.datum150.root
  root2 := Elkies28.K28Z028.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75566, by decide⟩ ⟨75567, by decide⟩ ⟨75568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146258) = [(75566, 2), (75567, 2), (75568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum149 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum150 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum151 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum149 (mem377 Elkies28.K28Z028.datum149 hm0) ⟨75566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum150 (mem377 Elkies28.K28Z028.datum150 hm1) ⟨75567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum151 (mem377 Elkies28.K28Z028.datum151 hm2) ⟨75568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146258

namespace Row146259
local instance : Fact (Nat.Prime 960667) := ⟨Elkies28.K28Z028.datum159.prime⟩
noncomputable def split : SplitData 960667 where
  t0 := Elkies28.K28Z028.datum159.translatedRoot
  t1 := Elkies28.K28Z028.datum160.translatedRoot
  t2 := Elkies28.K28Z028.datum161.translatedRoot
  exponent := Elkies28.K28Z028.datum159.exponent
  root0 := Elkies28.K28Z028.datum159.root
  root1 := Elkies28.K28Z028.datum160.root
  root2 := Elkies28.K28Z028.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75576, by decide⟩ ⟨75577, by decide⟩ ⟨75578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146259) = [(75576, 2), (75577, 2), (75578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum159 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum160 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum161 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum159 (mem377 Elkies28.K28Z028.datum159 hm0) ⟨75576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum160 (mem377 Elkies28.K28Z028.datum160 hm1) ⟨75577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum161 (mem377 Elkies28.K28Z028.datum161 hm2) ⟨75578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146259

namespace Row146260
local instance : Fact (Nat.Prime 960677) := ⟨Elkies28.K28Z028.datum162.prime⟩
noncomputable def split : SplitData 960677 where
  t0 := Elkies28.K28Z028.datum162.translatedRoot
  t1 := Elkies28.K28Z028.datum163.translatedRoot
  t2 := Elkies28.K28Z028.datum164.translatedRoot
  exponent := Elkies28.K28Z028.datum162.exponent
  root0 := Elkies28.K28Z028.datum162.root
  root1 := Elkies28.K28Z028.datum163.root
  root2 := Elkies28.K28Z028.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75579, by decide⟩ ⟨75580, by decide⟩ ⟨75581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146260) = [(75579, 2), (75580, 2), (75581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum162 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum163 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum164 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum162 (mem377 Elkies28.K28Z028.datum162 hm0) ⟨75579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum163 (mem377 Elkies28.K28Z028.datum163 hm1) ⟨75580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum164 (mem377 Elkies28.K28Z028.datum164 hm2) ⟨75581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146260

namespace Row146261
local instance : Fact (Nat.Prime 960737) := ⟨Elkies28.K28Z028.datum168.prime⟩
noncomputable def split : SplitData 960737 where
  t0 := Elkies28.K28Z028.datum168.translatedRoot
  t1 := Elkies28.K28Z028.datum169.translatedRoot
  t2 := Elkies28.K28Z028.datum170.translatedRoot
  exponent := Elkies28.K28Z028.datum168.exponent
  root0 := Elkies28.K28Z028.datum168.root
  root1 := Elkies28.K28Z028.datum169.root
  root2 := Elkies28.K28Z028.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75585, by decide⟩ ⟨75586, by decide⟩ ⟨75587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146261) = [(75585, 2), (75586, 2), (75587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum168 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum169 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum170 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum168 (mem377 Elkies28.K28Z028.datum168 hm0) ⟨75585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum169 (mem377 Elkies28.K28Z028.datum169 hm1) ⟨75586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum170 (mem377 Elkies28.K28Z028.datum170 hm2) ⟨75587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146261

namespace Row146262
local instance : Fact (Nat.Prime 960937) := ⟨Elkies28.K28Z028.datum174.prime⟩
noncomputable def split : SplitData 960937 where
  t0 := Elkies28.K28Z028.datum174.translatedRoot
  t1 := Elkies28.K28Z028.datum175.translatedRoot
  t2 := Elkies28.K28Z028.datum176.translatedRoot
  exponent := Elkies28.K28Z028.datum174.exponent
  root0 := Elkies28.K28Z028.datum174.root
  root1 := Elkies28.K28Z028.datum175.root
  root2 := Elkies28.K28Z028.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75591, by decide⟩ ⟨75592, by decide⟩ ⟨75593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146262) = [(75591, 2), (75592, 2), (75593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum174 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum175 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum176 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum174 (mem377 Elkies28.K28Z028.datum174 hm0) ⟨75591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum175 (mem377 Elkies28.K28Z028.datum175 hm1) ⟨75592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum176 (mem377 Elkies28.K28Z028.datum176 hm2) ⟨75593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146262

namespace Row146263
local instance : Fact (Nat.Prime 960991) := ⟨Elkies28.K28Z028.datum181.prime⟩
noncomputable def split : SplitData 960991 where
  t0 := Elkies28.K28Z028.datum181.translatedRoot
  t1 := Elkies28.K28Z028.datum182.translatedRoot
  t2 := Elkies28.K28Z028.datum183.translatedRoot
  exponent := Elkies28.K28Z028.datum181.exponent
  root0 := Elkies28.K28Z028.datum181.root
  root1 := Elkies28.K28Z028.datum182.root
  root2 := Elkies28.K28Z028.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75598, by decide⟩ ⟨75599, by decide⟩ ⟨75600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146263) = [(75598, 2), (75599, 2), (75600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum181 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum182 ∈ Elkies28.K28C377.rawData := by simp [Elkies28.K28C377.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum183 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum181 (mem377 Elkies28.K28Z028.datum181 hm0) ⟨75598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum182 (mem377 Elkies28.K28Z028.datum182 hm1) ⟨75599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum183 (mem378 Elkies28.K28Z028.datum183 hm2) ⟨75600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146263

namespace Row146264
local instance : Fact (Nat.Prime 961021) := ⟨Elkies28.K28Z028.datum185.prime⟩
noncomputable def split : SplitData 961021 where
  t0 := Elkies28.K28Z028.datum185.translatedRoot
  t1 := Elkies28.K28Z028.datum186.translatedRoot
  t2 := Elkies28.K28Z028.datum187.translatedRoot
  exponent := Elkies28.K28Z028.datum185.exponent
  root0 := Elkies28.K28Z028.datum185.root
  root1 := Elkies28.K28Z028.datum186.root
  root2 := Elkies28.K28Z028.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75602, by decide⟩ ⟨75603, by decide⟩ ⟨75604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146264) = [(75602, 2), (75603, 2), (75604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum185 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum186 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum187 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum185 (mem378 Elkies28.K28Z028.datum185 hm0) ⟨75602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum186 (mem378 Elkies28.K28Z028.datum186 hm1) ⟨75603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum187 (mem378 Elkies28.K28Z028.datum187 hm2) ⟨75604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146264

namespace Row146265
local instance : Fact (Nat.Prime 961097) := ⟨Elkies28.K28Z028.datum195.prime⟩
noncomputable def split : SplitData 961097 where
  t0 := Elkies28.K28Z028.datum195.translatedRoot
  t1 := Elkies28.K28Z028.datum196.translatedRoot
  t2 := Elkies28.K28Z028.datum197.translatedRoot
  exponent := Elkies28.K28Z028.datum195.exponent
  root0 := Elkies28.K28Z028.datum195.root
  root1 := Elkies28.K28Z028.datum196.root
  root2 := Elkies28.K28Z028.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75612, by decide⟩ ⟨75613, by decide⟩ ⟨75614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146265) = [(75612, 2), (75613, 2), (75614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum195 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum196 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum197 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum195 (mem378 Elkies28.K28Z028.datum195 hm0) ⟨75612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum196 (mem378 Elkies28.K28Z028.datum196 hm1) ⟨75613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum197 (mem378 Elkies28.K28Z028.datum197 hm2) ⟨75614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146265

namespace Row146266
local instance : Fact (Nat.Prime 961157) := ⟨Elkies28.K28Z028.datum203.prime⟩
noncomputable def split : SplitData 961157 where
  t0 := Elkies28.K28Z028.datum203.translatedRoot
  t1 := Elkies28.K28Z028.datum204.translatedRoot
  t2 := Elkies28.K28Z028.datum205.translatedRoot
  exponent := Elkies28.K28Z028.datum203.exponent
  root0 := Elkies28.K28Z028.datum203.root
  root1 := Elkies28.K28Z028.datum204.root
  root2 := Elkies28.K28Z028.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75620, by decide⟩ ⟨75621, by decide⟩ ⟨75622, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146266) = [(75620, 2), (75621, 2), (75622, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum203 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum204 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum205 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum203 (mem378 Elkies28.K28Z028.datum203 hm0) ⟨75620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum204 (mem378 Elkies28.K28Z028.datum204 hm1) ⟨75621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum205 (mem378 Elkies28.K28Z028.datum205 hm2) ⟨75622, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146266

namespace Row146267
local instance : Fact (Nat.Prime 961201) := ⟨Elkies28.K28Z028.datum208.prime⟩
noncomputable def split : SplitData 961201 where
  t0 := Elkies28.K28Z028.datum208.translatedRoot
  t1 := Elkies28.K28Z028.datum209.translatedRoot
  t2 := Elkies28.K28Z028.datum210.translatedRoot
  exponent := Elkies28.K28Z028.datum208.exponent
  root0 := Elkies28.K28Z028.datum208.root
  root1 := Elkies28.K28Z028.datum209.root
  root2 := Elkies28.K28Z028.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75625, by decide⟩ ⟨75626, by decide⟩ ⟨75627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146267) = [(75625, 2), (75626, 2), (75627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum208 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum209 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum210 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum208 (mem378 Elkies28.K28Z028.datum208 hm0) ⟨75625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum209 (mem378 Elkies28.K28Z028.datum209 hm1) ⟨75626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum210 (mem378 Elkies28.K28Z028.datum210 hm2) ⟨75627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146267

namespace Row146268
local instance : Fact (Nat.Prime 961243) := ⟨Elkies28.K28Z028.datum211.prime⟩
noncomputable def split : SplitData 961243 where
  t0 := Elkies28.K28Z028.datum211.translatedRoot
  t1 := Elkies28.K28Z028.datum212.translatedRoot
  t2 := Elkies28.K28Z028.datum213.translatedRoot
  exponent := Elkies28.K28Z028.datum211.exponent
  root0 := Elkies28.K28Z028.datum211.root
  root1 := Elkies28.K28Z028.datum212.root
  root2 := Elkies28.K28Z028.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75628, by decide⟩ ⟨75629, by decide⟩ ⟨75630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146268) = [(75628, 2), (75629, 2), (75630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum211 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum212 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum213 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum211 (mem378 Elkies28.K28Z028.datum211 hm0) ⟨75628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum212 (mem378 Elkies28.K28Z028.datum212 hm1) ⟨75629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum213 (mem378 Elkies28.K28Z028.datum213 hm2) ⟨75630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146268

namespace Row146269
local instance : Fact (Nat.Prime 961339) := ⟨Elkies28.K28Z028.datum216.prime⟩
noncomputable def split : SplitData 961339 where
  t0 := Elkies28.K28Z028.datum216.translatedRoot
  t1 := Elkies28.K28Z028.datum217.translatedRoot
  t2 := Elkies28.K28Z028.datum218.translatedRoot
  exponent := Elkies28.K28Z028.datum216.exponent
  root0 := Elkies28.K28Z028.datum216.root
  root1 := Elkies28.K28Z028.datum217.root
  root2 := Elkies28.K28Z028.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75633, by decide⟩ ⟨75634, by decide⟩ ⟨75635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146269) = [(75633, 2), (75634, 2), (75635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum216 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum217 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum218 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum216 (mem378 Elkies28.K28Z028.datum216 hm0) ⟨75633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum217 (mem378 Elkies28.K28Z028.datum217 hm1) ⟨75634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum218 (mem378 Elkies28.K28Z028.datum218 hm2) ⟨75635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146269

namespace Row146270
local instance : Fact (Nat.Prime 961547) := ⟨Elkies28.K28Z028.datum230.prime⟩
noncomputable def split : SplitData 961547 where
  t0 := Elkies28.K28Z028.datum230.translatedRoot
  t1 := Elkies28.K28Z028.datum231.translatedRoot
  t2 := Elkies28.K28Z028.datum232.translatedRoot
  exponent := Elkies28.K28Z028.datum230.exponent
  root0 := Elkies28.K28Z028.datum230.root
  root1 := Elkies28.K28Z028.datum231.root
  root2 := Elkies28.K28Z028.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75647, by decide⟩ ⟨75648, by decide⟩ ⟨75649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146270) = [(75647, 2), (75648, 2), (75649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum230 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum231 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum232 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum230 (mem378 Elkies28.K28Z028.datum230 hm0) ⟨75647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum231 (mem378 Elkies28.K28Z028.datum231 hm1) ⟨75648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum232 (mem378 Elkies28.K28Z028.datum232 hm2) ⟨75649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146270

namespace Row146271
local instance : Fact (Nat.Prime 961619) := ⟨Elkies28.K28Z028.datum235.prime⟩
noncomputable def split : SplitData 961619 where
  t0 := Elkies28.K28Z028.datum235.translatedRoot
  t1 := Elkies28.K28Z028.datum236.translatedRoot
  t2 := Elkies28.K28Z028.datum237.translatedRoot
  exponent := Elkies28.K28Z028.datum235.exponent
  root0 := Elkies28.K28Z028.datum235.root
  root1 := Elkies28.K28Z028.datum236.root
  root2 := Elkies28.K28Z028.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75652, by decide⟩ ⟨75653, by decide⟩ ⟨75654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146271) = [(75652, 2), (75653, 2), (75654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum235 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum236 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum237 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum235 (mem378 Elkies28.K28Z028.datum235 hm0) ⟨75652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum236 (mem378 Elkies28.K28Z028.datum236 hm1) ⟨75653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum237 (mem378 Elkies28.K28Z028.datum237 hm2) ⟨75654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146271

namespace Row146272
local instance : Fact (Nat.Prime 961747) := ⟨Elkies28.K28Z028.datum249.prime⟩
noncomputable def split : SplitData 961747 where
  t0 := Elkies28.K28Z028.datum249.translatedRoot
  t1 := Elkies28.K28Z028.datum250.translatedRoot
  t2 := Elkies28.K28Z028.datum251.translatedRoot
  exponent := Elkies28.K28Z028.datum249.exponent
  root0 := Elkies28.K28Z028.datum249.root
  root1 := Elkies28.K28Z028.datum250.root
  root2 := Elkies28.K28Z028.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75666, by decide⟩ ⟨75667, by decide⟩ ⟨75668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146272) = [(75666, 2), (75667, 2), (75668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum249 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum250 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum251 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum249 (mem378 Elkies28.K28Z028.datum249 hm0) ⟨75666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum250 (mem378 Elkies28.K28Z028.datum250 hm1) ⟨75667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum251 (mem378 Elkies28.K28Z028.datum251 hm2) ⟨75668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146272

namespace Row146273
local instance : Fact (Nat.Prime 961813) := ⟨Elkies28.K28Z028.datum258.prime⟩
noncomputable def split : SplitData 961813 where
  t0 := Elkies28.K28Z028.datum258.translatedRoot
  t1 := Elkies28.K28Z028.datum259.translatedRoot
  t2 := Elkies28.K28Z028.datum260.translatedRoot
  exponent := Elkies28.K28Z028.datum258.exponent
  root0 := Elkies28.K28Z028.datum258.root
  root1 := Elkies28.K28Z028.datum259.root
  root2 := Elkies28.K28Z028.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75675, by decide⟩ ⟨75676, by decide⟩ ⟨75677, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146273) = [(75675, 2), (75676, 2), (75677, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum258 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum259 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum260 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum258 (mem378 Elkies28.K28Z028.datum258 hm0) ⟨75675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum259 (mem378 Elkies28.K28Z028.datum259 hm1) ⟨75676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum260 (mem378 Elkies28.K28Z028.datum260 hm2) ⟨75677, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146273

namespace Row146274
local instance : Fact (Nat.Prime 961841) := ⟨Elkies28.K28Z028.datum261.prime⟩
noncomputable def split : SplitData 961841 where
  t0 := Elkies28.K28Z028.datum261.translatedRoot
  t1 := Elkies28.K28Z028.datum262.translatedRoot
  t2 := Elkies28.K28Z028.datum263.translatedRoot
  exponent := Elkies28.K28Z028.datum261.exponent
  root0 := Elkies28.K28Z028.datum261.root
  root1 := Elkies28.K28Z028.datum262.root
  root2 := Elkies28.K28Z028.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75678, by decide⟩ ⟨75679, by decide⟩ ⟨75680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146274) = [(75678, 2), (75679, 2), (75680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum261 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum262 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum263 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum261 (mem378 Elkies28.K28Z028.datum261 hm0) ⟨75678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum262 (mem378 Elkies28.K28Z028.datum262 hm1) ⟨75679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum263 (mem378 Elkies28.K28Z028.datum263 hm2) ⟨75680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146274

namespace Row146275
local instance : Fact (Nat.Prime 961937) := ⟨Elkies28.K28Z028.datum266.prime⟩
noncomputable def split : SplitData 961937 where
  t0 := Elkies28.K28Z028.datum266.translatedRoot
  t1 := Elkies28.K28Z028.datum267.translatedRoot
  t2 := Elkies28.K28Z028.datum268.translatedRoot
  exponent := Elkies28.K28Z028.datum266.exponent
  root0 := Elkies28.K28Z028.datum266.root
  root1 := Elkies28.K28Z028.datum267.root
  root2 := Elkies28.K28Z028.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75683, by decide⟩ ⟨75684, by decide⟩ ⟨75685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146275) = [(75683, 2), (75684, 2), (75685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum266 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum267 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum268 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum266 (mem378 Elkies28.K28Z028.datum266 hm0) ⟨75683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum267 (mem378 Elkies28.K28Z028.datum267 hm1) ⟨75684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum268 (mem378 Elkies28.K28Z028.datum268 hm2) ⟨75685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146275

namespace Row146276
local instance : Fact (Nat.Prime 961957) := ⟨Elkies28.K28Z028.datum270.prime⟩
noncomputable def split : SplitData 961957 where
  t0 := Elkies28.K28Z028.datum270.translatedRoot
  t1 := Elkies28.K28Z028.datum271.translatedRoot
  t2 := Elkies28.K28Z028.datum272.translatedRoot
  exponent := Elkies28.K28Z028.datum270.exponent
  root0 := Elkies28.K28Z028.datum270.root
  root1 := Elkies28.K28Z028.datum271.root
  root2 := Elkies28.K28Z028.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75687, by decide⟩ ⟨75688, by decide⟩ ⟨75689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146276) = [(75687, 2), (75688, 2), (75689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum270 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum271 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum272 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum270 (mem378 Elkies28.K28Z028.datum270 hm0) ⟨75687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum271 (mem378 Elkies28.K28Z028.datum271 hm1) ⟨75688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum272 (mem378 Elkies28.K28Z028.datum272 hm2) ⟨75689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146276

namespace Row146277
local instance : Fact (Nat.Prime 962119) := ⟨Elkies28.K28Z028.datum282.prime⟩
noncomputable def split : SplitData 962119 where
  t0 := Elkies28.K28Z028.datum282.translatedRoot
  t1 := Elkies28.K28Z028.datum283.translatedRoot
  t2 := Elkies28.K28Z028.datum284.translatedRoot
  exponent := Elkies28.K28Z028.datum282.exponent
  root0 := Elkies28.K28Z028.datum282.root
  root1 := Elkies28.K28Z028.datum283.root
  root2 := Elkies28.K28Z028.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75699, by decide⟩ ⟨75700, by decide⟩ ⟨75701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146277) = [(75699, 2), (75700, 2), (75701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum282 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum283 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum284 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum282 (mem378 Elkies28.K28Z028.datum282 hm0) ⟨75699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum283 (mem378 Elkies28.K28Z028.datum283 hm1) ⟨75700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum284 (mem378 Elkies28.K28Z028.datum284 hm2) ⟨75701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146277

namespace Row146278
local instance : Fact (Nat.Prime 962243) := ⟨Elkies28.K28Z028.datum289.prime⟩
noncomputable def split : SplitData 962243 where
  t0 := Elkies28.K28Z028.datum289.translatedRoot
  t1 := Elkies28.K28Z028.datum290.translatedRoot
  t2 := Elkies28.K28Z028.datum291.translatedRoot
  exponent := Elkies28.K28Z028.datum289.exponent
  root0 := Elkies28.K28Z028.datum289.root
  root1 := Elkies28.K28Z028.datum290.root
  root2 := Elkies28.K28Z028.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75706, by decide⟩ ⟨75707, by decide⟩ ⟨75708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146278) = [(75706, 2), (75707, 2), (75708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum289 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum290 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum291 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum289 (mem378 Elkies28.K28Z028.datum289 hm0) ⟨75706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum290 (mem378 Elkies28.K28Z028.datum290 hm1) ⟨75707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum291 (mem378 Elkies28.K28Z028.datum291 hm2) ⟨75708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146278

namespace Row146279
local instance : Fact (Nat.Prime 962303) := ⟨Elkies28.K28Z028.datum292.prime⟩
noncomputable def split : SplitData 962303 where
  t0 := Elkies28.K28Z028.datum292.translatedRoot
  t1 := Elkies28.K28Z028.datum293.translatedRoot
  t2 := Elkies28.K28Z028.datum294.translatedRoot
  exponent := Elkies28.K28Z028.datum292.exponent
  root0 := Elkies28.K28Z028.datum292.root
  root1 := Elkies28.K28Z028.datum293.root
  root2 := Elkies28.K28Z028.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75709, by decide⟩ ⟨75710, by decide⟩ ⟨75711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146279) = [(75709, 2), (75710, 2), (75711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum292 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum293 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum294 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum292 (mem378 Elkies28.K28Z028.datum292 hm0) ⟨75709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum293 (mem378 Elkies28.K28Z028.datum293 hm1) ⟨75710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum294 (mem378 Elkies28.K28Z028.datum294 hm2) ⟨75711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146279

namespace Row146280
local instance : Fact (Nat.Prime 962447) := ⟨Elkies28.K28Z028.datum299.prime⟩
noncomputable def split : SplitData 962447 where
  t0 := Elkies28.K28Z028.datum299.translatedRoot
  t1 := Elkies28.K28Z028.datum300.translatedRoot
  t2 := Elkies28.K28Z028.datum301.translatedRoot
  exponent := Elkies28.K28Z028.datum299.exponent
  root0 := Elkies28.K28Z028.datum299.root
  root1 := Elkies28.K28Z028.datum300.root
  root2 := Elkies28.K28Z028.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75716, by decide⟩ ⟨75717, by decide⟩ ⟨75718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146280) = [(75716, 2), (75717, 2), (75718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum299 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum300 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum301 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum299 (mem378 Elkies28.K28Z028.datum299 hm0) ⟨75716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum300 (mem378 Elkies28.K28Z028.datum300 hm1) ⟨75717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum301 (mem378 Elkies28.K28Z028.datum301 hm2) ⟨75718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146280

namespace Row146281
local instance : Fact (Nat.Prime 962471) := ⟨Elkies28.K28Z028.datum302.prime⟩
noncomputable def split : SplitData 962471 where
  t0 := Elkies28.K28Z028.datum302.translatedRoot
  t1 := Elkies28.K28Z028.datum303.translatedRoot
  t2 := Elkies28.K28Z028.datum304.translatedRoot
  exponent := Elkies28.K28Z028.datum302.exponent
  root0 := Elkies28.K28Z028.datum302.root
  root1 := Elkies28.K28Z028.datum303.root
  root2 := Elkies28.K28Z028.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75719, by decide⟩ ⟨75720, by decide⟩ ⟨75721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146281) = [(75719, 2), (75720, 2), (75721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum302 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum303 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum304 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum302 (mem378 Elkies28.K28Z028.datum302 hm0) ⟨75719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum303 (mem378 Elkies28.K28Z028.datum303 hm1) ⟨75720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum304 (mem378 Elkies28.K28Z028.datum304 hm2) ⟨75721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146281

namespace Row146282
local instance : Fact (Nat.Prime 962617) := ⟨Elkies28.K28Z028.datum312.prime⟩
noncomputable def split : SplitData 962617 where
  t0 := Elkies28.K28Z028.datum312.translatedRoot
  t1 := Elkies28.K28Z028.datum313.translatedRoot
  t2 := Elkies28.K28Z028.datum314.translatedRoot
  exponent := Elkies28.K28Z028.datum312.exponent
  root0 := Elkies28.K28Z028.datum312.root
  root1 := Elkies28.K28Z028.datum313.root
  root2 := Elkies28.K28Z028.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75729, by decide⟩ ⟨75730, by decide⟩ ⟨75731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146282) = [(75729, 2), (75730, 2), (75731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum312 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum313 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum314 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum312 (mem378 Elkies28.K28Z028.datum312 hm0) ⟨75729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum313 (mem378 Elkies28.K28Z028.datum313 hm1) ⟨75730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum314 (mem378 Elkies28.K28Z028.datum314 hm2) ⟨75731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146282

namespace Row146283
local instance : Fact (Nat.Prime 962623) := ⟨Elkies28.K28Z028.datum315.prime⟩
noncomputable def split : SplitData 962623 where
  t0 := Elkies28.K28Z028.datum315.translatedRoot
  t1 := Elkies28.K28Z028.datum316.translatedRoot
  t2 := Elkies28.K28Z028.datum317.translatedRoot
  exponent := Elkies28.K28Z028.datum315.exponent
  root0 := Elkies28.K28Z028.datum315.root
  root1 := Elkies28.K28Z028.datum316.root
  root2 := Elkies28.K28Z028.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75732, by decide⟩ ⟨75733, by decide⟩ ⟨75734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146283) = [(75732, 2), (75733, 2), (75734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum315 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum316 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum317 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum315 (mem378 Elkies28.K28Z028.datum315 hm0) ⟨75732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum316 (mem378 Elkies28.K28Z028.datum316 hm1) ⟨75733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum317 (mem378 Elkies28.K28Z028.datum317 hm2) ⟨75734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146283

namespace Row146284
local instance : Fact (Nat.Prime 962627) := ⟨Elkies28.K28Z028.datum318.prime⟩
noncomputable def split : SplitData 962627 where
  t0 := Elkies28.K28Z028.datum318.translatedRoot
  t1 := Elkies28.K28Z028.datum319.translatedRoot
  t2 := Elkies28.K28Z028.datum320.translatedRoot
  exponent := Elkies28.K28Z028.datum318.exponent
  root0 := Elkies28.K28Z028.datum318.root
  root1 := Elkies28.K28Z028.datum319.root
  root2 := Elkies28.K28Z028.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75735, by decide⟩ ⟨75736, by decide⟩ ⟨75737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146284) = [(75735, 2), (75736, 2), (75737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum318 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum319 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum320 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum318 (mem378 Elkies28.K28Z028.datum318 hm0) ⟨75735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum319 (mem378 Elkies28.K28Z028.datum319 hm1) ⟨75736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum320 (mem378 Elkies28.K28Z028.datum320 hm2) ⟨75737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146284

namespace Row146285
local instance : Fact (Nat.Prime 962653) := ⟨Elkies28.K28Z028.datum321.prime⟩
noncomputable def split : SplitData 962653 where
  t0 := Elkies28.K28Z028.datum321.translatedRoot
  t1 := Elkies28.K28Z028.datum322.translatedRoot
  t2 := Elkies28.K28Z028.datum323.translatedRoot
  exponent := Elkies28.K28Z028.datum321.exponent
  root0 := Elkies28.K28Z028.datum321.root
  root1 := Elkies28.K28Z028.datum322.root
  root2 := Elkies28.K28Z028.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75738, by decide⟩ ⟨75739, by decide⟩ ⟨75740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146285) = [(75738, 2), (75739, 2), (75740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum321 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum322 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum323 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum321 (mem378 Elkies28.K28Z028.datum321 hm0) ⟨75738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum322 (mem378 Elkies28.K28Z028.datum322 hm1) ⟨75739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum323 (mem378 Elkies28.K28Z028.datum323 hm2) ⟨75740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146285

namespace Row146286
local instance : Fact (Nat.Prime 962737) := ⟨Elkies28.K28Z028.datum327.prime⟩
noncomputable def split : SplitData 962737 where
  t0 := Elkies28.K28Z028.datum327.translatedRoot
  t1 := Elkies28.K28Z028.datum328.translatedRoot
  t2 := Elkies28.K28Z028.datum329.translatedRoot
  exponent := Elkies28.K28Z028.datum327.exponent
  root0 := Elkies28.K28Z028.datum327.root
  root1 := Elkies28.K28Z028.datum328.root
  root2 := Elkies28.K28Z028.datum329.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75744, by decide⟩ ⟨75745, by decide⟩ ⟨75746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146286) = [(75744, 2), (75745, 2), (75746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum327 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum328 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum329 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum327 (mem378 Elkies28.K28Z028.datum327 hm0) ⟨75744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum328 (mem378 Elkies28.K28Z028.datum328 hm1) ⟨75745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum329 (mem378 Elkies28.K28Z028.datum329 hm2) ⟨75746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146286

namespace Row146287
local instance : Fact (Nat.Prime 962783) := ⟨Elkies28.K28Z028.datum332.prime⟩
noncomputable def split : SplitData 962783 where
  t0 := Elkies28.K28Z028.datum332.translatedRoot
  t1 := Elkies28.K28Z028.datum333.translatedRoot
  t2 := Elkies28.K28Z028.datum334.translatedRoot
  exponent := Elkies28.K28Z028.datum332.exponent
  root0 := Elkies28.K28Z028.datum332.root
  root1 := Elkies28.K28Z028.datum333.root
  root2 := Elkies28.K28Z028.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75749, by decide⟩ ⟨75750, by decide⟩ ⟨75751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146287) = [(75749, 2), (75750, 2), (75751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum332 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum333 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum334 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum332 (mem378 Elkies28.K28Z028.datum332 hm0) ⟨75749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum333 (mem378 Elkies28.K28Z028.datum333 hm1) ⟨75750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum334 (mem378 Elkies28.K28Z028.datum334 hm2) ⟨75751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146287

namespace Row146288
local instance : Fact (Nat.Prime 962867) := ⟨Elkies28.K28Z028.datum339.prime⟩
noncomputable def split : SplitData 962867 where
  t0 := Elkies28.K28Z028.datum339.translatedRoot
  t1 := Elkies28.K28Z028.datum340.translatedRoot
  t2 := Elkies28.K28Z028.datum341.translatedRoot
  exponent := Elkies28.K28Z028.datum339.exponent
  root0 := Elkies28.K28Z028.datum339.root
  root1 := Elkies28.K28Z028.datum340.root
  root2 := Elkies28.K28Z028.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75756, by decide⟩ ⟨75757, by decide⟩ ⟨75758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146288) = [(75756, 2), (75757, 2), (75758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum339 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum340 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum341 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum339 (mem378 Elkies28.K28Z028.datum339 hm0) ⟨75756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum340 (mem378 Elkies28.K28Z028.datum340 hm1) ⟨75757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum341 (mem378 Elkies28.K28Z028.datum341 hm2) ⟨75758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146288

namespace Row146289
local instance : Fact (Nat.Prime 962971) := ⟨Elkies28.K28Z028.datum345.prime⟩
noncomputable def split : SplitData 962971 where
  t0 := Elkies28.K28Z028.datum345.translatedRoot
  t1 := Elkies28.K28Z028.datum346.translatedRoot
  t2 := Elkies28.K28Z028.datum347.translatedRoot
  exponent := Elkies28.K28Z028.datum345.exponent
  root0 := Elkies28.K28Z028.datum345.root
  root1 := Elkies28.K28Z028.datum346.root
  root2 := Elkies28.K28Z028.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75762, by decide⟩ ⟨75763, by decide⟩ ⟨75764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146289) = [(75762, 2), (75763, 2), (75764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum345 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum346 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum347 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum345 (mem378 Elkies28.K28Z028.datum345 hm0) ⟨75762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum346 (mem378 Elkies28.K28Z028.datum346 hm1) ⟨75763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum347 (mem378 Elkies28.K28Z028.datum347 hm2) ⟨75764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146289

namespace Row146290
local instance : Fact (Nat.Prime 963173) := ⟨Elkies28.K28Z028.datum355.prime⟩
noncomputable def split : SplitData 963173 where
  t0 := Elkies28.K28Z028.datum355.translatedRoot
  t1 := Elkies28.K28Z028.datum356.translatedRoot
  t2 := Elkies28.K28Z028.datum357.translatedRoot
  exponent := Elkies28.K28Z028.datum355.exponent
  root0 := Elkies28.K28Z028.datum355.root
  root1 := Elkies28.K28Z028.datum356.root
  root2 := Elkies28.K28Z028.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75772, by decide⟩ ⟨75773, by decide⟩ ⟨75774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146290) = [(75772, 2), (75773, 2), (75774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum355 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum356 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum357 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum355 (mem378 Elkies28.K28Z028.datum355 hm0) ⟨75772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum356 (mem378 Elkies28.K28Z028.datum356 hm1) ⟨75773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum357 (mem378 Elkies28.K28Z028.datum357 hm2) ⟨75774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146290

namespace Row146291
local instance : Fact (Nat.Prime 963187) := ⟨Elkies28.K28Z028.datum359.prime⟩
noncomputable def split : SplitData 963187 where
  t0 := Elkies28.K28Z028.datum359.translatedRoot
  t1 := Elkies28.K28Z028.datum360.translatedRoot
  t2 := Elkies28.K28Z028.datum361.translatedRoot
  exponent := Elkies28.K28Z028.datum359.exponent
  root0 := Elkies28.K28Z028.datum359.root
  root1 := Elkies28.K28Z028.datum360.root
  root2 := Elkies28.K28Z028.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75776, by decide⟩ ⟨75777, by decide⟩ ⟨75778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146291) = [(75776, 2), (75777, 2), (75778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum359 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum360 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum361 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum359 (mem378 Elkies28.K28Z028.datum359 hm0) ⟨75776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum360 (mem378 Elkies28.K28Z028.datum360 hm1) ⟨75777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum361 (mem378 Elkies28.K28Z028.datum361 hm2) ⟨75778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146291

namespace Row146292
local instance : Fact (Nat.Prime 963227) := ⟨Elkies28.K28Z028.datum364.prime⟩
noncomputable def split : SplitData 963227 where
  t0 := Elkies28.K28Z028.datum364.translatedRoot
  t1 := Elkies28.K28Z028.datum365.translatedRoot
  t2 := Elkies28.K28Z028.datum366.translatedRoot
  exponent := Elkies28.K28Z028.datum364.exponent
  root0 := Elkies28.K28Z028.datum364.root
  root1 := Elkies28.K28Z028.datum365.root
  root2 := Elkies28.K28Z028.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75781, by decide⟩ ⟨75782, by decide⟩ ⟨75783, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146292) = [(75781, 2), (75782, 2), (75783, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum364 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum365 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum366 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum364 (mem378 Elkies28.K28Z028.datum364 hm0) ⟨75781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum365 (mem378 Elkies28.K28Z028.datum365 hm1) ⟨75782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum366 (mem378 Elkies28.K28Z028.datum366 hm2) ⟨75783, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146292

namespace Row146293
local instance : Fact (Nat.Prime 963239) := ⟨Elkies28.K28Z028.datum367.prime⟩
noncomputable def split : SplitData 963239 where
  t0 := Elkies28.K28Z028.datum367.translatedRoot
  t1 := Elkies28.K28Z028.datum368.translatedRoot
  t2 := Elkies28.K28Z028.datum369.translatedRoot
  exponent := Elkies28.K28Z028.datum367.exponent
  root0 := Elkies28.K28Z028.datum367.root
  root1 := Elkies28.K28Z028.datum368.root
  root2 := Elkies28.K28Z028.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75784, by decide⟩ ⟨75785, by decide⟩ ⟨75786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146293) = [(75784, 2), (75785, 2), (75786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum367 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum368 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum369 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum367 (mem378 Elkies28.K28Z028.datum367 hm0) ⟨75784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum368 (mem378 Elkies28.K28Z028.datum368 hm1) ⟨75785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum369 (mem378 Elkies28.K28Z028.datum369 hm2) ⟨75786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146293

namespace Row146294
local instance : Fact (Nat.Prime 963397) := ⟨Elkies28.K28Z028.datum380.prime⟩
noncomputable def split : SplitData 963397 where
  t0 := Elkies28.K28Z028.datum380.translatedRoot
  t1 := Elkies28.K28Z028.datum381.translatedRoot
  t2 := Elkies28.K28Z028.datum382.translatedRoot
  exponent := Elkies28.K28Z028.datum380.exponent
  root0 := Elkies28.K28Z028.datum380.root
  root1 := Elkies28.K28Z028.datum381.root
  root2 := Elkies28.K28Z028.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75797, by decide⟩ ⟨75798, by decide⟩ ⟨75799, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146294) = [(75797, 2), (75798, 2), (75799, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum380 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum381 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum382 ∈ Elkies28.K28C378.rawData := by simp [Elkies28.K28C378.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum380 (mem378 Elkies28.K28Z028.datum380 hm0) ⟨75797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum381 (mem378 Elkies28.K28Z028.datum381 hm1) ⟨75798, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum382 (mem378 Elkies28.K28Z028.datum382 hm2) ⟨75799, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146294

namespace Row146295
local instance : Fact (Nat.Prime 963419) := ⟨Elkies28.K28Z028.datum383.prime⟩
noncomputable def split : SplitData 963419 where
  t0 := Elkies28.K28Z028.datum383.translatedRoot
  t1 := Elkies28.K28Z028.datum384.translatedRoot
  t2 := Elkies28.K28Z028.datum385.translatedRoot
  exponent := Elkies28.K28Z028.datum383.exponent
  root0 := Elkies28.K28Z028.datum383.root
  root1 := Elkies28.K28Z028.datum384.root
  root2 := Elkies28.K28Z028.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75800, by decide⟩ ⟨75801, by decide⟩ ⟨75802, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146295) = [(75800, 2), (75801, 2), (75802, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum383 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum384 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum385 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum383 (mem379 Elkies28.K28Z028.datum383 hm0) ⟨75800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum384 (mem379 Elkies28.K28Z028.datum384 hm1) ⟨75801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum385 (mem379 Elkies28.K28Z028.datum385 hm2) ⟨75802, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146295

namespace Row146296
local instance : Fact (Nat.Prime 963667) := ⟨Elkies28.K28Z028.datum396.prime⟩
noncomputable def split : SplitData 963667 where
  t0 := Elkies28.K28Z028.datum396.translatedRoot
  t1 := Elkies28.K28Z028.datum397.translatedRoot
  t2 := Elkies28.K28Z028.datum398.translatedRoot
  exponent := Elkies28.K28Z028.datum396.exponent
  root0 := Elkies28.K28Z028.datum396.root
  root1 := Elkies28.K28Z028.datum397.root
  root2 := Elkies28.K28Z028.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75813, by decide⟩ ⟨75814, by decide⟩ ⟨75815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146296) = [(75813, 2), (75814, 2), (75815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum396 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum397 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum398 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum396 (mem379 Elkies28.K28Z028.datum396 hm0) ⟨75813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum397 (mem379 Elkies28.K28Z028.datum397 hm1) ⟨75814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum398 (mem379 Elkies28.K28Z028.datum398 hm2) ⟨75815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146296

namespace Row146297
local instance : Fact (Nat.Prime 963691) := ⟨Elkies28.K28Z028.datum400.prime⟩
noncomputable def split : SplitData 963691 where
  t0 := Elkies28.K28Z028.datum400.translatedRoot
  t1 := Elkies28.K28Z028.datum401.translatedRoot
  t2 := Elkies28.K28Z028.datum402.translatedRoot
  exponent := Elkies28.K28Z028.datum400.exponent
  root0 := Elkies28.K28Z028.datum400.root
  root1 := Elkies28.K28Z028.datum401.root
  root2 := Elkies28.K28Z028.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75817, by decide⟩ ⟨75818, by decide⟩ ⟨75819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146297) = [(75817, 2), (75818, 2), (75819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum400 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum401 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum402 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum400 (mem379 Elkies28.K28Z028.datum400 hm0) ⟨75817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum401 (mem379 Elkies28.K28Z028.datum401 hm1) ⟨75818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum402 (mem379 Elkies28.K28Z028.datum402 hm2) ⟨75819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146297

namespace Row146298
local instance : Fact (Nat.Prime 963799) := ⟨Elkies28.K28Z028.datum409.prime⟩
noncomputable def split : SplitData 963799 where
  t0 := Elkies28.K28Z028.datum409.translatedRoot
  t1 := Elkies28.K28Z028.datum410.translatedRoot
  t2 := Elkies28.K28Z028.datum411.translatedRoot
  exponent := Elkies28.K28Z028.datum409.exponent
  root0 := Elkies28.K28Z028.datum409.root
  root1 := Elkies28.K28Z028.datum410.root
  root2 := Elkies28.K28Z028.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75826, by decide⟩ ⟨75827, by decide⟩ ⟨75828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146298) = [(75826, 2), (75827, 2), (75828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum409 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum410 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum411 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum409 (mem379 Elkies28.K28Z028.datum409 hm0) ⟨75826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum410 (mem379 Elkies28.K28Z028.datum410 hm1) ⟨75827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum411 (mem379 Elkies28.K28Z028.datum411 hm2) ⟨75828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146298

namespace Row146299
local instance : Fact (Nat.Prime 963973) := ⟨Elkies28.K28Z028.datum418.prime⟩
noncomputable def split : SplitData 963973 where
  t0 := Elkies28.K28Z028.datum418.translatedRoot
  t1 := Elkies28.K28Z028.datum419.translatedRoot
  t2 := Elkies28.K28Z028.datum420.translatedRoot
  exponent := Elkies28.K28Z028.datum418.exponent
  root0 := Elkies28.K28Z028.datum418.root
  root1 := Elkies28.K28Z028.datum419.root
  root2 := Elkies28.K28Z028.datum420.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75835, by decide⟩ ⟨75836, by decide⟩ ⟨75837, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146299) = [(75835, 2), (75836, 2), (75837, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum418 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum419 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum420 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum418 (mem379 Elkies28.K28Z028.datum418 hm0) ⟨75835, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum419 (mem379 Elkies28.K28Z028.datum419 hm1) ⟨75836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum420 (mem379 Elkies28.K28Z028.datum420 hm2) ⟨75837, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146299

namespace Row146300
local instance : Fact (Nat.Prime 964027) := ⟨Elkies28.K28Z028.datum421.prime⟩
noncomputable def split : SplitData 964027 where
  t0 := Elkies28.K28Z028.datum421.translatedRoot
  t1 := Elkies28.K28Z028.datum422.translatedRoot
  t2 := Elkies28.K28Z028.datum423.translatedRoot
  exponent := Elkies28.K28Z028.datum421.exponent
  root0 := Elkies28.K28Z028.datum421.root
  root1 := Elkies28.K28Z028.datum422.root
  root2 := Elkies28.K28Z028.datum423.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75838, by decide⟩ ⟨75839, by decide⟩ ⟨75840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146300) = [(75838, 2), (75839, 2), (75840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum421 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum422 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum423 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum421 (mem379 Elkies28.K28Z028.datum421 hm0) ⟨75838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum422 (mem379 Elkies28.K28Z028.datum422 hm1) ⟨75839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum423 (mem379 Elkies28.K28Z028.datum423 hm2) ⟨75840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146300

namespace Row146301
local instance : Fact (Nat.Prime 964133) := ⟨Elkies28.K28Z028.datum427.prime⟩
noncomputable def split : SplitData 964133 where
  t0 := Elkies28.K28Z028.datum427.translatedRoot
  t1 := Elkies28.K28Z028.datum428.translatedRoot
  t2 := Elkies28.K28Z028.datum429.translatedRoot
  exponent := Elkies28.K28Z028.datum427.exponent
  root0 := Elkies28.K28Z028.datum427.root
  root1 := Elkies28.K28Z028.datum428.root
  root2 := Elkies28.K28Z028.datum429.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75844, by decide⟩ ⟨75845, by decide⟩ ⟨75846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146301) = [(75844, 2), (75845, 2), (75846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum427 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum428 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum429 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum427 (mem379 Elkies28.K28Z028.datum427 hm0) ⟨75844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum428 (mem379 Elkies28.K28Z028.datum428 hm1) ⟨75845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum429 (mem379 Elkies28.K28Z028.datum429 hm2) ⟨75846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146301

namespace Row146302
local instance : Fact (Nat.Prime 964339) := ⟨Elkies28.K28Z028.datum437.prime⟩
noncomputable def split : SplitData 964339 where
  t0 := Elkies28.K28Z028.datum437.translatedRoot
  t1 := Elkies28.K28Z028.datum438.translatedRoot
  t2 := Elkies28.K28Z028.datum439.translatedRoot
  exponent := Elkies28.K28Z028.datum437.exponent
  root0 := Elkies28.K28Z028.datum437.root
  root1 := Elkies28.K28Z028.datum438.root
  root2 := Elkies28.K28Z028.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75854, by decide⟩ ⟨75855, by decide⟩ ⟨75856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146302) = [(75854, 2), (75855, 2), (75856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum437 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum438 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum439 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum437 (mem379 Elkies28.K28Z028.datum437 hm0) ⟨75854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum438 (mem379 Elkies28.K28Z028.datum438 hm1) ⟨75855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum439 (mem379 Elkies28.K28Z028.datum439 hm2) ⟨75856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146302

namespace Row146303
local instance : Fact (Nat.Prime 964351) := ⟨Elkies28.K28Z028.datum440.prime⟩
noncomputable def split : SplitData 964351 where
  t0 := Elkies28.K28Z028.datum440.translatedRoot
  t1 := Elkies28.K28Z028.datum441.translatedRoot
  t2 := Elkies28.K28Z028.datum442.translatedRoot
  exponent := Elkies28.K28Z028.datum440.exponent
  root0 := Elkies28.K28Z028.datum440.root
  root1 := Elkies28.K28Z028.datum441.root
  root2 := Elkies28.K28Z028.datum442.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75857, by decide⟩ ⟨75858, by decide⟩ ⟨75859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146303) = [(75857, 2), (75858, 2), (75859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum440 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum441 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum442 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum440 (mem379 Elkies28.K28Z028.datum440 hm0) ⟨75857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum441 (mem379 Elkies28.K28Z028.datum441 hm1) ⟨75858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum442 (mem379 Elkies28.K28Z028.datum442 hm2) ⟨75859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146303

namespace Row146304
local instance : Fact (Nat.Prime 964357) := ⟨Elkies28.K28Z028.datum443.prime⟩
noncomputable def split : SplitData 964357 where
  t0 := Elkies28.K28Z028.datum443.translatedRoot
  t1 := Elkies28.K28Z028.datum444.translatedRoot
  t2 := Elkies28.K28Z028.datum445.translatedRoot
  exponent := Elkies28.K28Z028.datum443.exponent
  root0 := Elkies28.K28Z028.datum443.root
  root1 := Elkies28.K28Z028.datum444.root
  root2 := Elkies28.K28Z028.datum445.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75860, by decide⟩ ⟨75861, by decide⟩ ⟨75862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146304) = [(75860, 2), (75861, 2), (75862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum443 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum444 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum445 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum443 (mem379 Elkies28.K28Z028.datum443 hm0) ⟨75860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum444 (mem379 Elkies28.K28Z028.datum444 hm1) ⟨75861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum445 (mem379 Elkies28.K28Z028.datum445 hm2) ⟨75862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146304

namespace Row146305
local instance : Fact (Nat.Prime 964373) := ⟨Elkies28.K28Z028.datum446.prime⟩
noncomputable def split : SplitData 964373 where
  t0 := Elkies28.K28Z028.datum446.translatedRoot
  t1 := Elkies28.K28Z028.datum447.translatedRoot
  t2 := Elkies28.K28Z028.datum448.translatedRoot
  exponent := Elkies28.K28Z028.datum446.exponent
  root0 := Elkies28.K28Z028.datum446.root
  root1 := Elkies28.K28Z028.datum447.root
  root2 := Elkies28.K28Z028.datum448.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75863, by decide⟩ ⟨75864, by decide⟩ ⟨75865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146305) = [(75863, 2), (75864, 2), (75865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum446 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum447 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum448 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum446 (mem379 Elkies28.K28Z028.datum446 hm0) ⟨75863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum447 (mem379 Elkies28.K28Z028.datum447 hm1) ⟨75864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum448 (mem379 Elkies28.K28Z028.datum448 hm2) ⟨75865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146305

namespace Row146306
local instance : Fact (Nat.Prime 964507) := ⟨Elkies28.K28Z028.datum452.prime⟩
noncomputable def split : SplitData 964507 where
  t0 := Elkies28.K28Z028.datum452.translatedRoot
  t1 := Elkies28.K28Z028.datum453.translatedRoot
  t2 := Elkies28.K28Z028.datum454.translatedRoot
  exponent := Elkies28.K28Z028.datum452.exponent
  root0 := Elkies28.K28Z028.datum452.root
  root1 := Elkies28.K28Z028.datum453.root
  root2 := Elkies28.K28Z028.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75869, by decide⟩ ⟨75870, by decide⟩ ⟨75871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146306) = [(75869, 2), (75870, 2), (75871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum452 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum453 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum454 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum452 (mem379 Elkies28.K28Z028.datum452 hm0) ⟨75869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum453 (mem379 Elkies28.K28Z028.datum453 hm1) ⟨75870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum454 (mem379 Elkies28.K28Z028.datum454 hm2) ⟨75871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146306

namespace Row146307
local instance : Fact (Nat.Prime 964577) := ⟨Elkies28.K28Z028.datum460.prime⟩
noncomputable def split : SplitData 964577 where
  t0 := Elkies28.K28Z028.datum460.translatedRoot
  t1 := Elkies28.K28Z028.datum461.translatedRoot
  t2 := Elkies28.K28Z028.datum462.translatedRoot
  exponent := Elkies28.K28Z028.datum460.exponent
  root0 := Elkies28.K28Z028.datum460.root
  root1 := Elkies28.K28Z028.datum461.root
  root2 := Elkies28.K28Z028.datum462.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75877, by decide⟩ ⟨75878, by decide⟩ ⟨75879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146307) = [(75877, 2), (75878, 2), (75879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum460 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum461 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum462 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum460 (mem379 Elkies28.K28Z028.datum460 hm0) ⟨75877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum461 (mem379 Elkies28.K28Z028.datum461 hm1) ⟨75878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum462 (mem379 Elkies28.K28Z028.datum462 hm2) ⟨75879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146307

namespace Row146308
local instance : Fact (Nat.Prime 964823) := ⟨Elkies28.K28Z028.datum474.prime⟩
noncomputable def split : SplitData 964823 where
  t0 := Elkies28.K28Z028.datum474.translatedRoot
  t1 := Elkies28.K28Z028.datum475.translatedRoot
  t2 := Elkies28.K28Z028.datum476.translatedRoot
  exponent := Elkies28.K28Z028.datum474.exponent
  root0 := Elkies28.K28Z028.datum474.root
  root1 := Elkies28.K28Z028.datum475.root
  root2 := Elkies28.K28Z028.datum476.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75891, by decide⟩ ⟨75892, by decide⟩ ⟨75893, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146308) = [(75891, 2), (75892, 2), (75893, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum474 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum475 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum476 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum474 (mem379 Elkies28.K28Z028.datum474 hm0) ⟨75891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum475 (mem379 Elkies28.K28Z028.datum475 hm1) ⟨75892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum476 (mem379 Elkies28.K28Z028.datum476 hm2) ⟨75893, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146308

namespace Row146309
local instance : Fact (Nat.Prime 964829) := ⟨Elkies28.K28Z028.datum477.prime⟩
noncomputable def split : SplitData 964829 where
  t0 := Elkies28.K28Z028.datum477.translatedRoot
  t1 := Elkies28.K28Z028.datum478.translatedRoot
  t2 := Elkies28.K28Z028.datum479.translatedRoot
  exponent := Elkies28.K28Z028.datum477.exponent
  root0 := Elkies28.K28Z028.datum477.root
  root1 := Elkies28.K28Z028.datum478.root
  root2 := Elkies28.K28Z028.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75894, by decide⟩ ⟨75895, by decide⟩ ⟨75896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146309) = [(75894, 2), (75895, 2), (75896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum477 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum478 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum479 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum477 (mem379 Elkies28.K28Z028.datum477 hm0) ⟨75894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum478 (mem379 Elkies28.K28Z028.datum478 hm1) ⟨75895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum479 (mem379 Elkies28.K28Z028.datum479 hm2) ⟨75896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146309

namespace Row146310
local instance : Fact (Nat.Prime 964861) := ⟨Elkies28.K28Z028.datum480.prime⟩
noncomputable def split : SplitData 964861 where
  t0 := Elkies28.K28Z028.datum480.translatedRoot
  t1 := Elkies28.K28Z028.datum481.translatedRoot
  t2 := Elkies28.K28Z028.datum482.translatedRoot
  exponent := Elkies28.K28Z028.datum480.exponent
  root0 := Elkies28.K28Z028.datum480.root
  root1 := Elkies28.K28Z028.datum481.root
  root2 := Elkies28.K28Z028.datum482.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75897, by decide⟩ ⟨75898, by decide⟩ ⟨75899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146310) = [(75897, 2), (75898, 2), (75899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum480 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum481 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum482 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum480 (mem379 Elkies28.K28Z028.datum480 hm0) ⟨75897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum481 (mem379 Elkies28.K28Z028.datum481 hm1) ⟨75898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum482 (mem379 Elkies28.K28Z028.datum482 hm2) ⟨75899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146310

namespace Row146311
local instance : Fact (Nat.Prime 964897) := ⟨Elkies28.K28Z028.datum486.prime⟩
noncomputable def split : SplitData 964897 where
  t0 := Elkies28.K28Z028.datum486.translatedRoot
  t1 := Elkies28.K28Z028.datum487.translatedRoot
  t2 := Elkies28.K28Z028.datum488.translatedRoot
  exponent := Elkies28.K28Z028.datum486.exponent
  root0 := Elkies28.K28Z028.datum486.root
  root1 := Elkies28.K28Z028.datum487.root
  root2 := Elkies28.K28Z028.datum488.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75903, by decide⟩ ⟨75904, by decide⟩ ⟨75905, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146311) = [(75903, 2), (75904, 2), (75905, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum486 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum487 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum488 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum486 (mem379 Elkies28.K28Z028.datum486 hm0) ⟨75903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum487 (mem379 Elkies28.K28Z028.datum487 hm1) ⟨75904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum488 (mem379 Elkies28.K28Z028.datum488 hm2) ⟨75905, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146311

namespace Row146312
local instance : Fact (Nat.Prime 965023) := ⟨Elkies28.K28Z028.datum492.prime⟩
noncomputable def split : SplitData 965023 where
  t0 := Elkies28.K28Z028.datum492.translatedRoot
  t1 := Elkies28.K28Z028.datum493.translatedRoot
  t2 := Elkies28.K28Z028.datum494.translatedRoot
  exponent := Elkies28.K28Z028.datum492.exponent
  root0 := Elkies28.K28Z028.datum492.root
  root1 := Elkies28.K28Z028.datum493.root
  root2 := Elkies28.K28Z028.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75909, by decide⟩ ⟨75910, by decide⟩ ⟨75911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146312) = [(75909, 2), (75910, 2), (75911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum492 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum493 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum494 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum492 (mem379 Elkies28.K28Z028.datum492 hm0) ⟨75909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum493 (mem379 Elkies28.K28Z028.datum493 hm1) ⟨75910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum494 (mem379 Elkies28.K28Z028.datum494 hm2) ⟨75911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146312

namespace Row146313
local instance : Fact (Nat.Prime 965113) := ⟨Elkies28.K28Z028.datum497.prime⟩
noncomputable def split : SplitData 965113 where
  t0 := Elkies28.K28Z028.datum497.translatedRoot
  t1 := Elkies28.K28Z028.datum498.translatedRoot
  t2 := Elkies28.K28Z028.datum499.translatedRoot
  exponent := Elkies28.K28Z028.datum497.exponent
  root0 := Elkies28.K28Z028.datum497.root
  root1 := Elkies28.K28Z028.datum498.root
  root2 := Elkies28.K28Z028.datum499.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75914, by decide⟩ ⟨75915, by decide⟩ ⟨75916, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146313) = [(75914, 2), (75915, 2), (75916, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum497 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum498 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum499 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum497 (mem379 Elkies28.K28Z028.datum497 hm0) ⟨75914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum498 (mem379 Elkies28.K28Z028.datum498 hm1) ⟨75915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum499 (mem379 Elkies28.K28Z028.datum499 hm2) ⟨75916, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146313

namespace Row146314
local instance : Fact (Nat.Prime 965117) := ⟨Elkies28.K28Z028.datum500.prime⟩
noncomputable def split : SplitData 965117 where
  t0 := Elkies28.K28Z028.datum500.translatedRoot
  t1 := Elkies28.K28Z028.datum501.translatedRoot
  t2 := Elkies28.K28Z028.datum502.translatedRoot
  exponent := Elkies28.K28Z028.datum500.exponent
  root0 := Elkies28.K28Z028.datum500.root
  root1 := Elkies28.K28Z028.datum501.root
  root2 := Elkies28.K28Z028.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75917, by decide⟩ ⟨75918, by decide⟩ ⟨75919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146314) = [(75917, 2), (75918, 2), (75919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum500 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum501 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum502 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum500 (mem379 Elkies28.K28Z028.datum500 hm0) ⟨75917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum501 (mem379 Elkies28.K28Z028.datum501 hm1) ⟨75918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum502 (mem379 Elkies28.K28Z028.datum502 hm2) ⟨75919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146314

namespace Row146315
local instance : Fact (Nat.Prime 965131) := ⟨Elkies28.K28Z028.datum503.prime⟩
noncomputable def split : SplitData 965131 where
  t0 := Elkies28.K28Z028.datum503.translatedRoot
  t1 := Elkies28.K28Z028.datum504.translatedRoot
  t2 := Elkies28.K28Z028.datum505.translatedRoot
  exponent := Elkies28.K28Z028.datum503.exponent
  root0 := Elkies28.K28Z028.datum503.root
  root1 := Elkies28.K28Z028.datum504.root
  root2 := Elkies28.K28Z028.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75920, by decide⟩ ⟨75921, by decide⟩ ⟨75922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146315) = [(75920, 2), (75921, 2), (75922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum503 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum504 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum505 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum503 (mem379 Elkies28.K28Z028.datum503 hm0) ⟨75920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum504 (mem379 Elkies28.K28Z028.datum504 hm1) ⟨75921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum505 (mem379 Elkies28.K28Z028.datum505 hm2) ⟨75922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146315

namespace Row146316
local instance : Fact (Nat.Prime 965197) := ⟨Elkies28.K28Z028.datum509.prime⟩
noncomputable def split : SplitData 965197 where
  t0 := Elkies28.K28Z028.datum509.translatedRoot
  t1 := Elkies28.K28Z028.datum510.translatedRoot
  t2 := Elkies28.K28Z028.datum511.translatedRoot
  exponent := Elkies28.K28Z028.datum509.exponent
  root0 := Elkies28.K28Z028.datum509.root
  root1 := Elkies28.K28Z028.datum510.root
  root2 := Elkies28.K28Z028.datum511.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75926, by decide⟩ ⟨75927, by decide⟩ ⟨75928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146316) = [(75926, 2), (75927, 2), (75928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum509 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum510 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum511 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum509 (mem379 Elkies28.K28Z028.datum509 hm0) ⟨75926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum510 (mem379 Elkies28.K28Z028.datum510 hm1) ⟨75927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum511 (mem379 Elkies28.K28Z028.datum511 hm2) ⟨75928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146316

namespace Row146317
local instance : Fact (Nat.Prime 965303) := ⟨Elkies28.K28Z028.datum515.prime⟩
noncomputable def split : SplitData 965303 where
  t0 := Elkies28.K28Z028.datum515.translatedRoot
  t1 := Elkies28.K28Z028.datum516.translatedRoot
  t2 := Elkies28.K28Z028.datum517.translatedRoot
  exponent := Elkies28.K28Z028.datum515.exponent
  root0 := Elkies28.K28Z028.datum515.root
  root1 := Elkies28.K28Z028.datum516.root
  root2 := Elkies28.K28Z028.datum517.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75932, by decide⟩ ⟨75933, by decide⟩ ⟨75934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146317) = [(75932, 2), (75933, 2), (75934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum515 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum516 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum517 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum515 (mem379 Elkies28.K28Z028.datum515 hm0) ⟨75932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum516 (mem379 Elkies28.K28Z028.datum516 hm1) ⟨75933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum517 (mem379 Elkies28.K28Z028.datum517 hm2) ⟨75934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146317

namespace Row146318
local instance : Fact (Nat.Prime 965357) := ⟨Elkies28.K28Z028.datum519.prime⟩
noncomputable def split : SplitData 965357 where
  t0 := Elkies28.K28Z028.datum519.translatedRoot
  t1 := Elkies28.K28Z028.datum520.translatedRoot
  t2 := Elkies28.K28Z028.datum521.translatedRoot
  exponent := Elkies28.K28Z028.datum519.exponent
  root0 := Elkies28.K28Z028.datum519.root
  root1 := Elkies28.K28Z028.datum520.root
  root2 := Elkies28.K28Z028.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75936, by decide⟩ ⟨75937, by decide⟩ ⟨75938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146318) = [(75936, 2), (75937, 2), (75938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum519 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum520 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum521 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum519 (mem379 Elkies28.K28Z028.datum519 hm0) ⟨75936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum520 (mem379 Elkies28.K28Z028.datum520 hm1) ⟨75937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum521 (mem379 Elkies28.K28Z028.datum521 hm2) ⟨75938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146318

namespace Row146319
local instance : Fact (Nat.Prime 965407) := ⟨Elkies28.K28Z028.datum523.prime⟩
noncomputable def split : SplitData 965407 where
  t0 := Elkies28.K28Z028.datum523.translatedRoot
  t1 := Elkies28.K28Z028.datum524.translatedRoot
  t2 := Elkies28.K28Z028.datum525.translatedRoot
  exponent := Elkies28.K28Z028.datum523.exponent
  root0 := Elkies28.K28Z028.datum523.root
  root1 := Elkies28.K28Z028.datum524.root
  root2 := Elkies28.K28Z028.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75940, by decide⟩ ⟨75941, by decide⟩ ⟨75942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146319) = [(75940, 2), (75941, 2), (75942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum523 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum524 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum525 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum523 (mem379 Elkies28.K28Z028.datum523 hm0) ⟨75940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum524 (mem379 Elkies28.K28Z028.datum524 hm1) ⟨75941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum525 (mem379 Elkies28.K28Z028.datum525 hm2) ⟨75942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146319

namespace Row146320
local instance : Fact (Nat.Prime 965453) := ⟨Elkies28.K28Z028.datum529.prime⟩
noncomputable def split : SplitData 965453 where
  t0 := Elkies28.K28Z028.datum529.translatedRoot
  t1 := Elkies28.K28Z028.datum530.translatedRoot
  t2 := Elkies28.K28Z028.datum531.translatedRoot
  exponent := Elkies28.K28Z028.datum529.exponent
  root0 := Elkies28.K28Z028.datum529.root
  root1 := Elkies28.K28Z028.datum530.root
  root2 := Elkies28.K28Z028.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75946, by decide⟩ ⟨75947, by decide⟩ ⟨75948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146320) = [(75946, 2), (75947, 2), (75948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum529 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum530 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum531 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum529 (mem379 Elkies28.K28Z028.datum529 hm0) ⟨75946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum530 (mem379 Elkies28.K28Z028.datum530 hm1) ⟨75947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum531 (mem379 Elkies28.K28Z028.datum531 hm2) ⟨75948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146320

namespace Row146321
local instance : Fact (Nat.Prime 965519) := ⟨Elkies28.K28Z028.datum534.prime⟩
noncomputable def split : SplitData 965519 where
  t0 := Elkies28.K28Z028.datum534.translatedRoot
  t1 := Elkies28.K28Z028.datum535.translatedRoot
  t2 := Elkies28.K28Z028.datum536.translatedRoot
  exponent := Elkies28.K28Z028.datum534.exponent
  root0 := Elkies28.K28Z028.datum534.root
  root1 := Elkies28.K28Z028.datum535.root
  root2 := Elkies28.K28Z028.datum536.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75951, by decide⟩ ⟨75952, by decide⟩ ⟨75953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146321) = [(75951, 2), (75952, 2), (75953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum534 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum535 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum536 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum534 (mem379 Elkies28.K28Z028.datum534 hm0) ⟨75951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum535 (mem379 Elkies28.K28Z028.datum535 hm1) ⟨75952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum536 (mem379 Elkies28.K28Z028.datum536 hm2) ⟨75953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146321

namespace Row146322
local instance : Fact (Nat.Prime 965639) := ⟨Elkies28.K28Z028.datum541.prime⟩
noncomputable def split : SplitData 965639 where
  t0 := Elkies28.K28Z028.datum541.translatedRoot
  t1 := Elkies28.K28Z028.datum542.translatedRoot
  t2 := Elkies28.K28Z028.datum543.translatedRoot
  exponent := Elkies28.K28Z028.datum541.exponent
  root0 := Elkies28.K28Z028.datum541.root
  root1 := Elkies28.K28Z028.datum542.root
  root2 := Elkies28.K28Z028.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75958, by decide⟩ ⟨75959, by decide⟩ ⟨75960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146322) = [(75958, 2), (75959, 2), (75960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum541 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum542 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum543 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum541 (mem379 Elkies28.K28Z028.datum541 hm0) ⟨75958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum542 (mem379 Elkies28.K28Z028.datum542 hm1) ⟨75959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum543 (mem379 Elkies28.K28Z028.datum543 hm2) ⟨75960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146322

namespace Row146323
local instance : Fact (Nat.Prime 965677) := ⟨Elkies28.K28Z028.datum544.prime⟩
noncomputable def split : SplitData 965677 where
  t0 := Elkies28.K28Z028.datum544.translatedRoot
  t1 := Elkies28.K28Z028.datum545.translatedRoot
  t2 := Elkies28.K28Z028.datum546.translatedRoot
  exponent := Elkies28.K28Z028.datum544.exponent
  root0 := Elkies28.K28Z028.datum544.root
  root1 := Elkies28.K28Z028.datum545.root
  root2 := Elkies28.K28Z028.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75961, by decide⟩ ⟨75962, by decide⟩ ⟨75963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146323) = [(75961, 2), (75962, 2), (75963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum544 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum545 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum546 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum544 (mem379 Elkies28.K28Z028.datum544 hm0) ⟨75961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum545 (mem379 Elkies28.K28Z028.datum545 hm1) ⟨75962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum546 (mem379 Elkies28.K28Z028.datum546 hm2) ⟨75963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146323

namespace Row146324
local instance : Fact (Nat.Prime 965801) := ⟨Elkies28.K28Z028.datum549.prime⟩
noncomputable def split : SplitData 965801 where
  t0 := Elkies28.K28Z028.datum549.translatedRoot
  t1 := Elkies28.K28Z028.datum550.translatedRoot
  t2 := Elkies28.K28Z028.datum551.translatedRoot
  exponent := Elkies28.K28Z028.datum549.exponent
  root0 := Elkies28.K28Z028.datum549.root
  root1 := Elkies28.K28Z028.datum550.root
  root2 := Elkies28.K28Z028.datum551.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75966, by decide⟩ ⟨75967, by decide⟩ ⟨75968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146324) = [(75966, 2), (75967, 2), (75968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum549 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum550 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum551 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum549 (mem379 Elkies28.K28Z028.datum549 hm0) ⟨75966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum550 (mem379 Elkies28.K28Z028.datum550 hm1) ⟨75967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum551 (mem379 Elkies28.K28Z028.datum551 hm2) ⟨75968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146324

namespace Row146325
local instance : Fact (Nat.Prime 965953) := ⟨Elkies28.K28Z028.datum554.prime⟩
noncomputable def split : SplitData 965953 where
  t0 := Elkies28.K28Z028.datum554.translatedRoot
  t1 := Elkies28.K28Z028.datum555.translatedRoot
  t2 := Elkies28.K28Z028.datum556.translatedRoot
  exponent := Elkies28.K28Z028.datum554.exponent
  root0 := Elkies28.K28Z028.datum554.root
  root1 := Elkies28.K28Z028.datum555.root
  root2 := Elkies28.K28Z028.datum556.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75971, by decide⟩ ⟨75972, by decide⟩ ⟨75973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146325) = [(75971, 2), (75972, 2), (75973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum554 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum555 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum556 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum554 (mem379 Elkies28.K28Z028.datum554 hm0) ⟨75971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum555 (mem379 Elkies28.K28Z028.datum555 hm1) ⟨75972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum556 (mem379 Elkies28.K28Z028.datum556 hm2) ⟨75973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146325

namespace Row146326
local instance : Fact (Nat.Prime 966013) := ⟨Elkies28.K28Z028.datum559.prime⟩
noncomputable def split : SplitData 966013 where
  t0 := Elkies28.K28Z028.datum559.translatedRoot
  t1 := Elkies28.K28Z028.datum560.translatedRoot
  t2 := Elkies28.K28Z028.datum561.translatedRoot
  exponent := Elkies28.K28Z028.datum559.exponent
  root0 := Elkies28.K28Z028.datum559.root
  root1 := Elkies28.K28Z028.datum560.root
  root2 := Elkies28.K28Z028.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75976, by decide⟩ ⟨75977, by decide⟩ ⟨75978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146326) = [(75976, 2), (75977, 2), (75978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum559 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum560 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum561 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum559 (mem379 Elkies28.K28Z028.datum559 hm0) ⟨75976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum560 (mem379 Elkies28.K28Z028.datum560 hm1) ⟨75977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum561 (mem379 Elkies28.K28Z028.datum561 hm2) ⟨75978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146326

namespace Row146327
local instance : Fact (Nat.Prime 966241) := ⟨Elkies28.K28Z028.datum569.prime⟩
noncomputable def split : SplitData 966241 where
  t0 := Elkies28.K28Z028.datum569.translatedRoot
  t1 := Elkies28.K28Z028.datum570.translatedRoot
  t2 := Elkies28.K28Z028.datum571.translatedRoot
  exponent := Elkies28.K28Z028.datum569.exponent
  root0 := Elkies28.K28Z028.datum569.root
  root1 := Elkies28.K28Z028.datum570.root
  root2 := Elkies28.K28Z028.datum571.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75986, by decide⟩ ⟨75987, by decide⟩ ⟨75988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146327) = [(75986, 2), (75987, 2), (75988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum569 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum570 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum571 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum569 (mem379 Elkies28.K28Z028.datum569 hm0) ⟨75986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum570 (mem379 Elkies28.K28Z028.datum570 hm1) ⟨75987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum571 (mem379 Elkies28.K28Z028.datum571 hm2) ⟨75988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146327

namespace Row146328
local instance : Fact (Nat.Prime 966307) := ⟨Elkies28.K28Z028.datum575.prime⟩
noncomputable def split : SplitData 966307 where
  t0 := Elkies28.K28Z028.datum575.translatedRoot
  t1 := Elkies28.K28Z028.datum576.translatedRoot
  t2 := Elkies28.K28Z028.datum577.translatedRoot
  exponent := Elkies28.K28Z028.datum575.exponent
  root0 := Elkies28.K28Z028.datum575.root
  root1 := Elkies28.K28Z028.datum576.root
  root2 := Elkies28.K28Z028.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75992, by decide⟩ ⟨75993, by decide⟩ ⟨75994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146328) = [(75992, 2), (75993, 2), (75994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum575 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum576 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum577 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum575 (mem379 Elkies28.K28Z028.datum575 hm0) ⟨75992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum576 (mem379 Elkies28.K28Z028.datum576 hm1) ⟨75993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum577 (mem379 Elkies28.K28Z028.datum577 hm2) ⟨75994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146328

namespace Row146329
local instance : Fact (Nat.Prime 966337) := ⟨Elkies28.K28Z028.datum580.prime⟩
noncomputable def split : SplitData 966337 where
  t0 := Elkies28.K28Z028.datum580.translatedRoot
  t1 := Elkies28.K28Z028.datum581.translatedRoot
  t2 := Elkies28.K28Z028.datum582.translatedRoot
  exponent := Elkies28.K28Z028.datum580.exponent
  root0 := Elkies28.K28Z028.datum580.root
  root1 := Elkies28.K28Z028.datum581.root
  root2 := Elkies28.K28Z028.datum582.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨75997, by decide⟩ ⟨75998, by decide⟩ ⟨75999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146329) = [(75997, 2), (75998, 2), (75999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum580 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum581 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum582 ∈ Elkies28.K28C379.rawData := by simp [Elkies28.K28C379.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum580 (mem379 Elkies28.K28Z028.datum580 hm0) ⟨75997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum581 (mem379 Elkies28.K28Z028.datum581 hm1) ⟨75998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum582 (mem379 Elkies28.K28Z028.datum582 hm2) ⟨75999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146329

namespace Row146330
local instance : Fact (Nat.Prime 966377) := ⟨Elkies28.K28Z028.datum584.prime⟩
noncomputable def split : SplitData 966377 where
  t0 := Elkies28.K28Z028.datum584.translatedRoot
  t1 := Elkies28.K28Z028.datum585.translatedRoot
  t2 := Elkies28.K28Z028.datum586.translatedRoot
  exponent := Elkies28.K28Z028.datum584.exponent
  root0 := Elkies28.K28Z028.datum584.root
  root1 := Elkies28.K28Z028.datum585.root
  root2 := Elkies28.K28Z028.datum586.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76001, by decide⟩ ⟨76002, by decide⟩ ⟨76003, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146330) = [(76001, 2), (76002, 2), (76003, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum584 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum585 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum586 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum584 (mem380 Elkies28.K28Z028.datum584 hm0) ⟨76001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum585 (mem380 Elkies28.K28Z028.datum585 hm1) ⟨76002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum586 (mem380 Elkies28.K28Z028.datum586 hm2) ⟨76003, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146330

namespace Row146331
local instance : Fact (Nat.Prime 966491) := ⟨Elkies28.K28Z028.datum593.prime⟩
noncomputable def split : SplitData 966491 where
  t0 := Elkies28.K28Z028.datum593.translatedRoot
  t1 := Elkies28.K28Z028.datum594.translatedRoot
  t2 := Elkies28.K28Z028.datum595.translatedRoot
  exponent := Elkies28.K28Z028.datum593.exponent
  root0 := Elkies28.K28Z028.datum593.root
  root1 := Elkies28.K28Z028.datum594.root
  root2 := Elkies28.K28Z028.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76010, by decide⟩ ⟨76011, by decide⟩ ⟨76012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146331) = [(76010, 2), (76011, 2), (76012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum593 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum594 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum595 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum593 (mem380 Elkies28.K28Z028.datum593 hm0) ⟨76010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum594 (mem380 Elkies28.K28Z028.datum594 hm1) ⟨76011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum595 (mem380 Elkies28.K28Z028.datum595 hm2) ⟨76012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146331

namespace Row146332
local instance : Fact (Nat.Prime 966527) := ⟨Elkies28.K28Z028.datum597.prime⟩
noncomputable def split : SplitData 966527 where
  t0 := Elkies28.K28Z028.datum597.translatedRoot
  t1 := Elkies28.K28Z028.datum598.translatedRoot
  t2 := Elkies28.K28Z028.datum599.translatedRoot
  exponent := Elkies28.K28Z028.datum597.exponent
  root0 := Elkies28.K28Z028.datum597.root
  root1 := Elkies28.K28Z028.datum598.root
  root2 := Elkies28.K28Z028.datum599.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76014, by decide⟩ ⟨76015, by decide⟩ ⟨76016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146332) = [(76014, 2), (76015, 2), (76016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum597 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum598 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum599 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum597 (mem380 Elkies28.K28Z028.datum597 hm0) ⟨76014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum598 (mem380 Elkies28.K28Z028.datum598 hm1) ⟨76015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum599 (mem380 Elkies28.K28Z028.datum599 hm2) ⟨76016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146332

namespace Row146333
local instance : Fact (Nat.Prime 966727) := ⟨Elkies28.K28Z028.datum607.prime⟩
noncomputable def split : SplitData 966727 where
  t0 := Elkies28.K28Z028.datum607.translatedRoot
  t1 := Elkies28.K28Z028.datum608.translatedRoot
  t2 := Elkies28.K28Z028.datum609.translatedRoot
  exponent := Elkies28.K28Z028.datum607.exponent
  root0 := Elkies28.K28Z028.datum607.root
  root1 := Elkies28.K28Z028.datum608.root
  root2 := Elkies28.K28Z028.datum609.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76024, by decide⟩ ⟨76025, by decide⟩ ⟨76026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146333) = [(76024, 2), (76025, 2), (76026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum607 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum608 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum609 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum607 (mem380 Elkies28.K28Z028.datum607 hm0) ⟨76024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum608 (mem380 Elkies28.K28Z028.datum608 hm1) ⟨76025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum609 (mem380 Elkies28.K28Z028.datum609 hm2) ⟨76026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146333

namespace Row146334
local instance : Fact (Nat.Prime 966781) := ⟨Elkies28.K28Z028.datum610.prime⟩
noncomputable def split : SplitData 966781 where
  t0 := Elkies28.K28Z028.datum610.translatedRoot
  t1 := Elkies28.K28Z028.datum611.translatedRoot
  t2 := Elkies28.K28Z028.datum612.translatedRoot
  exponent := Elkies28.K28Z028.datum610.exponent
  root0 := Elkies28.K28Z028.datum610.root
  root1 := Elkies28.K28Z028.datum611.root
  root2 := Elkies28.K28Z028.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76027, by decide⟩ ⟨76028, by decide⟩ ⟨76029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146334) = [(76027, 2), (76028, 2), (76029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum610 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum611 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum612 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum610 (mem380 Elkies28.K28Z028.datum610 hm0) ⟨76027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum611 (mem380 Elkies28.K28Z028.datum611 hm1) ⟨76028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum612 (mem380 Elkies28.K28Z028.datum612 hm2) ⟨76029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146334

namespace Row146335
local instance : Fact (Nat.Prime 966871) := ⟨Elkies28.K28Z028.datum615.prime⟩
noncomputable def split : SplitData 966871 where
  t0 := Elkies28.K28Z028.datum615.translatedRoot
  t1 := Elkies28.K28Z028.datum616.translatedRoot
  t2 := Elkies28.K28Z028.datum617.translatedRoot
  exponent := Elkies28.K28Z028.datum615.exponent
  root0 := Elkies28.K28Z028.datum615.root
  root1 := Elkies28.K28Z028.datum616.root
  root2 := Elkies28.K28Z028.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76032, by decide⟩ ⟨76033, by decide⟩ ⟨76034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146335) = [(76032, 2), (76033, 2), (76034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum615 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum616 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum617 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum615 (mem380 Elkies28.K28Z028.datum615 hm0) ⟨76032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum616 (mem380 Elkies28.K28Z028.datum616 hm1) ⟨76033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum617 (mem380 Elkies28.K28Z028.datum617 hm2) ⟨76034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146335

namespace Row146336
local instance : Fact (Nat.Prime 966971) := ⟨Elkies28.K28Z028.datum622.prime⟩
noncomputable def split : SplitData 966971 where
  t0 := Elkies28.K28Z028.datum622.translatedRoot
  t1 := Elkies28.K28Z028.datum623.translatedRoot
  t2 := Elkies28.K28Z028.datum624.translatedRoot
  exponent := Elkies28.K28Z028.datum622.exponent
  root0 := Elkies28.K28Z028.datum622.root
  root1 := Elkies28.K28Z028.datum623.root
  root2 := Elkies28.K28Z028.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76039, by decide⟩ ⟨76040, by decide⟩ ⟨76041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146336) = [(76039, 2), (76040, 2), (76041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum622 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum623 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum624 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum622 (mem380 Elkies28.K28Z028.datum622 hm0) ⟨76039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum623 (mem380 Elkies28.K28Z028.datum623 hm1) ⟨76040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum624 (mem380 Elkies28.K28Z028.datum624 hm2) ⟨76041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146336

namespace Row146337
local instance : Fact (Nat.Prime 966997) := ⟨Elkies28.K28Z028.datum626.prime⟩
noncomputable def split : SplitData 966997 where
  t0 := Elkies28.K28Z028.datum626.translatedRoot
  t1 := Elkies28.K28Z028.datum627.translatedRoot
  t2 := Elkies28.K28Z028.datum628.translatedRoot
  exponent := Elkies28.K28Z028.datum626.exponent
  root0 := Elkies28.K28Z028.datum626.root
  root1 := Elkies28.K28Z028.datum627.root
  root2 := Elkies28.K28Z028.datum628.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76043, by decide⟩ ⟨76044, by decide⟩ ⟨76045, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146337) = [(76043, 2), (76044, 2), (76045, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum626 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum627 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum628 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum626 (mem380 Elkies28.K28Z028.datum626 hm0) ⟨76043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum627 (mem380 Elkies28.K28Z028.datum627 hm1) ⟨76044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum628 (mem380 Elkies28.K28Z028.datum628 hm2) ⟨76045, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146337

namespace Row146338
local instance : Fact (Nat.Prime 967129) := ⟨Elkies28.K28Z028.datum631.prime⟩
noncomputable def split : SplitData 967129 where
  t0 := Elkies28.K28Z028.datum631.translatedRoot
  t1 := Elkies28.K28Z028.datum632.translatedRoot
  t2 := Elkies28.K28Z028.datum633.translatedRoot
  exponent := Elkies28.K28Z028.datum631.exponent
  root0 := Elkies28.K28Z028.datum631.root
  root1 := Elkies28.K28Z028.datum632.root
  root2 := Elkies28.K28Z028.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76048, by decide⟩ ⟨76049, by decide⟩ ⟨76050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146338) = [(76048, 2), (76049, 2), (76050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum631 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum632 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum633 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum631 (mem380 Elkies28.K28Z028.datum631 hm0) ⟨76048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum632 (mem380 Elkies28.K28Z028.datum632 hm1) ⟨76049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum633 (mem380 Elkies28.K28Z028.datum633 hm2) ⟨76050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146338

namespace Row146339
local instance : Fact (Nat.Prime 967171) := ⟨Elkies28.K28Z028.datum635.prime⟩
noncomputable def split : SplitData 967171 where
  t0 := Elkies28.K28Z028.datum635.translatedRoot
  t1 := Elkies28.K28Z028.datum636.translatedRoot
  t2 := Elkies28.K28Z028.datum637.translatedRoot
  exponent := Elkies28.K28Z028.datum635.exponent
  root0 := Elkies28.K28Z028.datum635.root
  root1 := Elkies28.K28Z028.datum636.root
  root2 := Elkies28.K28Z028.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76052, by decide⟩ ⟨76053, by decide⟩ ⟨76054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146339) = [(76052, 2), (76053, 2), (76054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum635 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum636 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum637 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum635 (mem380 Elkies28.K28Z028.datum635 hm0) ⟨76052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum636 (mem380 Elkies28.K28Z028.datum636 hm1) ⟨76053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum637 (mem380 Elkies28.K28Z028.datum637 hm2) ⟨76054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146339

namespace Row146340
local instance : Fact (Nat.Prime 967259) := ⟨Elkies28.K28Z028.datum640.prime⟩
noncomputable def split : SplitData 967259 where
  t0 := Elkies28.K28Z028.datum640.translatedRoot
  t1 := Elkies28.K28Z028.datum641.translatedRoot
  t2 := Elkies28.K28Z028.datum642.translatedRoot
  exponent := Elkies28.K28Z028.datum640.exponent
  root0 := Elkies28.K28Z028.datum640.root
  root1 := Elkies28.K28Z028.datum641.root
  root2 := Elkies28.K28Z028.datum642.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76057, by decide⟩ ⟨76058, by decide⟩ ⟨76059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146340) = [(76057, 2), (76058, 2), (76059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum640 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum641 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum642 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum640 (mem380 Elkies28.K28Z028.datum640 hm0) ⟨76057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum641 (mem380 Elkies28.K28Z028.datum641 hm1) ⟨76058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum642 (mem380 Elkies28.K28Z028.datum642 hm2) ⟨76059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146340

namespace Row146341
local instance : Fact (Nat.Prime 967319) := ⟨Elkies28.K28Z028.datum644.prime⟩
noncomputable def split : SplitData 967319 where
  t0 := Elkies28.K28Z028.datum644.translatedRoot
  t1 := Elkies28.K28Z028.datum645.translatedRoot
  t2 := Elkies28.K28Z028.datum646.translatedRoot
  exponent := Elkies28.K28Z028.datum644.exponent
  root0 := Elkies28.K28Z028.datum644.root
  root1 := Elkies28.K28Z028.datum645.root
  root2 := Elkies28.K28Z028.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76061, by decide⟩ ⟨76062, by decide⟩ ⟨76063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146341) = [(76061, 2), (76062, 2), (76063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum644 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum645 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum646 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum644 (mem380 Elkies28.K28Z028.datum644 hm0) ⟨76061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum645 (mem380 Elkies28.K28Z028.datum645 hm1) ⟨76062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum646 (mem380 Elkies28.K28Z028.datum646 hm2) ⟨76063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146341

namespace Row146342
local instance : Fact (Nat.Prime 967361) := ⟨Elkies28.K28Z028.datum648.prime⟩
noncomputable def split : SplitData 967361 where
  t0 := Elkies28.K28Z028.datum648.translatedRoot
  t1 := Elkies28.K28Z028.datum649.translatedRoot
  t2 := Elkies28.K28Z028.datum650.translatedRoot
  exponent := Elkies28.K28Z028.datum648.exponent
  root0 := Elkies28.K28Z028.datum648.root
  root1 := Elkies28.K28Z028.datum649.root
  root2 := Elkies28.K28Z028.datum650.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76065, by decide⟩ ⟨76066, by decide⟩ ⟨76067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146342) = [(76065, 2), (76066, 2), (76067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum648 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum649 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum650 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum648 (mem380 Elkies28.K28Z028.datum648 hm0) ⟨76065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum649 (mem380 Elkies28.K28Z028.datum649 hm1) ⟨76066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum650 (mem380 Elkies28.K28Z028.datum650 hm2) ⟨76067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146342

namespace Row146343
local instance : Fact (Nat.Prime 967427) := ⟨Elkies28.K28Z028.datum654.prime⟩
noncomputable def split : SplitData 967427 where
  t0 := Elkies28.K28Z028.datum654.translatedRoot
  t1 := Elkies28.K28Z028.datum655.translatedRoot
  t2 := Elkies28.K28Z028.datum656.translatedRoot
  exponent := Elkies28.K28Z028.datum654.exponent
  root0 := Elkies28.K28Z028.datum654.root
  root1 := Elkies28.K28Z028.datum655.root
  root2 := Elkies28.K28Z028.datum656.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76071, by decide⟩ ⟨76072, by decide⟩ ⟨76073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146343) = [(76071, 2), (76072, 2), (76073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum654 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum655 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum656 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum654 (mem380 Elkies28.K28Z028.datum654 hm0) ⟨76071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum655 (mem380 Elkies28.K28Z028.datum655 hm1) ⟨76072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum656 (mem380 Elkies28.K28Z028.datum656 hm2) ⟨76073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146343

namespace Row146344
local instance : Fact (Nat.Prime 967751) := ⟨Elkies28.K28Z028.datum670.prime⟩
noncomputable def split : SplitData 967751 where
  t0 := Elkies28.K28Z028.datum670.translatedRoot
  t1 := Elkies28.K28Z028.datum671.translatedRoot
  t2 := Elkies28.K28Z028.datum672.translatedRoot
  exponent := Elkies28.K28Z028.datum670.exponent
  root0 := Elkies28.K28Z028.datum670.root
  root1 := Elkies28.K28Z028.datum671.root
  root2 := Elkies28.K28Z028.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76087, by decide⟩ ⟨76088, by decide⟩ ⟨76089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146344) = [(76087, 2), (76088, 2), (76089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum670 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum671 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum672 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum670 (mem380 Elkies28.K28Z028.datum670 hm0) ⟨76087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum671 (mem380 Elkies28.K28Z028.datum671 hm1) ⟨76088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum672 (mem380 Elkies28.K28Z028.datum672 hm2) ⟨76089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146344

namespace Row146345
local instance : Fact (Nat.Prime 967753) := ⟨Elkies28.K28Z028.datum673.prime⟩
noncomputable def split : SplitData 967753 where
  t0 := Elkies28.K28Z028.datum673.translatedRoot
  t1 := Elkies28.K28Z028.datum674.translatedRoot
  t2 := Elkies28.K28Z028.datum675.translatedRoot
  exponent := Elkies28.K28Z028.datum673.exponent
  root0 := Elkies28.K28Z028.datum673.root
  root1 := Elkies28.K28Z028.datum674.root
  root2 := Elkies28.K28Z028.datum675.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76090, by decide⟩ ⟨76091, by decide⟩ ⟨76092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146345) = [(76090, 2), (76091, 2), (76092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum673 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum674 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum675 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum673 (mem380 Elkies28.K28Z028.datum673 hm0) ⟨76090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum674 (mem380 Elkies28.K28Z028.datum674 hm1) ⟨76091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum675 (mem380 Elkies28.K28Z028.datum675 hm2) ⟨76092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146345

namespace Row146346
local instance : Fact (Nat.Prime 967781) := ⟨Elkies28.K28Z028.datum677.prime⟩
noncomputable def split : SplitData 967781 where
  t0 := Elkies28.K28Z028.datum677.translatedRoot
  t1 := Elkies28.K28Z028.datum678.translatedRoot
  t2 := Elkies28.K28Z028.datum679.translatedRoot
  exponent := Elkies28.K28Z028.datum677.exponent
  root0 := Elkies28.K28Z028.datum677.root
  root1 := Elkies28.K28Z028.datum678.root
  root2 := Elkies28.K28Z028.datum679.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76094, by decide⟩ ⟨76095, by decide⟩ ⟨76096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146346) = [(76094, 2), (76095, 2), (76096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum677 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum678 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum679 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum677 (mem380 Elkies28.K28Z028.datum677 hm0) ⟨76094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum678 (mem380 Elkies28.K28Z028.datum678 hm1) ⟨76095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum679 (mem380 Elkies28.K28Z028.datum679 hm2) ⟨76096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146346

namespace Row146347
local instance : Fact (Nat.Prime 967831) := ⟨Elkies28.K28Z028.datum682.prime⟩
noncomputable def split : SplitData 967831 where
  t0 := Elkies28.K28Z028.datum682.translatedRoot
  t1 := Elkies28.K28Z028.datum683.translatedRoot
  t2 := Elkies28.K28Z028.datum684.translatedRoot
  exponent := Elkies28.K28Z028.datum682.exponent
  root0 := Elkies28.K28Z028.datum682.root
  root1 := Elkies28.K28Z028.datum683.root
  root2 := Elkies28.K28Z028.datum684.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 146347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨76099, by decide⟩ ⟨76100, by decide⟩ ⟨76101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 146347) = [(76099, 2), (76100, 2), (76101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum682 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum683 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum684 ∈ Elkies28.K28C380.rawData := by simp [Elkies28.K28C380.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z028.datum682 (mem380 Elkies28.K28Z028.datum682 hm0) ⟨76099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum683 (mem380 Elkies28.K28Z028.datum683 hm1) ⟨76100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z028.datum684 (mem380 Elkies28.K28Z028.datum684 hm2) ⟨76101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row146347

def part000 : List (Fin 149155) := [rowFin 146248, rowFin 146249, rowFin 146250, rowFin 146251, rowFin 146252, rowFin 146253, rowFin 146254, rowFin 146255, rowFin 146256, rowFin 146257]

def part001 : List (Fin 149155) := [rowFin 146258, rowFin 146259, rowFin 146260, rowFin 146261, rowFin 146262, rowFin 146263, rowFin 146264, rowFin 146265, rowFin 146266, rowFin 146267]

def part002 : List (Fin 149155) := [rowFin 146268, rowFin 146269, rowFin 146270, rowFin 146271, rowFin 146272, rowFin 146273, rowFin 146274, rowFin 146275, rowFin 146276, rowFin 146277]

def part003 : List (Fin 149155) := [rowFin 146278, rowFin 146279, rowFin 146280, rowFin 146281, rowFin 146282, rowFin 146283, rowFin 146284, rowFin 146285, rowFin 146286, rowFin 146287]

def part004 : List (Fin 149155) := [rowFin 146288, rowFin 146289, rowFin 146290, rowFin 146291, rowFin 146292, rowFin 146293, rowFin 146294, rowFin 146295, rowFin 146296, rowFin 146297]

def part005 : List (Fin 149155) := [rowFin 146298, rowFin 146299, rowFin 146300, rowFin 146301, rowFin 146302, rowFin 146303, rowFin 146304, rowFin 146305, rowFin 146306, rowFin 146307]

def part006 : List (Fin 149155) := [rowFin 146308, rowFin 146309, rowFin 146310, rowFin 146311, rowFin 146312, rowFin 146313, rowFin 146314, rowFin 146315, rowFin 146316, rowFin 146317]

def part007 : List (Fin 149155) := [rowFin 146318, rowFin 146319, rowFin 146320, rowFin 146321, rowFin 146322, rowFin 146323, rowFin 146324, rowFin 146325, rowFin 146326, rowFin 146327]

def part008 : List (Fin 149155) := [rowFin 146328, rowFin 146329, rowFin 146330, rowFin 146331, rowFin 146332, rowFin 146333, rowFin 146334, rowFin 146335, rowFin 146336, rowFin 146337]

def part009 : List (Fin 149155) := [rowFin 146338, rowFin 146339, rowFin 146340, rowFin 146341, rowFin 146342, rowFin 146343, rowFin 146344, rowFin 146345, rowFin 146346, rowFin 146347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146248.done (And.intro Row146249.done (And.intro Row146250.done (And.intro Row146251.done (And.intro Row146252.done (And.intro Row146253.done (And.intro Row146254.done (And.intro Row146255.done (And.intro Row146256.done (Row146257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146258.done (And.intro Row146259.done (And.intro Row146260.done (And.intro Row146261.done (And.intro Row146262.done (And.intro Row146263.done (And.intro Row146264.done (And.intro Row146265.done (And.intro Row146266.done (Row146267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146268.done (And.intro Row146269.done (And.intro Row146270.done (And.intro Row146271.done (And.intro Row146272.done (And.intro Row146273.done (And.intro Row146274.done (And.intro Row146275.done (And.intro Row146276.done (Row146277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146278.done (And.intro Row146279.done (And.intro Row146280.done (And.intro Row146281.done (And.intro Row146282.done (And.intro Row146283.done (And.intro Row146284.done (And.intro Row146285.done (And.intro Row146286.done (Row146287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146288.done (And.intro Row146289.done (And.intro Row146290.done (And.intro Row146291.done (And.intro Row146292.done (And.intro Row146293.done (And.intro Row146294.done (And.intro Row146295.done (And.intro Row146296.done (Row146297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146298.done (And.intro Row146299.done (And.intro Row146300.done (And.intro Row146301.done (And.intro Row146302.done (And.intro Row146303.done (And.intro Row146304.done (And.intro Row146305.done (And.intro Row146306.done (Row146307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146308.done (And.intro Row146309.done (And.intro Row146310.done (And.intro Row146311.done (And.intro Row146312.done (And.intro Row146313.done (And.intro Row146314.done (And.intro Row146315.done (And.intro Row146316.done (Row146317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146318.done (And.intro Row146319.done (And.intro Row146320.done (And.intro Row146321.done (And.intro Row146322.done (And.intro Row146323.done (And.intro Row146324.done (And.intro Row146325.done (And.intro Row146326.done (Row146327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146328.done (And.intro Row146329.done (And.intro Row146330.done (And.intro Row146331.done (And.intro Row146332.done (And.intro Row146333.done (And.intro Row146334.done (And.intro Row146335.done (And.intro Row146336.done (Row146337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row146338.done (And.intro Row146339.done (And.intro Row146340.done (And.intro Row146341.done (And.intro Row146342.done (And.intro Row146343.done (And.intro Row146344.done (And.intro Row146345.done (And.intro Row146346.done (Row146347.done)))))))))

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
end Elkies28.ScalarShards.G127
